module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Daniel Nieves Roldán,
   "On the relationship between Lozi maps and max-type difference equations", arXiv:2209.03582
   (v1), https://arxiv.org/abs/2209.03582, DOI: https://doi.org/10.1080/10236198.2022.2120393.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_03582.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Topological Conjugacies Between Lozi Maps and Max-Type Difference Equations

Formalization of Section 2 and Subsection 5.1 of Antonio Linero Bas and Daniel Nieves Roldán,
*On the relationship between Lozi maps and max-type difference equations* (`arXiv:2209.03582v1`).

## Main results

- `loziSystem1_conjugate_loziSystem2`, `loziSystem2_conjugate_loziSystem3`,
  `loziSystem1_conjugate_loziSystem3`: topological conjugacy among the three Lozi formulations
  ($b \neq 0$), plus `not_isTopologicallyConjugate_loziSystem2_loziSystem3Printed` for the printed
  $b$-free variant of the third formulation.
- `logAffineHomeomorph1D`, `logAffineHomeomorph`: log-affine homeomorphisms
  $u \mapsto \log_A(u^q) + p$ on $(0, \infty)$ and $(0, \infty)^2$.
- `lemma_initial_logb_eq`, `isTopologicalConjugacy_maxTypeMap_genLoziMap`: Lemma 1 and Remark 1
  transforming generalized Lozi maps into max-type difference equations.
- `isTopologicalConjugacy_delta_eq_zero`, `prop_delta_eq_zero`, `prop_delta_eq_zero_sum_one`,
  `example1_part1`, `example1_part2`: Proposition 1 ($\delta = 0$) and Example 1.
- `prop_delta_ne_zero_general`, `prop_delta_ne_zero_gt_one`, `prop_delta_ne_zero_lt_one`,
  `prop_delta_ne_zero_sum_one_gt_one`, `prop_delta_ne_zero_sum_one_lt_one`, `example2`:
  Proposition 2 ($\delta \neq 0$) and Example 2.
- `cor_grove_ladas_delta_zero_repaired`, `cor_grove_ladas_delta_zero_scaled`,
  `not_cor_grove_ladas_delta_zero_unconditioned`, `cor_grove_ladas_delta_pos`,
  `cor_grove_ladas_delta_neg`: Corollary 1 (Grove–Ladas normal forms) and counterexample.
- `loziHalf_isTopologicalConjugacy_emax`, `maxTypeStep_emax_eq`,
  `eqLex_isTopologicalConjugacy_maxFamily`, `loziDiagMap_conjugate_maxType`: explicit conjugacies
  for the max-type families in Sections 3 and 4.
- `abuSaris_gt_one_conjugate`, `abuSaris_gt_one_mutually_conjugate`, `abuSaris_lt_one_conjugate`,
  `abuSaris_lt_one_mutually_conjugate`: Section 5.1 conjugacies for the Abu-Saris–Allan equation.
-/

namespace Papers.arxiv_2209_03582

open Function Set

public section

private lemma maxTypeMap_congr {k₁ l₁ m₁ C₁ D₁ k₂ l₂ m₂ C₂ D₂ : ℝ}
    (hC₁ : 0 < C₁) (hD₁ : 0 < D₁) (hC₂ : 0 < C₂) (hD₂ : 0 < D₂)
    (hk : k₁ = k₂) (hl : l₁ = l₂) (hm : m₁ = m₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    maxTypeMap k₁ l₁ m₁ C₁ D₁ hC₁ hD₁ = maxTypeMap k₂ l₂ m₂ C₂ D₂ hC₂ hD₂ := by
  subst hk hl hm hC hD; rfl

/-! ### Equivalence of the three Lozi formulations -/

/-- The third Lozi formulation is the generalized Lozi map with parameters `(-a, 0, b, 1)`. -/
lemma loziSystem3_eq_genLoziMap (a b : ℝ) : loziSystem3 a b = genLoziMap (-a) 0 b 1 := by
  ext ⟨x, y⟩
  · simp [loziSystem3_apply, genLoziMap_apply]
  · simp [loziSystem3_apply, genLoziMap_apply]; ring

/-- Explicit conjugacy between the first and second Lozi formulations via
`(x, y) ↦ (x, b⁻¹ * y)`. -/
theorem isTopologicalConjugacy_loziSystem1_loziSystem2 {a b : ℝ} (hb : b ≠ 0) :
    ((Homeomorph.refl ℝ).prodCongr
      (Homeomorph.mulLeft₀ b⁻¹ (inv_ne_zero hb))).IsTopologicalConjugacy
        (loziSystem1 a b) (loziSystem2 a b) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro ⟨x, y⟩
  ext <;> simp [loziSystem1_apply, loziSystem2_apply, hb]

/-- The first and second Lozi formulations are topologically conjugate whenever `b ≠ 0`. -/
theorem loziSystem1_conjugate_loziSystem2 {a b : ℝ} (hb : b ≠ 0) :
    Dynamics.IsTopologicallyConjugate (loziSystem1 a b) (loziSystem2 a b) :=
  ⟨_, isTopologicalConjugacy_loziSystem1_loziSystem2 hb⟩

/-- Explicit conjugacy between the second and third Lozi formulations via coordinate swap. -/
theorem isTopologicalConjugacy_loziSystem2_loziSystem3 (a b : ℝ) :
    (Homeomorph.prodComm ℝ ℝ).IsTopologicalConjugacy (loziSystem2 a b) (loziSystem3 a b) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro ⟨x, y⟩
  simp [loziSystem2_apply, loziSystem3_apply]

/-- The second and third Lozi formulations are topologically conjugate for all `a, b ∈ ℝ`. -/
theorem loziSystem2_conjugate_loziSystem3 (a b : ℝ) :
    Dynamics.IsTopologicallyConjugate (loziSystem2 a b) (loziSystem3 a b) :=
  ⟨_, isTopologicalConjugacy_loziSystem2_loziSystem3 a b⟩

/-- The first and third Lozi formulations are topologically conjugate whenever `b ≠ 0`. -/
theorem loziSystem1_conjugate_loziSystem3 {a b : ℝ} (hb : b ≠ 0) :
    Dynamics.IsTopologicallyConjugate (loziSystem1 a b) (loziSystem3 a b) :=
  (loziSystem1_conjugate_loziSystem2 hb).trans (loziSystem2_conjugate_loziSystem3 a b)

/-- Counterexample showing that omitting the parameter `b` in the third Lozi formulation breaks
topological conjugacy with the second formulation at `(a, b) = (1, 2)`: the second system has a
unique fixed point `(-1/2, -1/2)`, whereas the `b`-free variant has two distinct fixed points
`(1, 1)` and `(-1, -1)`. -/
theorem not_isTopologicallyConjugate_loziSystem2_loziSystem3Printed :
    ¬ Dynamics.IsTopologicallyConjugate (loziSystem2 1 2) (loziSystem3Printed 1) := by
  rintro ⟨h, hh⟩
  have huniq : ∀ p : ℝ × ℝ, IsFixedPt (loziSystem2 1 2) p → p = (-(1 / 2), -(1 / 2)) := by
    intro ⟨x, y⟩ hp
    have hp' : (1 - 1 * |x| + 2 * y, x) = (x, y) := by
      simpa [IsFixedPt, loziSystem2_apply] using hp
    rcases Prod.mk.inj hp' with ⟨h1, h2⟩
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h1; linarith
    · rw [abs_of_neg hx] at h1; exact Prod.ext (by linarith) (by linarith)
  have hf1 : IsFixedPt (loziSystem3Printed 1) (1, 1) := by
    simp [IsFixedPt, loziSystem3Printed_apply]
  have hfm1 : IsFixedPt (loziSystem3Printed 1) (-1, -1) := by
    simp [IsFixedPt, loziSystem3Printed_apply]
  have h1 := huniq _ (hh.symm.isFixedPt_iff.mp hf1)
  have h2 := huniq _ (hh.symm.isFixedPt_iff.mp hfm1)
  have heq : ((1 : ℝ), (1 : ℝ)) = (-1, -1) := h.symm.injective (h1.trans h2.symm)
  have hfst : (1 : ℝ) = -1 := congrArg Prod.fst heq
  norm_num at hfst

/-! ### Log-affine homeomorphism and initial transformation -/

private lemma cond_aux {A α q : ℝ}
    (hcond : (1 < A ∧ 0 < α / q) ∨ (0 < A ∧ A < 1 ∧ α / q < 0)) :
    0 < A ∧ A ≠ 1 ∧ q ≠ 0 ∧ α ≠ 0 := by
  rcases hcond with ⟨hA, hq⟩ | ⟨hA0, hA1, hq⟩
  · exact ⟨by linarith, ne_of_gt hA, fun h ↦ by simp [h] at hq, fun h ↦ by simp [h] at hq⟩
  · exact ⟨hA0, ne_of_lt hA1, fun h ↦ by simp [h] at hq, fun h ↦ by simp [h] at hq⟩

private lemma logb_rpow {A z x : ℝ} (hz : 0 < z) : Real.logb A (z ^ x) = x * Real.logb A z := by
  rw [Real.logb, Real.log_rpow hz, Real.logb]; ring

private lemma logb_rpow_self {A x : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) :
    Real.logb A (A ^ x) = x := by
  rw [Real.logb, Real.log_rpow hA0,
    mul_div_cancel_right₀ _ (Real.log_ne_zero_of_pos_of_ne_one hA0 hA1)]

/-- One-dimensional log-affine homeomorphism `(0, ∞) ≃ₜ ℝ` given by `u ↦ log_A (u^q) + p`. -/
noncomputable def logAffineHomeomorph1D {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0) :
    Ioi (0 : ℝ) ≃ₜ ℝ :=
  Real.expOrderIso.toHomeomorph.symm.trans
    ((Homeomorph.mulLeft₀ (q / Real.log A)
        (div_ne_zero hq (Real.log_ne_zero_of_pos_of_ne_one hA0 hA1))).trans
      (Homeomorph.addRight p))

@[simp] lemma logAffineHomeomorph1D_apply {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (u : Ioi (0 : ℝ)) :
    logAffineHomeomorph1D (p := p) hA0 hA1 hq u = Real.logb A (u.1 ^ q) + p := by
  have hu : 0 < u.1 := u.2
  have hexp : Real.expOrderIso.symm u = Real.log u.1 := by
    apply Real.exp_injective
    have h1 : (Real.expOrderIso (Real.expOrderIso.symm u) : ℝ) = u.1 := by
      rw [OrderIso.apply_symm_apply]
    rw [Real.coe_expOrderIso_apply] at h1
    rw [h1, Real.exp_log hu]
  change (q / Real.log A) * Real.expOrderIso.symm u + p = Real.logb A (u.1 ^ q) + p
  rw [hexp, Real.logb, Real.log_rpow hu]; ring

@[simp] lemma logAffineHomeomorph1D_symm_apply {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1)
    (hq : q ≠ 0) (w : ℝ) :
    ((logAffineHomeomorph1D (p := p) hA0 hA1 hq).symm w : ℝ) = A ^ ((w - p) / q) := by
  have hlog : Real.log A ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hA0 hA1
  change (Real.expOrderIso ((q / Real.log A)⁻¹ * (w - p)) : ℝ) = A ^ ((w - p) / q)
  rw [Real.coe_expOrderIso_apply, Real.rpow_def_of_pos hA0]
  congr 1; field_simp [hq, hlog]

/-- Two-dimensional log-affine homeomorphism `(0, ∞)² ≃ₜ ℝ²` applying `logAffineHomeomorph1D`
coordinatewise. -/
noncomputable def logAffineHomeomorph {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0) :
    (Ioi (0 : ℝ) × Ioi (0 : ℝ)) ≃ₜ (ℝ × ℝ) :=
  (logAffineHomeomorph1D (p := p) hA0 hA1 hq).prodCongr
    (logAffineHomeomorph1D (p := p) hA0 hA1 hq)

@[simp] lemma logAffineHomeomorph_apply {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (u v : Ioi (0 : ℝ)) :
    logAffineHomeomorph (p := p) hA0 hA1 hq (u, v) =
      (Real.logb A (u.1 ^ q) + p, Real.logb A (v.1 ^ q) + p) := by
  simp [logAffineHomeomorph]

@[simp] lemma logAffineHomeomorph_fst {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (z : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    (logAffineHomeomorph (p := p) hA0 hA1 hq z).1 = Real.logb A (z.1.1 ^ q) + p := by
  rcases z with ⟨u, v⟩; simp

@[simp] lemma logAffineHomeomorph_snd {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (z : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    (logAffineHomeomorph (p := p) hA0 hA1 hq z).2 = Real.logb A (z.2.1 ^ q) + p := by
  rcases z with ⟨u, v⟩; simp

@[simp] lemma logAffineHomeomorph_symm_fst {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (z : ℝ × ℝ) :
    (((logAffineHomeomorph (p := p) hA0 hA1 hq).symm z).1 : ℝ) = A ^ ((z.1 - p) / q) := by
  rcases z with ⟨x, y⟩; simp [logAffineHomeomorph]

@[simp] lemma logAffineHomeomorph_symm_snd {A p q : ℝ} (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (z : ℝ × ℝ) :
    (((logAffineHomeomorph (p := p) hA0 hA1 hq).symm z).2 : ℝ) = A ^ ((z.2 - p) / q) := by
  rcases z with ⟨x, y⟩; simp [logAffineHomeomorph]

private lemma logb_max_eq {A α p q z : ℝ} (hz : 0 < z)
    (hcond : (1 < A ∧ 0 < α / q) ∨ (0 < A ∧ A < 1 ∧ α / q < 0)) :
    Real.logb A (max (z ^ (2 * α)) (A ^ (-(2 * α * p / q)))) =
      (α / q) * |Real.logb A (z ^ q) + p| + α * Real.logb A z - α * p / q := by
  have ⟨hA0, hA1, hq, _⟩ := cond_aux hcond
  have hzpow : 0 < z ^ (2 * α) := Real.rpow_pos_of_pos hz _
  have hApow : 0 < A ^ (-(2 * α * p / q)) := Real.rpow_pos_of_pos hA0 _
  rw [logb_rpow hz, abs_eq_max_neg]
  rcases hcond with ⟨hA, hαq⟩ | ⟨_, hA1lt, hαq⟩
  · have hmono : Real.logb A (max (z ^ (2 * α)) (A ^ (-(2 * α * p / q)))) =
        max (Real.logb A (z ^ (2 * α))) (Real.logb A (A ^ (-(2 * α * p / q)))) := by
      rcases le_total (z ^ (2 * α)) (A ^ (-(2 * α * p / q))) with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.logb_le_logb_of_le hA hzpow hle)]
      · rw [max_eq_left hle, max_eq_left (Real.logb_le_logb_of_le hA hApow hle)]
    rw [hmono, logb_rpow hz, logb_rpow_self hA0 hA1, mul_max_of_nonneg _ _ hαq.le,
      ← max_add_add_right, ← max_sub_sub_right]
    congr 1 <;> field_simp [hq] <;> ring
  · have hlogA_neg : Real.log A < 0 := Real.log_neg hA0 hA1lt
    have hlogb_anti : ∀ {u v : ℝ}, 0 < u → u ≤ v → Real.logb A v ≤ Real.logb A u := by
      intro u v hu huv
      rw [Real.logb, Real.logb, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (Real.log_le_log hu huv) (inv_nonpos.mpr hlogA_neg.le)
    have hanti : Real.logb A (max (z ^ (2 * α)) (A ^ (-(2 * α * p / q)))) =
        min (Real.logb A (z ^ (2 * α))) (Real.logb A (A ^ (-(2 * α * p / q)))) := by
      rcases le_total (z ^ (2 * α)) (A ^ (-(2 * α * p / q))) with hle | hle
      · rw [max_eq_right hle, min_eq_right (hlogb_anti hzpow hle)]
      · rw [max_eq_left hle, min_eq_left (hlogb_anti hApow hle)]
    have hmul_max : ∀ u v : ℝ, (α / q) * max u v = min ((α / q) * u) ((α / q) * v) := by
      intro u v
      rcases le_total u v with h | h
      · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hαq.le)]
      · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hαq.le)]
    rw [hanti, logb_rpow hz, logb_rpow_self hA0 hA1, hmul_max,
      ← min_add_add_right, ← min_sub_sub_right]
    congr 1 <;> field_simp [hq] <;> ring

private lemma logb_quot_eq {A p q α β γ δ z_prev z_curr : ℝ}
    (hz_prev : 0 < z_prev) (hz_curr : 0 < z_curr)
    (hcond : (1 < A ∧ 0 < α / q) ∨ (0 < A ∧ A < 1 ∧ α / q < 0)) :
    Real.logb A (max (z_curr ^ (2 * α)) (A ^ (-(2 * α * p / q))) /
        (z_curr ^ (α - β) * z_prev ^ (-γ))) + (p * (α + β + γ - 1) + δ) / q =
      (α * |Real.logb A (z_curr ^ q) + p| + β * (Real.logb A (z_curr ^ q) + p) +
        γ * (Real.logb A (z_prev ^ q) + p) + δ - p) / q := by
  have ⟨hA0, _, hq, _⟩ := cond_aux hcond
  have hmaxpos : 0 < max (z_curr ^ (2 * α)) (A ^ (-(2 * α * p / q))) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) (le_max_right _ _)
  have hcurr : 0 < z_curr ^ (α - β) := Real.rpow_pos_of_pos hz_curr _
  have hprev : 0 < z_prev ^ (-γ) := Real.rpow_pos_of_pos hz_prev _
  rw [Real.logb_div hmaxpos.ne' (mul_pos hcurr hprev).ne',
    Real.logb_mul hcurr.ne' hprev.ne', logb_max_eq hz_curr hcond,
    logb_rpow hz_curr, logb_rpow hz_prev, logb_rpow hz_curr, logb_rpow hz_prev]
  field_simp [hq]
  ring

/-- Scalar logarithmic transformation relating a generalized Lozi recurrence to a max-type
difference equation under the sign compatibility condition on `A` and `α / q`. -/
theorem lemma_initial_logb_eq {A p q α β γ δ z_prev z_curr z_next : ℝ}
    (hz_prev : 0 < z_prev) (hz_curr : 0 < z_curr) (hz_next : 0 < z_next)
    (hcond : (1 < A ∧ 0 < α / q) ∨ (0 < A ∧ A < 1 ∧ α / q < 0)) :
    Real.logb A (z_next ^ q) + p =
        α * |Real.logb A (z_curr ^ q) + p| + β * (Real.logb A (z_curr ^ q) + p) +
          γ * (Real.logb A (z_prev ^ q) + p) + δ ↔
      Real.logb A z_next =
        Real.logb A (max (z_curr ^ (2 * α)) (A ^ (-(2 * α * p / q))) /
          (z_curr ^ (α - β) * z_prev ^ (-γ))) + (p * (α + β + γ - 1) + δ) / q := by
  have ⟨_, _, hq, _⟩ := cond_aux hcond
  rw [logb_quot_eq hz_prev hz_curr hcond, logb_rpow hz_next]
  constructor
  · intro h; field_simp [hq]; linarith
  · intro h
    have h' := congrArg (· * q) h
    simp only [div_mul_cancel₀ _ hq] at h'
    linarith

/-- Explicit topological conjugacy between the max-type companion map on `(0, ∞)²` and the
generalized Lozi map on `ℝ²` via `logAffineHomeomorph`. -/
theorem isTopologicalConjugacy_maxTypeMap_genLoziMap {A p q α β γ δ : ℝ}
    (hA0 : 0 < A) (hA1 : A ≠ 1) (hq : q ≠ 0)
    (hcond : (1 < A ∧ 0 < α / q) ∨ (0 < A ∧ A < 1 ∧ α / q < 0)) :
    (logAffineHomeomorph (p := p) hA0 hA1 hq).IsTopologicalConjugacy
      (maxTypeMap (2 * α) (α - β) (-γ) (A ^ (-(2 * α * p / q)))
        (A ^ ((p * (α + β + γ - 1) + δ) / q))
        (Real.rpow_pos_of_pos hA0 _) (Real.rpow_pos_of_pos hA0 _))
      (genLoziMap α β γ δ) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro ⟨u, v⟩
  have hstep : 0 < maxTypeStep (2 * α) (α - β) (-γ) (A ^ (-(2 * α * p / q)))
      (A ^ ((p * (α + β + γ - 1) + δ) / q)) u.1 v.1 :=
    maxTypeStep_pos (Real.rpow_pos_of_pos hA0 _) (Real.rpow_pos_of_pos hA0 _) u.2 v.2
  have hquot : 0 < max (v.1 ^ (2 * α)) (A ^ (-(2 * α * p / q))) /
      (v.1 ^ (α - β) * u.1 ^ (-γ)) :=
    div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) (le_max_right _ _))
      (mul_pos (Real.rpow_pos_of_pos v.2 _) (Real.rpow_pos_of_pos u.2 _))
  apply Prod.ext
  · simp [logAffineHomeomorph_fst, maxTypeMap_fst, genLoziMap_apply]
  · simp only [logAffineHomeomorph_snd, logAffineHomeomorph_apply, genLoziMap_apply,
      maxTypeMap_snd_val]
    have hlogstep : Real.logb A (maxTypeStep (2 * α) (α - β) (-γ) (A ^ (-(2 * α * p / q)))
        (A ^ ((p * (α + β + γ - 1) + δ) / q)) u.1 v.1) =
        Real.logb A (max (v.1 ^ (2 * α)) (A ^ (-(2 * α * p / q))) /
          (v.1 ^ (α - β) * u.1 ^ (-γ))) + (p * (α + β + γ - 1) + δ) / q := by
      rw [maxTypeStep_def, Real.logb_mul hquot.ne' (Real.rpow_pos_of_pos hA0 _).ne',
        logb_rpow_self hA0 hA1]
    exact (lemma_initial_logb_eq u.2 v.2 hstep hcond).mpr hlogstep

/-! ### The homogeneous case `δ = 0` -/

/-- Explicit topological conjugacy for the `δ = 0` case using base `e`, `q = α`, and
`p = -log B / 2`. -/
theorem isTopologicalConjugacy_delta_eq_zero {α β γ B : ℝ} (hα : α ≠ 0) (hB : 0 < B) :
    (logAffineHomeomorph (A := Real.exp 1) (p := -Real.log B / 2) (q := α)
        (Real.exp_pos 1) (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) hα).IsTopologicalConjugacy
      (maxTypeMap (2 * α) (α - β) (-γ) B (B ^ ((α + β + γ - 1) / (-2 * α)))
        hB (Real.rpow_pos_of_pos hB _))
      (genLoziMap α β γ 0) := by
  have hcond : (1 < Real.exp 1 ∧ 0 < α / α) ∨ (0 < Real.exp 1 ∧ Real.exp 1 < 1 ∧ α / α < 0) :=
    Or.inl ⟨Real.one_lt_exp_iff.mpr zero_lt_one, by rw [div_self hα]; norm_num⟩
  have hbase := isTopologicalConjugacy_maxTypeMap_genLoziMap (p := -Real.log B / 2) (β := β)
    (γ := γ) (δ := 0) (Real.exp_pos 1) (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) hα hcond
  have hCeq : (Real.exp 1) ^ (-(2 * α * (-Real.log B / 2) / α)) = B := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
    rw [show 1 * -(2 * α * (-Real.log B / 2) / α) = Real.log B by field_simp [hα], Real.exp_log hB]
  have hDeq : (Real.exp 1) ^ (((-Real.log B / 2) * (α + β + γ - 1) + 0) / α) =
      B ^ ((α + β + γ - 1) / (-2 * α)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.rpow_def_of_pos hB, Real.log_exp]
    congr 1; field_simp [hα]; ring
  convert hbase using 1
  exact maxTypeMap_congr _ _ _ _ rfl rfl rfl hCeq.symm hDeq.symm

/-- For `δ = 0` and `α ≠ 0`, the generalized Lozi map is topologically conjugate to the scaled
max-type equation for every `B > 0`. -/
theorem prop_delta_eq_zero {α β γ B : ℝ} (hα : α ≠ 0) (hB : 0 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ 0)
      (maxTypeMap (2 * α) (α - β) (-γ) B (B ^ ((α + β + γ - 1) / (-2 * α)))
        hB (Real.rpow_pos_of_pos hB _)) :=
  (Dynamics.isTopologicallyConjugate_iff.mpr
    ⟨_, isTopologicalConjugacy_delta_eq_zero hα hB⟩).symm

/-- For `δ = 0`, `α ≠ 0`, and `α + β + γ - 1 = 0`, the generalized Lozi map is topologically
conjugate to the unscaled max-type equation for every `B > 0`. -/
theorem prop_delta_eq_zero_sum_one {α β γ B : ℝ} (hα : α ≠ 0) (hsum : α + β + γ - 1 = 0)
    (hB : 0 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ 0)
      (maxTypeMap (2 * α) (α - β) (-γ) B 1 hB zero_lt_one) := by
  have h := prop_delta_eq_zero (β := β) (γ := γ) hα hB
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ rfl rfl rfl rfl (by rw [hsum, zero_div, Real.rpow_zero])

/-- Explicit conjugacy between `z_{n+1} = max{z_n^3, A} / (z_n z_{n-1})` and
`y_{n+1} = (3/2)|y_n| + (1/2)y_n - y_{n-1}` for all `A > 0`. -/
theorem eqLex_isTopologicalConjugacy_maxFamily {A : ℝ} (hA : 0 < A) :
    (logAffineHomeomorph (A := Real.exp 1) (p := -Real.log A / 2) (q := (3 : ℝ) / 2)
        (Real.exp_pos 1) (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one))
        (by norm_num)).IsTopologicalConjugacy
      (maxTypeMap 3 1 1 A 1 hA zero_lt_one)
      (genLoziMap (3 / 2) (1 / 2) (-1) 0) := by
  have h := isTopologicalConjugacy_delta_eq_zero (α := 3 / 2) (β := 1 / 2) (γ := -1)
    (by norm_num) hA
  have hD : A ^ (((3 : ℝ) / 2 + 1 / 2 + -1 - 1) / (-2 * (3 / 2))) = 1 := by
    rw [show ((3 : ℝ) / 2 + 1 / 2 + -1 - 1) / (-2 * (3 / 2)) = 0 by norm_num, Real.rpow_zero]
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by norm_num) (by norm_num) (by norm_num) rfl hD.symm

/-- The generalized Lozi map `y_{n+1} = (3/2)|y_n| + (1/2)y_n - y_{n-1}` is topologically
conjugate to `z_{n+1} = max{z_n^3, B} / (z_n z_{n-1})` for all `B > 0`. -/
theorem example1_part1 {B : ℝ} (hB : 0 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap (3 / 2) (1 / 2) (-1) 0)
      (maxTypeMap 3 1 1 B 1 hB zero_lt_one) :=
  (Dynamics.isTopologicallyConjugate_iff.mpr
    ⟨_, eqLex_isTopologicalConjugacy_maxFamily hB⟩).symm

/-- The generalized Lozi map `y_{n+1} = |y_n| + y_n + y_{n-1}` is topologically conjugate to
`z_{n+1} = B⁻¹ * max{z_n^2, B} * z_{n-1}` for all `B > 0`. -/
theorem example1_part2 {B : ℝ} (hB : 0 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap 1 1 1 0)
      (maxTypeMap 2 0 (-1) B B⁻¹ hB (inv_pos.mpr hB)) := by
  have h := prop_delta_eq_zero (α := 1) (β := 1) (γ := 1) one_ne_zero hB
  have hD : B ^ (((1 : ℝ) + 1 + 1 - 1) / (-2 * 1)) = B⁻¹ := by
    rw [show ((1 : ℝ) + 1 + 1 - 1) / (-2 * 1) = -1 by norm_num, Real.rpow_neg_one]
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by norm_num) (by norm_num) rfl rfl hD.symm

/-! ### The inhomogeneous case `δ ≠ 0` -/

/-- General topological conjugacy for arbitrary `p, q, A` satisfying the sign condition. -/
theorem prop_delta_ne_zero_general {A p q α β γ δ : ℝ}
    (hcond : (1 < A ∧ 0 < α / q) ∨ (0 < A ∧ A < 1 ∧ α / q < 0)) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) (A ^ (-(2 * α * p / q)))
        (A ^ ((p * (α + β + γ - 1) + δ) / q))
        (Real.rpow_pos_of_pos (by rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith) _)
        (Real.rpow_pos_of_pos (by rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith) _)) := by
  have ⟨hA0, hA1, hq, _⟩ := cond_aux hcond
  exact (Dynamics.isTopologicallyConjugate_iff.mpr
    ⟨_, isTopologicalConjugacy_maxTypeMap_genLoziMap hA0 hA1 hq hcond⟩).symm

private lemma prop_delta_ne_zero_unscaled_aux {α β γ δ A : ℝ} (hα : α ≠ 0)
    (hs : α + β + γ - 1 ≠ 0) (hδ : δ ≠ 0) (hA0 : 0 < A)
    (hcond : (1 < A ∧ 0 < α / (2 * α * δ / (α + β + γ - 1))) ∨
      (0 < A ∧ A < 1 ∧ α / (2 * α * δ / (α + β + γ - 1)) < 0)) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) A 1 hA0 zero_lt_one) := by
  set s : ℝ := α + β + γ - 1
  set p : ℝ := -δ / s
  set q : ℝ := 2 * α * δ / s
  have h := prop_delta_ne_zero_general (A := A) (p := p) (q := q) (α := α) (β := β)
    (γ := γ) (δ := δ) hcond
  have hC : A ^ (-(2 * α * p / q)) = A := by
    rw [show -(2 * α * p / q) = 1 by dsimp [p, q]; field_simp [hα, hδ, hs], Real.rpow_one]
  have hD : A ^ ((p * s + δ) / q) = 1 := by
    rw [show (p * s + δ) / q = 0 by dsimp [p, q]; field_simp [hα, hδ, hs]; ring, Real.rpow_zero]
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ rfl rfl rfl hC.symm hD.symm

/-- When `δ / (α + β + γ - 1) > 0` and `α ≠ 0`, the generalized Lozi map is topologically conjugate
to the unscaled max-type equation for every `B > 1`. -/
theorem prop_delta_ne_zero_gt_one {α β γ δ B : ℝ} (hα : α ≠ 0)
    (hpos : 0 < δ / (α + β + γ - 1)) (hB : 1 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) B 1 (by linarith) zero_lt_one) := by
  have hs : α + β + γ - 1 ≠ 0 := fun h ↦ by simp [h] at hpos
  have hδ : δ ≠ 0 := fun h ↦ by simp [h] at hpos
  have hαq : 0 < α / (2 * α * δ / (α + β + γ - 1)) := by
    rw [show α / (2 * α * δ / (α + β + γ - 1)) = 1 / (2 * (δ / (α + β + γ - 1))) by
      field_simp [hα, hδ, hs]]
    positivity
  exact prop_delta_ne_zero_unscaled_aux hα hs hδ (by linarith) (Or.inl ⟨hB, hαq⟩)

/-- When `δ / (α + β + γ - 1) < 0` and `α ≠ 0`, the generalized Lozi map is topologically conjugate
to the unscaled max-type equation for every `0 < C < 1`. -/
theorem prop_delta_ne_zero_lt_one {α β γ δ C : ℝ} (hα : α ≠ 0)
    (hneg : δ / (α + β + γ - 1) < 0) (hC0 : 0 < C) (hC1 : C < 1) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) C 1 hC0 zero_lt_one) := by
  have hs : α + β + γ - 1 ≠ 0 := fun h ↦ by simp [h] at hneg
  have hδ : δ ≠ 0 := fun h ↦ by simp [h] at hneg
  have hαq : α / (2 * α * δ / (α + β + γ - 1)) < 0 := by
    rw [show α / (2 * α * δ / (α + β + γ - 1)) = 1 / (2 * (δ / (α + β + γ - 1))) by
      field_simp [hα, hδ, hs]]
    exact div_neg_of_pos_of_neg one_pos (by linarith)
  exact prop_delta_ne_zero_unscaled_aux hα hs hδ hC0 (Or.inr ⟨hC0, hC1, hαq⟩)

private lemma prop_delta_ne_zero_scaled_aux {α β γ δ A : ℝ} (hδ : δ ≠ 0) (hA0 : 0 < A)
    (hcond : (1 < A ∧ 0 < α / δ) ∨ (0 < A ∧ A < 1 ∧ α / δ < 0)) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) 1 A zero_lt_one hA0) := by
  have h := prop_delta_ne_zero_general (A := A) (p := 0) (q := δ) (α := α) (β := β)
    (γ := γ) (δ := δ) hcond
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ rfl rfl rfl (by simp) (by simp [div_self hδ])

/-- When `δ / α > 0`, taking `p = 0` conjugates the generalized Lozi map to the multiplicatively
scaled max-type equation with threshold `1` and factor `B` for every `B > 1`. -/
theorem prop_delta_ne_zero_sum_one_gt_one {α β γ δ B : ℝ}
    (hpos : 0 < δ / α) (hB : 1 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) 1 B zero_lt_one (by linarith)) :=
  prop_delta_ne_zero_scaled_aux (fun h ↦ by simp [h] at hpos) (by linarith)
    (Or.inl ⟨hB, by rw [← inv_div]; exact inv_pos.mpr hpos⟩)

/-- When `δ / α < 0`, taking `p = 0` conjugates the generalized Lozi map to the multiplicatively
scaled max-type equation with threshold `1` and factor `C` for every `0 < C < 1`. -/
theorem prop_delta_ne_zero_sum_one_lt_one {α β γ δ C : ℝ}
    (hneg : δ / α < 0) (hC0 : 0 < C) (hC1 : C < 1) :
    Dynamics.IsTopologicallyConjugate (genLoziMap α β γ δ)
      (maxTypeMap (2 * α) (α - β) (-γ) 1 C zero_lt_one hC0) :=
  prop_delta_ne_zero_scaled_aux (fun h ↦ by simp [h] at hneg) hC0
    (Or.inr ⟨hC0, hC1, by rw [← inv_div]; exact inv_lt_zero.mpr hneg⟩)

/-- The generalized Lozi map `y_{n+1} = (1/2)|y_n| - (1/2)y_n - 2y_{n-1} + 1` is topologically
conjugate to `z_{n+1} = (max{z_n, 1} / (z_n z_{n-1}^2)) * B` for all `B > 1`. -/
theorem example2 {B : ℝ} (hB : 1 < B) :
    Dynamics.IsTopologicallyConjugate (genLoziMap (1 / 2) (-(1 / 2)) (-2) 1)
      (maxTypeMap 1 1 2 1 B zero_lt_one (by linarith)) := by
  have h := prop_delta_ne_zero_sum_one_gt_one (α := 1 / 2) (β := -(1 / 2)) (γ := -2) (δ := 1)
    (by norm_num) hB
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by norm_num) (by norm_num) (by norm_num) rfl rfl

/-! ### Grove–Ladas normal forms and erratum counterexample -/

/-- Repaired `δ = 0` Grove–Ladas conjugacy: under `k ≠ 0` and `k - 1 - l - m = 0`, the Lozi map
with `(k/2, k/2 - l, -m, 0)` is conjugate to `x_{n+1} = max{x_n^k, A} / (x_n^l x_{n-1}^m)` for all
`A > 0`. -/
theorem cor_grove_ladas_delta_zero_repaired {k l m A : ℝ} (hk : k ≠ 0)
    (hsum : k - 1 - l - m = 0) (hA : 0 < A) :
    Dynamics.IsTopologicallyConjugate (genLoziMap (k / 2) (k / 2 - l) (-m) 0)
      (maxTypeMap k l m A 1 hA zero_lt_one) := by
  have h := prop_delta_eq_zero_sum_one (α := k / 2) (β := k / 2 - l) (γ := -m)
    (div_ne_zero hk two_ne_zero) (by linarith) hA
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by ring) (by ring) (by ring) rfl rfl

/-- General `δ = 0` Grove–Ladas conjugacy retaining the scaling factor
`A ^ ((k - 1 - l - m) / (-k))` for all `k ≠ 0` and `A > 0`. -/
theorem cor_grove_ladas_delta_zero_scaled {k l m A : ℝ} (hk : k ≠ 0) (hA : 0 < A) :
    Dynamics.IsTopologicallyConjugate (genLoziMap (k / 2) (k / 2 - l) (-m) 0)
      (maxTypeMap k l m A (A ^ ((k - 1 - l - m) / (-k))) hA (Real.rpow_pos_of_pos hA _)) := by
  have h := prop_delta_eq_zero (α := k / 2) (β := k / 2 - l) (γ := -m)
    (div_ne_zero hk two_ne_zero) hA
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by ring) (by ring) (by ring) rfl (by congr 1; ring)

/-- Counterexample showing that the unscaled `δ = 0` Grove–Ladas conjugacy fails without
`k - 1 - l - m = 0`: at `(k, l, m, A) = (2, 0, 0, 2)`, the Lozi map has the fixed point `(0, 0)`,
whereas `z_{n+1} = max{z_n^2, 2}` has no fixed point in `(0, ∞)²`. -/
theorem not_cor_grove_ladas_delta_zero_unconditioned :
    ¬ Dynamics.IsTopologicallyConjugate (genLoziMap 1 1 0 0)
      (maxTypeMap 2 0 0 2 1 (by norm_num) zero_lt_one) := by
  rintro ⟨h, hh⟩
  have hfix0 : IsFixedPt (genLoziMap 1 1 0 0) (0, 0) := by
    simp [IsFixedPt, genLoziMap_apply]
  have hfix : IsFixedPt (maxTypeMap 2 0 0 2 1 (by norm_num) zero_lt_one) (h (0, 0)) :=
    hh.isFixedPt_iff.mp hfix0
  set y : ℝ := (h (0, 0)).2.1
  have hy_eq : max (y ^ (2 : ℝ)) 2 = y := by
    have h2 : ((maxTypeMap 2 0 0 2 1 (by norm_num) zero_lt_one (h (0, 0))).2 : ℝ) = y :=
      congrArg (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ p.2.1) hfix
    simpa [maxTypeMap_snd_val, maxTypeStep_def] using h2
  have h2le : (2 : ℝ) ≤ y := by
    rw [← hy_eq]
    exact le_max_right (y ^ (2 : ℝ)) 2
  have hsqle : y ^ (2 : ℕ) ≤ y := by
    calc y ^ (2 : ℕ) = y ^ (2 : ℝ) := by norm_cast
      _ ≤ max (y ^ (2 : ℝ)) 2 := le_max_left _ _
      _ = y := hy_eq
  nlinarith

/-- For `k ≠ 0` and `δ = k - 1 - l - m`, the Grove–Ladas generalized Lozi map is topologically
conjugate to `x_{n+1} = max{x_n^k, A} / (x_n^l x_{n-1}^m)` for every `A > 1`. -/
theorem cor_grove_ladas_delta_pos {k l m A : ℝ} (hk : k ≠ 0) (hA : 1 < A) :
    Dynamics.IsTopologicallyConjugate (genLoziMap (k / 2) (k / 2 - l) (-m) (k - 1 - l - m))
      (maxTypeMap k l m A 1 (by linarith) zero_lt_one) := by
  by_cases hsum : k - 1 - l - m = 0
  · rw [hsum]; exact cor_grove_ladas_delta_zero_repaired hk hsum (by linarith)
  · have hpos : 0 < (k - 1 - l - m) / (k / 2 + (k / 2 - l) + -m - 1) := by
      rw [show k / 2 + (k / 2 - l) + -m - 1 = k - 1 - l - m by ring, div_self hsum]
      exact zero_lt_one
    have h := prop_delta_ne_zero_gt_one (α := k / 2) (β := k / 2 - l) (γ := -m)
      (δ := k - 1 - l - m) (div_ne_zero hk two_ne_zero) hpos hA
    convert h using 1
    exact maxTypeMap_congr _ _ _ _ (by ring) (by ring) (by ring) rfl rfl

/-- For `k ≠ 0` and `δ = -(k - 1 - l - m)`, the Grove–Ladas generalized Lozi map is topologically
conjugate to `x_{n+1} = max{x_n^k, A} / (x_n^l x_{n-1}^m)` for every `0 < A < 1`. -/
theorem cor_grove_ladas_delta_neg {k l m A : ℝ} (hk : k ≠ 0) (hA0 : 0 < A) (hA1 : A < 1) :
    Dynamics.IsTopologicallyConjugate (genLoziMap (k / 2) (k / 2 - l) (-m) (-(k - 1 - l - m)))
      (maxTypeMap k l m A 1 hA0 zero_lt_one) := by
  by_cases hsum : k - 1 - l - m = 0
  · rw [hsum, neg_zero]; exact cor_grove_ladas_delta_zero_repaired hk hsum hA0
  · have hneg : -(k - 1 - l - m) / (k / 2 + (k / 2 - l) + -m - 1) < 0 := by
      rw [show k / 2 + (k / 2 - l) + -m - 1 = k - 1 - l - m by ring, neg_div, div_self hsum]
      norm_num
    have h := prop_delta_ne_zero_lt_one (α := k / 2) (β := k / 2 - l) (γ := -m)
      (δ := -(k - 1 - l - m)) (div_ne_zero hk two_ne_zero) hneg hA0 hA1
    convert h using 1
    exact maxTypeMap_congr _ _ _ _ (by ring) (by ring) (by ring) rfl rfl

/-! ### Explicit conjugacies for downstream families -/

/-- Simplification of the max-type step function corresponding to `a = b = 1/2`:
`max{y⁻¹, A} / (y^(-1/2) * x^(-1/2)) = (y * x)^(1/2) * max{y⁻¹, A}`. -/
theorem maxTypeStep_emax_eq {A x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    maxTypeStep (-1) (-(1 / 2)) (-(1 / 2)) A 1 x y = (y * x) ^ ((1 : ℝ) / 2) * max y⁻¹ A := by
  rw [maxTypeStep_def, mul_one, Real.rpow_neg_one, ← Real.mul_rpow hy.le hx.le,
    Real.rpow_neg (mul_pos hy hx).le, div_inv_eq_mul, mul_comm]

/-- Explicit topological conjugacy between the max-type equation associated to `a = b = 1/2` and
`loziHalfMap` via `u ↦ log_A u + 1` for every `0 < A < 1`. -/
theorem loziHalf_isTopologicalConjugacy_emax {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    (logAffineHomeomorph (p := (1 : ℝ)) hA0 (ne_of_lt hA1) one_ne_zero).IsTopologicalConjugacy
      (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) loziHalfMap := by
  have hcond : (1 < A ∧ 0 < (-(1 / 2 : ℝ)) / 1) ∨
      (0 < A ∧ A < 1 ∧ (-(1 / 2 : ℝ)) / 1 < 0) :=
    Or.inr ⟨hA0, hA1, by norm_num⟩
  have h := isTopologicalConjugacy_maxTypeMap_genLoziMap (p := 1) (β := 0) (γ := 1 / 2) (δ := 1)
    hA0 (ne_of_lt hA1) one_ne_zero hcond
  have hC : A ^ (-(2 * -(1 / 2 : ℝ) * 1 / 1)) = A := by
    rw [show -(2 * -(1 / 2 : ℝ) * 1 / 1) = 1 by norm_num, Real.rpow_one]
  have hD : A ^ ((1 * (-(1 / 2 : ℝ) + 0 + 1 / 2 - 1) + 1) / 1) = 1 := by
    rw [show (1 * (-(1 / 2 : ℝ) + 0 + 1 / 2 - 1) + 1) / 1 = 0 by norm_num, Real.rpow_zero]
  rw [loziHalfMap_def, loziDiagMap_eq_genLoziMap]
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hC.symm hD.symm

/-- For every `a ≠ 0` and `0 < A < 1`, the diagonal Lozi map `loziDiagMap a` is topologically
conjugate to `z_{n+1} = max{z_n^(-2a), A} / (z_n^(-a) z_{n-1}^(-a))`. -/
theorem loziDiagMap_conjugate_maxType {a A : ℝ} (ha : a ≠ 0) (hA0 : 0 < A) (hA1 : A < 1) :
    Dynamics.IsTopologicallyConjugate (loziDiagMap a)
      (maxTypeMap (-2 * a) (-a) (-a) A 1 hA0 zero_lt_one) := by
  rw [loziDiagMap_eq_genLoziMap]
  have h := prop_delta_ne_zero_lt_one (α := -a) (β := 0) (γ := a) (δ := 1) (neg_ne_zero.mpr ha)
    (by norm_num) hA0 hA1
  convert h using 1
  exact maxTypeMap_congr _ _ _ _ (by ring) (by ring) rfl rfl rfl

/-! ### Abu-Saris–Allan max-type family -/

/-- For every `A > 1`, the Abu-Saris–Allan equation `x_{n+1} = max{x_n^2, A} / (x_n x_{n-1})` is
topologically conjugate to `y_{n+1} = |y_n| - y_{n-1} - 1`. -/
theorem abuSaris_gt_one_conjugate {A : ℝ} (hA : 1 < A) :
    Dynamics.IsTopologicallyConjugate (genLoziMap 1 0 (-1) (-1))
      (maxTypeMap 2 1 1 A 1 (by linarith) zero_lt_one) := by
  have h := cor_grove_ladas_delta_pos (k := 2) (l := 1) (m := 1) (by norm_num) hA
  have hmap : genLoziMap ((2 : ℝ) / 2) (2 / 2 - 1) (-1) (2 - 1 - 1 - 1) =
      genLoziMap 1 0 (-1) (-1) := by
    congr 1 <;> norm_num
  rwa [hmap] at h

/-- All members of the Abu-Saris–Allan family `x_{n+1} = max{x_n^2, A} / (x_n x_{n-1})` with
`A > 1` are mutually topologically conjugate. -/
theorem abuSaris_gt_one_mutually_conjugate {A B : ℝ} (hA : 1 < A) (hB : 1 < B) :
    Dynamics.IsTopologicallyConjugate
      (maxTypeMap 2 1 1 A 1 (by linarith) zero_lt_one)
      (maxTypeMap 2 1 1 B 1 (by linarith) zero_lt_one) :=
  (abuSaris_gt_one_conjugate hA).symm.trans (abuSaris_gt_one_conjugate hB)

/-- For every `0 < A < 1`, the Abu-Saris–Allan equation `x_{n+1} = max{x_n^2, A} / (x_n x_{n-1})` is
topologically conjugate to `y_{n+1} = |y_n| - y_{n-1} + 1`. -/
theorem abuSaris_lt_one_conjugate {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    Dynamics.IsTopologicallyConjugate (genLoziMap 1 0 (-1) 1)
      (maxTypeMap 2 1 1 A 1 hA0 zero_lt_one) := by
  have h := cor_grove_ladas_delta_neg (k := 2) (l := 1) (m := 1) (by norm_num) hA0 hA1
  have hmap : genLoziMap ((2 : ℝ) / 2) (2 / 2 - 1) (-1) (-(2 - 1 - 1 - 1)) =
      genLoziMap 1 0 (-1) 1 := by
    congr 1 <;> norm_num
  rwa [hmap] at h

/-- All members of the Abu-Saris–Allan family `x_{n+1} = max{x_n^2, A} / (x_n x_{n-1})` with
`0 < A < 1` are mutually topologically conjugate. -/
theorem abuSaris_lt_one_mutually_conjugate {A B : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (hB0 : 0 < B) (hB1 : B < 1) :
    Dynamics.IsTopologicallyConjugate
      (maxTypeMap 2 1 1 A 1 hA0 zero_lt_one)
      (maxTypeMap 2 1 1 B 1 hB0 zero_lt_one) :=
  (abuSaris_lt_one_conjugate hA0 hA1).symm.trans (abuSaris_lt_one_conjugate hB0 hB1)

end

end Papers.arxiv_2209_03582
