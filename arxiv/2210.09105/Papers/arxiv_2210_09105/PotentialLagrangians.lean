/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Z. E. Musielak, "New Role of
   Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems",
   arXiv:2210.09105 (v2), https://arxiv.org/abs/2210.09105, DOI:
   https://doi.org/10.1088/1402-4896/acbdcf. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2210_09105.DuffingOscillators

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Potential-Type and Reciprocal Non-Standard Lagrangians, Havas Case, and Errata 5–6

Formalization of Sections 4.5 and 5 of R. Das and Z. E. Musielak, *New Role of Null Lagrangians
in Derivation of Equations of Motion for Dynamical Systems* (`arXiv:2210.09105v2`,
`HO_rd_zm_v12.tex`, lines 643–761), together with a joint intended-domain non-vacuity witness
spanning all oscillator and potential constructions.

## Main declarations

* **Potential-type NSLs (`\label{eomoscillator-potential}`–`\label{lns-potential}`) & Erratum 5**:
  `Papers.arxiv_2210_09105.potentialG`, `Papers.arxiv_2210_09105.potentialF`,
  `Papers.arxiv_2210_09105.potentialNSLagrangian`, `Papers.arxiv_2210_09105.shoPotential`,
  `Papers.arxiv_2210_09105.shoPotentialNSLagrangian`,
  `Papers.arxiv_2210_09105.shoPotentialNSLagrangianErratum`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_corollary1_potential_eq_zero_iff`,
  `Papers.arxiv_2210_09105.potentialG_satisfies_ode`,
  `Papers.arxiv_2210_09105.arctan_log_satisfies_constraint`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_potentialNSLagrangian`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_potentialNSLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.shoPotential_satisfies_ode`,
  `Papers.arxiv_2210_09105.shoPotentialNSLagrangian_corollary1_compat`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_shoPotentialNSLagrangianErratum`,
  `Papers.arxiv_2210_09105.erratum_lnsPotential_missing_m_fails`,
  `Papers.arxiv_2210_09105.erratum_lnsPotential_missing_m_witness`,
  `Papers.arxiv_2210_09105.repaired_shoPotentialNSLagrangian_eq_zero_iff`.
* **Reciprocal NSLs (`\label{ns1}`–`\label{nullcond}`), Erratum 6, & Havas case**:
  `Papers.arxiv_2210_09105.reciprocalNSLagrangian1`,
  `Papers.arxiv_2210_09105.reciprocalNSLagrangian2`,
  `Papers.arxiv_2210_09105.reciprocalNSLagrangian1_eq_reciprocalNSLagrangian2`,
  `Papers.arxiv_2210_09105.erratum_nullcond_neither_suffices_nor_necessary`,
  `Papers.arxiv_2210_09105.repaired_affineVel_null_iff`,
  `Papers.arxiv_2210_09105.repaired_affineVel_potential`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_reciprocalNSLagrangian2_eq_zero_iff`,
  `Papers.arxiv_2210_09105.havasNSLagrangian`,
  `Papers.arxiv_2210_09105.havasNSLagrangian_eq_shoPotentialNSLagrangian`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_havasNSLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.havasNSLagrangian_ne_shoNSLagrangian_witness`.
* **Joint witness**: `Papers.arxiv_2210_09105.oscillators_joint_witness`.

## Source correspondence & errata

`HO_rd_zm_v12.tex` (`arXiv:2210.09105v2`, lines 643–761):
* **Erratum 5 (`\label{lns-potential}`, line 685)**: Drops the multiplier `m` from `+ m * U(x)`
  in `L_{ns}^{potential}`, breaking Euler–Lagrange equivalence whenever `m ≠ 0, 1`
  (`erratum_lnsPotential_missing_m_fails`, `repaired_shoPotentialNSLagrangian_eq_zero_iff`).
* **Erratum 6 (`\label{nullcond}`, lines 722–724)**: Claims `∂_t B = ∂_x(x C)` is necessary and
  sufficient for `B x' + C` to be a null Lagrangian; neither implication holds
  (`erratum_nullcond_neither_suffices_nor_necessary`), and the true condition is `∂_t B = ∂_x C`
  (`repaired_affineVel_null_iff`, `repaired_affineVel_potential`).
* Minor typo (line 703): `F(x)t)` for `F(x, t)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_09105

section PotentialHelpers

private lemma contDiffOn_deriv_of_two_pot {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ (n + 1 : ℕ) Φ₀ I) : ContDiffOn ℝ n (deriv Φ₀) I := by
  have heq : deriv Φ₀ = fun q ↦ fderiv ℝ Φ₀ q 1 := funext fun q ↦ by simp
  rw [heq]; exact ((hΦ₀.fderiv_of_isOpen hI le_rfl).clm_apply contDiffOn_const).congr fun _ _ ↦ rfl

private lemma hasDerivAt_arctan_log (c₀ c₁ u : ℝ) :
    HasDerivAt (fun y ↦ y * (Real.arctan y + c₀) + (c₁ - Real.log (Real.sqrt (1 + y ^ 2))))
      (Real.arctan u + c₀) u := by
  have hS : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y ↦ 1 + y ^ 2) (2 * u) u :=
    ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by simp)
  refine (((hasDerivAt_id u).fun_mul ((Real.hasDerivAt_arctan u).add_const c₀)).fun_add
    (((hsq.sqrt (by positivity)).log hS).const_sub c₁)).congr_deriv ?_
  simp only [id_eq, one_mul]; field_simp; rw [Real.sq_sqrt (by positivity)]; ring

end PotentialHelpers

/-! ### 1. Null Lagrangians and Potential Functions
(`\label{eomoscillator-potential}`–`\label{lns-potential}`) -/

section PotentialOscillators

/-- Logarithmic outer function `c₁ - log √(1 + u^2)`. -/
noncomputable def potentialG (c₁ u : ℝ) : ℝ := c₁ - Real.log (Real.sqrt (1 + u ^ 2))

/-- Arctangent outer function `arctan u + c₀`. -/
noncomputable def potentialF (c₀ u : ℝ) : ℝ := Real.arctan u + c₀

/-- Potential-type non-standard Lagrangian built via `corollary1Lagrangian`. -/
noncomputable def potentialNSLagrangian (Φ₀ : ℝ → ℝ) (U₀ : ℝ × ℝ → ℝ)
    (m c₁ c₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  corollary1Lagrangian (fun (v, q, _) ↦ deriv Φ₀ q * v) (fun _ ↦ 1)
    (fun (_, q, s) ↦ U₀ (q, s)) (fun (v, q, _) ↦ deriv Φ₀ q * v)
    (potentialF c₀) (potentialG c₁) m

/-- Harmonic-oscillator force potential `k - (1 / m) * log √(γ₀ * x^2 + c₁)`. -/
noncomputable def shoPotential (m k γ₀ c₁ x : ℝ) : ℝ :=
  k - (1 / m) * Real.log (Real.sqrt (γ₀ * x ^ 2 + c₁))

/-- Repaired potential-type harmonic oscillator Lagrangian retaining multiplier `m`. -/
noncomputable def shoPotentialNSLagrangian (γ₀ c₁ m k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
    Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) + m * shoPotential m k γ₀ c₁ p.2.1

/-- Erroneous potential-type harmonic oscillator Lagrangian omitting `m` on `shoPotential`. -/
noncomputable def shoPotentialNSLagrangianErratum (γ₀ c₁ m k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
    Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) + shoPotential m k γ₀ c₁ p.2.1

/-- Definitional unfolding of `potentialG`. -/
theorem potentialG_def (c₁ u : ℝ) :
    potentialG c₁ u = c₁ - Real.log (Real.sqrt (1 + u ^ 2)) := rfl

/-- Definitional unfolding of `potentialF`. -/
theorem potentialF_def (c₀ u : ℝ) : potentialF c₀ u = Real.arctan u + c₀ := rfl

/-- Definitional unfolding of `potentialNSLagrangian`. -/
theorem potentialNSLagrangian_def (Φ₀ : ℝ → ℝ) (U₀ : ℝ × ℝ → ℝ) (m c₁ c₀ : ℝ) :
    potentialNSLagrangian Φ₀ U₀ m c₁ c₀ =
      corollary1Lagrangian (fun (v, q, _) ↦ deriv Φ₀ q * v) (fun _ ↦ 1)
        (fun (_, q, s) ↦ U₀ (q, s)) (fun (v, q, _) ↦ deriv Φ₀ q * v)
        (potentialF c₀) (potentialG c₁) m := rfl

/-- Definitional unfolding of `shoPotential`. -/
theorem shoPotential_def (m k γ₀ c₁ x : ℝ) :
    shoPotential m k γ₀ c₁ x = k - (1 / m) * Real.log (Real.sqrt (γ₀ * x ^ 2 + c₁)) := rfl

/-- Definitional unfolding of `shoPotentialNSLagrangian`. -/
theorem shoPotentialNSLagrangian_def (γ₀ c₁ m k : ℝ) (p : ℝ × ℝ × ℝ) :
    shoPotentialNSLagrangian γ₀ c₁ m k p =
      shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
        Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) +
        m * shoPotential m k γ₀ c₁ p.2.1 := rfl

/-- Definitional unfolding of `shoPotentialNSLagrangianErratum`. -/
theorem shoPotentialNSLagrangianErratum_def (γ₀ c₁ m k : ℝ) (p : ℝ × ℝ × ℝ) :
    shoPotentialNSLagrangianErratum γ₀ c₁ m k p =
      shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
        Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) +
        shoPotential m k γ₀ c₁ p.2.1 := rfl

@[simp] theorem potentialG_zero (c₁ : ℝ) : potentialG c₁ 0 = c₁ := by simp [potentialG_def]

@[simp] theorem potentialF_zero (c₀ : ℝ) : potentialF c₀ 0 = c₀ := by simp [potentialF_def]

@[simp] theorem potentialNSLagrangian_apply (Φ₀ : ℝ → ℝ) (U₀ : ℝ × ℝ → ℝ)
    (m c₁ c₀ v q s : ℝ) :
    potentialNSLagrangian Φ₀ U₀ m c₁ c₀ (v, q, s) =
      deriv Φ₀ q * v * (Real.arctan (deriv Φ₀ q * v) + c₀) +
        (c₁ - Real.log (Real.sqrt (1 + (deriv Φ₀ q * v) ^ 2))) + m * U₀ (q, s) := by
  simp [potentialNSLagrangian_def, potentialF_def, potentialG_def]

@[simp] theorem shoPotentialNSLagrangian_zero_vel (γ₀ c₁ m k x t : ℝ) :
    shoPotentialNSLagrangian γ₀ c₁ m k (0, x, t) = m * shoPotential m k γ₀ c₁ x := by
  simp [shoPotentialNSLagrangian_def]

@[simp] theorem shoPotentialNSLagrangianErratum_zero_vel (γ₀ c₁ m k x t : ℝ) :
    shoPotentialNSLagrangianErratum γ₀ c₁ m k (0, x, t) = shoPotential m k γ₀ c₁ x := by
  simp [shoPotentialNSLagrangianErratum_def]

/-- General Euler–Lagrange reduction for the `Q = Lnull, R = 1, λ = 0` potential construction. -/
theorem eulerLagrange1D_corollary1_potential_eq_zero_iff
    {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, p.2.1 ∈ I)
    {U₀ : ℝ × ℝ → ℝ} {F G : ℝ → ℝ} {m : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hU₀ : ContDiffAt ℝ 2 U₀ (x t, t)) (hF : ContDiffAt ℝ 2 F (deriv Φ₀ (x t) * deriv x t))
    (hG : ContDiffAt ℝ 2 G (deriv Φ₀ (x t) * deriv x t))
    (h_lam : ∀ p ∈ W, (deriv Φ₀ p.2.1 * p.1) * deriv F (deriv Φ₀ p.2.1 * p.1) +
        deriv G (deriv Φ₀ p.2.1 * p.1) = 0)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : deriv Φ₀ (x t) * deriv x t ≠ 0)
    (hG'_ne : deriv G (deriv Φ₀ (x t) * deriv x t) ≠ 0) :
    TauCeti.eulerLagrange1D
      (corollary1Lagrangian (fun (v, q, _) ↦ deriv Φ₀ q * v) (fun _ ↦ 1)
        (fun (_, q, s) ↦ U₀ (q, s)) (fun (v, q, _) ↦ deriv Φ₀ q * v) F G m) x t = 0 ↔
      deriv (deriv x) t + deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 +
        m * partialFst U₀ (x t, t) / deriv Φ₀ (x t) ^ 2 *
          (deriv Φ₀ (x t) * deriv x t / deriv G (deriv Φ₀ (x t) * deriv x t)) = 0 := by
  let Lnull : ℝ × ℝ × ℝ → ℝ := fun (v, q, _) ↦ deriv Φ₀ q * v
  have hΦ₀'_cd : ContDiffOn ℝ 2 (deriv Φ₀) I := contDiffOn_deriv_of_two_pot (n := 2) hI hΦ₀
  have hL_cd : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t) :=
    ((hΦ₀'_cd.contDiffAt (hI.mem_nhds (hW_sub _ ht))).comp (deriv x t, x t, t)
      contDiffAt_snd.fst).mul contDiffAt_fst
  have hL_el : TauCeti.eulerLagrange1D Lnull x t = 0 := by
    have heq : Lnull = fun (v, q, s) ↦ (fun p : ℝ × ℝ ↦ deriv Φ₀ p.1) (q, s) * v + 0 := by
      ext ⟨v, q, s⟩; simp [Lnull]
    have hB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv Φ₀ p.1) (I ×ˢ univ) :=
      ((hΦ₀'_cd.of_le one_le_two).comp contDiffOn_fst fun _ hp ↦ hp.1)
    have haff := TauCeti.eulerLagrange1D_affineVel_eq_sub (hI.prod isOpen_univ)
      (C := fun _ ↦ (0 : ℝ)) hB (contDiff_const (c := (0 : ℝ))).contDiffOn hx
      ⟨hW_sub _ ht, Set.mem_univ _⟩
    rw [heq, haff, partialSnd_comp_fst, partialFst_const, sub_zero]
  have hmain := eulerLagrange1D_corollary1Lagrangian hW (Q := Lnull) (R := fun _ ↦ (1 : ℝ))
    (U := fun (_, q, s) ↦ U₀ (q, s)) (Lnull := Lnull) (F := F) (G := G) (m := m) (lam₀ := 0)
    contDiffAt_const (hU₀.comp (deriv x t, x t, t) (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd))
    hL_cd hF hG hx ht (fun ⟨_, _, _⟩ _ ↦ by simp [Lnull])
    (fun ⟨v, q, s⟩ hp ↦ by simpa [Lnull] using h_lam (v, q, s) hp) one_ne_zero hL_ne hL_el
  have hL_vel : TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t = deriv Φ₀ (x t) := by
    rw [TauCeti.lagrangianVelDeriv_def]
    exact (by simpa using (hasDerivAt_id (deriv x t)).const_mul (deriv Φ₀ (x t)) :
      HasDerivAt (fun w ↦ deriv Φ₀ (x t) * w) (deriv Φ₀ (x t)) (deriv x t)).deriv
  have hdL : HasDerivAt (fun s ↦ Lnull (deriv x s, x s, s))
      (deriv Φ₀ (x t) * deriv (deriv x) t + deriv (deriv Φ₀) (x t) * deriv x t ^ 2) t :=
    ((((hΦ₀'_cd.contDiffAt (hI.mem_nhds (hW_sub _ ht))).differentiableAt
      two_ne_zero).hasDerivAt.comp t (hx.differentiableAt two_ne_zero).hasDerivAt).fun_mul
      (((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt)).congr_deriv
      (by dsimp [Function.comp_def]; ring)
  have hdG : deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t =
      deriv G (Lnull (deriv x t, x t, t)) *
        (deriv Φ₀ (x t) * deriv (deriv x) t + deriv (deriv Φ₀) (x t) * deriv x t ^ 2) := by
    simpa [Function.comp_def] using
      (((hG.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt.comp t hdL).deriv
  have hΦ'ne : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) (hW_sub _ ht)
  have hx'ne : deriv x t ≠ 0 := right_ne_zero_of_mul hL_ne
  have hfac : -(deriv Φ₀ (x t) ^ 2 * deriv G (deriv Φ₀ (x t) * deriv x t) /
      (deriv Φ₀ (x t) * deriv x t)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hΦ'ne) hG'_ne) hL_ne)
  rw [hmain, show TauCeti.eulerLagrange1D (fun p ↦ (1 : ℝ) * Lnull p) x t = 0 by
      simpa only [one_mul] using hL_el, TauCeti.eulerLagrange1D_const,
    TauCeti.eulerLagrange1D_posOnly_eq_neg_partialFst U₀ x t, hL_vel, hdG,
    show 0 * F (Lnull (deriv x t, x t, t)) + 0 * G (Lnull (deriv x t, x t, t)) +
        m * -partialFst U₀ (x t, t) + 0 * (TauCeti.lagrangianVelDeriv (fun _ ↦ (1 : ℝ))
            (deriv x t) (x t) t / 1 + deriv Φ₀ (x t) / Lnull (deriv x t, x t, t)) *
          deriv (fun s ↦ Lnull (deriv x s, x s, s)) t -
        deriv Φ₀ (x t) * (1 / Lnull (deriv x t, x t, t)) *
          (deriv G (Lnull (deriv x t, x t, t)) *
            (deriv Φ₀ (x t) * deriv (deriv x) t + deriv (deriv Φ₀) (x t) * deriv x t ^ 2)) =
        -(deriv Φ₀ (x t) ^ 2 * deriv G (deriv Φ₀ (x t) * deriv x t) /
            (deriv Φ₀ (x t) * deriv x t)) *
          (deriv (deriv x) t + deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 +
            m * partialFst U₀ (x t, t) / deriv Φ₀ (x t) ^ 2 *
              (deriv Φ₀ (x t) * deriv x t / deriv G (deriv Φ₀ (x t) * deriv x t))) by
      dsimp only [Lnull]; field_simp; ring, mul_eq_zero]
  simp [hfac]

/-- Global verification of `dG/du = -u / (1 + u^2)` for `potentialG c₁`. -/
theorem potentialG_satisfies_ode (c₁ u : ℝ) : deriv (potentialG c₁) u = -(u / (1 + u ^ 2)) := by
  have heq : potentialG c₁ = fun y ↦ c₁ - Real.log (Real.sqrt (1 + y ^ 2)) := funext fun y ↦ rfl
  have hS : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y ↦ 1 + y ^ 2) (2 * u) u :=
    ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by simp)
  rw [heq]; refine ((((hsq.sqrt (by positivity)).log hS).const_sub c₁).congr_deriv ?_).deriv
  field_simp; rw [Real.sq_sqrt (by positivity)]

/-- Global compatibility `u * (potentialF c₀)' u + (potentialG c₁)' u = 0` for all `u : ℝ`. -/
theorem arctan_log_satisfies_constraint (c₀ c₁ u : ℝ) :
    u * deriv (potentialF c₀) u + deriv (potentialG c₁) u = 0 := by
  have hF : deriv (potentialF c₀) u = 1 / (1 + u ^ 2) := by
    rw [show potentialF c₀ = fun y ↦ Real.arctan y + c₀ from rfl]
    exact ((Real.hasDerivAt_arctan u).add_const c₀).deriv
  rw [hF, potentialG_satisfies_ode]; ring

private lemma eulerLagrange1D_arctan_log_core {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ → ℝ} (hr_cd : ContDiffOn ℝ 1 r I) (hr_ne : ∀ q ∈ I, r q ≠ 0)
    {U₀ : ℝ × ℝ → ℝ} {m c₁ c₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hU₀ : DifferentiableAt ℝ (fun q ↦ U₀ (q, t)) (x t))
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D
      (fun (p : ℝ × ℝ × ℝ) ↦ r p.2.1 * p.1 * (Real.arctan (r p.2.1 * p.1) + c₀) +
        (c₁ - Real.log (Real.sqrt (1 + (r p.2.1 * p.1) ^ 2))) + m * U₀ (p.2.1, p.2.2)) x t =
      r (x t) ^ 2 / (1 + (r (x t) * deriv x t) ^ 2) *
        (deriv (deriv x) t +
          (deriv r (x t) / r (x t) - m * partialFst U₀ (x t, t)) * deriv x t ^ 2 -
          m * partialFst U₀ (x t, t) / r (x t) ^ 2) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun p ↦
    r p.2.1 * p.1 * (Real.arctan (r p.2.1 * p.1) + c₀) +
      (c₁ - Real.log (Real.sqrt (1 + (r p.2.1 * p.1) ^ 2))) + m * U₀ (p.2.1, p.2.2)
  have hvel : ∀ v q s : ℝ, TauCeti.lagrangianVelDeriv L v q s =
      r q * (Real.arctan (r q * v) + c₀) := fun v q s ↦ by
    rw [TauCeti.lagrangianVelDeriv_def]
    have hu : HasDerivAt (fun w ↦ r q * w) (r q) v := by
      simpa using (hasDerivAt_id v).const_mul (r q)
    exact (((((hasDerivAt_arctan_log c₀ c₁ (r q * v)).comp v hu).add_const
      (m * U₀ (q, s))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)).deriv
  have hr_at : HasDerivAt r (deriv r (x t)) (x t) :=
    ((hr_cd.contDiffAt (hI.mem_nhds hxt)).differentiableAt one_ne_zero).hasDerivAt
  have hx1 : HasDerivAt x (deriv x t) t := (hx.differentiableAt two_ne_zero).hasDerivAt
  have hu_t : HasDerivAt (fun s ↦ r (x s) * deriv x s)
      (deriv r (x t) * deriv x t ^ 2 + r (x t) * deriv (deriv x) t) t :=
    ((hr_at.comp t hx1).fun_mul
      ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).congr_deriv
      (by dsimp [Function.comp_def]; ring)
  have hm_fun : TauCeti.lagrangianMomentum L x =
      fun s ↦ r (x s) * (Real.arctan (r (x s) * deriv x s) + c₀) :=
    funext fun s ↦ by rw [TauCeti.lagrangianMomentum_def, hvel]
  have hm_deriv : HasDerivAt (TauCeti.lagrangianMomentum L x)
      (deriv r (x t) * deriv x t * (Real.arctan (r (x t) * deriv x t) + c₀) +
        r (x t) * (deriv r (x t) * deriv x t ^ 2 + r (x t) * deriv (deriv x) t) /
          (1 + (r (x t) * deriv x t) ^ 2)) t := by
    rw [hm_fun]; refine ((hr_at.comp t hx1).fun_mul (hu_t.arctan.add_const c₀)).congr_deriv ?_
    dsimp [Function.comp_def]; field_simp
  have hpos_deriv : HasDerivAt (fun q ↦ L (deriv x t, q, t))
      ((Real.arctan (r (x t) * deriv x t) + c₀) * (deriv r (x t) * deriv x t) +
        m * partialFst U₀ (x t, t)) (x t) := by
    have hU' : HasDerivAt (fun q ↦ m * U₀ (q, t)) (m * partialFst U₀ (x t, t)) (x t) := by
      rw [partialFst_def]; exact hU₀.hasDerivAt.const_mul m
    exact (((hasDerivAt_arctan_log c₀ c₁ (r (x t) * deriv x t)).comp (x t)
      (hr_at.mul_const (deriv x t))).fun_add hU').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_deriv.deriv, hpos_deriv.deriv]
  have hrne : r (x t) ≠ 0 := hr_ne (x t) hxt
  have h1p : 1 + (r (x t) * deriv x t) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact Euler–Lagrange expansion for `potentialNSLagrangian Φ₀ U₀ m c₁ c₀`. -/
theorem eulerLagrange1D_potentialNSLagrangian {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {U₀ : ℝ × ℝ → ℝ} {m c₁ c₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hU₀ : DifferentiableAt ℝ (fun q ↦ U₀ (q, t)) (x t))
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D (potentialNSLagrangian Φ₀ U₀ m c₁ c₀) x t =
      deriv Φ₀ (x t) ^ 2 / (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) *
        (deriv (deriv x) t +
          (deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) - m * partialFst U₀ (x t, t)) *
            deriv x t ^ 2 -
          m * partialFst U₀ (x t, t) / deriv Φ₀ (x t) ^ 2) := by
  have heq : potentialNSLagrangian Φ₀ U₀ m c₁ c₀ =
      fun p ↦ deriv Φ₀ p.2.1 * p.1 * (Real.arctan (deriv Φ₀ p.2.1 * p.1) + c₀) +
        (c₁ - Real.log (Real.sqrt (1 + (deriv Φ₀ p.2.1 * p.1) ^ 2))) + m * U₀ (p.2.1, p.2.2) := by
    ext ⟨v, q, s⟩; exact potentialNSLagrangian_apply Φ₀ U₀ m c₁ c₀ v q s
  rw [heq]
  exact eulerLagrange1D_arctan_log_core hI (contDiffOn_deriv_of_two_pot (n := 1) hI hΦ₀)
    hΦ₀' hU₀ hx hxt

/-- Unconditional recovery of `x'' t + γ₀ * f(x t) = 0` from `potentialNSLagrangian`. -/
theorem eulerLagrange1D_potentialNSLagrangian_eq_zero_iff {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {U₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {γ₀ m c₁ c₀ : ℝ} (hm : m ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hU₀ : DifferentiableAt ℝ (fun q ↦ U₀ (q, t)) (x t))
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I)
    (hgauge : deriv (deriv Φ₀) (x t) + γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3 = 0)
    (hpot : partialFst U₀ (x t, t) + (γ₀ / m) * f (x t) * deriv Φ₀ (x t) ^ 2 = 0) :
    TauCeti.eulerLagrange1D (potentialNSLagrangian Φ₀ U₀ m c₁ c₀) x t = 0 ↔
      deriv (deriv x) t + γ₀ * f (x t) = 0 := by
  have hr_ne : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) hxt
  have hfac : deriv Φ₀ (x t) ^ 2 / (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hr_ne) (by positivity)
  have hmU : m * partialFst U₀ (x t, t) = -(γ₀ * f (x t) * deriv Φ₀ (x t) ^ 2) := by
    rw [show partialFst U₀ (x t, t) = -((γ₀ / m) * f (x t) * deriv Φ₀ (x t) ^ 2) by linarith]
    field_simp
  have hΦd : deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) = -(γ₀ * f (x t) * deriv Φ₀ (x t) ^ 2) := by
    rw [show deriv (deriv Φ₀) (x t) = -(γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3) by linarith]
    field_simp
  rw [eulerLagrange1D_potentialNSLagrangian hI hΦ₀ hΦ₀' hU₀ hx hxt, mul_eq_zero,
    show deriv (deriv x) t +
      (deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) - m * partialFst U₀ (x t, t)) * deriv x t ^ 2 -
      m * partialFst U₀ (x t, t) / deriv Φ₀ (x t) ^ 2 = deriv (deriv x) t + γ₀ * f (x t) by
      rw [hΦd, hmU]; field_simp; ring]
  simp [hfac]

private lemma shoD_pot_hasDerivAt (γ₀ c₁ q : ℝ) :
    HasDerivAt (fun y ↦ γ₀ * y ^ 2 + c₁) (2 * γ₀ * q) q :=
  (((hasDerivAt_pow 2 q).const_mul γ₀).add_const c₁).congr_deriv (by ring)

/-- Verification that `shoPotential m k γ₀ c₁` solves `U'(x) + (γ₀ / m) * x / (γ₀ x^2 + c₁) = 0`. -/
theorem shoPotential_satisfies_ode {m k γ₀ c₁ x : ℝ} (hm : m ≠ 0)
    (hpos : 0 < γ₀ * x ^ 2 + c₁) :
    deriv (shoPotential m k γ₀ c₁) x + (γ₀ / m) * x * (γ₀ * x ^ 2 + c₁)⁻¹ = 0 := by
  have heq : shoPotential m k γ₀ c₁ =
      fun y ↦ k - (1 / m) * Real.log (Real.sqrt (γ₀ * y ^ 2 + c₁)) := funext fun y ↦ rfl
  have hd : HasDerivAt (shoPotential m k γ₀ c₁) (-((γ₀ / m) * x * (γ₀ * x ^ 2 + c₁)⁻¹)) x := by
    rw [heq]; refine ((((shoD_pot_hasDerivAt γ₀ c₁ x).sqrt hpos.ne').log
      (Real.sqrt_pos.mpr hpos).ne').const_mul (1 / m) |>.const_sub k).congr_deriv ?_
    field_simp; rw [Real.sq_sqrt hpos.le]
  rw [hd.deriv]; ring

/-- Compatibility of `shoPotentialNSLagrangian` with `potentialNSLagrangian`
(`corollary1Lagrangian`) on any open convex interval `I` where `0 < γ₀ * q ^ 2 + c₁`. -/
theorem shoPotentialNSLagrangian_corollary1_compat {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ γ₀ c₁ m k : ℝ} (hx₀ : x₀ ∈ I) (hpos : ∀ q ∈ I, 0 < γ₀ * q ^ 2 + c₁)
    {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ I) :
    shoPotentialNSLagrangian γ₀ c₁ m k p =
      potentialNSLagrangian (fun q ↦ shoGauge x₀ γ₀ c₁ (q, 0))
        (fun r ↦ shoPotential m k γ₀ c₁ r.1) m 0 0 p := by
  have hcov := shoGauge_totalTimeDeriv_eq hI hIc hx₀ hpos
  have hdΦ : deriv (fun q ↦ shoGauge x₀ γ₀ c₁ (q, 0)) p.2.1 =
      (Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁))⁻¹ := by
    have ht := hcov.2 1 p.2.1 0 hp
    rw [TauCeti.totalTimeDeriv_def, partialSnd_shoGauge, add_zero, mul_one,
      shoNullLagrangian_def, one_div, partialFst_def] at ht
    exact ht
  rw [potentialNSLagrangian_apply, hdΦ]
  have hln : (Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁))⁻¹ * p.1 = shoNullLagrangian γ₀ c₁ p := by
    rw [shoNullLagrangian_def, div_eq_mul_inv, mul_comm]
  rw [hln, add_zero, zero_sub, shoPotentialNSLagrangian_def]; ring

private lemma shoPotential_arctan_log_el {γ₀ c₁ m k mult : ℝ} (hm : m ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D
      (fun p : ℝ × ℝ × ℝ ↦
        shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
          Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) +
          mult * shoPotential m k γ₀ c₁ p.2.1) x t =
      (1 / (γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2)) *
        (deriv (deriv x) t + (mult / m) * γ₀ * x t +
          ((mult / m - 1) * (γ₀ * x t / (γ₀ * x t ^ 2 + c₁))) * deriv x t ^ 2) := by
  let I : Set ℝ := {q : ℝ | 0 < γ₀ * q ^ 2 + c₁}
  have hI : IsOpen I :=
    isOpen_lt continuous_const ((continuous_const.mul (continuous_pow 2)).add continuous_const)
  let r : ℝ → ℝ := fun q ↦ (Real.sqrt (γ₀ * q ^ 2 + c₁))⁻¹
  have hr_cd : ContDiffOn ℝ 1 r I :=
    (((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffOn.sqrt
      fun q hq ↦ ne_of_gt hq).inv fun q hq ↦ (Real.sqrt_pos.mpr hq).ne'
  have hU_diff : DifferentiableAt ℝ (fun q ↦ shoPotential m k γ₀ c₁ q) (x t) :=
    (((((shoD_pot_hasDerivAt γ₀ c₁ (x t)).sqrt hpos.ne').log
      (Real.sqrt_pos.mpr hpos).ne').const_mul (1 / m) |>.const_sub k).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (shoPotential_def m k γ₀ c₁ y).symm)).differentiableAt
  let U₀ : ℝ × ℝ → ℝ := fun p ↦ shoPotential m k γ₀ c₁ p.1
  have heq : (fun p : ℝ × ℝ × ℝ ↦
        shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
          Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) +
          mult * shoPotential m k γ₀ c₁ p.2.1) =
      fun p : ℝ × ℝ × ℝ ↦ r p.2.1 * p.1 * (Real.arctan (r p.2.1 * p.1) + 0) +
        (0 - Real.log (Real.sqrt (1 + (r p.2.1 * p.1) ^ 2))) + mult * U₀ (p.2.1, p.2.2) := by
    ext ⟨v, q, s⟩; simp [shoNullLagrangian_def, r, U₀, div_eq_mul_inv, mul_comm, sub_eq_add_neg]
  rw [heq, eulerLagrange1D_arctan_log_core hI hr_cd (fun q hq ↦ inv_ne_zero
    (Real.sqrt_pos.mpr hq).ne') hU_diff hx hpos]
  have hr2 : r (x t) ^ 2 = (γ₀ * x t ^ 2 + c₁)⁻¹ := by
    dsimp only [r]; rw [inv_pow, Real.sq_sqrt hpos.le]
  have hrd : deriv r (x t) / r (x t) = -(γ₀ * x t) / (γ₀ * x t ^ 2 + c₁) := by
    have h1 : deriv r (x t) =
        -(γ₀ * x t) / ((γ₀ * x t ^ 2 + c₁) * Real.sqrt (γ₀ * x t ^ 2 + c₁)) := by
      have hSne : Real.sqrt (γ₀ * x t ^ 2 + c₁) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hd : HasDerivAt r
          (-(γ₀ * x t) / ((γ₀ * x t ^ 2 + c₁) * Real.sqrt (γ₀ * x t ^ 2 + c₁))) (x t) := by
        refine (((shoD_pot_hasDerivAt γ₀ c₁ (x t)).sqrt hpos.ne').fun_inv hSne).congr_deriv ?_
        field_simp; rw [Real.sq_sqrt hpos.le]
      exact hd.deriv
    rw [h1]; dsimp only [r]; field_simp
  have hUd : partialFst U₀ (x t, t) = -((γ₀ / m) * x t * (γ₀ * x t ^ 2 + c₁)⁻¹) := by
    dsimp only [U₀]; rw [partialFst_comp_fst]
    linarith [shoPotential_satisfies_ode (k := k) hm hpos]
  rw [mul_pow, hrd, hUd, hr2]
  have hden : γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (deriv x t)]
  field_simp; ring

/-- Exact Euler–Lagrange evaluation for `shoPotentialNSLagrangianErratum`. -/
theorem eulerLagrange1D_shoPotentialNSLagrangianErratum {γ₀ c₁ m k : ℝ} (hm : m ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum γ₀ c₁ m k) x t =
      (1 / (γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2)) *
        (deriv (deriv x) t + (γ₀ / m) * x t +
          ((1 - m) / m) * (γ₀ * x t / (γ₀ * x t ^ 2 + c₁)) * deriv x t ^ 2) := by
  have heq : shoPotentialNSLagrangianErratum γ₀ c₁ m k = fun p : ℝ × ℝ × ℝ ↦
      shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
        Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) +
        1 * shoPotential m k γ₀ c₁ p.2.1 := by
    ext ⟨v, q, s⟩; simp [shoPotentialNSLagrangianErratum_def]
  rw [heq, shoPotential_arctan_log_el hm hx hpos]
  have hden : γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (deriv x t)]
  field_simp

/-- Disproof of the potential-type harmonic Lagrangian missing factor `m` (`\label{lns-potential}`,
Erratum 5) for all `m ≠ 0, 1`. -/
theorem erratum_lnsPotential_missing_m_fails {γ₀ c₁ m k : ℝ} (hm : m ≠ 0) (hm1 : m ≠ 1)
    (hγ₀ : γ₀ ≠ 0) {x : ℝ → ℝ} {t : ℝ} (hx₀ : x t ≠ 0) (hpos : 0 < γ₀ * x t ^ 2 + c₁)
    (hx : ContDiffAt ℝ 2 x t) (hsho : deriv (deriv x) t + γ₀ * x t = 0) :
    TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum γ₀ c₁ m k) x t ≠ 0 ∧
      ¬ (TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum γ₀ c₁ m k) x t = 0 ↔
        deriv (deriv x) t + γ₀ * x t = 0) := by
  have hEL : TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum γ₀ c₁ m k) x t =
      ((1 - m) / m) * γ₀ * x t / (γ₀ * x t ^ 2 + c₁) := by
    rw [eulerLagrange1D_shoPotentialNSLagrangianErratum hm hx hpos]
    have hdd : deriv (deriv x) t = -(γ₀ * x t) := by linarith
    have hden : γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (deriv x t)]
    rw [hdd]; field_simp; ring
  have hne : TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum γ₀ c₁ m k) x t ≠ 0 := by
    rw [hEL]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero
      (sub_ne_zero.mpr hm1.symm) hm) hγ₀) hx₀) hpos.ne'
  exact ⟨hne, fun hiff ↦ hne (hiff.mpr hsho)⟩

/-- Witness for `erratum_lnsPotential_missing_m_fails` at `m=2, γ₀=1, c₁=1, k=0` on `Real.cos`. -/
theorem erratum_lnsPotential_missing_m_witness :
    deriv (deriv Real.cos) 0 + 1 * Real.cos 0 = 0 ∧
      TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum 1 1 2 0) Real.cos 0 = -1 / 4 ∧
      TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum 1 1 2 0) Real.cos 0 ≠ 0 := by
  have hdd : deriv (deriv Real.cos) 0 = -1 := by
    have hd : deriv Real.cos = fun s ↦ -Real.sin s := funext fun _ ↦ Real.deriv_cos
    rw [hd, (Real.hasDerivAt_sin 0).fun_neg.deriv]; simp
  have hel : TauCeti.eulerLagrange1D (shoPotentialNSLagrangianErratum 1 1 2 0) Real.cos 0 =
      -1 / 4 := by
    rw [eulerLagrange1D_shoPotentialNSLagrangianErratum (by norm_num)
      Real.contDiff_cos.contDiffAt (by simp), hdd, Real.deriv_cos]; norm_num
  exact ⟨by rw [hdd]; simp, hel, by rw [hel]; norm_num⟩

/-- Repaired potential-type harmonic oscillator equivalence restoring `+ m * shoPotential`. -/
theorem repaired_shoPotentialNSLagrangian_eq_zero_iff {γ₀ c₁ m k : ℝ} (hm : m ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D (shoPotentialNSLagrangian γ₀ c₁ m k) x t = 0 ↔
      deriv (deriv x) t + γ₀ * x t = 0 := by
  have heq : shoPotentialNSLagrangian γ₀ c₁ m k = fun p : ℝ × ℝ × ℝ ↦
      shoNullLagrangian γ₀ c₁ p * Real.arctan (shoNullLagrangian γ₀ c₁ p) -
        Real.log (Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)) +
        m * shoPotential m k γ₀ c₁ p.2.1 := funext fun p ↦ shoPotentialNSLagrangian_def ..
  have hden : γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (deriv x t)]
  rw [heq, shoPotential_arctan_log_el hm hx hpos, div_self hm, one_mul, sub_self, zero_mul,
    zero_mul, add_zero, mul_eq_zero]; simp [hden]

end PotentialOscillators

/-! ### 2. Discussion, Erratum 6, and Havas Special Case (`\label{ns1}`–`\label{nullcond}`) -/

section DiscussionAndHavas

/-- First reciprocal non-standard Lagrangian `(F(x, t) * v + G(x, t) * x + H(x, t))⁻¹`. -/
noncomputable def reciprocalNSLagrangian1 (F G H : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (F (p.2.1, p.2.2) * p.1 + G (p.2.1, p.2.2) * p.2.1 + H (p.2.1, p.2.2))⁻¹

/-- Second reciprocal non-standard Lagrangian `(B(x, t) * v + C(x, t))⁻¹`. -/
noncomputable def reciprocalNSLagrangian2 (B C : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (B (p.2.1, p.2.2) * p.1 + C (p.2.1, p.2.2))⁻¹

/-- Definitional unfolding of `reciprocalNSLagrangian1`. -/
theorem reciprocalNSLagrangian1_def (F G H : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    reciprocalNSLagrangian1 F G H p =
      (F (p.2.1, p.2.2) * p.1 + G (p.2.1, p.2.2) * p.2.1 + H (p.2.1, p.2.2))⁻¹ := rfl

/-- Definitional unfolding of `reciprocalNSLagrangian2`. -/
theorem reciprocalNSLagrangian2_def (B C : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    reciprocalNSLagrangian2 B C p = (B (p.2.1, p.2.2) * p.1 + C (p.2.1, p.2.2))⁻¹ := rfl

@[simp] theorem reciprocalNSLagrangian1_zero_vel (F G H : ℝ × ℝ → ℝ) (x t : ℝ) :
    reciprocalNSLagrangian1 F G H (0, x, t) = (G (x, t) * x + H (x, t))⁻¹ := by
  simp [reciprocalNSLagrangian1_def]

@[simp] theorem reciprocalNSLagrangian2_zero_vel (B C : ℝ × ℝ → ℝ) (x t : ℝ) :
    reciprocalNSLagrangian2 B C (0, x, t) = (C (x, t))⁻¹ := by simp [reciprocalNSLagrangian2_def]

/-- Identification of `reciprocalNSLagrangian1 F G H` with
`reciprocalNSLagrangian2 F (fun p ↦ G p * p.1 + H p)`. -/
theorem reciprocalNSLagrangian1_eq_reciprocalNSLagrangian2 (F G H : ℝ × ℝ → ℝ) :
    reciprocalNSLagrangian1 F G H = reciprocalNSLagrangian2 F (fun p ↦ G p * p.1 + H p) := by
  ext ⟨v, x, t⟩; simp [reciprocalNSLagrangian1_def, reciprocalNSLagrangian2_def, add_assoc]

/-- Disproof of both directions of `∂_t B = ∂_x (x * C)` (`\label{nullcond}`, Erratum 6). -/
theorem erratum_nullcond_neither_suffices_nor_necessary :
    ((∀ p : ℝ × ℝ, partialSnd (0 : ℝ × ℝ → ℝ) p ≠
        partialFst (fun q : ℝ × ℝ ↦ q.1 * (1 : ℝ)) p) ∧
      (∀ v q s : ℝ, (0 : ℝ × ℝ → ℝ) (q, s) * v + (1 : ℝ) =
        TauCeti.totalTimeDeriv (fun p ↦ p.2) v q s) ∧
      (∀ x : ℝ → ℝ, ∀ t : ℝ,
        TauCeti.eulerLagrange1D (fun (v, q, s) ↦ (0 : ℝ × ℝ → ℝ) (q, s) * v + 1) x t = 0)) ∧
    ((∀ p : ℝ × ℝ, partialSnd Prod.snd p =
        partialFst (fun q : ℝ × ℝ ↦ q.1 * (1 : ℝ)) p) ∧
      (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t →
        TauCeti.eulerLagrange1D (fun (v, q, s) ↦ Prod.snd (q, s) * v + 1) x t = 1) ∧
      (∀ Ω : Set (ℝ × ℝ), IsOpen Ω → Ω.Nonempty →
        ¬ ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ Ω ∧
          ∀ v q s : ℝ, (q, s) ∈ Ω → Prod.snd (q, s) * v + 1 = TauCeti.totalTimeDeriv Φ v q s)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p
    rw [show (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 from rfl, partialSnd_const,
      show partialFst (fun q : ℝ × ℝ ↦ q.1 * (1 : ℝ)) p = 1 by
        simpa only [mul_one] using partialFst_fst p]
    exact zero_ne_one
  · intro v q s; rw [TauCeti.totalTimeDeriv_def, partialFst_snd, partialSnd_snd]; simp
  · intro x t; simp [TauCeti.eulerLagrange1D_const]
  · intro p; rw [partialSnd_snd]; simpa only [mul_one] using (partialFst_fst p).symm
  · intro x t hx
    simpa [partialSnd_snd, partialFst_const] using
      TauCeti.eulerLagrange1D_affineVel_eq_sub isOpen_univ (B := Prod.snd) (C := fun _ ↦ 1)
        contDiff_snd.contDiffOn contDiff_const.contDiffOn hx (Set.mem_univ (x t, t))
  · intro Ω hΩ ⟨⟨q₀, t₀⟩, hp⟩ ⟨Φ, hΦ, hEq⟩
    have h1 := TauCeti.eulerLagrange1D_affineVel_eq_sub isOpen_univ (B := Prod.snd) (C := fun _ ↦ 1)
      contDiff_snd.contDiffOn contDiff_const.contDiffOn contDiffAt_const (Set.mem_univ (q₀, t₀))
    simp only [partialSnd_snd, partialFst_const, sub_zero] at h1
    have hc := TauCeti.eulerLagrange1D_congrOn_open
      (L₁ := fun (v, q, s) ↦ Prod.snd (q, s) * v + 1)
      (L₂ := fun (v, q, s) ↦ TauCeti.totalTimeDeriv Φ v q s)
      (hΩ.preimage continuous_snd) (fun ⟨v, q, s⟩ hqs ↦ hEq v q s hqs) contDiffAt_const hp
    rw [h1, TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero hΩ hΦ contDiffAt_const hp] at hc
    exact one_ne_zero hc

/-- Repaired characterization of affine-velocity null Lagrangians on an open planar set `Ω`. -/
theorem repaired_affineVel_null_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {B C : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B Ω) (hC : ContDiffOn ℝ 1 C Ω) :
    (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ Ω →
      TauCeti.eulerLagrange1D (fun (v, q, s) ↦ B (q, s) * v + C (q, s)) x t = 0) ↔
      ∀ p ∈ Ω, partialSnd B p = partialFst C p :=
  TauCeti.forall_eulerLagrange1D_affineVel_eq_zero_iff hΩ hB hC

/-- Repaired rectangular Poincaré exactness for affine-velocity null Lagrangians. -/
theorem repaired_affineVel_potential {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {B C : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ n B (I ×ˢ J)) (hC : ContDiffOn ℝ n C (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd B p = partialFst C p) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 1 : ℕ∞) Φ (I ×ˢ J) ∧
      ∀ v q s : ℝ, (q, s) ∈ I ×ˢ J →
        B (q, s) * v + C (q, s) = TauCeti.totalTimeDeriv Φ v q s :=
  TauCeti.exists_contDiffOn_potential_of_eulerLagrange1D_affineVel_eq_zero hn hI hIc hJ hJc hB hC
    ((TauCeti.forall_eulerLagrange1D_affineVel_eq_zero_iff (hI.prod hJ)
      (hB.of_le (by exact_mod_cast hn)) (hC.of_le (by exact_mod_cast hn))).mpr hclosed)

/-- Euler–Lagrange equivalence for `reciprocalNSLagrangian2 B C` on `{B * v + C ≠ 0}`. -/
theorem eulerLagrange1D_reciprocalNSLagrangian2_eq_zero_iff
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {B C : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ 2 B Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hclosed : ∀ p ∈ Ω, partialSnd B p = partialFst C p)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : (x t, t) ∈ Ω)
    (hden : B (x t, t) * deriv x t + C (x t, t) ≠ 0) (hBne : B (x t, t) ≠ 0) :
    TauCeti.eulerLagrange1D (reciprocalNSLagrangian2 B C) x t = 0 ↔
      deriv (fun s ↦ B (x s, s) * deriv x s + C (x s, s)) t = 0 := by
  let Lnull : ℝ × ℝ × ℝ → ℝ := fun p ↦ B (p.2.1, p.2.2) * p.1 + C (p.2.1, p.2.2)
  have hL_cd : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t) :=
    (((hB.contDiffAt (hΩ.mem_nhds hxt)).comp (deriv x t, x t, t)
      (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)).mul contDiffAt_fst).add
      ((hC.contDiffAt (hΩ.mem_nhds hxt)).comp (deriv x t, x t, t)
        (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd))
  have hL_el : TauCeti.eulerLagrange1D Lnull x t = 0 := by
    have hL' : Lnull = fun (v, q, s) ↦ B (q, s) * v + C (q, s) := by ext ⟨v, q, s⟩; rfl
    rw [hL', TauCeti.eulerLagrange1D_affineVel_eq_sub hΩ (hB.of_le one_le_two)
      (hC.of_le one_le_two) hx hxt, sub_eq_zero]
    exact hclosed (x t, t) hxt
  have hvel : TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t = B (x t, t) := by
    rw [TauCeti.lagrangianVelDeriv_def]
    have hv : HasDerivAt (fun w ↦ B (x t, t) * w + C (x t, t)) (B (x t, t)) (deriv x t) := by
      simpa using ((hasDerivAt_id (deriv x t)).const_mul (B (x t, t))).add_const (C (x t, t))
    exact hv.deriv
  have hinv_d2 : deriv (deriv (fun u : ℝ ↦ u⁻¹)) (Lnull (deriv x t, x t, t)) =
      2 / Lnull (deriv x t, x t, t) ^ 3 := by
    have hev : deriv (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 (Lnull (deriv x t, x t, t))] fun u : ℝ ↦ -(u ^ 2)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hden) fun u hu ↦
        (((hasDerivAt_id u).fun_inv hu).congr_deriv (by dsimp; field_simp)).deriv
    have hd2 : HasDerivAt (fun u ↦ -(u ^ 2)⁻¹)
        (2 / Lnull (deriv x t, x t, t) ^ 3) (Lnull (deriv x t, x t, t)) :=
      (((hasDerivAt_pow 2 (Lnull (deriv x t, x t, t))).fun_inv
        (pow_ne_zero 2 hden)).neg).congr_deriv (by simp; field_simp)
    rw [hev.deriv_eq, hd2.deriv]
  have heq : reciprocalNSLagrangian2 B C = fun p ↦ (fun u : ℝ ↦ u⁻¹) (Lnull p) :=
    funext fun ⟨v, q, s⟩ ↦ reciprocalNSLagrangian2_def B C (v, q, s)
  rw [heq, TauCeti.eulerLagrange1D_comp (L := Lnull) (F := fun u : ℝ ↦ u⁻¹) hL_cd
    ((contDiffAt_id (x := Lnull (deriv x t, x t, t))).inv hden) hx, hL_el, mul_zero, zero_add,
    hvel, hinv_d2, mul_eq_zero, mul_eq_zero]
  have hfac : B (x t, t) ≠ 0 ∧ 2 / Lnull (deriv x t, x t, t) ^ 3 ≠ 0 :=
    ⟨hBne, div_ne_zero two_ne_zero (pow_ne_zero 3 hden)⟩
  simp [Lnull, hfac]

/-- Havas non-standard Lagrangian for the harmonic oscillator (`c₁ = 0, γ₀ = ω^2`). -/
noncomputable def havasNSLagrangian (ω m k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 / (ω * |p.2.1|)) * Real.arctan (p.1 / (ω * |p.2.1|)) -
    Real.log (Real.sqrt (1 + (p.1 / (ω * |p.2.1|)) ^ 2)) +
    m * (k - (1 / m) * Real.log (ω * |p.2.1|))

/-- Definitional unfolding of `havasNSLagrangian`. -/
theorem havasNSLagrangian_def (ω m k : ℝ) (p : ℝ × ℝ × ℝ) :
    havasNSLagrangian ω m k p =
      (p.1 / (ω * |p.2.1|)) * Real.arctan (p.1 / (ω * |p.2.1|)) -
        Real.log (Real.sqrt (1 + (p.1 / (ω * |p.2.1|)) ^ 2)) +
        m * (k - (1 / m) * Real.log (ω * |p.2.1|)) := rfl

@[simp] theorem havasNSLagrangian_zero_vel (ω m k x t : ℝ) :
    havasNSLagrangian ω m k (0, x, t) = m * (k - (1 / m) * Real.log (ω * |x|)) := by
  simp [havasNSLagrangian_def]

/-- Equality of `havasNSLagrangian ω m k` with `shoPotentialNSLagrangian (ω ^ 2) 0 m k`. -/
theorem havasNSLagrangian_eq_shoPotentialNSLagrangian {ω : ℝ} (hω : 0 ≤ ω) (m k : ℝ)
    (p : ℝ × ℝ × ℝ) :
    havasNSLagrangian ω m k p = shoPotentialNSLagrangian (ω ^ 2) 0 m k p := by
  have hsq : Real.sqrt (ω ^ 2 * p.2.1 ^ 2 + 0) = ω * |p.2.1| := by
    rw [add_zero, ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hω]
  simp only [havasNSLagrangian_def, shoPotentialNSLagrangian_def, shoNullLagrangian_def,
    shoPotential_def, hsq]

/-- Equivalence of `eulerLagrange1D (havasNSLagrangian ω m k) x t = 0` with `x'' + ω^2 x = 0`. -/
theorem eulerLagrange1D_havasNSLagrangian_eq_zero_iff {ω m k : ℝ} (hω : 0 < ω) (hm : m ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ≠ 0) :
    TauCeti.eulerLagrange1D (havasNSLagrangian ω m k) x t = 0 ↔
      deriv (deriv x) t + ω ^ 2 * x t = 0 := by
  rw [show havasNSLagrangian ω m k = shoPotentialNSLagrangian (ω ^ 2) 0 m k from
    funext fun p ↦ havasNSLagrangian_eq_shoPotentialNSLagrangian hω.le m k p]
  exact repaired_shoPotentialNSLagrangian_eq_zero_iff hm hx (by positivity)

/-- Concrete distinction witness between `havasNSLagrangian 1 1 0` and `shoNSLagrangian 1 1`. -/
theorem havasNSLagrangian_ne_shoNSLagrangian_witness :
    havasNSLagrangian 1 1 0 (0, 1, 0) ≠ shoNSLagrangian 1 1 (0, 1, 0) ∧
      havasNSLagrangian 1 1 0 (0, 4, 0) - havasNSLagrangian 1 1 0 (0, 1, 0) ≠
        shoNSLagrangian 1 1 (0, 4, 0) - shoNSLagrangian 1 1 (0, 1, 0) := by
  have h1 : havasNSLagrangian 1 1 0 (0, 1, 0) = 0 := by simp [havasNSLagrangian_def]
  have h2 : shoNSLagrangian 1 1 (0, 1, 0) = -Real.sqrt 2 := by
    simp [shoNSLagrangian_def]; norm_num
  have h3 : havasNSLagrangian 1 1 0 (0, 4, 0) = -Real.log 4 := by simp [havasNSLagrangian_def]
  have h4 : shoNSLagrangian 1 1 (0, 4, 0) = -Real.sqrt 17 := by
    simp [shoNSLagrangian_def]; norm_num
  refine ⟨by rw [h1, h2]; simp, ?_⟩; rw [h1, h2, h3, h4]
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [(Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hexp)]
  have hsq17 : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end DiscussionAndHavas

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Joint intended-domain non-vacuity witness across the harmonic, sine/pendulum, linear Bateman,
classical Duffing, sine-Duffing, repaired potential SHO, Havas SHO, and reciprocal affine-velocity
constructions on concrete non-degenerate trajectories. -/
theorem oscillators_joint_witness :
    (deriv Real.cos (Real.pi / 4) ≠ 0 ∧
      TauCeti.eulerLagrange1D (shoNullLagrangian 1 1) Real.cos (Real.pi / 4) = 0 ∧
      TauCeti.eulerLagrange1D (shoNSLagrangian 1 1) Real.cos (Real.pi / 4) = 0 ∧
      deriv Real.cos 0 = 0 ∧
      TauCeti.eulerLagrange1D (shoNullLagrangian 1 1) Real.cos 0 = 0 ∧
      TauCeti.eulerLagrange1D (shoNSLagrangian 1 1) Real.cos 0 = 0) ∧
    (deriv Real.sin 0 ≠ 0 ∧
      TauCeti.eulerLagrange1D (sineNSLagrangian 1 1 2) Real.sin 0 = 0 ∧
      TauCeti.eulerLagrange1D (sineNSLagrangian 1 1 2) Real.sin (Real.pi / 2) ≠ 0) ∧
    (TauCeti.eulerLagrange1D (dampedNSLagrangian Real.arsinh 1) Real.cos 0 = 0 ∧
      |Real.sqrt (1 + (deriv Real.arsinh (Real.sin 0) * deriv Real.sin 0) ^ 2) /
          (Real.exp (1 * 0) * deriv Real.arsinh (Real.sin 0)) *
          TauCeti.eulerLagrange1D (dampedNSLagrangian Real.arsinh 1) Real.sin 0 -
        (deriv (deriv Real.sin) 0 + 1 * deriv Real.sin 0 + 1 * Real.sin 0)| ≤
        |1| * deriv Real.arsinh (Real.sin 0) ^ 2 * |deriv Real.sin 0| ^ 3 *
          Real.sqrt (1 + (deriv Real.arsinh (Real.sin 0) * deriv Real.sin 0) ^ 2)) ∧
    (TauCeti.eulerLagrange1D (duffingNullLagrangian 1 1 1) Real.sin 0 = 0 ∧
      TauCeti.eulerLagrange1D (sineDuffingNullLagrangian 1 1 1 5) Real.sin 0 = 0) ∧
    (TauCeti.eulerLagrange1D (shoPotentialNSLagrangian 1 1 2 0) Real.cos 0 = 0 ∧
      TauCeti.eulerLagrange1D (shoPotentialNSLagrangian 1 1 2 0) Real.cos (Real.pi / 4) = 0 ∧
      TauCeti.eulerLagrange1D (havasNSLagrangian 1 2 0) Real.cos 0 = 0) ∧
    (∀ t : ℝ, let x : ℝ → ℝ := fun s ↦ -s ^ 2 / 2 + s + 2
      (1 : ℝ) * deriv x t + t ≠ 0 ∧
      TauCeti.eulerLagrange1D (reciprocalNSLagrangian2 (fun _ ↦ 1) Prod.snd) x t = 0) := by
  have hcos_dd : ∀ s : ℝ, deriv (deriv Real.cos) s + 1 * Real.cos s = 0 := fun s ↦ by
    have hd : deriv Real.cos = fun r ↦ -Real.sin r := funext fun _ ↦ Real.deriv_cos
    rw [hd, (Real.hasDerivAt_sin s).fun_neg.deriv]; ring
  have hsin_dd : ∀ s : ℝ, deriv (deriv Real.sin) s = -Real.sin s := fun s ↦ by
    rw [Real.deriv_sin, Real.deriv_cos]
  have hsine_0 : TauCeti.eulerLagrange1D (sineNSLagrangian 1 1 2) Real.sin 0 = 0 := by
    rw [eulerLagrange1D_sineNSLagrangian_eq_zero_iff one_pos Real.contDiff_sin.contDiffAt
      (by linarith [Real.cos_le_one (1 * Real.sin 0)]), hsin_dd]; simp
  have hsine_pi2 : TauCeti.eulerLagrange1D (sineNSLagrangian 1 1 2) Real.sin (Real.pi / 2) ≠ 0 := by
    rw [ne_eq, eulerLagrange1D_sineNSLagrangian_eq_zero_iff one_pos Real.contDiff_sin.contDiffAt
      (by linarith [Real.cos_le_one (1 * Real.sin (Real.pi / 2))]), hsin_dd]
    simp only [Real.sin_pi_div_two, one_mul]; linarith [Real.sin_lt zero_lt_one]
  have harsinh_d : ∀ q : ℝ, deriv Real.arsinh q = (Real.sqrt (1 + q ^ 2))⁻¹ := fun q ↦
    (Real.hasDerivAt_arsinh q).deriv
  have harsinh_ne : ∀ q : ℝ, deriv Real.arsinh q ≠ 0 := fun q ↦ by rw [harsinh_d]; positivity
  have harsinh_gauge : ∀ q : ℝ,
      deriv (deriv Real.arsinh) q + 1 * q * deriv Real.arsinh q ^ 3 = 0 := fun q ↦ by
    have h1 : (fun y : ℝ ↦ (Real.sqrt (1 + y ^ 2))⁻¹) = fun y ↦ (Real.sqrt (1 * y ^ 2 + 1))⁻¹ :=
      funext fun y ↦ by rw [one_mul, add_comm]
    have hode := shoGauge_solves_ode (γ₀ := 1) (c₁ := 1) (q := q) (by positivity)
    have hp3 : ((Real.sqrt (1 * q ^ 2 + 1))⁻¹) ^ 3 ≠ 0 := pow_ne_zero 3 (by positivity)
    rw [div_eq_iff hp3, ← h1] at hode; simp only [one_mul, add_comm (q ^ 2) 1] at hode
    rw [funext harsinh_d]; dsimp only; linarith
  have hbat_cos : TauCeti.eulerLagrange1D (dampedNSLagrangian Real.arsinh 1) Real.cos 0 = 0 := by
    rw [eulerLagrange1D_dampedNSLagrangian_simplified isOpen_univ
      Real.contDiff_arsinh.contDiffOn (fun q _ ↦ harsinh_ne q) 1 Real.contDiff_cos.contDiffAt
      (Set.mem_univ _), Real.deriv_cos, Real.sin_zero, neg_zero, mul_zero,
      show deriv Real.arsinh (Real.cos 0) * 0 = 0 by ring, Real.arsinh_zero, mul_zero, zero_mul,
      add_zero]
    have hp3 : deriv Real.arsinh (Real.cos 0) ^ 3 ≠ 0 := pow_ne_zero 3 (harsinh_ne _)
    have hdd : deriv (deriv Real.arsinh) (Real.cos 0) =
        -(1 * Real.cos 0 * deriv Real.arsinh (Real.cos 0) ^ 3) := by
      linarith [harsinh_gauge (Real.cos 0)]
    rw [hdd, neg_div, sub_neg_eq_add, mul_div_cancel_right₀ _ hp3, hcos_dd, mul_zero]
  have hbat_sin := damped_eom_zeroth_order_residual_le isOpen_univ
    Real.contDiff_arsinh.contDiffOn (fun q _ ↦ harsinh_ne q) (f := id) (γ₀ := 1) (b := 1)
    Real.contDiff_sin.contDiffAt (Set.mem_univ _) (harsinh_gauge (Real.sin 0))
  have hhvas : TauCeti.eulerLagrange1D (havasNSLagrangian 1 2 0) Real.cos 0 = 0 := by
    rw [eulerLagrange1D_havasNSLagrangian_eq_zero_iff one_pos (by norm_num)
      Real.contDiff_cos.contDiffAt (by simp)]
    simp [one_pow]
  refine ⟨⟨?_, eulerLagrange1D_shoNullLagrangian_eq_zero Real.differentiable_cos.differentiableAt
      (by positivity), (eulerLagrange1D_shoNSLagrangian_eq_zero_iff Real.contDiff_cos.contDiffAt
      (by positivity)).mpr (hcos_dd _), by simp [Real.deriv_cos],
    eulerLagrange1D_shoNullLagrangian_eq_zero Real.differentiable_cos.differentiableAt
      (by positivity), (eulerLagrange1D_shoNSLagrangian_eq_zero_iff Real.contDiff_cos.contDiffAt
      (by positivity)).mpr (hcos_dd _)⟩,
    ⟨by simp [Real.deriv_sin], hsine_0, hsine_pi2⟩,
    ⟨hbat_cos, by simpa only [id_eq] using hbat_sin⟩,
    ⟨eulerLagrange1D_duffingNullLagrangian_eq_zero Real.differentiable_sin.differentiableAt
      (by norm_num), eulerLagrange1D_sineDuffingNullLagrangian_eq_zero
      Real.differentiable_sin.differentiableAt (by simp; norm_num)⟩,
    ⟨(repaired_shoPotentialNSLagrangian_eq_zero_iff (m := 2) (by norm_num)
        Real.contDiff_cos.contDiffAt (by positivity)).mpr (hcos_dd 0),
     (repaired_shoPotentialNSLagrangian_eq_zero_iff (m := 2) (by norm_num)
        Real.contDiff_cos.contDiffAt (by positivity)).mpr (hcos_dd _),
     hhvas⟩,
    fun t ↦ ?_⟩
  · rw [Real.deriv_cos, neg_ne_zero, Real.sin_pi_div_four]; positivity
  · dsimp only
    let x : ℝ → ℝ := fun s ↦ -s ^ 2 / 2 + s + 2
    have hx_cd : ContDiff ℝ (⊤ : ℕ∞) x :=
      ((contDiff_id.pow 2).neg.div_const 2).add contDiff_id |>.add contDiff_const
    have hx_d1 : ∀ s : ℝ, deriv x s = -s + 1 := fun s ↦
      ((((hasDerivAt_pow 2 s).neg.div_const 2).add (hasDerivAt_id s)).add_const 2 |>.congr_deriv
        (by simp; ring)).deriv
    have hden_eq : ∀ s : ℝ, (1 : ℝ) * deriv x s + Prod.snd (x s, s) = 1 := fun s ↦ by
      rw [hx_d1 s]; dsimp; ring
    have hden_ne : (1 : ℝ) * deriv x t + Prod.snd (x t, t) ≠ 0 := by
      rw [hden_eq t]; exact one_ne_zero
    exact ⟨hden_ne, by rw [eulerLagrange1D_reciprocalNSLagrangian2_eq_zero_iff isOpen_univ
        contDiff_const.contDiffOn contDiff_snd.contDiffOn
        (fun p _ ↦ by rw [partialSnd_const, partialFst_snd]) (hx_cd.contDiffAt.of_le (by simp))
        (Set.mem_univ _) hden_ne one_ne_zero, show (fun s ↦ (1 : ℝ) * deriv x s +
          Prod.snd (x s, s)) = fun _ ↦ 1 from funext hden_eq, deriv_const]⟩

end JointWitness

end Papers.arxiv_2210_09105
