/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v2),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.Construction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-Standard Lagrangians from Composition with Null Lagrangians

This module formalizes Section 4 (constructing non-standard Lagrangians by post-composition
`F ∘ L`) and the core Section 6 equivalence (`d/dt [L_null] = 0`) of
`Paper_rd_zm_v20.tex`:

1. **Composed Lagrangians and explicit equations of motion**:
   `compLagrangian`, `affineVelEOM`, and `nullEOM`, with `_def`, `@[simp, grind =] _apply`,
   `nullEOM_eq_affineVelEOM`, and `ContDiffAt` / `ContDiffOn` regularity lemmas.
2. **General composition formula (Proposition 3)**:
   chain rules `lagMom_compLagrangian` and `lagPosDeriv_compLagrangian`, the Euler–Lagrange
   composition identity `eulerLagrangeOp_compLagrangian` for `C²` curves, Lagrangians, and outer
   maps (without unnecessary invertibility or `C^∞` assumptions),
   `eulerLagrangeOp_compLagrangian_eq_zero_iff`, and explicit specializations to `id`, `Real.exp`,
   `Real.log`, and `Inv.inv`.
3. **Null-Lagrangian specialization (Corollary 1 and main equivalence)**:
   elimination of the `eulerLagrangeOp L` term when `IsNullLagrangianOn L Ω`
   (`eulerLagrangeOp_compLagrangian_of_isNullLagrangianOn`), equivalence with `dL/dt = 0` when
   `lagMom L * F''(L) ≠ 0` (`eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero`), the
   stationary-action equivalence `isActionStationary_compLagrangian_iff_deriv_eq_zero`, and the
   `Real.exp`, `Real.log`, and `Inv.inv` specializations.
4. **Explicit null equations of motion and higher harmonics**:
   exact time derivatives of `affineVelLagrangian` and `genNullLagrangian` along `C²` curves
   (`hasDerivAt_affineVelLagrangian_along_curve`, `hasDerivAt_genNullLagrangian_along_curve`),
   the combined equivalence `eulerLagrangeOp_compLagrangian_genNull_eq_zero_iff`, and the
   higher-harmonic derivative recurrence `deriv_harmonicAffineLagrangian_succ`,
   `deriv_harmonicNullLagrangian_succ`,
   and `eulerLagrangeOp_compLagrangian_harmonicNull_succ_eq_zero_iff`.
5. **Non-vacuity witnesses**:
   non-null harmonic oscillator exponential witness (`prop3_exp_harmonic_witness`), null-derived
   quadratic-damping reciprocal witness (`corollary1_inv_quadDamping_witness`), and explicit
   harmonic-shift witness (`harmonicNullEOM_witness`).

## Main declarations

* `compLagrangian`, `affineVelEOM`, `nullEOM`, `nullEOM_eq_affineVelEOM`,
  `contDiffAt_compLagrangian`, `contDiffOn_compLagrangian`, `contDiffAt_genNullLagrangian`,
  `contDiffAt_harmonicNullLagrangian`: post-composed Lagrangians, explicit velocity-affine and
  null equations of motion, and `ContDiff` regularity lemmas.
* `lagMom_compLagrangian`, `lagPosDeriv_compLagrangian`, `eulerLagrangeOp_compLagrangian`,
  `eulerLagrangeOp_compLagrangian_eq_zero_iff`: Proposition 3 Euler–Lagrange composition formula.
* `eulerLagrangeOp_compLagrangian_id`, `eulerLagrangeOp_compLagrangian_exp`,
  `eulerLagrangeOp_compLagrangian_exp_eq_zero_iff`, `eulerLagrangeOp_compLagrangian_log`,
  `eulerLagrangeOp_compLagrangian_log_eq_zero_iff`, `eulerLagrangeOp_compLagrangian_inv`,
  `eulerLagrangeOp_compLagrangian_inv_eq_zero_iff`: Proposition 3 examples.
* `eulerLagrangeOp_compLagrangian_of_isNullLagrangianOn`,
  `eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero`,
  `isActionStationary_compLagrangian_iff_deriv_eq_zero`,
  `eulerLagrangeOp_exp_null_eq_zero_iff`, `eulerLagrangeOp_log_null_eq_zero_iff`,
  `eulerLagrangeOp_inv_null_eq_zero_iff`: Corollary 1 and the core `d/dt [L_null] = 0` equivalence.
* `hasDerivAt_affineVelLagrangian_along_curve`, `deriv_affineVelLagrangian_along_curve`,
  `hasDerivAt_genNullLagrangian_along_curve`, `deriv_genNullLagrangian_along_curve`,
  `eulerLagrangeOp_compLagrangian_genNull_eq_zero_iff`: explicit null EOM.
* `deriv_harmonicAffineLagrangian_succ`, `deriv_harmonicNullLagrangian_succ`,
  `eulerLagrangeOp_compLagrangian_harmonicNull_succ_eq_zero_iff`: higher-harmonic EOM recurrence.
* `prop3_exp_harmonic_witness`, `corollary1_inv_quadDamping_witness`,
  `harmonicNullEOM_witness`: non-vacuity witnesses.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`,
Section 4, lines 552–673, and Section 6, lines 1148–1157):

*  (lines 565–599): `compLagrangian`, `lagMom_compLagrangian`,
  `lagPosDeriv_compLagrangian`, `eulerLagrangeOp_compLagrangian`,
  `eulerLagrangeOp_compLagrangian_eq_zero_iff`, `eulerLagrangeOp_compLagrangian_id`,
  `eulerLagrangeOp_compLagrangian_exp`, `eulerLagrangeOp_compLagrangian_exp_eq_zero_iff`,
  `eulerLagrangeOp_compLagrangian_log`, `eulerLagrangeOp_compLagrangian_log_eq_zero_iff`,
  `eulerLagrangeOp_compLagrangian_inv`, `eulerLagrangeOp_compLagrangian_inv_eq_zero_iff`.
*  (lines 613–636) and  (lines 1148–1157):
  `eulerLagrangeOp_compLagrangian_of_isNullLagrangianOn`,
  `eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero`,
  `isActionStationary_compLagrangian_iff_deriv_eq_zero`,
  `eulerLagrangeOp_exp_null_eq_zero_iff`, `eulerLagrangeOp_log_null_eq_zero_iff`,
  `eulerLagrangeOp_inv_null_eq_zero_iff`.
*  (lines 644–651): `affineVelEOM`, `nullEOM`, `nullEOM_eq_affineVelEOM`,
  `hasDerivAt_affineVelLagrangian_along_curve`, `deriv_affineVelLagrangian_along_curve`,
  `hasDerivAt_genNullLagrangian_along_curve`, `deriv_genNullLagrangian_along_curve`,
  `eulerLagrangeOp_compLagrangian_genNull_eq_zero_iff`.
*  (lines 658–666): `deriv_harmonicAffineLagrangian_succ`,
  `deriv_harmonicNullLagrangian_succ`,
  `eulerLagrangeOp_compLagrangian_harmonicNull_succ_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Definitions, EOM Matching, and Regularity -/

section DefinitionsAndRegularity

/-- Post-composition of a time-dependent 1D Lagrangian `L : ℝ × ℝ × ℝ → ℝ` with an outer scalar
function `F : ℝ → ℝ`. -/
@[expose] def compLagrangian (F : ℝ → ℝ) (L : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ F (L z)

/-- Explicit second-order equation-of-motion expression
`B(q t, t) q''(t) + (∂_x B(q t, t) q'(t) + 2 ∂_t B(q t, t)) q'(t) + ∂_t Q(q t, t)`
for a velocity-affine Lagrangian `affineVelLagrangian B Q`. -/
noncomputable def affineVelEOM (B Q : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  B (q t, t) * iteratedDeriv 2 q t +
    (partialFst B (q t, t) * deriv q t + 2 * partialSnd B (q t, t)) * deriv q t +
    partialSnd Q (q t, t)

/-- Explicit second-order equation-of-motion expression
`B(q t, t) q''(t) + (∂_x B(q t, t) q'(t) + 2 ∂_t B(q t, t)) q'(t) + ∂_t C(q t, t) q t + f'(t)`
for a generalized null Lagrangian `genNullLagrangian B C f`. -/
noncomputable def nullEOM (B C : ℝ × ℝ → ℝ) (f q : ℝ → ℝ) (t : ℝ) : ℝ :=
  B (q t, t) * iteratedDeriv 2 q t +
    (partialFst B (q t, t) * deriv q t + 2 * partialSnd B (q t, t)) * deriv q t +
    partialSnd C (q t, t) * q t + deriv f t

/-- Definitional unfolding of `compLagrangian`. -/
theorem compLagrangian_def (F : ℝ → ℝ) (L : ℝ × ℝ × ℝ → ℝ) :
    compLagrangian F L = fun z ↦ F (L z) := rfl

@[simp, grind =]
theorem compLagrangian_apply (F : ℝ → ℝ) (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    compLagrangian F L z = F (L z) := rfl

@[simp]
theorem compLagrangian_id (L : ℝ × ℝ × ℝ → ℝ) : compLagrangian id L = L := rfl

/-- Definitional unfolding of `affineVelEOM`. -/
theorem affineVelEOM_def (B Q : ℝ × ℝ → ℝ) (q : ℝ → ℝ) :
    affineVelEOM B Q q = fun t ↦
      B (q t, t) * iteratedDeriv 2 q t +
        (partialFst B (q t, t) * deriv q t + 2 * partialSnd B (q t, t)) * deriv q t +
        partialSnd Q (q t, t) := (rfl)

@[simp, grind =]
theorem affineVelEOM_apply (B Q : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    affineVelEOM B Q q t =
      B (q t, t) * iteratedDeriv 2 q t +
        (partialFst B (q t, t) * deriv q t + 2 * partialSnd B (q t, t)) * deriv q t +
        partialSnd Q (q t, t) := (rfl)

/-- Definitional unfolding of `nullEOM`. -/
theorem nullEOM_def (B C : ℝ × ℝ → ℝ) (f q : ℝ → ℝ) :
    nullEOM B C f q = fun t ↦
      B (q t, t) * iteratedDeriv 2 q t +
        (partialFst B (q t, t) * deriv q t + 2 * partialSnd B (q t, t)) * deriv q t +
        partialSnd C (q t, t) * q t + deriv f t := (rfl)

@[simp, grind =]
theorem nullEOM_apply (B C : ℝ × ℝ → ℝ) (f q : ℝ → ℝ) (t : ℝ) :
    nullEOM B C f q t =
      B (q t, t) * iteratedDeriv 2 q t +
        (partialFst B (q t, t) * deriv q t + 2 * partialSnd B (q t, t)) * deriv q t +
        partialSnd C (q t, t) * q t + deriv f t := (rfl)

/-- When `Q (x, s) = C (x, s) * x + f s` identically and `C`, `f` are differentiable in time at
`(q t, t)` and `t`, `nullEOM B C f q t` equals `affineVelEOM B Q q t`. -/
theorem nullEOM_eq_affineVelEOM {B C Q : ℝ × ℝ → ℝ} {f q : ℝ → ℝ} {t : ℝ}
    (hQ : ∀ x s, Q (x, s) = C (x, s) * x + f s)
    (hC : DifferentiableAt ℝ (fun s ↦ C (q t, s)) t)
    (hf : DifferentiableAt ℝ f t) :
    nullEOM B C f q t = affineVelEOM B Q q t := by
  have hQ_snd : partialSnd Q (q t, t) = partialSnd C (q t, t) * q t + deriv f t := by
    rw [partialSnd_def, partialSnd_def]
    have hfun : (fun s ↦ Q (q t, s)) = fun s ↦ C (q t, s) * q t + f s :=
      funext fun s ↦ hQ (q t) s
    rw [hfun]
    exact ((hC.hasDerivAt.mul_const (q t)).fun_add hf.hasDerivAt).deriv
  rw [nullEOM_apply, affineVelEOM_apply, hQ_snd]
  ring

/-- Regularity of `compLagrangian F L` at a point `z` where `L` is `C^n` at `z` and `F` is `C^n`
at `L z`. -/
theorem contDiffAt_compLagrangian {n : WithTop ℕ∞} {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ}
    {z : ℝ × ℝ × ℝ} (hF : ContDiffAt ℝ n F (L z)) (hL : ContDiffAt ℝ n L z) :
    ContDiffAt ℝ n (compLagrangian F L) z :=
  hF.comp z hL

/-- Regularity of `compLagrangian F L` on `Ω` when `L` is `C^n` on `Ω`, `L` maps `Ω` into `S`,
and `F` is `C^n` on `S`. -/
theorem contDiffOn_compLagrangian {n : WithTop ℕ∞} {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {S : Set ℝ} (hF : ContDiffOn ℝ n F S) (hL : ContDiffOn ℝ n L Ω)
    (hmaps : MapsTo L Ω S) :
    ContDiffOn ℝ n (compLagrangian F L) Ω :=
  hF.comp hL hmaps

/-- Pointwise `C^n` regularity of `genNullLagrangian B C f` at `(t, x, v)` when `B, C` are `C^n`
on an open set `U` containing `(x, t)` and `f` is `C^n` at `t`. -/
theorem contDiffAt_genNullLagrangian {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hB : ContDiffOn ℝ n B U) (hC : ContDiffOn ℝ n C U)
    {t x v : ℝ} (hf : ContDiffAt ℝ n f t) (hmem : (x, t) ∈ U) :
    ContDiffAt ℝ n (genNullLagrangian B C f) (t, x, v) := by
  have heq : genNullLagrangian B C f =
      fun z : ℝ × ℝ × ℝ ↦ B (z.2.1, z.1) * z.2.2 + C (z.2.1, z.1) * z.2.1 + f z.1 := by
    ext ⟨s, y, w⟩
    exact genNullLagrangian_apply B C f s y w
  rw [heq]
  have hmap : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ (z.2.1, z.1)) (t, x, v) :=
    (contDiff_fst.comp contDiff_snd).prodMk contDiff_fst |>.contDiffAt
  have hBc : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ B (z.2.1, z.1)) (t, x, v) :=
    (hB.contDiffAt (hU.mem_nhds hmem)).comp (t, x, v) hmap
  have hCc : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ C (z.2.1, z.1)) (t, x, v) :=
    (hC.contDiffAt (hU.mem_nhds hmem)).comp (t, x, v) hmap
  have hx : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (t, x, v) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hv : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (t, x, v) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hf' : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ f z.1) (t, x, v) :=
    hf.comp (t, x, v) contDiffAt_fst
  exact ((hBc.mul hv).add (hCc.mul hx)).add hf'

/-- Pointwise `C^m` regularity of `harmonicNullLagrangian k B C f` at `(t, x, v)` when `B, C` are
`C^(m + k)` on an open set `U` containing `(x, t)` and `f` is `C^m` at `t`. -/
theorem contDiffAt_harmonicNullLagrangian {m : WithTop ℕ∞} {k : ℕ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {B C : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hB : ContDiffOn ℝ (m + k) B U) (hC : ContDiffOn ℝ (m + k) C U)
    {t x v : ℝ} (hf : ContDiffAt ℝ m f t) (hmem : (x, t) ∈ U) :
    ContDiffAt ℝ m (harmonicNullLagrangian k B C f) (t, x, v) := by
  have heq : harmonicNullLagrangian k B C f =
      fun z : ℝ × ℝ × ℝ ↦ harmonicOp k B (z.2.1, z.1) * z.2.2 +
        harmonicOp k (fun p ↦ p.1 * C p) (z.2.1, z.1) + f z.1 := by
    ext ⟨s, y, w⟩
    exact harmonicNullLagrangian_apply k B C f s y w
  rw [heq]
  have hQ : ContDiffOn ℝ (m + k) (fun p : ℝ × ℝ ↦ p.1 * C p) U :=
    contDiffOn_fst.mul hC
  have hBk : ContDiffOn ℝ m (harmonicOp k B) U := contDiffOn_harmonicOp hU k hB
  have hQk : ContDiffOn ℝ m (harmonicOp k (fun p : ℝ × ℝ ↦ p.1 * C p)) U :=
    contDiffOn_harmonicOp hU k hQ
  have hmap : ContDiffAt ℝ m (fun z : ℝ × ℝ × ℝ ↦ (z.2.1, z.1)) (t, x, v) :=
    (contDiff_fst.comp contDiff_snd).prodMk contDiff_fst |>.contDiffAt
  have hBc : ContDiffAt ℝ m
      (harmonicOp k B ∘ fun z : ℝ × ℝ × ℝ ↦ (z.2.1, z.1)) (t, x, v) :=
    (hBk.contDiffAt (hU.mem_nhds hmem)).comp (t, x, v) hmap
  have hQc : ContDiffAt ℝ m
      (harmonicOp k (fun p : ℝ × ℝ ↦ p.1 * C p) ∘
        fun z : ℝ × ℝ × ℝ ↦ (z.2.1, z.1)) (t, x, v) :=
    (hQk.contDiffAt (hU.mem_nhds hmem)).comp (t, x, v) hmap
  have hv : ContDiffAt ℝ m (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (t, x, v) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hf' : ContDiffAt ℝ m (fun z : ℝ × ℝ × ℝ ↦ f z.1) (t, x, v) :=
    hf.comp (t, x, v) contDiffAt_fst
  exact ((hBc.mul hv).add hQc).add hf'

end DefinitionsAndRegularity

/-! ### 2. Proposition 3: Euler–Lagrange Operator on Composed Lagrangians -/

section Proposition3

/-- Chain rule for canonical momentum under outer composition:
`lagMom (compLagrangian F L) t x v = deriv F (L (t, x, v)) * lagMom L t x v`. -/
theorem lagMom_compLagrangian {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (hF : DifferentiableAt ℝ F (L (t, x, v)))
    (hL : DifferentiableAt ℝ (fun w ↦ L (t, x, w)) v) :
    lagMom (compLagrangian F L) t x v = deriv F (L (t, x, v)) * lagMom L t x v := by
  rw [lagMom_def, lagMom_def]
  exact deriv_comp v hF hL

/-- Chain rule for position derivative under outer composition:
`lagPosDeriv (compLagrangian F L) t x v = deriv F (L (t, x, v)) * lagPosDeriv L t x v`. -/
theorem lagPosDeriv_compLagrangian {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (hF : DifferentiableAt ℝ F (L (t, x, v)))
    (hL : DifferentiableAt ℝ (fun y ↦ L (t, y, v)) x) :
    lagPosDeriv (compLagrangian F L) t x v = deriv F (L (t, x, v)) * lagPosDeriv L t x v := by
  rw [lagPosDeriv_def, lagPosDeriv_def]
  exact deriv_comp x hF hL

private lemma hasDerivAt_deriv_of_contDiffAt_two {F : ℝ → ℝ} {y : ℝ}
    (hF : ContDiffAt ℝ 2 F y) :
    HasDerivAt (deriv F) (iteratedDeriv 2 F y) y := by
  have h1 : ContDiffAt ℝ 1 (deriv F) y := hF.derivWithin (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (h1.differentiableAt one_ne_zero).hasDerivAt

/-- For `C²` trajectories `q`, `C²` base Lagrangians `L`, and `C²` outer maps
`F`, the Euler–Lagrange operator on `compLagrangian F L` satisfies
`eulerLagrangeOp (compLagrangian F L) q t =`
`lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) * deriv (L ∘ jet) t +`
`eulerLagrangeOp L q t * deriv F (L (t, q t, deriv q t))`.
No invertibility or `C^∞` assumptions are needed. -/
theorem eulerLagrangeOp_compLagrangian {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t)
    (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hF : ContDiffAt ℝ 2 F (L (t, q t, deriv q t))) :
    eulerLagrangeOp (compLagrangian F L) q t =
      lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) *
          deriv (fun s ↦ L (s, q s, deriv q s)) t +
        eulerLagrangeOp L q t * deriv F (L (t, q t, deriv q t)) := by
  let g : ℝ → ℝ := fun s ↦ L (s, q s, deriv q s)
  have hjet : ContDiffAt ℝ 1 (fun s ↦ (s, q s, deriv q s)) t :=
    contDiffAt_id.prodMk ((hq.of_le one_le_two).prodMk (hq.derivWithin le_rfl))
  have hg_cd : ContDiffAt ℝ 1 g t := (hL.of_le one_le_two).comp t hjet
  have hg_diff : DifferentiableAt ℝ g t := hg_cd.differentiableAt one_ne_zero
  have hL_ev : ∀ᶠ z in 𝓝 (t, q t, deriv q t), ContDiffAt ℝ 1 L z :=
    (hL.of_le one_le_two).eventually (by simp)
  have hF_ev : ∀ᶠ y in 𝓝 (g t), ContDiffAt ℝ 1 F y :=
    (hF.of_le one_le_two).eventually (by simp)
  have hmom_ev : (fun s ↦ lagMom (compLagrangian F L) s (q s) (deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ deriv F (g s) * lagMom L s (q s) (deriv q s) := by
    filter_upwards [hjet.continuousAt.eventually hL_ev,
      hg_cd.continuousAt.eventually hF_ev] with s hsL hsF
    exact lagMom_compLagrangian (hsF.differentiableAt one_ne_zero)
      (hasDerivAt_lagMom_of_hasFDerivAt (hsL.differentiableAt one_ne_zero).hasFDerivAt
        |>.differentiableAt)
  have hderivF_curve : HasDerivAt (fun s ↦ deriv F (g s))
      (iteratedDeriv 2 F (g t) * deriv g t) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_deriv_of_contDiffAt_two hF).comp t hg_diff.hasDerivAt
  have hmom_curve : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s))
      (deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t) t :=
    ((contDiffAt_lagMom_along_curve hq hL).differentiableAt one_ne_zero).hasDerivAt
  have hprod : HasDerivAt (fun s ↦ deriv F (g s) * lagMom L s (q s) (deriv q s))
      ((iteratedDeriv 2 F (g t) * deriv g t) * lagMom L t (q t) (deriv q t) +
        deriv F (g t) * deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t) t :=
    hderivF_curve.mul hmom_curve
  have hpos : lagPosDeriv (compLagrangian F L) t (q t) (deriv q t) =
      deriv F (g t) * lagPosDeriv L t (q t) (deriv q t) :=
    lagPosDeriv_compLagrangian (hF.differentiableAt two_ne_zero)
      (hasDerivAt_lagPosDeriv_of_hasFDerivAt (hL.differentiableAt two_ne_zero).hasFDerivAt
        |>.differentiableAt)
  rw [eulerLagrangeOp_def, hmom_ev.deriv_eq, hprod.deriv, hpos, eulerLagrangeOp_def]
  ring

/-- Vanishing equivalence for `eulerLagrangeOp (compLagrangian F L) q t = 0` under `C²` regularity
of `q`, `L`, and `F`. -/
theorem eulerLagrangeOp_compLagrangian_eq_zero_iff {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hF : ContDiffAt ℝ 2 F (L (t, q t, deriv q t))) :
    eulerLagrangeOp (compLagrangian F L) q t = 0 ↔
      lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) *
          deriv (fun s ↦ L (s, q s, deriv q s)) t +
        eulerLagrangeOp L q t * deriv F (L (t, q t, deriv q t)) = 0 := by
  rw [eulerLagrangeOp_compLagrangian hq hL hF]

/-- Identity composition `F = id` leaves `eulerLagrangeOp` unchanged. -/
theorem eulerLagrangeOp_compLagrangian_id (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp (compLagrangian id L) q t = eulerLagrangeOp L q t := rfl

private lemma iteratedDeriv_two_exp (y : ℝ) : iteratedDeriv 2 Real.exp y = Real.exp y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]

private lemma iteratedDeriv_two_log {y : ℝ} (hy : y ≠ 0) :
    iteratedDeriv 2 Real.log y = -(y ^ 2)⁻¹ := by
  have h1 : deriv Real.log = Inv.inv := funext Real.deriv_log
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have hd : HasDerivAt Inv.inv (-(y ^ 2)⁻¹) y := by
    simpa [one_div] using (hasDerivAt_inv hy)
  exact hd.deriv

private lemma iteratedDeriv_two_inv {y : ℝ} (hy : y ≠ 0) :
    iteratedDeriv 2 Inv.inv y = 2 / y ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_inv']
  have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (2 / y ^ 3) y := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * y) / (y ^ 2) ^ 2) y :=
      hpow.inv (pow_ne_zero 2 hy)
    convert hinv.neg using 1
    field_simp [hy]
  exact hd.deriv

/-- Exponential specialization of the Euler–Lagrange composition formula:
`eulerLagrangeOp (compLagrangian Real.exp L) q t =
(lagMom L * dL/dt + eulerLagrangeOp L q t) * exp L`. -/
theorem eulerLagrangeOp_compLagrangian_exp {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t)) :
    eulerLagrangeOp (compLagrangian Real.exp L) q t =
      (lagMom L t (q t) (deriv q t) * deriv (fun s ↦ L (s, q s, deriv q s)) t +
          eulerLagrangeOp L q t) *
        Real.exp (L (t, q t, deriv q t)) := by
  rw [eulerLagrangeOp_compLagrangian hq hL Real.contDiff_exp.contDiffAt,
    iteratedDeriv_two_exp, Real.deriv_exp]
  ring

/-- Vanishing equivalence for exponential post-composition when `lagMom L t (q t) (deriv q t) ≠ 0`:
`eulerLagrangeOp (compLagrangian Real.exp L) q t = 0` iff
`d/dt (L (t, q t, deriv q t)) + eulerLagrangeOp L q t / lagMom L t (q t) (deriv q t) = 0`. -/
theorem eulerLagrangeOp_compLagrangian_exp_eq_zero_iff {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hp : lagMom L t (q t) (deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Real.exp L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t +
        eulerLagrangeOp L q t / lagMom L t (q t) (deriv q t) = 0 := by
  rw [eulerLagrangeOp_compLagrangian_exp hq hL, mul_eq_zero,
    or_iff_left (Real.exp_pos _).ne']
  have hfac : lagMom L t (q t) (deriv q t) * deriv (fun s ↦ L (s, q s, deriv q s)) t +
        eulerLagrangeOp L q t =
      lagMom L t (q t) (deriv q t) *
        (deriv (fun s ↦ L (s, q s, deriv q s)) t +
          eulerLagrangeOp L q t / lagMom L t (q t) (deriv q t)) := by
    field_simp [hp]
  rw [hfac, mul_eq_zero, or_iff_right hp]

/-- Logarithmic specialization of the Euler–Lagrange composition formula away from
`L (t, q t, deriv q t) = 0`. -/
theorem eulerLagrangeOp_compLagrangian_log {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hL0 : L (t, q t, deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Real.log L) q t =
      -lagMom L t (q t) (deriv q t) * deriv (fun s ↦ L (s, q s, deriv q s)) t /
          L (t, q t, deriv q t) ^ 2 +
        eulerLagrangeOp L q t / L (t, q t, deriv q t) := by
  rw [eulerLagrangeOp_compLagrangian hq hL (Real.contDiffAt_log.2 hL0),
    iteratedDeriv_two_log hL0, Real.deriv_log]
  ring

/-- Vanishing equivalence for logarithmic post-composition away from `L = 0` and `lagMom L = 0`:
`eulerLagrangeOp (compLagrangian Real.log L) q t = 0` iff
`d/dt (L (t, q t, deriv q t)) - (eulerLagrangeOp L q t / lagMom L t (q t) (deriv q t)) * L = 0`. -/
theorem eulerLagrangeOp_compLagrangian_log_eq_zero_iff {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hL0 : L (t, q t, deriv q t) ≠ 0) (hp : lagMom L t (q t) (deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Real.log L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t -
        (eulerLagrangeOp L q t / lagMom L t (q t) (deriv q t)) * L (t, q t, deriv q t) = 0 := by
  rw [eulerLagrangeOp_compLagrangian_log hq hL hL0]
  have hfac : -lagMom L t (q t) (deriv q t) * deriv (fun s ↦ L (s, q s, deriv q s)) t /
          L (t, q t, deriv q t) ^ 2 +
        eulerLagrangeOp L q t / L (t, q t, deriv q t) =
      (-lagMom L t (q t) (deriv q t) / L (t, q t, deriv q t) ^ 2) *
        (deriv (fun s ↦ L (s, q s, deriv q s)) t -
          (eulerLagrangeOp L q t / lagMom L t (q t) (deriv q t)) * L (t, q t, deriv q t)) := by
    field_simp [hL0, hp]
    ring
  have hne : -lagMom L t (q t) (deriv q t) / L (t, q t, deriv q t) ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hp) (pow_ne_zero 2 hL0)
  rw [hfac, mul_eq_zero, or_iff_right hne]

/-- Reciprocal specialization of the Euler–Lagrange composition formula away from
`L (t, q t, deriv q t) = 0`. -/
theorem eulerLagrangeOp_compLagrangian_inv {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hL0 : L (t, q t, deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Inv.inv L) q t =
      2 * lagMom L t (q t) (deriv q t) * deriv (fun s ↦ L (s, q s, deriv q s)) t /
          L (t, q t, deriv q t) ^ 3 -
        eulerLagrangeOp L q t / L (t, q t, deriv q t) ^ 2 := by
  rw [eulerLagrangeOp_compLagrangian hq hL (contDiffAt_inv ℝ hL0),
    iteratedDeriv_two_inv hL0, congrFun deriv_inv' _]
  ring

/-- Vanishing equivalence for reciprocal post-composition away from `L = 0` and `lagMom L = 0`:
`eulerLagrangeOp (compLagrangian Inv.inv L) q t = 0` iff
`d/dt (L (t, q t, deriv q t)) - (eulerLagrangeOp L q t / (2 * lagMom L)) * L = 0`. -/
theorem eulerLagrangeOp_compLagrangian_inv_eq_zero_iff {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hL0 : L (t, q t, deriv q t) ≠ 0) (hp : lagMom L t (q t) (deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Inv.inv L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t -
        (eulerLagrangeOp L q t / (2 * lagMom L t (q t) (deriv q t))) *
          L (t, q t, deriv q t) = 0 := by
  rw [eulerLagrangeOp_compLagrangian_inv hq hL hL0]
  have hfac : 2 * lagMom L t (q t) (deriv q t) * deriv (fun s ↦ L (s, q s, deriv q s)) t /
          L (t, q t, deriv q t) ^ 3 -
        eulerLagrangeOp L q t / L (t, q t, deriv q t) ^ 2 =
      (2 * lagMom L t (q t) (deriv q t) / L (t, q t, deriv q t) ^ 3) *
        (deriv (fun s ↦ L (s, q s, deriv q s)) t -
          (eulerLagrangeOp L q t / (2 * lagMom L t (q t) (deriv q t))) *
            L (t, q t, deriv q t)) := by
    field_simp [hL0, hp]
  have hne : 2 * lagMom L t (q t) (deriv q t) / L (t, q t, deriv q t) ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hp) (pow_ne_zero 3 hL0)
  rw [hfac, mul_eq_zero, or_iff_right hne]

end Proposition3

/-! ### 3. Null-Lagrangian Specialization and the Core Equivalence `d/dt [L_null] = 0` -/

section Corollary1AndMain

/-- When `L` is a null Lagrangian on `Ω` and `(t, q t, deriv q t) ∈ Ω`, the `eulerLagrangeOp L q t`
term vanishes and `eulerLagrangeOp (compLagrangian F L) q t` equals
`lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) * deriv (L ∘ jet) t`. -/
theorem eulerLagrangeOp_compLagrangian_of_isNullLagrangianOn {F : ℝ → ℝ}
    {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hF : ContDiffAt ℝ 2 F (L (t, q t, deriv q t)))
    (hnull : IsNullLagrangianOn L Ω) (hmem : (t, q t, deriv q t) ∈ Ω) :
    eulerLagrangeOp (compLagrangian F L) q t =
      lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) *
        deriv (fun s ↦ L (s, q s, deriv q s)) t := by
  rw [eulerLagrangeOp_compLagrangian hq hL hF, hnull q t hq hmem, zero_mul, add_zero]

/-- When `L` is null on `Ω` containing `(t, q t, deriv q t)` and
`lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) ≠ 0`, the
Euler–Lagrange equation for `compLagrangian F L` is equivalent to
`d/dt [L (t, q t, deriv q t)] = 0`. -/
theorem eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero {F : ℝ → ℝ}
    {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hF : ContDiffAt ℝ 2 F (L (t, q t, deriv q t)))
    (hnull : IsNullLagrangianOn L Ω) (hmem : (t, q t, deriv q t) ∈ Ω)
    (hne : lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t = 0 := by
  rw [eulerLagrangeOp_compLagrangian_of_isNullLagrangianOn hq hL hF hnull hmem,
    mul_eq_zero, or_iff_right hne]

/-- Variational principle for post-composed null Lagrangians: for `2 ≤ n ≤ ∞`, a
`C^n` curve `q` on `uIcc a b` is a stationary point of the action of `compLagrangian F L` among
fixed-endpoint `C^n` variations if and only if `d/dt [L (t, q t, deriv q t)] = 0` at every
`t ∈ uIoo a b`, provided `L` is null on `Ω` and `lagMom L * F''(L) ≠ 0` on `uIoo a b`. -/
theorem isActionStationary_compLagrangian_iff_deriv_eq_zero {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {F : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {q : ℝ → ℝ}
    {a b : ℝ} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hF : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 F (L (t, q t, deriv q t)))
    (hnull : IsNullLagrangianOn L Ω)
    (hmem : ∀ t ∈ uIoo a b, (t, q t, deriv q t) ∈ Ω)
    (hne : ∀ t ∈ uIoo a b,
      lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) ≠ 0) :
    TauCeti.IsActionStationary n (fun t pv ↦ compLagrangian F L (t, pv.1, pv.2)) q a b ↔
      ∀ t ∈ uIoo a b, deriv (fun s ↦ L (s, q s, deriv q s)) t = 0 := by
  rw [isActionStationary_iff_eulerLagrangeOp hn hn' hq
    fun t ht ↦ contDiffAt_compLagrangian (hF t ht) (hL t ht)]
  refine forall₂_congr fun t ht ↦ ?_
  have htIcc := uIoo_subset_uIcc_self ht
  exact eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero
    ((hq t htIcc).of_le hn) (hL t htIcc) (hF t htIcc) hnull (hmem t ht) (hne t ht)

/-- Exponential post-composition of a null Lagrangian `L` with `lagMom L ≠ 0`:
`eulerLagrangeOp (compLagrangian Real.exp L) q t = 0 ↔ deriv (fun s ↦ L (s, q s, deriv q s)) t = 0`.
-/
theorem eulerLagrangeOp_exp_null_eq_zero_iff {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hnull : IsNullLagrangianOn L Ω) (hmem : (t, q t, deriv q t) ∈ Ω)
    (hp : lagMom L t (q t) (deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Real.exp L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t = 0 := by
  refine eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL
    Real.contDiff_exp.contDiffAt hnull hmem ?_
  rw [iteratedDeriv_two_exp]
  exact mul_ne_zero hp (Real.exp_pos _).ne'

/-- Logarithmic post-composition of a null Lagrangian `L` with `L ≠ 0` and `lagMom L ≠ 0`:
`eulerLagrangeOp (compLagrangian Real.log L) q t = 0 ↔ deriv (fun s ↦ L (s, q s, deriv q s)) t = 0`.
-/
theorem eulerLagrangeOp_log_null_eq_zero_iff {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hnull : IsNullLagrangianOn L Ω) (hmem : (t, q t, deriv q t) ∈ Ω)
    (hL0 : L (t, q t, deriv q t) ≠ 0) (hp : lagMom L t (q t) (deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Real.log L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t = 0 := by
  refine eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL
    (Real.contDiffAt_log.2 hL0) hnull hmem ?_
  rw [iteratedDeriv_two_log hL0]
  exact mul_ne_zero hp (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hL0)))

/-- Reciprocal post-composition of a null Lagrangian `L` with `L ≠ 0` and `lagMom L ≠ 0`:
`eulerLagrangeOp (compLagrangian Inv.inv L) q t = 0 ↔ deriv (fun s ↦ L (s, q s, deriv q s)) t = 0`.
-/
theorem eulerLagrangeOp_inv_null_eq_zero_iff {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t))
    (hnull : IsNullLagrangianOn L Ω) (hmem : (t, q t, deriv q t) ∈ Ω)
    (hL0 : L (t, q t, deriv q t) ≠ 0) (hp : lagMom L t (q t) (deriv q t) ≠ 0) :
    eulerLagrangeOp (compLagrangian Inv.inv L) q t = 0 ↔
      deriv (fun s ↦ L (s, q s, deriv q s)) t = 0 := by
  refine eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL
    (contDiffAt_inv ℝ hL0) hnull hmem ?_
  rw [iteratedDeriv_two_inv hL0]
  exact mul_ne_zero hp (div_ne_zero two_ne_zero (pow_ne_zero 3 hL0))

end Corollary1AndMain

/-! ### 4. Explicit Equation of Motion for Null Lagrangians -/

section ExplicitNullEOM

/-- Exact total time derivative of a `C¹` velocity-affine Lagrangian `affineVelLagrangian B Q`
along a `C²` curve `q` at `t` when `partialSnd B (q t, t) = partialFst Q (q t, t)`:
`HasDerivAt (fun s ↦ affineVelLagrangian B Q (s, q s, deriv q s)) (affineVelEOM B Q q t) t`. -/
theorem hasDerivAt_affineVelLagrangian_along_curve {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B U) (hQ : ContDiffOn ℝ 1 Q U)
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hmem : (q t, t) ∈ U)
    (hbc : partialSnd B (q t, t) = partialFst Q (q t, t)) :
    HasDerivAt (fun s ↦ affineVelLagrangian B Q (s, q s, deriv q s))
      (affineVelEOM B Q q t) t := by
  have hq1 : DifferentiableAt ℝ q t := hq.differentiableAt two_ne_zero
  have hq2 : HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hBd := hasDerivAt_along_curve_gen hU hB hq1 hmem
  have hQd := hasDerivAt_along_curve_gen hU hQ hq1 hmem
  have hmul := hBd.mul hq2
  have hsum := hmul.fun_add hQd
  convert hsum using 1
  · ext s; simp [affineVelLagrangian_apply]
  · rw [affineVelEOM_apply, ← hbc]; ring

/-- Value of `deriv (fun s ↦ affineVelLagrangian B Q (s, q s, deriv q s)) t` under the hypotheses
of `hasDerivAt_affineVelLagrangian_along_curve`. -/
theorem deriv_affineVelLagrangian_along_curve {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B U) (hQ : ContDiffOn ℝ 1 Q U)
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hmem : (q t, t) ∈ U)
    (hbc : partialSnd B (q t, t) = partialFst Q (q t, t)) :
    deriv (fun s ↦ affineVelLagrangian B Q (s, q s, deriv q s)) t =
      affineVelEOM B Q q t :=
  (hasDerivAt_affineVelLagrangian_along_curve hU hB hQ hq hmem hbc).deriv

/-- Exact total time derivative of `genNullLagrangian B C f` along a `C²` curve `q` at `t` when
`B, C` are `C¹` on open `U` with `partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t)`
and `f` is differentiable at `t`. -/
theorem hasDerivAt_genNullLagrangian_along_curve {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} {f q : ℝ → ℝ} {t : ℝ} (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U)
    (hf : DifferentiableAt ℝ f t) (hq : ContDiffAt ℝ 2 q t) (hmem : (q t, t) ∈ U)
    (hbc : partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t)) :
    HasDerivAt (fun s ↦ genNullLagrangian B C f (s, q s, deriv q s))
      (nullEOM B C f q t) t := by
  let Q₀ : ℝ × ℝ → ℝ := fun p ↦ p.1 * C p
  have hQ₀ : ContDiffOn ℝ 1 Q₀ U := contDiffOn_fst.mul hC
  have haff := hasDerivAt_affineVelLagrangian_along_curve hU hB hQ₀ hq hmem hbc
  have hsum := haff.fun_add hf.hasDerivAt
  have hQ₀_snd : partialSnd Q₀ (q t, t) = partialSnd C (q t, t) * q t := by
    rw [partialSnd_def, partialSnd_def]
    simp [Q₀, mul_comm]
  convert hsum using 1
  · ext s; simp [genNullLagrangian_apply, affineVelLagrangian_apply, Q₀]; ring
  · rw [nullEOM_apply, affineVelEOM_apply, hQ₀_snd]

/-- Value of `deriv (fun s ↦ genNullLagrangian B C f (s, q s, deriv q s)) t` under the hypotheses
of `hasDerivAt_genNullLagrangian_along_curve`. -/
theorem deriv_genNullLagrangian_along_curve {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} {f q : ℝ → ℝ} {t : ℝ} (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U)
    (hf : DifferentiableAt ℝ f t) (hq : ContDiffAt ℝ 2 q t) (hmem : (q t, t) ∈ U)
    (hbc : partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t)) :
    deriv (fun s ↦ genNullLagrangian B C f (s, q s, deriv q s)) t =
      nullEOM B C f q t :=
  (hasDerivAt_genNullLagrangian_along_curve hU hB hC hf hq hmem hbc).deriv

/-- Explicit null-Lagrangian equation of motion: for `C²` planar
coefficients `B, C` on an open set `U` satisfying
`partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t)`, a `C²` function `f` at `t`,
a `C²` curve `q` at `t` with `(q t, t) ∈ U`, and a `C²` outer map `F` at
`genNullLagrangian B C f (t, q t, deriv q t)` satisfying
`B (q t, t) * iteratedDeriv 2 F (...) ≠ 0`, the Euler–Lagrange equation of
`compLagrangian F (genNullLagrangian B C f)` is equivalent to `nullEOM B C f q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_genNull_eq_zero_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ → ℝ} {B C : ℝ × ℝ → ℝ} {f q : ℝ → ℝ} {t : ℝ}
    (hB : ContDiffOn ℝ 2 B U) (hC : ContDiffOn ℝ 2 C U) (hf : ContDiffAt ℝ 2 f t)
    (hq : ContDiffAt ℝ 2 q t) (hmem : (q t, t) ∈ U)
    (hbc : partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t))
    (hF : ContDiffAt ℝ 2 F (genNullLagrangian B C f (t, q t, deriv q t)))
    (hne : B (q t, t) * iteratedDeriv 2 F (genNullLagrangian B C f (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (genNullLagrangian B C f)) q t = 0 ↔
      nullEOM B C f q t = 0 := by
  have hB1 : ContDiffOn ℝ 1 B U := hB.of_le one_le_two
  have hC1 : ContDiffOn ℝ 1 C U := hC.of_le one_le_two
  have hL : ContDiffAt ℝ 2 (genNullLagrangian B C f) (t, q t, deriv q t) :=
    contDiffAt_genNullLagrangian hU hB hC hf hmem
  have hEL : eulerLagrangeOp (genNullLagrangian B C f) q t = 0 := by
    rw [eulerLagrangeOp_genNullLagrangian hU f hB1 hC1 (hq.differentiableAt two_ne_zero) hmem,
      ← partialFst_mul_fst (hC1.differentiableAt_fst hU le_rfl hmem), hbc, sub_self]
  rw [eulerLagrangeOp_compLagrangian hq hL hF, hEL, zero_mul, add_zero,
    lagMom_genNullLagrangian, mul_eq_zero, or_iff_right hne,
    deriv_genNullLagrangian_along_curve hU hB1 hC1 (hf.differentiableAt two_ne_zero) hq hmem hbc]

end ExplicitNullEOM

/-! ### 5. Higher-Harmonic Equations of Motion -/

section HarmonicEOM

/-- Derivative recurrence for higher harmonics of `harmonicAffineLagrangian`: when `B` is
`C^(n + 2)` and `Q` is `C^(n + 1)` on open `U` with
`∀ p ∈ U, partialSnd (harmonicOp n B) p = partialFst (harmonicOp n Q) p`, `f` is differentiable
at `t`, and `q` is `C²` at `t` with `(q t, t) ∈ U`,
`d/dt [harmonicAffineLagrangian (n + 1) B Q f] =`
`d/dt [harmonicAffineLagrangian n B Q f] + d²/dt² [harmonicOp n B (q t, t)]`. -/
theorem deriv_harmonicAffineLagrangian_succ {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (f : ℝ → ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hB : ContDiffOn ℝ (n + 2 : ℕ) B U) (hQ : ContDiffOn ℝ (n + 1 : ℕ) Q U)
    (hbc : ∀ p ∈ U, partialSnd (harmonicOp n B) p = partialFst (harmonicOp n Q) p)
    (hf : DifferentiableAt ℝ f t) (hq : ContDiffAt ℝ 2 q t)
    (hmem : (q t, t) ∈ U) :
    deriv (fun s ↦ harmonicAffineLagrangian (n + 1) B Q f (s, q s, deriv q s)) t =
      deriv (fun s ↦ harmonicAffineLagrangian n B Q f (s, q s, deriv q s)) t +
        iteratedDeriv 2 (fun s ↦ harmonicOp n B (q s, s)) t := by
  have hle : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (n + 1)
  have hB1 : ContDiffOn ℝ (n + 1 : ℕ) B U := hB.of_le hle
  have hBn2 : ContDiffOn ℝ 2 (harmonicOp n B) U := by
    have hcast : (2 : WithTop ℕ∞) + (n : ℕ) = ((n + 2 : ℕ) : WithTop ℕ∞) := by
      norm_cast; ring
    exact contDiffOn_harmonicOp hU n (hcast ▸ hB)
  have hBn1 : ContDiffOn ℝ 1 (harmonicOp n B) U := hBn2.of_le one_le_two
  have hQn1 : ContDiffOn ℝ 1 (harmonicOp n Q) U := by
    have hcast : (1 : WithTop ℕ∞) + (n : ℕ) = ((n + 1 : ℕ) : WithTop ℕ∞) := by
      norm_cast; ring
    exact contDiffOn_harmonicOp hU n (hcast ▸ hQ)
  have hq_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 q s := hq.eventually (by simp)
  have hmem_ev : ∀ᶠ s in 𝓝 t, (q s, s) ∈ U :=
    (hq.continuousAt.prodMk continuousAt_id).eventually (hU.mem_nhds hmem)
  have hev : (fun s ↦ harmonicAffineLagrangian (n + 1) B Q f (s, q s, deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ harmonicAffineLagrangian n B Q f (s, q s, deriv q s) +
        deriv (fun r ↦ harmonicOp n B (q r, r)) s := by
    filter_upwards [hq_ev, hmem_ev] with s hqs hs_mem
    exact harmonicAffineLagrangian_succ hU f hB1 hQ (hbc _ hs_mem)
      (hqs.differentiableAt two_ne_zero) hs_mem
  have hq_pair : ContDiffAt ℝ 2 (fun s ↦ (q s, s)) t := hq.prodMk contDiffAt_id
  have hcurve_cd2 : ContDiffAt ℝ 2 (fun s ↦ harmonicOp n B (q s, s)) t :=
    ContDiffAt.comp (g := harmonicOp n B) (f := fun s ↦ (q s, s)) t
      (hBn2.contDiffAt (hU.mem_nhds hmem)) hq_pair
  have hd_harm : HasDerivAt (fun s ↦ deriv (fun r ↦ harmonicOp n B (q r, r)) s)
      (iteratedDeriv 2 (fun s ↦ harmonicOp n B (q s, s)) t) t :=
    hasDerivAt_deriv_of_contDiffAt_two hcurve_cd2
  have hdiff_n : DifferentiableAt ℝ
      (fun s ↦ harmonicAffineLagrangian n B Q f (s, q s, deriv q s)) t := by
    have heq : (fun s ↦ harmonicAffineLagrangian n B Q f (s, q s, deriv q s)) =
        fun s ↦ harmonicOp n B (q s, s) * deriv q s + harmonicOp n Q (q s, s) + f s := by
      ext s; exact harmonicAffineLagrangian_apply n B Q f s (q s) (deriv q s)
    rw [heq]
    have hB_diff := (hasDerivAt_along_curve_gen hU hBn1 (hq.differentiableAt two_ne_zero)
      hmem).differentiableAt
    have hQ_diff := (hasDerivAt_along_curve_gen hU hQn1 (hq.differentiableAt two_ne_zero)
      hmem).differentiableAt
    have hq'_diff : DifferentiableAt ℝ (deriv q) t :=
      (hq.derivWithin le_rfl).differentiableAt one_ne_zero
    exact ((hB_diff.mul hq'_diff).add hQ_diff).add hf
  rw [hev.deriv_eq, deriv_fun_add hdiff_n hd_harm.differentiableAt, hd_harm.deriv]

/-- Higher-harmonic derivative recurrence for `harmonicNullLagrangian`: for `C^(n + 2)` functions
`B, C` on an open set `U` satisfying `partialSnd B = partialFst (fun p ↦ p.1 * C p)` on `U`, `f`
differentiable at `t`, and `q` `C²` at `t` with `(q t, t) ∈ U`,
`d/dt [harmonicNullLagrangian (n + 1) B C f] =`
`d/dt [harmonicNullLagrangian n B C f] + d²/dt² [harmonicOp n B (q t, t)]`. -/
theorem deriv_harmonicNullLagrangian_succ {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hB : ContDiffOn ℝ (n + 2 : ℕ) B U) (hC : ContDiffOn ℝ (n + 2 : ℕ) C U)
    (hbc : ∀ p ∈ U, partialSnd B p = partialFst (fun r ↦ r.1 * C r) p)
    (hf : DifferentiableAt ℝ f t) (hq : ContDiffAt ℝ 2 q t)
    (hmem : (q t, t) ∈ U) :
    deriv (fun s ↦ harmonicNullLagrangian (n + 1) B C f (s, q s, deriv q s)) t =
      deriv (fun s ↦ harmonicNullLagrangian n B C f (s, q s, deriv q s)) t +
        iteratedDeriv 2 (fun s ↦ harmonicOp n B (q s, s)) t := by
  have hle : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (n + 1)
  have hQ : ContDiffOn ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ p.1 * C p) U :=
    contDiffOn_fst.mul (hC.of_le hle)
  have hB1 : ContDiffOn ℝ (n + 1 : ℕ) B U := hB.of_le hle
  have hbc_n : ∀ p ∈ U,
      partialSnd (harmonicOp n B) p = partialFst (harmonicOp n (fun r ↦ r.1 * C r)) p :=
    fun p hp ↦ partialSnd_harmonicOp_eq_partialFst_harmonicOp hU hB1 hQ hbc hp
  simpa only [harmonicNullLagrangian_def] using
    deriv_harmonicAffineLagrangian_succ hU f hB hQ hbc_n hf hq hmem

/-- Higher-harmonic non-standard EOM equivalence: for `C^(n + 3)` planar functions `B, C` on an
open set `U` satisfying `partialSnd B = partialFst (fun p ↦ p.1 * C p)` on `U`, `f` `C²` at `t`,
`q` `C²` at `t` with `(q t, t) ∈ U`, and a `C²` outer map `F` with
`harmonicOp (n + 1) B (q t, t) * iteratedDeriv 2 F (...) ≠ 0`, the Euler–Lagrange equation for
`compLagrangian F (harmonicNullLagrangian (n + 1) B C f)` is equivalent to
`d/dt [harmonicNullLagrangian n B C f] + d²/dt² [harmonicOp n B (q t, t)] = 0`. -/
theorem eulerLagrangeOp_compLagrangian_harmonicNull_succ_eq_zero_iff {n : ℕ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ → ℝ} {B C : ℝ × ℝ → ℝ} {f q : ℝ → ℝ} {t : ℝ}
    (hB : ContDiffOn ℝ (n + 3 : ℕ) B U) (hC : ContDiffOn ℝ (n + 3 : ℕ) C U)
    (hbc : ∀ p ∈ U, partialSnd B p = partialFst (fun r ↦ r.1 * C r) p)
    (hf : ContDiffAt ℝ 2 f t) (hq : ContDiffAt ℝ 2 q t) (hmem : (q t, t) ∈ U)
    (hF : ContDiffAt ℝ 2 F (harmonicNullLagrangian (n + 1) B C f (t, q t, deriv q t)))
    (hne : harmonicOp (n + 1) B (q t, t) *
      iteratedDeriv 2 F (harmonicNullLagrangian (n + 1) B C f (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (harmonicNullLagrangian (n + 1) B C f)) q t = 0 ↔
      deriv (fun s ↦ harmonicNullLagrangian n B C f (s, q s, deriv q s)) t +
        iteratedDeriv 2 (fun s ↦ harmonicOp n B (q s, s)) t = 0 := by
  have hcast3 : (2 : WithTop ℕ∞) + ((n + 1 : ℕ) : ℕ) = ((n + 3 : ℕ) : WithTop ℕ∞) := by
    norm_cast; ring
  have hle23 : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (n + 2)
  have hB2 : ContDiffOn ℝ (n + 2 : ℕ) B U := hB.of_le hle23
  have hC2 : ContDiffOn ℝ (n + 2 : ℕ) C U := hC.of_le hle23
  have hL : ContDiffAt ℝ 2 (harmonicNullLagrangian (n + 1) B C f) (t, q t, deriv q t) :=
    contDiffAt_harmonicNullLagrangian hU (hcast3 ▸ hB) (hcast3 ▸ hC) hf hmem
  have hnull : IsNullLagrangianOn (harmonicNullLagrangian (n + 1) B C f)
      {z | (z.2.1, z.1) ∈ U} :=
    isNullLagrangianOn_harmonicNullLagrangian hU f hB2 hC2 hbc
  have hmom : lagMom (harmonicNullLagrangian (n + 1) B C f) t (q t) (deriv q t) =
      harmonicOp (n + 1) B (q t, t) := by
    rw [harmonicNullLagrangian_def, harmonicAffineLagrangian_def, lagMom_affineVelLagrangian]
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL hF hnull hmem
    (hmom ▸ hne), deriv_harmonicNullLagrangian_succ hU f hB2 hC2 hbc
    (hf.differentiableAt two_ne_zero) hq hmem]

end HarmonicEOM

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `eulerLagrangeOp_compLagrangian` on a genuine non-null standard
Lagrangian: for `L (t, x, v) = v ^ 2 / 2 - x ^ 2 / 2` and `F = Real.exp`, `L` is not null
(`eulerLagrangeOp L` is nonzero on `fun _ ↦ 1` at `0`), `eulerLagrangeOp_compLagrangian` yields the
exact composed EOM on every `C²` curve `q`, and at `(q, t) = (Real.exp, 0)` the composed
Euler–Lagrange operator evaluates to `2`. -/
theorem prop3_exp_harmonic_witness :
    let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 2 / 2 - z.2.1 ^ 2 / 2
    ¬ IsNullLagrangian L ∧
      (∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t →
        eulerLagrangeOp (compLagrangian Real.exp L) q t =
          (deriv q t * (deriv q t * iteratedDeriv 2 q t - q t * deriv q t) +
              (iteratedDeriv 2 q t + q t)) *
            Real.exp ((deriv q t) ^ 2 / 2 - (q t) ^ 2 / 2)) ∧
      eulerLagrangeOp (compLagrangian Real.exp L) Real.exp 0 = 2 := by
  dsimp only
  let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 2 / 2 - z.2.1 ^ 2 / 2
  have hL_cd : ContDiff ℝ 2 L :=
    ((contDiff_snd.comp contDiff_snd).pow 2 |>.div_const 2).sub
      ((contDiff_fst.comp contDiff_snd).pow 2 |>.div_const 2)
  have hmom : ∀ t x v : ℝ, lagMom L t x v = v := fun t x v ↦ by
    rw [lagMom_def]
    exact ((((hasDerivAt_pow 2 v).div_const 2).sub_const (x ^ 2 / 2)).congr_deriv
      (by ring)).deriv
  have hpos : ∀ t x v : ℝ, lagPosDeriv L t x v = -x := fun t x v ↦ by
    rw [lagPosDeriv_def]
    exact (((hasDerivAt_const x (v ^ 2 / 2)).fun_sub
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)).deriv
  have hEL_L : ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t →
      eulerLagrangeOp L q t = iteratedDeriv 2 q t + q t := fun q t hq ↦ by
    have hq2 : HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
    have hmom_fn : (fun s ↦ lagMom L s (q s) (deriv q s)) = deriv q :=
      funext fun s ↦ hmom s (q s) (deriv q s)
    rw [eulerLagrangeOp_def, hmom_fn, hq2.deriv, hpos]; ring
  have hform : ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t →
      eulerLagrangeOp (compLagrangian Real.exp L) q t =
        (deriv q t * (deriv q t * iteratedDeriv 2 q t - q t * deriv q t) +
            (iteratedDeriv 2 q t + q t)) *
          Real.exp ((deriv q t) ^ 2 / 2 - (q t) ^ 2 / 2) := by
    intro q t hq
    have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
    have hq2 : HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
    have hL_deriv : HasDerivAt (fun s ↦ L (s, q s, deriv q s))
        (deriv q t * iteratedDeriv 2 q t - q t * deriv q t) t :=
      (((hq2.pow 2).div_const 2).sub ((hq1.pow 2).div_const 2)).congr_deriv (by ring)
    rw [eulerLagrangeOp_compLagrangian_exp hq hL_cd.contDiffAt, hmom, hL_deriv.deriv, hEL_L q t hq]
  refine ⟨?_, hform, ?_⟩
  · intro hnull
    have h1 := hnull (fun _ ↦ (1 : ℝ)) 0 contDiffAt_const (mem_univ _)
    rw [hEL_L _ 0 contDiffAt_const, iteratedDeriv_succ, iteratedDeriv_one] at h1
    simp at h1
  · rw [hform Real.exp 0 Real.contDiff_exp.contDiffAt, iteratedDeriv_two_exp]
    simp; norm_num

/-- Non-vacuity witness for `eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero` on a null
Lagrangian yielding a quadratic-damping system: `L (t, x, v) = v * Real.exp x` is globally null,
composition with `F y = (y + 1)⁻¹` reduces `eulerLagrangeOp (compLagrangian F L) q t = 0` to
`q''(t) + q'(t)^2 = 0` whenever `q'(t) * exp(q t) + 1 ≠ 0`, and `q t = Real.log (t + 1)`
satisfies this equation on `{t | -1 < t}`. -/
theorem corollary1_inv_quadDamping_witness :
    let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 * Real.exp z.2.1
    let F : ℝ → ℝ := fun y ↦ (y + 1)⁻¹
    IsNullLagrangian L ∧
      (∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → deriv q t * Real.exp (q t) + 1 ≠ 0 →
        (eulerLagrangeOp (compLagrangian F L) q t = 0 ↔
          iteratedDeriv 2 q t + (deriv q t) ^ 2 = 0)) ∧
      (∀ t : ℝ, -1 < t →
        eulerLagrangeOp (compLagrangian F L) (fun s ↦ Real.log (s + 1)) t = 0) := by
  dsimp only
  let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 * Real.exp z.2.1
  let F : ℝ → ℝ := fun y ↦ (y + 1)⁻¹
  let B : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.1
  have hL_eq : L = genNullLagrangian B (fun _ ↦ 0) (fun _ ↦ 0) := by
    ext ⟨t, x, v⟩; simp [L, B, genNullLagrangian_apply, mul_comm]
  have hB_cd : ContDiffOn ℝ 1 B Set.univ := (Real.contDiff_exp.comp contDiff_fst).contDiffOn
  have hnull : IsNullLagrangian L := by
    rw [isNullLagrangian_def, hL_eq]
    change IsNullLagrangianOn (genNullLagrangian B (fun _ ↦ 0) (fun _ ↦ 0))
      {z : ℝ × ℝ × ℝ | (z.2.1, z.1) ∈ Set.univ}
    rw [isNullLagrangianOn_genNullLagrangian_iff isOpen_univ _ hB_cd contDiffOn_const]
    intro ⟨x, t⟩ _; simp [B, partialSnd_def]
  have hL_cd : ContDiff ℝ 2 L :=
    (contDiff_snd.comp contDiff_snd).mul
      (Real.contDiff_exp.comp (contDiff_fst.comp contDiff_snd))
  have hF_d2 : ∀ y : ℝ, y + 1 ≠ 0 → iteratedDeriv 2 F y = 2 / (y + 1) ^ 3 := fun y hy ↦ by
    have h1 : deriv F = fun u ↦ -((u + 1) ^ 2)⁻¹ := by
      ext u
      change deriv (fun z ↦ (z + 1)⁻¹) u = -((u + 1) ^ 2)⁻¹
      rw [show (fun z : ℝ ↦ (z + 1)⁻¹) = fun z ↦ Inv.inv (z + 1) from rfl,
        deriv_comp_add_const, deriv_inv']
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hpow : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ 2) (2 * (y + 1)) y := by
      convert ((hasDerivAt_id' y).add_const 1).fun_pow 2 using 1; norm_num
    exact (((hpow.inv (pow_ne_zero 2 hy)).neg).congr_deriv (by field_simp [hy])).deriv
  have hiff : ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → deriv q t * Real.exp (q t) + 1 ≠ 0 →
      (eulerLagrangeOp (compLagrangian F L) q t = 0 ↔
        iteratedDeriv 2 q t + (deriv q t) ^ 2 = 0) := by
    intro q t hq hden
    have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
    have hq2 : HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
    have hne : lagMom L t (q t) (deriv q t) * iteratedDeriv 2 F (L (t, q t, deriv q t)) ≠ 0 := by
      rw [hL_eq, lagMom_genNullLagrangian]
      rw [← hL_eq, hF_d2 _ hden]
      exact mul_ne_zero (Real.exp_pos _).ne' (div_ne_zero two_ne_zero (pow_ne_zero 3 hden))
    have hF_cd : ContDiffAt ℝ 2 F (L (t, q t, deriv q t)) :=
      (contDiffAt_inv ℝ hden).comp (L (t, q t, deriv q t)) (contDiffAt_id.add contDiffAt_const)
    rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL_cd.contDiffAt hF_cd
      hnull (mem_univ _) hne]
    have hexp : HasDerivAt (fun s ↦ Real.exp (q s)) (Real.exp (q t) * deriv q t) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (q t)).comp t hq1
    have hL_deriv : HasDerivAt (fun s ↦ L (s, q s, deriv q s))
        ((iteratedDeriv 2 q t + (deriv q t) ^ 2) * Real.exp (q t)) t :=
      (hq2.mul hexp).congr_deriv (by ring)
    rw [hL_deriv.deriv, mul_eq_zero, or_iff_left (Real.exp_pos _).ne']
  refine ⟨hnull, hiff, fun t ht ↦ ?_⟩
  let q : ℝ → ℝ := fun s ↦ Real.log (s + 1)
  have hpos_t : 0 < t + 1 := by linarith
  have hq_cd : ContDiffAt ℝ 2 q t :=
    (Real.contDiffAt_log.2 hpos_t.ne').comp t (contDiffAt_id.add contDiffAt_const)
  have hq_ev : deriv q =ᶠ[𝓝 t] fun s ↦ (s + 1)⁻¹ := by
    filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).mem_nhds ht] with s (hs : -1 < s)
    have hd : HasDerivAt q (s + 1)⁻¹ s := by
      simpa [q, Function.comp_def] using (Real.hasDerivAt_log (by linarith : s + 1 ≠ 0)).comp s
        ((hasDerivAt_id s).add_const 1)
    exact hd.deriv
  have hq'_t : deriv q t = (t + 1)⁻¹ := hq_ev.eq_of_nhds
  have hq''_t : iteratedDeriv 2 q t = -((t + 1) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hq_ev.deriv_eq]
    exact (((hasDerivAt_id' t).add_const 1).fun_inv hpos_t.ne').congr_deriv (by ring) |>.deriv
  have hden : deriv q t * Real.exp (q t) + 1 ≠ 0 := by
    rw [hq'_t, Real.exp_log hpos_t, inv_mul_cancel₀ hpos_t.ne']; norm_num
  rw [hiff q t hq_cd hden, hq''_t, hq'_t]
  field_simp [hpos_t.ne']; ring

/-- Non-vacuity witness for the higher-harmonic EOM recurrence `deriv_harmonicNullLagrangian_succ`:
for `n = 1`, `B (x, t) = t * x ^ 2`, `C (x, t) = (1 / 3) * x ^ 2`, `f = id`, and `q s = s ^ 2` at
`t = 1`, the harmonic shift `iteratedDeriv 2 (fun s ↦ harmonicOp 1 B (q s, s)) 1` evaluates to
`32 ≠ 0` and satisfies `deriv_harmonicNullLagrangian_succ`. -/
theorem harmonicNullEOM_witness :
    let B : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 ^ 2
    let C : ℝ × ℝ → ℝ := fun p ↦ (1 / 3) * p.1 ^ 2
    let q : ℝ → ℝ := fun s ↦ s ^ 2
    iteratedDeriv 2 (fun s ↦ harmonicOp 1 B (q s, s)) 1 = 32 ∧
      deriv (fun s ↦ harmonicNullLagrangian 2 B C id (s, q s, deriv q s)) 1 =
        deriv (fun s ↦ harmonicNullLagrangian 1 B C id (s, q s, deriv q s)) 1 + 32 := by
  dsimp only
  let B : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 ^ 2
  let C : ℝ × ℝ → ℝ := fun p ↦ (1 / 3) * p.1 ^ 2
  let q : ℝ → ℝ := fun s ↦ s ^ 2
  have hB1 : partialFst B = fun p ↦ 2 * p.2 * p.1 := by
    ext ⟨x, t⟩; rw [partialFst_def]
    exact (((hasDerivAt_pow 2 x).const_mul t).congr_deriv (by ring)).deriv
  have hharm1 : (fun s ↦ harmonicOp 1 B (q s, s)) = fun s ↦ s ^ 5 + 2 * s ^ 3 := by
    ext s; rw [harmonicOp_one, hB1]; simp only [B, q]; ring
  have hshift : iteratedDeriv 2 (fun s ↦ harmonicOp 1 B (q s, s)) 1 = 32 := by
    rw [hharm1, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦ s ^ 5 + 2 * s ^ 3) = fun s ↦ 5 * s ^ 4 + 6 * s ^ 2 := by
      ext s
      exact (((hasDerivAt_pow 5 s).fun_add ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv
        (by ring)).deriv
    rw [hd1]
    exact (((hasDerivAt_pow 4 (1 : ℝ)).const_mul 5).fun_add
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 6) |>.congr_deriv (by norm_num)).deriv
  refine ⟨hshift, ?_⟩
  have hB_cd : ContDiffOn ℝ (1 + 2 : ℕ) B Set.univ :=
    (contDiff_snd.mul (contDiff_fst.pow 2)).contDiffOn
  have hC_cd : ContDiffOn ℝ (1 + 2 : ℕ) C Set.univ :=
    (contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn
  have hbc : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      partialSnd B p = partialFst (fun r ↦ r.1 * C r) p := by
    intro ⟨x, t⟩ _
    have hs : partialSnd B (x, t) = x ^ 2 := by
      rw [partialSnd_def]; exact ((hasDerivAt_id t).mul_const (x ^ 2)).deriv.trans (by ring)
    have hf : partialFst (fun r ↦ r.1 * C r) (x, t) = x ^ 2 := by
      rw [partialFst_def]
      have hd : HasDerivAt (fun y ↦ y * ((1 / 3) * y ^ 2)) (x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ) using 1 <;> [ext y; skip] <;> ring
      exact hd.deriv
    rw [hs, hf]
  have hrec := deriv_harmonicNullLagrangian_succ (q := q) isOpen_univ id hB_cd hC_cd hbc
    differentiable_id.differentiableAt ((contDiff_id.pow 2).contDiffAt (x := 1)) (mem_univ _)
  rwa [hshift] at hrec

end Witnesses

end Papers.arxiv_2203_04470

end
