module

public import Papers.arxiv_2203_08100.Characteristics

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Linearized Transport Operator, Self-Mapping, and Contraction (`arXiv:2203.08100`, Section 3)

Weighted function sets `X_α`, `Y_{β,1}`, `Y_{β,2}`, the linearized Riemann-invariant transport
operator `Φ(v, R̄, S̄) = (u, R, S)` defined via characteristic curves, regularity and linear PDE
verification, invariance (`Proposition \ref{phi-def}`), uniform Lipschitz bounds, and `L^∞`
contraction (`Proposition \ref{pr-con}`) for Yuusuke Sugiyama, *Local solvability for a quasilinear
wave equation with the far field degeneracy: 1D case* (`arXiv:2203.08100`,
`main.tex` lines 400–743).

## Main declarations

* `Papers.arxiv_2203_08100.InSetX`, `Papers.arxiv_2203_08100.inSetX_def`,
  `Papers.arxiv_2203_08100.inSetX_iff`, `Papers.arxiv_2203_08100.InSetY`,
  `Papers.arxiv_2203_08100.inSetY_def`, `Papers.arxiv_2203_08100.inSetY_iff`:
  weighted `C¹` function sets `X_α` and `Y_{β,j}` (`\eqref{c1}`–`\eqref{c4}`).
* `Papers.arxiv_2203_08100.rhsN1L`, `Papers.arxiv_2203_08100.rhsN2L`,
  `Papers.arxiv_2203_08100.phiR`, `Papers.arxiv_2203_08100.phiS`,
  `Papers.arxiv_2203_08100.phiU`: linearized source terms and the iteration map `Φ`
  (`\eqref{lfs}`, `\eqref{def-u0}`, `\eqref{lfs2}`).
* `Papers.arxiv_2203_08100.transport_integral_contDiffOn`,
  `Papers.arxiv_2203_08100.phi_solves_linear_transport`: `C¹` regularity, spatial variational
  formulas (`\eqref{V-eql}`, `\eqref{W-eql}`), and linear transport PDEs (`\eqref{lfs}`).
* `Papers.arxiv_2203_08100.integral_riemann_diff_div_rpow`,
  `Papers.arxiv_2203_08100.phi_def`, `Papers.arxiv_2203_08100.pr_con`: integration-by-parts
  identity (`\eqref{rs-hen}`), self-mapping and Lipschitz estimates (`Proposition \ref{phi-def}`),
  and `L^∞` contraction (`Proposition \ref{pr-con}`).

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 410–435 (`\eqref{c1}`–`\eqref{c4}`): `InSetX`, `InSetY`.
  * Lines 436–490 (`\eqref{lfs}`, `\eqref{def-u0}`, `\eqref{lfs2}`): `rhsN1L`, `rhsN2L`, `phiR`,
    `phiS`, `phiU`, `transport_integral_contDiffOn`, `phi_solves_linear_transport`.
  * Lines 472–658 (`Proposition \ref{phi-def}`, `\eqref{R-es}`–`\eqref{m1}`):
    `integral_riemann_diff_div_rpow`, `phi_def`.
  * Lines 659–743 (`Proposition \ref{pr-con}`, `\eqref{r-t}`–`\eqref{r-t2}`): `pr_con`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Weighted Function Sets `X_α` and `Y_{β, j}` (`\eqref{c1}`–`\eqref{c4}`) -/

section FunctionSets

/-- Membership in the weighted `C¹` function set `X_α` on `[0, T] × ℝ` (`\eqref{c1}`,
`\eqref{c1-2}`, `\eqref{c1-3}`). -/
def InSetX (T a α β A₀ A₁ A₂ A₃ : ℝ) (u₀ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ x : ℝ, f (0, x) = u₀ x) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    A₀ * japaneseBracket x ^ (-α) ≤ f (t, x) ∧ f (t, x) ≤ A₁) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    f (t, x) ^ a * |spaceDeriv f (t, x)| ≤ A₂ * japaneseBracket x ^ (-β)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    |timeDeriv T f (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))

/-- Definitional unfolding of `InSetX`. -/
theorem inSetX_def (T a α β A₀ A₁ A₂ A₃ : ℝ) (u₀ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    InSetX T a α β A₀ A₁ A₂ A₃ u₀ f =
      (ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : ℝ, f (0, x) = u₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        A₀ * japaneseBracket x ^ (-α) ≤ f (t, x) ∧ f (t, x) ≤ A₁) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        f (t, x) ^ a * |spaceDeriv f (t, x)| ≤ A₂ * japaneseBracket x ^ (-β)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |timeDeriv T f (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))) := by
  rw [InSetX]

@[simp, grind =]
theorem inSetX_iff (T a α β A₀ A₁ A₂ A₃ : ℝ) (u₀ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    InSetX T a α β A₀ A₁ A₂ A₃ u₀ f ↔
      ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : ℝ, f (0, x) = u₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        A₀ * japaneseBracket x ^ (-α) ≤ f (t, x) ∧ f (t, x) ≤ A₁) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        f (t, x) ^ a * |spaceDeriv f (t, x)| ≤ A₂ * japaneseBracket x ^ (-β)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |timeDeriv T f (t, x)| ≤ A₃ * japaneseBracket x ^ (-β)) := by
  rw [inSetX_def]

/-- Membership in the weighted `C¹` function set `Y_{β, j}` on `[0, T] × ℝ` (`\eqref{c2}`,
`\eqref{c3}`, `\eqref{c4}`). -/
def InSetY (T a α β A₃ A₄ A₅ : ℝ) (g₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 g (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ x : ℝ, g (0, x) = g₀ x) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    |g (t, x)| ≤ A₃ * japaneseBracket x ^ (-β)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    |spaceDeriv g (t, x)| ≤ A₄ * japaneseBracket x ^ (-gammaExp a α)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    |timeDeriv T g (t, x)| ≤ A₅ * japaneseBracket x ^ (-gammaExp a α))

/-- Definitional unfolding of `InSetY`. -/
theorem inSetY_def (T a α β A₃ A₄ A₅ : ℝ) (g₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    InSetY T a α β A₃ A₄ A₅ g₀ g =
      (ContDiffOn ℝ 1 g (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : ℝ, g (0, x) = g₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |g (t, x)| ≤ A₃ * japaneseBracket x ^ (-β)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |spaceDeriv g (t, x)| ≤ A₄ * japaneseBracket x ^ (-gammaExp a α)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |timeDeriv T g (t, x)| ≤ A₅ * japaneseBracket x ^ (-gammaExp a α))) := by
  rw [InSetY]

@[simp, grind =]
theorem inSetY_iff (T a α β A₃ A₄ A₅ : ℝ) (g₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    InSetY T a α β A₃ A₄ A₅ g₀ g ↔
      ContDiffOn ℝ 1 g (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : ℝ, g (0, x) = g₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |g (t, x)| ≤ A₃ * japaneseBracket x ^ (-β)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |spaceDeriv g (t, x)| ≤ A₄ * japaneseBracket x ^ (-gammaExp a α)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |timeDeriv T g (t, x)| ≤ A₅ * japaneseBracket x ^ (-gammaExp a α)) := by
  rw [inSetY_def]

/-- Gradient estimate `\eqref{u-pro2}` deduced from `\eqref{c1-2}` when `α ≤ β` and `0 ≤ A₂`. -/
theorem InSetX.grad_alpha {T a α β A₀ A₁ A₂ A₃ : ℝ} {u₀ : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (hv : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v) (hA₂ : 0 ≤ A₂) (hαβ : α ≤ β)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
  (hv.2.2.2.1 t ht x).trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_rpow_le_of_le x hαβ) hA₂)

/-- Spatial derivative bound `|∂_x v(t, x)| ≤ (A₂ / A₀ ^ a) * ⟨x⟩ ^ (a * α - β)` for `v ∈ X_α`. -/
theorem InSetX.abs_spaceDeriv_le {T a α β A₀ A₁ A₂ A₃ : ℝ} {u₀ : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (hv : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v) (ha : 0 ≤ a) (hA₀ : 0 < A₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |spaceDeriv v (t, x)| ≤ (A₂ / A₀ ^ a) * japaneseBracket x ^ (a * α - β) := by
  have hv_low := (hv.2.2.1 t ht x).1
  have hlow_pow : A₀ ^ a * japaneseBracket x ^ (-a * α) ≤ v (t, x) ^ a := by
    calc A₀ ^ a * japaneseBracket x ^ (-a * α)
        = (A₀ * japaneseBracket x ^ (-α)) ^ a := by
          rw [Real.mul_rpow hA₀.le (japaneseBracket_rpow_nonneg x (-α)),
            ← Real.rpow_mul (japaneseBracket_pos x).le]
          congr 2; ring
      _ ≤ v (t, x) ^ a :=
          Real.rpow_le_rpow (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg x (-α))) hv_low ha
  have hpow_pos : 0 < A₀ ^ a * japaneseBracket x ^ (-a * α) :=
    mul_pos (Real.rpow_pos_of_pos hA₀ a) (japaneseBracket_rpow_pos x (-a * α))
  have h1 : A₀ ^ a * japaneseBracket x ^ (-a * α) * |spaceDeriv v (t, x)| ≤
      v (t, x) ^ a * |spaceDeriv v (t, x)| :=
    mul_le_mul_of_nonneg_right hlow_pow (abs_nonneg _)
  have h2 := h1.trans (hv.2.2.2.1 t ht x)
  have hdiv := (le_div_iff₀' hpow_pos).mpr h2
  refine hdiv.trans_eq ?_
  have hA0a : A₀ ^ a ≠ 0 := (Real.rpow_pos_of_pos hA₀ a).ne'
  have hjb_ne : japaneseBracket x ≠ 0 := (japaneseBracket_pos x).ne'
  rw [show a * α - β = -β - (-a * α) by ring, Real.rpow_sub (japaneseBracket_pos x)]
  field_simp

/-- Weighted Lipschitz bound for `v₁ ^ a - v₂ ^ a` across all `a ≥ 0` via `gammaExp a α`. -/
theorem InSetX.rpow_sub_le {T a α β A₀ A₁ A₂ A₃ : ℝ} {u₀ : ℝ → ℝ} {v₁ v₂ : ℝ × ℝ → ℝ}
    (hv₁ : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₁) (hv₂ : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₂)
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |v₁ (t, x) ^ a - v₂ (t, x) ^ a| ≤
      a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * japaneseBracket x ^ gammaExp a α *
        |v₁ (t, x) - v₂ (t, x)| := by
  set m : ℝ := A₀ * japaneseBracket x ^ (-α)
  set M : ℝ := max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * japaneseBracket x ^ gammaExp a α
  have hm_pos : 0 < m := mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))
  have hd : ∀ θ ∈ Set.Icc m A₁,
      HasDerivWithinAt (fun z : ℝ ↦ z ^ a) (a * θ ^ (a - 1)) (Set.Icc m A₁) θ := fun θ hθ ↦
    (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos hθ.1).ne')).hasDerivWithinAt
  have hbd : ∀ θ ∈ Set.Icc m A₁, ‖a * θ ^ (a - 1)‖ ≤ a * M := fun θ hθ ↦ by
    have hθ_pos : 0 < θ := lt_of_lt_of_le hm_pos hθ.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha,
      abs_of_pos (Real.rpow_pos_of_pos hθ_pos (a - 1))]
    refine mul_le_mul_of_nonneg_left ?_ ha
    rcases le_or_gt 1 a with ha1 | ha1
    · have h1 : θ ^ (a - 1) ≤ A₁ ^ (a - 1) :=
        Real.rpow_le_rpow hθ_pos.le hθ.2 (sub_nonneg.mpr ha1)
      have h2 : A₁ ^ (a - 1) ≤ max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) := le_max_right _ _
      have h3 : max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * 1 ≤ M := by
        dsimp [M]; rw [gammaExp_of_one_le ha1, Real.rpow_zero]
      linarith
    · have h1 : θ ^ (a - 1) ≤ m ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hθ.1 (sub_nonpos.mpr ha1.le)
      have h2 : m ^ (a - 1) = A₀ ^ (a - 1) * japaneseBracket x ^ gammaExp a α := by
        dsimp [m]
        rw [Real.mul_rpow hA₀.le (japaneseBracket_rpow_nonneg x (-α)),
          ← Real.rpow_mul (japaneseBracket_pos x).le, gammaExp_of_lt_one ha1]
        congr 2; ring
      have h3 : A₀ ^ (a - 1) ≤ max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) := le_max_left _ _
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3
        (japaneseBracket_rpow_nonneg x (gammaExp a α))))
  have hmv := (convex_Icc m A₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (hv₂.2.2.1 t ht x) (hv₁.2.2.1 t ht x)
  simpa only [Real.norm_eq_abs, M, mul_assoc] using hmv

end FunctionSets

/-! ### 2. Linearized Transport Operator `Φ` and Characteristic Differentiation -/

section LinearOperator

/-- First linearized right-hand side `N₁(v, R̄, S̄) + L(v, R̄, S̄)` in `\eqref{lfs}`. -/
noncomputable def rhsN1L (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  nonlinN1 a (v p) (Rbar p) (Sbar p) + linTermL F a (v p) (Rbar p) (Sbar p)

/-- Definitional unfolding of `rhsN1L`. -/
theorem rhsN1L_def (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rhsN1L a F v Rbar Sbar p =
      nonlinN1 a (v p) (Rbar p) (Sbar p) + linTermL F a (v p) (Rbar p) (Sbar p) := by
  rw [rhsN1L]

/-- Second linearized right-hand side `N₂(v, R̄, S̄) + L(v, R̄, S̄)` in `\eqref{lfs}`. -/
noncomputable def rhsN2L (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  nonlinN2 a (v p) (Rbar p) (Sbar p) + linTermL F a (v p) (Rbar p) (Sbar p)

/-- Definitional unfolding of `rhsN2L`. -/
theorem rhsN2L_def (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rhsN2L a F v Rbar Sbar p =
      nonlinN2 a (v p) (Rbar p) (Sbar p) + linTermL F a (v p) (Rbar p) (Sbar p) := by
  rw [rhsN2L]

/-- First Riemann component `R` of `Φ(v, R̄, S̄)` defined by `\eqref{lfs2}`. -/
noncomputable def phiR (T a : ℝ) (F R₀ : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  R₀ (charMinus T a v 0 p.1 p.2) +
    ∫ s in (0 : ℝ)..p.1, rhsN1L a F v Rbar Sbar (s, charMinus T a v s p.1 p.2)

/-- Definitional unfolding of `phiR`. -/
theorem phiR_def (T a : ℝ) (F R₀ : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phiR T a F R₀ v Rbar Sbar p =
      R₀ (charMinus T a v 0 p.1 p.2) +
        ∫ s in (0 : ℝ)..p.1, rhsN1L a F v Rbar Sbar (s, charMinus T a v s p.1 p.2) := by
  rw [phiR]

/-- Second Riemann component `S` of `Φ(v, R̄, S̄)` defined by `\eqref{lfs2}`. -/
noncomputable def phiS (T a : ℝ) (F S₀ : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  S₀ (charPlus T a v 0 p.1 p.2) +
    ∫ s in (0 : ℝ)..p.1, rhsN2L a F v Rbar Sbar (s, charPlus T a v s p.1 p.2)

/-- Definitional unfolding of `phiS`. -/
theorem phiS_def (T a : ℝ) (F S₀ : ℝ → ℝ) (v Rbar Sbar : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phiS T a F S₀ v Rbar Sbar p =
      S₀ (charPlus T a v 0 p.1 p.2) +
        ∫ s in (0 : ℝ)..p.1, rhsN2L a F v Rbar Sbar (s, charPlus T a v s p.1 p.2) := by
  rw [phiS]

/-- Wave component `u` of `Φ(v, R̄, S̄)` defined by `\eqref{def-u0}`. -/
noncomputable def phiU (u₀ : ℝ → ℝ) (R S : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u₀ p.2 + ∫ s in (0 : ℝ)..p.1, (R (s, p.2) + S (s, p.2)) / 2

/-- Definitional unfolding of `phiU`. -/
theorem phiU_def (u₀ : ℝ → ℝ) (R S : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phiU u₀ R S p = u₀ p.2 + ∫ s in (0 : ℝ)..p.1, (R (s, p.2) + S (s, p.2)) / 2 := by
  rw [phiU]

/-- **Method of characteristics regularity & PDE lemma**: if `g₀` is `C¹(ℝ)`, `H` is `C¹` on
`[0, T] × ℝ`, and `v` satisfies `\eqref{u-pro}`–`\eqref{u-pro2}`, then the characteristic integral
`w(t, x) = g₀(x_±(0; t, x)) + ∫_0^t H(s, x_±(s; t, x)) ds` is `C¹` on `[0, T] × ℝ`, satisfies
`w(0, x) = g₀(x)`, has spatial derivative given by the differentiated characteristic integral
(`\eqref{V-eql}`/`\eqref{W-eql}`), and solves `∂_t w + sign * v^a ∂_x w = H`. -/
theorem transport_integral_contDiffOn {T a sign α A₀ A₁ A₂ : ℝ} {v : ℝ × ℝ → ℝ}
    {g₀ : ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hg₀ : ContDiff ℝ 1 g₀) (hH : ContDiffOn ℝ 1 H (Set.Icc 0 T ×ˢ Set.univ)) :
    let w : ℝ × ℝ → ℝ := fun p ↦
      g₀ (charCurve T a sign v 0 p.1 p.2) +
        ∫ s in (0 : ℝ)..p.1, H (s, charCurve T a sign v s p.1 p.2)
    ContDiffOn ℝ 1 w (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ x : ℝ, w (0, x) = g₀ x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, spaceDeriv w (t, x) =
      deriv g₀ (charCurve T a sign v 0 t x) * deriv (fun y ↦ charCurve T a sign v 0 t y) x +
        ∫ s in (0 : ℝ)..t, spaceDeriv H (s, charCurve T a sign v s t x) *
          deriv (fun y ↦ charCurve T a sign v s t y) x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      timeDeriv T w (t, x) + sign * v (t, x) ^ a * spaceDeriv w (t, x) = H (t, x)) := by
  intro w
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hchar_cont := continuousOn_charCurve ha hA₀ hA₂ hv_cd hv_bnd hv_grad (sign := sign)
  have hdchar_cont :=
    continuousOn_deriv_charCurve_space hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad (sign := sign)
  have hH_cont := hH.continuousOn
  have hHx_cont : ContinuousOn (spaceDeriv H) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hH hT (m := 0)).continuousOn
  have hdg₀_cont : Continuous (deriv g₀) := hg₀.continuous_deriv le_rfl
  let Wx : ℝ × ℝ → ℝ := fun p ↦
    deriv g₀ (charCurve T a sign v 0 p.1 p.2) * deriv (fun y ↦ charCurve T a sign v 0 p.1 y) p.2 +
      ∫ s in (0 : ℝ)..p.1, spaceDeriv H (s, charCurve T a sign v s p.1 p.2) *
        deriv (fun y ↦ charCurve T a sign v s p.1 y) p.2
  let Wt : ℝ × ℝ → ℝ := fun p ↦ -sign * v p ^ a * Wx p + H p
  have hWx_sp : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, HasDerivAt (fun y ↦ w (t, y)) (Wx (t, x)) x := by
    intro t ht x
    have hcd0 :=
      contDiff_charCurve_space hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad h0_mem ht (sign := sign)
    have hterm0 : HasDerivAt (fun y ↦ g₀ (charCurve T a sign v 0 t y))
        (deriv g₀ (charCurve T a sign v 0 t x) * deriv (fun y ↦ charCurve T a sign v 0 t y) x) x :=
      (hg₀.differentiable one_ne_zero _).hasDerivAt.comp x
        (hcd0.differentiable one_ne_zero x).hasDerivAt
    let G : ℝ → ℝ → ℝ := fun s y ↦ H (s, charCurve T a sign v s t y)
    let Gy : ℝ → ℝ → ℝ := fun s y ↦
      spaceDeriv H (s, charCurve T a sign v s t y) * deriv (fun z ↦ charCurve T a sign v s t z) y
    have hchar_slice : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a sign v p.1 t p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hchar_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
    have hdchar_slice : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv (fun z ↦ charCurve T a sign v p.1 t z) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hdchar_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
    have hG_c : ContinuousOn (uncurry G) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      hH_cont.comp (continuousOn_fst.prodMk (hchar_slice.mono (prod_mono_right (subset_univ _))))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hGy_c : ContinuousOn (uncurry Gy) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      (hHx_cont.comp (continuousOn_fst.prodMk
        (hchar_slice.mono (prod_mono_right (subset_univ _)))) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul
        (hdchar_slice.mono (prod_mono_right (subset_univ _)))
    have hderiv_y : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (x - 1) (x + 1),
        HasDerivAt (fun z ↦ G s z) (Gy s y) y := fun s hs y _ ↦
      (ContDiffOn.hasDerivAt_spaceDeriv hH hs (x := charCurve T a sign v s t y)).comp y
        ((contDiff_charCurve_space hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad
          hs ht).differentiable one_ne_zero y).hasDerivAt
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (A := 0) (B := T) (δ := 1) (t₀ := x) (r := fun _ ↦ 0) (s := fun _ ↦ t) (r' := 0) (s' := 0)
      one_pos hG_c hGy_c hderiv_y (Eventually.of_forall fun _ ↦ h0_mem)
      (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x 0) (hasDerivAt_const x t)
    exact (hterm0.add hleib).congr_deriv (by dsimp [Wx, Gy]; ring)
  have hWx_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, spaceDeriv w (t, x) = Wx (t, x) := by
    intro t ht x; rw [spaceDeriv_def]; exact (hWx_sp t ht x).deriv
  have hWx_cont : ContinuousOn Wx (Set.Icc 0 T ×ˢ Set.univ) := by
    have h0_char : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a sign v 0 p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hchar_cont.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun p hp ↦ ⟨h0_mem, hp.1, mem_univ _⟩
    have h0_dchar : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a sign v 0 p.1 y) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hdchar_cont.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun p hp ↦ ⟨h0_mem, hp.1, mem_univ _⟩
    have hterm0_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv g₀ (charCurve T a sign v 0 p.1 p.2) *
          deriv (fun y ↦ charCurve T a sign v 0 p.1 y) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      (hdg₀_cont.comp_continuousOn h0_char).mul h0_dchar
    have hint_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, spaceDeriv H (s, charCurve T a sign v s p.1 p.2) *
          deriv (fun y ↦ charCurve T a sign v s p.1 y) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
      let J : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (x₀ - 1) (x₀ + 1)
      let g : ℝ → ℝ × ℝ → ℝ := fun s q ↦
        spaceDeriv H (s, charCurve T a sign v s q.1 q.2) *
          deriv (fun y ↦ charCurve T a sign v s q.1 y) q.2
      have hg_all : ContinuousOn (uncurry g) (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) :=
        (hHx_cont.comp (continuousOn_fst.prodMk hchar_cont) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul
          hdchar_cont
      have hg_K : ContinuousOn (uncurry g) (Set.Icc 0 T ×ˢ J) :=
        hg_all.mono (prod_mono_right (prod_mono_right (subset_univ _)))
      have hK_comp : IsCompact (Set.Icc 0 T ×ˢ J) :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hmem0 : (0, (t₀, x₀)) ∈ Set.Icc 0 T ×ˢ J :=
        ⟨h0_mem, ht₀, ⟨by linarith, by linarith⟩⟩
      obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn ⟨(0, (t₀, x₀)), hmem0⟩
        (continuous_norm.comp_continuousOn hg_K)
      set M : ℝ := ‖uncurry g p_max‖
      have hg_le : ∀ s ∈ Set.Icc 0 T, ∀ q ∈ J, |g s q| ≤ M :=
        fun s hs q hq ↦ isMaxOn_iff.mp hp_max (s, q) ⟨hs, hq⟩
      have hM_nn : 0 ≤ M := norm_nonneg _
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hg_unif⟩ := Metric.uniformContinuousOn_iff.mp
        (hK_comp.uniformContinuousOn_of_continuous hg_K)
        (ε / (2 * (T + 1))) (div_pos hε (by positivity))
      set δ := min 1 (min δ₁ (ε / (2 * (M + 1))))
      refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), ?_⟩
      rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
      rcases hdist with ⟨hdt, hdx⟩
      have hq_mem : (t, x) ∈ J := by
        have h1 : |x - x₀| < 1 := hdx.trans_le (min_le_left _ _)
        rw [abs_lt] at h1; exact ⟨ht, by linarith [h1.1], by linarith [h1.2]⟩
      have hi (q : ℝ × ℝ) (hq : q ∈ J) (a' b' : ℝ)
          (ha' : a' ∈ Set.Icc 0 T) (hb' : b' ∈ Set.Icc 0 T) :
          IntervalIntegrable (fun s ↦ g s q) volume a' b' :=
        ((hg_K.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
          ⟨hs, hq⟩).mono (Set.uIcc_subset_Icc ha' hb')).intervalIntegrable
      have hsplit : (∫ s in (0 : ℝ)..t, g s (t, x)) - (∫ s in (0 : ℝ)..t₀, g s (t₀, x₀)) =
          (∫ s in (0 : ℝ)..t, (g s (t, x) - g s (t₀, x₀))) + (∫ s in t₀..t, g s (t₀, x₀)) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hi (t₀, x₀) hmem0.2 0 t₀ h0_mem ht₀) (hi (t₀, x₀) hmem0.2 t₀ t ht₀ ht)
        have hsub := intervalIntegral.integral_sub
          (hi (t, x) hq_mem 0 t h0_mem ht) (hi (t₀, x₀) hmem0.2 0 t h0_mem ht)
        linarith
      have hb1 : |∫ s in (0 : ℝ)..t, (g s (t, x) - g s (t₀, x₀))| < ε / 2 := by
        have hpt : ∀ s ∈ Set.uIoc 0 t, ‖g s (t, x) - g s (t₀, x₀)‖ ≤ ε / (2 * (T + 1)) :=
          fun s hs ↦ by
          have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
          have hdp : dist (s, (t, x)) (s, (t₀, x₀)) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, Real.dist_eq,
              Real.dist_eq]
            exact max_lt (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
              (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hg_unif (s, (t, x)) ⟨hs_mem, hq_mem⟩ (s, (t₀, x₀)) ⟨hs_mem, hmem0.2⟩ hdp).le
        have hterm1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hterm1
        have hT1 : (0 : ℝ) < T + 1 := by linarith
        calc |∫ s in (0 : ℝ)..t, (g s (t, x) - g s (t₀, x₀))| ≤ (ε / (2 * (T + 1))) * t := hterm1
          _ ≤ (ε / (2 * (T + 1))) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ < (ε / (2 * (T + 1))) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [hT1.ne']
      have hb2 : |∫ s in t₀..t, g s (t₀, x₀)| < ε / 2 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
          (f := fun s ↦ g s (t₀, x₀)) fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact hg_le s (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)) (t₀, x₀) hmem0.2
        rw [Real.norm_eq_abs] at hle
        have hM1 : 0 < M + 1 := by positivity
        calc |∫ s in t₀..t, g s (t₀, x₀)| ≤ M * |t - t₀| := hle
          _ ≤ (M + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
          _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left
              (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM1
          _ = ε / 2 := by field_simp [hM1.ne']
      rw [Real.dist_eq, hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact hterm0_c.add hint_c
  have hWt_td : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ w (τ, x)) (Wt (t, x)) (Set.Icc 0 T) t := by
    intro t ht x
    have hd0 := hasDerivWithinAt_charCurve_initTime hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad h0_mem ht x
      (sign := sign)
    have hterm0 : HasDerivWithinAt (fun τ ↦ g₀ (charCurve T a sign v 0 τ x))
        (deriv g₀ (charCurve T a sign v 0 t x) *
          (-sign * v (t, x) ^ a * deriv (fun y ↦ charCurve T a sign v 0 t y) x))
        (Set.Icc 0 T) t :=
      (hg₀.differentiable one_ne_zero _).hasDerivAt.comp_hasDerivWithinAt t hd0
    let F : ℝ → ℝ → ℝ := fun s τ ↦ H (s, charCurve T a sign v s τ x)
    let Ft : ℝ → ℝ → ℝ := fun s τ ↦
      spaceDeriv H (s, charCurve T a sign v s τ x) *
        (-sign * v (τ, x) ^ a * deriv (fun y ↦ charCurve T a sign v s τ y) x)
    have hv_slice_cont : ContinuousOn (fun τ : ℝ ↦ v (τ, x)) (Set.Icc 0 T) :=
      hv_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hchar_tx : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a sign v p.1 p.2 x)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hchar_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        fun p hp ↦ ⟨hp.1, hp.2, mem_univ _⟩
    have hdchar_tx : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a sign v p.1 p.2 y) x)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hdchar_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        fun p hp ↦ ⟨hp.1, hp.2, mem_univ _⟩
    have hF_c : ContinuousOn (uncurry F) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hH_cont.comp (continuousOn_fst.prodMk hchar_tx) fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hFt_c : ContinuousOn (uncurry Ft) (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
      have hpow_c : ContinuousOn (fun p : ℝ × ℝ ↦ -sign * v (p.2, x) ^ a)
          (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
        continuousOn_const.mul
          ((hv_slice_cont.comp (continuousOn_snd (s := Set.Icc 0 T ×ˢ Set.Icc 0 T))
            (fun p hp ↦ hp.2)).rpow_const
            fun p hp ↦ Or.inl (lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α)))
              (hv_bnd p.2 hp.2 x).1).ne')
      exact (hHx_cont.comp (continuousOn_fst.prodMk hchar_tx) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul
        (hpow_c.mul hdchar_tx)
    have hderiv_τ : ∀ s ∈ Set.Icc 0 T, ∀ τ ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ F s r) (Ft s τ) (Set.Icc 0 T) τ := by
      intro s hs τ hτ
      have hd1 := ContDiffOn.hasDerivAt_spaceDeriv hH hs (x := charCurve T a sign v s τ x)
      have hd2 := hasDerivWithinAt_charCurve_initTime hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad hs hτ x
        (sign := sign)
      exact hd1.comp_hasDerivWithinAt τ hd2
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      hF_c hFt_c hderiv_τ h0_mem ht eventually_mem_nhdsWithin
      (hasDerivWithinAt_id t (Set.Icc 0 T))
    have hsum := hterm0.add hleib
    refine hsum.congr_deriv ?_
    have hinit : F t t * 1 = H (t, x) := by simp [F, charCurve_init ht]
    have hpull : (∫ s in (0 : ℝ)..t, Ft s t) =
        (-sign * v (t, x) ^ a) * ∫ s in (0 : ℝ)..t,
          spaceDeriv H (s, charCurve T a sign v s t x) *
            deriv (fun y ↦ charCurve T a sign v s t y) x := by
      have hfn : (fun s ↦ Ft s t) = fun s ↦
          (-sign * v (t, x) ^ a) * (spaceDeriv H (s, charCurve T a sign v s t x) *
            deriv (fun y ↦ charCurve T a sign v s t y) x) :=
        funext fun s ↦ by dsimp [Ft]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hinit, hpull]; dsimp [Wt, Wx]; ring
  have hWt_cont : ContinuousOn Wt (Set.Icc 0 T ×ˢ Set.univ) := by
    have hpow_c : ContinuousOn (fun p : ℝ × ℝ ↦ -sign * v p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      continuousOn_const.mul (hv_cd.continuousOn.rpow_const fun p hp ↦
        Or.inl (lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α)))
          (hv_bnd p.1 hp.1 p.2).1).ne')
    exact (hpow_c.mul hWx_cont).add hH_cont
  have hw_cd : ContDiffOn ℝ 1 w (Set.Icc 0 T ×ˢ Set.univ) :=
    contDiffOn_one_of_partials hT hWt_cont hWx_cont hWt_td hWx_sp
  refine ⟨hw_cd, fun x ↦ ?_, hWx_eq, fun t ht x ↦ ?_⟩
  · simp [w, charCurve_init h0_mem]
  · have htd_eq : timeDeriv T w (t, x) = Wt (t, x) := by
      rw [timeDeriv_def]; exact (hWt_td t ht x).derivWithin ((uniqueDiffOn_Icc hT) t ht)
    rw [htd_eq, hWx_eq t ht x]; dsimp [Wt]; ring

/-- `C¹` regularity of `rhsN1L` and `rhsN2L` on `[0, T] × ℝ`. -/
theorem rhsNL_contDiffOn {T a α A₀ A₁ : ℝ} {F : ℝ → ℝ} {v Rbar Sbar : ℝ × ℝ → ℝ}
    (hA₀ : 0 < A₀) (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hRbar_cd : ContDiffOn ℝ 1 Rbar (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar_cd : ContDiffOn ℝ 1 Sbar (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0)) :
    ContDiffOn ℝ 1 (rhsN1L a F v Rbar Sbar) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContDiffOn ℝ 1 (rhsN2L a F v Rbar Sbar) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hv_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < v p := fun p hp ↦
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α))) (hv_bnd p.1 hp.1 p.2).1
  have hva : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
    hv_cd.rpow_const_of_ne fun p hp ↦ (hv_pos p hp).ne'
  have hFv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ F (v p)) (Set.Icc 0 T ×ˢ Set.univ) :=
    hF_cd.comp hv_cd fun p hp ↦ hv_pos p hp
  have hL : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ linTermL F a (v p) (Rbar p) (Sbar p))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    ((hFv.mul (hRbar_cd.sub hSbar_cd)).div ((contDiffOn_const (c := (2 : ℝ))).mul hva)
      (fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos p hp) a).ne')).congr
      fun p _ ↦ by rw [linTermL_def]; rfl
  have hN1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ nonlinN1 a (v p) (Rbar p) (Sbar p))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (((contDiffOn_const (c := a)).div ((contDiffOn_const (c := (2 : ℝ))).mul hv_cd)
      (fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne')).mul
      ((hRbar_cd.pow 2).sub (hRbar_cd.mul hSbar_cd))).congr
      fun p _ ↦ by rw [nonlinN1_def]; rfl
  have hN2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ nonlinN2 a (v p) (Rbar p) (Sbar p))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (((contDiffOn_const (c := a)).div ((contDiffOn_const (c := (2 : ℝ))).mul hv_cd)
      (fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne')).mul
      ((hSbar_cd.pow 2).sub (hRbar_cd.mul hSbar_cd))).congr
      fun p _ ↦ by rw [nonlinN2_def]; rfl
  exact ⟨(hN1.add hL).congr fun p _ ↦ (rhsN1L_def a F v Rbar Sbar p).symm,
    (hN2.add hL).congr fun p _ ↦ (rhsN2L_def a F v Rbar Sbar p).symm⟩

/-- `C¹` regularity and linear transport equations `\eqref{lfs}` for `(phiU, phiR, phiS)`. -/
theorem phi_solves_linear_transport {T a α A₀ A₁ A₂ : ℝ} {F u₀ R₀ S₀ : ℝ → ℝ}
    {v Rbar Sbar : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hRbar_cd : ContDiffOn ℝ 1 Rbar (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar_cd : ContDiffOn ℝ 1 Sbar (Set.Icc 0 T ×ˢ Set.univ))
    (hu₀ : ContDiff ℝ 1 u₀) (hR₀ : ContDiff ℝ 1 R₀) (hS₀ : ContDiff ℝ 1 S₀)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0)) :
    let R := phiR T a F R₀ v Rbar Sbar
    let S := phiS T a F S₀ v Rbar Sbar
    let u := phiU u₀ R S
    ContDiffOn ℝ 1 R (Set.Icc 0 T ×ˢ Set.univ) ∧
    ContDiffOn ℝ 1 S (Set.Icc 0 T ×ˢ Set.univ) ∧
    ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ x, R (0, x) = R₀ x ∧ S (0, x) = S₀ x ∧ u (0, x) = u₀ x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x,
      timeDeriv T R (t, x) - v (t, x) ^ a * spaceDeriv R (t, x) =
        rhsN1L a F v Rbar Sbar (t, x) ∧
      timeDeriv T S (t, x) + v (t, x) ^ a * spaceDeriv S (t, x) =
        rhsN2L a F v Rbar Sbar (t, x) ∧
      timeDeriv T u (t, x) = (R (t, x) + S (t, x)) / 2) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x,
      spaceDeriv R (t, x) =
        deriv R₀ (charMinus T a v 0 t x) * deriv (fun y ↦ charMinus T a v 0 t y) x +
          ∫ s in (0 : ℝ)..t, spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
            deriv (fun y ↦ charMinus T a v s t y) x ∧
      spaceDeriv S (t, x) =
        deriv S₀ (charPlus T a v 0 t x) * deriv (fun y ↦ charPlus T a v 0 t y) x +
          ∫ s in (0 : ℝ)..t, spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
            deriv (fun y ↦ charPlus T a v s t y) x ∧
      spaceDeriv u (t, x) =
        deriv u₀ x + ∫ s in (0 : ℝ)..t, (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2) := by
  intro R S u
  obtain ⟨hH1, hH2⟩ := rhsNL_contDiffOn hA₀ hv_cd hRbar_cd hSbar_cd hv_bnd hF_cd
  have hR_all := transport_integral_contDiffOn (sign := -1) hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad
    hR₀ hH1
  have hS_all := transport_integral_contDiffOn (sign := 1) hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad
    hS₀ hH2
  dsimp only at hR_all hS_all
  have hR_eq : R = fun p ↦
      R₀ (charCurve T a (-1) v 0 p.1 p.2) +
        ∫ s in (0 : ℝ)..p.1, rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s p.1 p.2) :=
    funext fun p ↦ by simp [R, phiR_def, charMinus_def]
  have hS_eq : S = fun p ↦
      S₀ (charCurve T a 1 v 0 p.1 p.2) +
        ∫ s in (0 : ℝ)..p.1, rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s p.1 p.2) :=
    funext fun p ↦ by simp [S, phiS_def, charPlus_def]
  rw [← hR_eq] at hR_all
  rw [← hS_eq] at hS_all
  rcases hR_all with ⟨hR_cd, hR_0, hR_x, hR_t⟩
  rcases hS_all with ⟨hS_cd, hS_0, hS_x, hS_t⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ (R p + S p) / 2
  have hG_cd : ContDiffOn ℝ 1 G (Set.Icc 0 T ×ˢ Set.univ) := (hR_cd.add hS_cd).div_const 2
  have hGx_cont : ContinuousOn (spaceDeriv G) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hG_cd hT (m := 0)).continuousOn
  have hGx_eq : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
      spaceDeriv G p = (spaceDeriv R p + spaceDeriv S p) / 2 := fun p hp ↦ by
    rw [spaceDeriv_def, spaceDeriv_def, spaceDeriv_def]
    have hfn : (fun y ↦ G (p.1, y)) = fun y ↦ (1 / 2 : ℝ) * (R (p.1, y) + S (p.1, y)) :=
      funext fun y ↦ by dsimp [G]; ring
    rw [hfn, deriv_const_mul_field,
      deriv_fun_add ((ContDiffOn.hasDerivAt_spaceDeriv hR_cd hp.1).differentiableAt)
        ((ContDiffOn.hasDerivAt_spaceDeriv hS_cd hp.1).differentiableAt)]; ring
  let Ux : ℝ × ℝ → ℝ := fun p ↦
    deriv u₀ p.2 + ∫ s in (0 : ℝ)..p.1, (spaceDeriv R (s, p.2) + spaceDeriv S (s, p.2)) / 2
  have hUx_sp : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, HasDerivAt (fun y ↦ u (t, y)) (Ux (t, x)) x := by
    intro t ht x
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun s y ↦ G (s, y)) (Ft := fun s y ↦ spaceDeriv G (s, y))
      (A := 0) (B := T) (δ := 1) (t₀ := x) (r := fun _ ↦ 0) (s := fun _ ↦ t) (r' := 0) (s' := 0)
      one_pos
      (hG_cd.continuousOn.mono (prod_mono_right (subset_univ _)))
      (hGx_cont.mono (prod_mono_right (subset_univ _)))
      (fun s hs y _ ↦ ContDiffOn.hasDerivAt_spaceDeriv hG_cd hs (x := y))
      (Eventually.of_forall fun _ ↦ h0_mem) (Eventually.of_forall fun _ ↦ ht)
      (hasDerivAt_const x 0) (hasDerivAt_const x t)
    have hint_eq : (∫ s in (0 : ℝ)..t, spaceDeriv G (s, x)) =
        ∫ s in (0 : ℝ)..t, (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2 :=
      intervalIntegral.integral_congr fun s hs ↦
        hGx_eq (s, x) ⟨Set.uIcc_subset_Icc h0_mem ht hs, mem_univ _⟩
    have hsum := ((hu₀.differentiable one_ne_zero x).hasDerivAt).add hleib
    exact hsum.congr_deriv (by dsimp [Ux]; rw [hint_eq]; ring)
  have hUx_cont : ContinuousOn Ux (Set.Icc 0 T ×ˢ Set.univ) := by
    have hu0'_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv u₀ p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
      (hu₀.continuous_deriv le_rfl).comp_continuousOn continuousOn_snd
    have hint_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, (spaceDeriv R (s, p.2) + spaceDeriv S (s, p.2)) / 2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
      have heq_on : EqOn
          (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1,
            (spaceDeriv R (s, p.2) + spaceDeriv S (s, p.2)) / 2)
          (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, spaceDeriv G (s, p.2))
          (Set.Icc 0 T ×ˢ Set.univ) := fun p hp ↦
        intervalIntegral.integral_congr fun s hs ↦
          (hGx_eq (s, p.2) ⟨Set.uIcc_subset_Icc h0_mem hp.1 hs, mem_univ _⟩).symm
      refine ContinuousOn.congr ?_ heq_on
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
      let J : Set ℝ := Set.Icc (x₀ - 1) (x₀ + 1)
      have hGx_J : ContinuousOn (uncurry fun s y ↦ spaceDeriv G (s, y)) (Set.Icc 0 T ×ˢ J) :=
        hGx_cont.mono (prod_mono_right (subset_univ _))
      have hK_comp : IsCompact (Set.Icc 0 T ×ˢ J) := isCompact_Icc.prod isCompact_Icc
      have hx₀J : x₀ ∈ J := ⟨by linarith, by linarith⟩
      obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn ⟨(0, x₀), h0_mem, hx₀J⟩
        (continuous_norm.comp_continuousOn hGx_J)
      set M : ℝ := ‖uncurry (fun s y ↦ spaceDeriv G (s, y)) p_max‖
      have hle_M : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ J, |spaceDeriv G (s, y)| ≤ M :=
        fun s hs y hy ↦ isMaxOn_iff.mp hp_max (s, y) ⟨hs, hy⟩
      have hM_nn : 0 ≤ M := norm_nonneg _
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp
        (hK_comp.uniformContinuousOn_of_continuous hGx_J)
        (ε / (2 * (T + 1))) (div_pos hε (by positivity))
      set δ := min 1 (min δ₁ (ε / (2 * (M + 1))))
      refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), ?_⟩
      rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
      rcases hdist with ⟨hdt, hdx⟩
      have hxJ : x ∈ J := by
        have h1 : |x - x₀| < 1 := hdx.trans_le (min_le_left _ _)
        rw [abs_lt] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hi (y : ℝ) (hy : y ∈ J) (a' b' : ℝ) (ha' : a' ∈ Set.Icc 0 T) (hb' : b' ∈ Set.Icc 0 T) :
          IntervalIntegrable (fun s ↦ spaceDeriv G (s, y)) volume a' b' :=
        ((hGx_J.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
          ⟨hs, hy⟩).mono (Set.uIcc_subset_Icc ha' hb')).intervalIntegrable
      have hsplit : (∫ s in (0 : ℝ)..t, spaceDeriv G (s, x)) -
          (∫ s in (0 : ℝ)..t₀, spaceDeriv G (s, x₀)) =
          (∫ s in (0 : ℝ)..t, (spaceDeriv G (s, x) - spaceDeriv G (s, x₀))) +
            (∫ s in t₀..t, spaceDeriv G (s, x₀)) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hi x₀ hx₀J 0 t₀ h0_mem ht₀) (hi x₀ hx₀J t₀ t ht₀ ht)
        have hsub := intervalIntegral.integral_sub
          (hi x hxJ 0 t h0_mem ht) (hi x₀ hx₀J 0 t h0_mem ht)
        linarith
      have hb1 : |∫ s in (0 : ℝ)..t, (spaceDeriv G (s, x) - spaceDeriv G (s, x₀))| < ε / 2 := by
        have hpt : ∀ s ∈ Set.uIoc 0 t,
            ‖spaceDeriv G (s, x) - spaceDeriv G (s, x₀)‖ ≤ ε / (2 * (T + 1)) := fun s hs ↦ by
          have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
          have hdp : dist (s, x) (s, x₀) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            exact hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hunif (s, x) ⟨hs_mem, hxJ⟩ (s, x₀) ⟨hs_mem, hx₀J⟩ hdp).le
        have hterm1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hterm1
        have hT1 : (0 : ℝ) < T + 1 := by linarith
        calc |∫ s in (0 : ℝ)..t, (spaceDeriv G (s, x) - spaceDeriv G (s, x₀))|
            ≤ (ε / (2 * (T + 1))) * t := hterm1
          _ ≤ (ε / (2 * (T + 1))) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ < (ε / (2 * (T + 1))) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [hT1.ne']
      have hb2 : |∫ s in t₀..t, spaceDeriv G (s, x₀)| < ε / 2 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
          (f := fun s ↦ spaceDeriv G (s, x₀)) fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact hle_M s (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)) x₀ hx₀J
        rw [Real.norm_eq_abs] at hle
        have hM1 : 0 < M + 1 := by positivity
        calc |∫ s in t₀..t, spaceDeriv G (s, x₀)| ≤ M * |t - t₀| := hle
          _ ≤ (M + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
          _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left
              (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM1
          _ = ε / 2 := by field_simp [hM1.ne']
      rw [Real.dist_eq, hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact hu0'_c.add hint_c
  have hUt_td : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ u (τ, x)) (G (t, x)) (Set.Icc 0 T) t := by
    intro t ht x
    let g_proj : ℝ → ℝ := fun s ↦ G (projIcc 0 T hT.le s, x)
    have hg_proj_cont : Continuous g_proj :=
      hG_cd.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_projIcc).prodMk continuous_const)
        fun s ↦ ⟨(projIcc 0 T hT.le s).2, mem_univ _⟩
    have hprim := (hg_proj_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (u₀ x)
    dsimp [g_proj] at hprim
    rw [projIcc_of_mem hT.le ht] at hprim
    have hev : (fun τ ↦ u (τ, x)) =ᶠ[𝓝[Set.Icc 0 T] t]
        fun τ ↦ u₀ x + ∫ s in (0 : ℝ)..τ, G (projIcc 0 T hT.le s, x) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
        dsimp [u, G]; rw [phiU_def]
        refine congrArg (u₀ x + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [projIcc_of_mem hT.le (Set.uIcc_subset_Icc h0_mem hτ hs)]
    exact hprim.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      dsimp [u, G]; rw [phiU_def]
      refine congrArg (u₀ x + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [projIcc_of_mem hT.le (Set.uIcc_subset_Icc h0_mem ht hs)])
  have hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) :=
    contDiffOn_one_of_partials hT hG_cd.continuousOn hUx_cont hUt_td hUx_sp
  refine ⟨hR_cd, hS_cd, hu_cd, fun x ↦ ⟨?_, ?_, ?_⟩, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · simpa [R, phiR_def, charMinus_def] using hR_0 x
  · simpa [S, phiS_def, charPlus_def] using hS_0 x
  · simp [u, phiU_def]
  · have hRt := hR_t t ht x
    have hSt := hS_t t ht x
    have hut_eq : timeDeriv T u (t, x) = G (t, x) := by
      rw [timeDeriv_def]; exact (hUt_td t ht x).derivWithin ((uniqueDiffOn_Icc hT) t ht)
    exact ⟨by linarith, by linarith, hut_eq⟩
  · have hux_eq : spaceDeriv u (t, x) = Ux (t, x) := by
      rw [spaceDeriv_def]; exact (hUx_sp t ht x).deriv
    exact ⟨by simpa [charMinus_def] using hR_x t ht x,
      by simpa [charPlus_def] using hS_x t ht x, hux_eq⟩

/-- **Integration-by-parts identity (`\eqref{rs-hen}`)** on `[0, T]`: for `C¹` functions `v, R, S`
with `0 < v`,
`∫_0^t (R_t - S_t) / (2 v^a) ds = (R(t, x) - S(t, x)) / (2 v(t, x)^a) -`
`(R(0, x) - S(0, x)) / (2 v(0, x)^a) + ∫_0^t a (R - S) v_t / (2 v^(a + 1)) ds`. -/
theorem integral_riemann_diff_div_rpow {T a : ℝ} {v R S : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hR_cd : ContDiffOn ℝ 1 R (Set.Icc 0 T ×ˢ Set.univ))
    (hS_cd : ContDiffOn ℝ 1 S (Set.Icc 0 T ×ˢ Set.univ))
    (hv_pos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < v (t, x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    (∫ s in (0 : ℝ)..t, (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a)) =
      (R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) -
        (R (0, x) - S (0, x)) / (2 * v (0, x) ^ a) +
        ∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  let g : ℝ → ℝ := fun s ↦ (R (s, x) - S (s, x)) / (2 * v (s, x) ^ a)
  let g₁ : ℝ → ℝ := fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a)
  let g₂ : ℝ → ℝ := fun s ↦
    a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))
  have hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (g₁ s - g₂ s) (Set.Icc 0 T) s := by
    intro s hs
    have hdR := ContDiffOn.hasDerivWithinAt_timeDeriv hR_cd hT (x := x) hs
    have hdS := ContDiffOn.hasDerivWithinAt_timeDeriv hS_cd hT (x := x) hs
    have hdv := ContDiffOn.hasDerivWithinAt_timeDeriv hv_cd hT (x := x) hs
    have hv_s : 0 < v (s, x) := hv_pos s hs x
    have hpow1 := (Real.hasDerivAt_rpow_const (p := a) (x := v (s, x))
      (Or.inl hv_s.ne')).comp_hasDerivWithinAt s hdv
    have hpow := hpow1.const_mul 2
    have hq := (hdR.sub hdS).div hpow (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hv_s a).ne')
    refine hq.congr_deriv ?_
    dsimp [g₁, g₂]
    have hsub1 : v (s, x) ^ (a - 1) = v (s, x) ^ a / v (s, x) := by
      rw [Real.rpow_sub hv_s, Real.rpow_one]
    have hadd1 : v (s, x) ^ (a + 1) = v (s, x) ^ a * v (s, x) := by
      rw [Real.rpow_add hv_s, Real.rpow_one]
    rw [hsub1, hadd1]
    field_simp
  have hRt_c : ContinuousOn (timeDeriv T R) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.timeDeriv_contDiffOn hR_cd hT (m := 0)).continuousOn
  have hSt_c : ContinuousOn (timeDeriv T S) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.timeDeriv_contDiffOn hS_cd hT (m := 0)).continuousOn
  have hvt_c : ContinuousOn (timeDeriv T v) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.timeDeriv_contDiffOn hv_cd hT (m := 0)).continuousOn
  have hslice {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T ×ˢ Set.univ)) :
      ContinuousOn (fun s ↦ f (s, x)) (Set.Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hg_c : ContinuousOn g (Set.Icc 0 T) :=
    ((hslice hR_cd.continuousOn).sub (hslice hS_cd.continuousOn)).div
      (continuousOn_const.mul ((hslice hv_cd.continuousOn).rpow_const
        fun s hs ↦ Or.inl (hv_pos s hs x).ne'))
      fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos s hs x) a).ne'
  have hg₁_c : ContinuousOn g₁ (Set.Icc 0 T) :=
    ((hslice hRt_c).sub (hslice hSt_c)).div
      (continuousOn_const.mul ((hslice hv_cd.continuousOn).rpow_const
        fun s hs ↦ Or.inl (hv_pos s hs x).ne'))
      fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos s hs x) a).ne'
  have hg₂_c : ContinuousOn g₂ (Set.Icc 0 T) :=
    (((continuousOn_const.mul ((hslice hR_cd.continuousOn).sub (hslice hS_cd.continuousOn))).mul
      (hslice hvt_c)).div
      (continuousOn_const.mul ((hslice hv_cd.continuousOn).rpow_const
        fun s hs ↦ Or.inl (hv_pos s hs x).ne'))
      fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos s hs x) (a + 1)).ne')
  have hsub_uIcc := Set.uIcc_subset_Icc h0_mem ht
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hg_c.mono hsub_Icc)
    (fun s hs ↦ by
      have hs_ioo : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      exact (hderiv s (Ioo_subset_Icc_self hs_ioo)).hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2))
    ((hg₁_c.sub hg₂_c).mono hsub_uIcc).intervalIntegrable
  have hsplit : (∫ y in (0 : ℝ)..t, (g₁ - g₂) y) =
      (∫ y in (0 : ℝ)..t, g₁ y) - ∫ y in (0 : ℝ)..t, g₂ y :=
    intervalIntegral.integral_sub
      (hg₁_c.mono hsub_uIcc).intervalIntegrable (hg₂_c.mono hsub_uIcc).intervalIntegrable
  dsimp [g, g₁, g₂] at hftc hsplit
  linarith

end LinearOperator

end Papers.arxiv_2203_08100
