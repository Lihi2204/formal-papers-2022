module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2204_08028.SymmetryAnalysis

import PaperLib.Analysis.FractionalCalculus.ErdelyiKober.Similarity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Finite Symmetry Invariance, Counterexamples, and Classification for `arXiv:2204.08028`

Formalizes the finite symmetry group transformations, non-trivial homogeneous solutions,
counterexamples, and full infinitesimal classification ("spanned by" necessity + sufficiency) for
Bakhshandeh-Chamazkoti and Alipour (`arXiv:2204.08028`, Section 2, Theorem 1, Eqs.
`(eq:vectorfield2)` and `(eq:coeff)`) under standard Lean axioms:

1. **Finite symmetry transformations**: dependent-variable scaling
   `isHomogFracHeatSolution_exp_mul` ($\mathbf{X}_4 = u \partial_u$), homogeneous and inhomogeneous
   superposition `isHomogFracHeatSolution_add_mul` and `isFracHeatSolution_add_mul`
   ($\mathbf{X}_6 = g \partial_u$), equidimensional and anisotropic scaling
   (`isHomogFracHeatSolution_dilation_of_eq`, `isHomogFracHeatSolution_anisotropic_dilation`),
   whole-line Weyl translation invariance `isHomogWeylFracHeatSolution_comp_sub`, and anchor-$0$
   non-invariance `not_translation_invariant_rlPartialT`.
2. **Inhomogeneous scaling counterexamples**: `not_isFracHeatSolution_exp_mul_of_ne_zero` (and
   explicit witnesses at $(\alpha, \beta) = (1/2, 1/2)$ and $(1, 2)$) showing $\mathbf{X}_4$ fails
   whenever $f(p) \neq 0$.
3. **Non-trivial homogeneous solutions and $\alpha \neq \beta$ counterexamples**: constructs
   explicit non-trivial homogeneous solutions `nontrivHomogSolX` and `nontrivHomogSolY` across the
   paper's exact standing regime $0 < \alpha \le 1$, $0 < \beta < 1$, and proves
   `not_isHomogFracHeatSolution_dilation_of_ne` and
   `not_satisfiesDeterminingEqsRL_symGen5_of_ne` whenever $\alpha \neq \beta$ (plus a concrete
   witness at $(\alpha, \beta) = (1/2, 1/3)$).
4. **Complete classification ("spanned by") of `SatisfiesDeterminingEqsRL`**: proves
   `satisfiesDeterminingEqsRL_iff_exists_symInfinitesimal`, showing that every coordinate-slice
   $C^2$ solution of `SatisfiesDeterminingEqsRL α β V posOctant` for $0 < \alpha \le 1$,
   $0 < \beta < 1$ equals `symInfinitesimal β α 0 0 0 c₄ c₅ g` with
   `IsHomogFracHeatSolution α β g posOctant`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_08028

/-! ### Finite Symmetry Group Transformations and Inhomogeneous Superposition -/

/-- **Theorem 1(a) ($\mathbf{X}_4 = u \partial_u$ dependent-variable scaling symmetry)**:
if $u$ solves the homogeneous fractional heat equation on $\Omega$, then $e^\varepsilon u$ also
solves it on $\Omega$ for every $\varepsilon \in \mathbb{R}$. -/
theorem isHomogFracHeatSolution_exp_mul {α β : ℝ} (ε : ℝ) {u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hu : IsHomogFracHeatSolution α β u Ω) :
    IsHomogFracHeatSolution α β (fun p ↦ Real.exp ε * u p) Ω := by
  rw [isHomogFracHeatSolution_iff] at hu ⊢
  intro p hp
  have hsmul : (fun q ↦ Real.exp ε * u q) = Real.exp ε • u := rfl
  rw [hsmul, rlPartialT_const_smul, rlPartialX_const_smul, rlPartialY_const_smul, hu p hp]
  ring

private lemma rlPartial_add_mul {α β : ℝ} (ε : ℝ) {u g : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hα : 0 < α) (hβ : 0 < β) (hΩ : Ω ⊆ posOctant)
    (hut : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ u (s, p.2.1, p.2.2)))
    (hux : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, s, p.2.2)))
    (huy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, p.2.1, s)))
    (hgt : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ g (s, p.2.1, p.2.2)))
    (hgx : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ g (p.1, s, p.2.2)))
    (hgy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ g (p.1, p.2.1, s)))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Ω) :
    rlPartialT α (fun q ↦ u q + ε * g q) p = rlPartialT α u p + ε * rlPartialT α g p ∧
    rlPartialX β (fun q ↦ u q + ε * g q) p = rlPartialX β u p + ε * rlPartialX β g p ∧
    rlPartialY β (fun q ↦ u q + ε * g q) p = rlPartialY β u p + ε * rlPartialY β g p := by
  obtain ⟨ht, hx, hy⟩ := hΩ hp
  refine ⟨?_, ?_, ?_⟩
  · rw [rlPartialT_def, rlPartialT_def, rlPartialT_def]
    have h1 : (fun s ↦ u (s, p.2.1, p.2.2) + ε * g (s, p.2.1, p.2.2)) =
        (fun s ↦ u (s, p.2.1, p.2.2)) + (fun s ↦ ε • g (s, p.2.1, p.2.2)) := rfl
    have h1' : (fun s ↦ ε • g (s, p.2.1, p.2.2)) = ε • fun s ↦ g (s, p.2.1, p.2.2) := rfl
    rw [h1, rlDeriv0_add hα ht (hut p hp) ((hgt p hp).const_smul ε), h1', rlDeriv0_const_smul]
  · rw [rlPartialX_def, rlPartialX_def, rlPartialX_def]
    have h2 : (fun s ↦ u (p.1, s, p.2.2) + ε * g (p.1, s, p.2.2)) =
        (fun s ↦ u (p.1, s, p.2.2)) + (fun s ↦ ε • g (p.1, s, p.2.2)) := rfl
    have h2' : (fun s ↦ ε • g (p.1, s, p.2.2)) = ε • fun s ↦ g (p.1, s, p.2.2) := rfl
    rw [h2, rlDeriv0_add hβ hx (hux p hp) ((hgx p hp).const_smul ε), h2', rlDeriv0_const_smul]
  · rw [rlPartialY_def, rlPartialY_def, rlPartialY_def]
    have h3 : (fun s ↦ u (p.1, p.2.1, s) + ε * g (p.1, p.2.1, s)) =
        (fun s ↦ u (p.1, p.2.1, s)) + (fun s ↦ ε • g (p.1, p.2.1, s)) := rfl
    have h3' : (fun s ↦ ε • g (p.1, p.2.1, s)) = ε • fun s ↦ g (p.1, p.2.1, s) := rfl
    rw [h3, rlDeriv0_add hβ hy (huy p hp) ((hgy p hp).const_smul ε), h3', rlDeriv0_const_smul]

/-- **Theorem 1(b) ($\mathbf{X}_6 = g(t, x, y) \partial_u$ superposition symmetry)**:
for $\alpha, \beta > 0$ on $\Omega \subseteq (0, \infty)^3$, if $u$ and $g$ are smooth along
coordinate slices and solve the homogeneous fractional heat equation on $\Omega$, then
$u + \varepsilon g$ also solves it on $\Omega$ for every $\varepsilon \in \mathbb{R}$. -/
theorem isHomogFracHeatSolution_add_mul {α β : ℝ} (ε : ℝ) {u g : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hα : 0 < α) (hβ : 0 < β) (hΩ : Ω ⊆ posOctant)
    (hut : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ u (s, p.2.1, p.2.2)))
    (hux : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, s, p.2.2)))
    (huy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, p.2.1, s)))
    (hgt : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ g (s, p.2.1, p.2.2)))
    (hgx : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ g (p.1, s, p.2.2)))
    (hgy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ g (p.1, p.2.1, s)))
    (hu : IsHomogFracHeatSolution α β u Ω) (hg : IsHomogFracHeatSolution α β g Ω) :
    IsHomogFracHeatSolution α β (fun p ↦ u p + ε * g p) Ω := by
  rw [isHomogFracHeatSolution_iff] at hu hg ⊢
  intro p hp
  obtain ⟨h1, h2, h3⟩ := rlPartial_add_mul ε hα hβ hΩ hut hux huy hgt hgx hgy hp
  rw [h1, h2, h3, hu p hp, hg p hp]; ring

/-- **Inhomogeneous superposition ($\mathbf{X}_6 = g \partial_u$ on Eq. `(heateq)`)**:
if $u$ solves the inhomogeneous equation `IsFracHeatSolution α β f u Ω` and $g$ solves the
homogeneous equation `IsHomogFracHeatSolution α β g Ω`, then $u + \varepsilon g$ solves
`IsFracHeatSolution α β f (fun p ↦ u p + ε * g p) Ω` for every $\varepsilon \in \mathbb{R}$. -/
theorem isFracHeatSolution_add_mul {α β : ℝ} (ε : ℝ) {f u g : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hα : 0 < α) (hβ : 0 < β) (hΩ : Ω ⊆ posOctant)
    (hut : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ u (s, p.2.1, p.2.2)))
    (hux : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, s, p.2.2)))
    (huy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, p.2.1, s)))
    (hgt : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ g (s, p.2.1, p.2.2)))
    (hgx : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ g (p.1, s, p.2.2)))
    (hgy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ g (p.1, p.2.1, s)))
    (hu : IsFracHeatSolution α β f u Ω) (hg : IsHomogFracHeatSolution α β g Ω) :
    IsFracHeatSolution α β f (fun p ↦ u p + ε * g p) Ω := by
  rw [isFracHeatSolution_iff] at hu ⊢
  rw [isHomogFracHeatSolution_iff] at hg
  intro p hp
  obtain ⟨h1, h2, h3⟩ := rlPartial_add_mul ε hα hβ hΩ hut hux huy hgt hgx hgy hp
  rw [h1, h2, h3, hu p hp, hg p hp]; ring

/-- **Failure of dependent-variable scaling $\mathbf{X}_4 = u \partial_u$ for $f \neq 0$**:
whenever $f(p) \neq 0$ at some $p \in \Omega$ and $\varepsilon \neq 0$, scaling a solution $u$ of
`IsFracHeatSolution α β f u Ω` to $e^\varepsilon u$ violates `IsFracHeatSolution α β f _ Ω`. -/
theorem not_isFracHeatSolution_exp_mul_of_ne_zero {α β ε : ℝ} (hε : ε ≠ 0)
    {f u : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (hp : p ∈ Ω)
    (hfp : f p ≠ 0) (hu : IsFracHeatSolution α β f u Ω) :
    ¬ IsFracHeatSolution α β f (fun q ↦ Real.exp ε * u q) Ω := by
  intro hscaled
  have h1 := (isFracHeatSolution_iff.mp hu) p hp
  have h2 := (isFracHeatSolution_iff.mp hscaled) p hp
  have hsmul : (fun q ↦ Real.exp ε * u q) = Real.exp ε • u := rfl
  rw [hsmul, rlPartialT_const_smul, rlPartialX_const_smul, rlPartialY_const_smul] at h2
  have hdiff : (Real.exp ε - 1) * f p = 0 := by linear_combination h2 - Real.exp ε * h1
  rcases mul_eq_zero.mp hdiff with hexp | hf0
  · exact hε (Real.exp_injective ((sub_eq_zero.mp hexp).trans Real.exp_zero.symm))
  · exact hfp hf0

/-- Concrete witness of `not_isFracHeatSolution_exp_mul_of_ne_zero` at integer order
$(\alpha, \beta) = (1, 2)$ with constant source $f(t, x, y) = 1$ and $u(t, x, y) = t$. -/
theorem not_isFracHeatSolution_exp_mul_inhomog_one_two :
    let f : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
    let u : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1
    IsFracHeatSolution 1 2 f u posOctant ∧
      ¬ IsFracHeatSolution 1 2 f (fun q ↦ Real.exp 1 * u q) posOctant := by
  dsimp only
  have hu : IsFracHeatSolution 1 2 (fun _ ↦ 1) (fun p ↦ p.1) posOctant := by
    rw [isFracHeatSolution_iff]
    intro p _
    have ht : rlPartialT 1 (fun q ↦ q.1) p = 1 := by
      rw [rlPartialT_def, rlDeriv0_one]; simp
    have hx : rlPartialX 2 (fun q ↦ q.1) p = 0 := by
      rw [rlPartialX_def, rlDeriv0_two, iteratedDeriv_succ, iteratedDeriv_one]; simp
    have hy : rlPartialY 2 (fun q ↦ q.1) p = 0 := by
      rw [rlPartialY_def, rlDeriv0_two, iteratedDeriv_succ, iteratedDeriv_one]; simp
    rw [ht, hx, hy]; ring
  have hp1 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := ⟨one_pos, one_pos, one_pos⟩
  exact ⟨hu, not_isFracHeatSolution_exp_mul_of_ne_zero one_ne_zero hp1 one_ne_zero hu⟩

/-- Concrete witness of `not_isFracHeatSolution_exp_mul_of_ne_zero` in the fractional regime
$(\alpha, \beta) = (1/2, 1/2)$ on `posOctant` with $u(t, x, y) = t$ and $f(t, x, y) =
\frac{2}{\Gamma(1/2)} t^{1/2} - \frac{t}{\Gamma(1/2)} (x^{-1/2} + y^{-1/2})$. -/
theorem not_isFracHeatSolution_exp_mul_inhomog_half :
    let f : ℝ × ℝ × ℝ → ℝ := fun p ↦
      (2 / Real.Gamma (1 / 2)) * p.1 ^ (1 / 2 : ℝ) -
        (p.1 / Real.Gamma (1 / 2)) * (p.2.1 ^ (-(1 / 2 : ℝ)) + p.2.2 ^ (-(1 / 2 : ℝ)))
    let u : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1
    IsFracHeatSolution (1 / 2) (1 / 2) f u posOctant ∧
      ¬ IsFracHeatSolution (1 / 2) (1 / 2) f (fun q ↦ Real.exp 1 * u q) posOctant := by
  dsimp only
  set f : ℝ × ℝ × ℝ → ℝ := fun p ↦
    (2 / Real.Gamma (1 / 2)) * p.1 ^ (1 / 2 : ℝ) -
      (p.1 / Real.Gamma (1 / 2)) * (p.2.1 ^ (-(1 / 2 : ℝ)) + p.2.2 ^ (-(1 / 2 : ℝ)))
  have hG2 : Real.Gamma (1 + 1 - (1 / 2 : ℝ)) = Real.Gamma (1 / 2) / 2 := by
    rw [show (1 : ℝ) + 1 - 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num)]; ring
  have hG2' : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hu : IsFracHeatSolution (1 / 2) (1 / 2) f (fun p ↦ p.1) posOctant := by
    rw [isFracHeatSolution_iff]
    intro p hp
    have ht : rlPartialT (1 / 2) (fun q ↦ q.1) p =
        (2 / Real.Gamma (1 / 2)) * p.1 ^ (1 / 2 : ℝ) := by
      rw [rlPartialT_def]
      have hpow := rlDeriv0_rpow_of_Ioo (n := 1) (α := 1 / 2) (γ := 1) (z := p.1)
        (by norm_num) (by norm_num) hp.1 (by norm_num) (fun k ↦ by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
      simp only [Real.rpow_one] at hpow
      rw [hpow, hG2', hG2, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
      ring
    have hx : rlPartialX (1 / 2) (fun q ↦ q.1) p =
        p.1 * (p.2.1 ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) := by
      rw [rlPartialX_def, rlDeriv0_const (by norm_num) (by norm_num) hp.2.1 p.1,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    have hy : rlPartialY (1 / 2) (fun q ↦ q.1) p =
        p.1 * (p.2.2 ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) := by
      rw [rlPartialY_def, rlDeriv0_const (by norm_num) (by norm_num) hp.2.2 p.1,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    rw [ht, hx, hy]; simp only [f]; ring
  have hp4 : ((4 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := ⟨by norm_num, one_pos, one_pos⟩
  have hfp4 : f (4, 1, 1) ≠ 0 := by
    simp only [f]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4, Real.one_rpow,
      show (2 / Real.Gamma (1 / 2)) * 2 - (4 / Real.Gamma (1 / 2)) * (1 + 1) =
        -(4 / Real.Gamma (1 / 2)) by ring]
    exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne')
  exact ⟨hu, not_isFracHeatSolution_exp_mul_of_ne_zero one_ne_zero hp4 hfp4 hu⟩

private lemma iteratedDeriv_comp_mul_left_aux (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun s ↦ φ (c * s)) x = c ^ n * iteratedDeriv n φ (c * x) := by
  induction n generalizing φ x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun s ↦ φ (c * s)) = fun s ↦ c * deriv φ (c * s) from
        funext fun s ↦ deriv_comp_mul_left c φ s,
      iteratedDeriv_const_mul_field, ih (deriv φ) x, ← iteratedDeriv_succ', pow_succ']
    ring

/-- Linear spatial/temporal scaling for `rlDeriv0` across all real orders $\alpha \in \mathbb{R}$
and $c > 0$: $(D_0^\alpha (s \mapsto \varphi(c s)))(x) = c^\alpha (D_0^\alpha \varphi)(c x)$. -/
theorem rlDeriv0_comp_mul_left {α c x : ℝ} (hc : 0 < c) (φ : ℝ → ℝ) :
    rlDeriv0 α (fun s ↦ φ (c * s)) x = c ^ α * rlDeriv0 α φ (c * x) := by
  classical
  rw [rlDeriv0_def, rlDeriv0_def]
  split_ifs with h
  · rw [iteratedDeriv_comp_mul_left_aux, congrArg (c ^ ·) h, Real.rpow_natCast]
  · exact PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_comp_mul_left hc

/-- Directional scaling of `rlPartialT` under $(t, x, y) \mapsto (c_1 t, c_2 x, c_3 y)$ for
$c_1 > 0$. -/
theorem rlPartialT_dilation {α c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rlPartialT α (fun q ↦ u (c₁ * q.1, c₂ * q.2.1, c₃ * q.2.2)) p =
      c₁ ^ α * rlPartialT α u (c₁ * p.1, c₂ * p.2.1, c₃ * p.2.2) :=
  rlDeriv0_comp_mul_left hc₁ (fun s ↦ u (s, c₂ * p.2.1, c₃ * p.2.2))

/-- Directional scaling of `rlPartialX` under $(t, x, y) \mapsto (c_1 t, c_2 x, c_3 y)$ for
$c_2 > 0$. -/
theorem rlPartialX_dilation {β c₁ c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rlPartialX β (fun q ↦ u (c₁ * q.1, c₂ * q.2.1, c₃ * q.2.2)) p =
      c₂ ^ β * rlPartialX β u (c₁ * p.1, c₂ * p.2.1, c₃ * p.2.2) :=
  rlDeriv0_comp_mul_left hc₂ (fun s ↦ u (c₁ * p.1, s, c₃ * p.2.2))

/-- Directional scaling of `rlPartialY` under $(t, x, y) \mapsto (c_1 t, c_2 x, c_3 y)$ for
$c_3 > 0$. -/
theorem rlPartialY_dilation {β c₁ c₂ c₃ : ℝ} (hc₃ : 0 < c₃) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rlPartialY β (fun q ↦ u (c₁ * q.1, c₂ * q.2.1, c₃ * q.2.2)) p =
      c₃ ^ β * rlPartialY β u (c₁ * p.1, c₂ * p.2.1, c₃ * p.2.2) :=
  rlDeriv0_comp_mul_left hc₃ (fun s ↦ u (c₁ * p.1, c₂ * p.2.1, s))

/-- **Theorem 1(c) ($\mathbf{X}_5$ dilation group symmetry, equidimensional orders
$\alpha = \beta$)**: for $\alpha, \beta \in \mathbb{R}$ with $\alpha = \beta$ and $\varepsilon \in
\mathbb{R}$, if $u$ solves the homogeneous fractional heat equation on `(0, ∞)^3`, then
$(t, x, y) \mapsto u(e^{-\alpha \varepsilon} t, e^{-\beta \varepsilon} x, e^{-\beta \varepsilon} y)$
also solves it on `(0, ∞)^3`. -/
theorem isHomogFracHeatSolution_dilation_of_eq {α β : ℝ} (hαβ : α = β) (ε : ℝ)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : IsHomogFracHeatSolution α β u posOctant) :
    IsHomogFracHeatSolution α β
      (fun p ↦ u (Real.exp (-α * ε) * p.1, Real.exp (-β * ε) * p.2.1, Real.exp (-β * ε) * p.2.2))
      posOctant := by
  rw [isHomogFracHeatSolution_iff] at hu ⊢
  intro p hp
  have hp' : (Real.exp (-α * ε) * p.1, Real.exp (-β * ε) * p.2.1, Real.exp (-β * ε) * p.2.2) ∈
      posOctant :=
    ⟨mul_pos (Real.exp_pos _) hp.1, mul_pos (Real.exp_pos _) hp.2.1,
      mul_pos (Real.exp_pos _) hp.2.2⟩
  rw [rlPartialT_dilation (Real.exp_pos _), rlPartialX_dilation (Real.exp_pos _),
    rlPartialY_dilation (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul, hu _ hp', hαβ]
  ring

/-- **Theorem 1(c') (anisotropic dilation group symmetry from Eq. `(eq:coeff)`)**:
for arbitrary real orders $\alpha, \beta \in \mathbb{R}$ and $\varepsilon \in \mathbb{R}$, if $u$
solves the homogeneous fractional heat equation on `(0, ∞)^3`, then
$(t, x, y) \mapsto
u(e^{-\beta \varepsilon} t, e^{-\alpha \varepsilon} x, e^{-\alpha \varepsilon} y)$
also solves it on `(0, ∞)^3`. -/
theorem isHomogFracHeatSolution_anisotropic_dilation {α β : ℝ} (ε : ℝ)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : IsHomogFracHeatSolution α β u posOctant) :
    IsHomogFracHeatSolution α β
      (fun p ↦ u (Real.exp (-β * ε) * p.1, Real.exp (-α * ε) * p.2.1, Real.exp (-α * ε) * p.2.2))
      posOctant := by
  rw [isHomogFracHeatSolution_iff] at hu ⊢
  intro p hp
  have hp' : (Real.exp (-β * ε) * p.1, Real.exp (-α * ε) * p.2.1, Real.exp (-α * ε) * p.2.2) ∈
      posOctant :=
    ⟨mul_pos (Real.exp_pos _) hp.1, mul_pos (Real.exp_pos _) hp.2.1,
      mul_pos (Real.exp_pos _) hp.2.2⟩
  rw [rlPartialT_dilation (Real.exp_pos _), rlPartialX_dilation (Real.exp_pos _),
    rlPartialY_dilation (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul, hu _ hp']
  have hexp : -β * ε * α = -α * ε * β := by ring
  rw [hexp]; ring

/-- **Theorem 1(d) ($\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3$ whole-line Weyl translation
invariance)**: translating a homogeneous whole-line Weyl solution $u$ by $a \in \mathbb{R}^3$ yields
a homogeneous whole-line Weyl solution on $\{p \mid p - a \in \Omega\}$. -/
theorem isHomogWeylFracHeatSolution_comp_sub {α β : ℝ} {u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (a : ℝ × ℝ × ℝ) :
    IsWeylFracHeatSolution α β 0 (fun q ↦ u (q - a)) {p | p - a ∈ Ω} ↔
      IsWeylFracHeatSolution α β 0 u Ω :=
  isWeylFracHeatSolution_comp_sub (α := α) (β := β) (f := 0) (u := u) (Ω := Ω) a

/-- **Anchor-0 non-invariance under $t$-translation ($\mathbf{X}_1 = \partial_t$)**:
for the constant function $u(t, x, y) = 1$, order $\alpha = 1/2$, point $p = (1, 1, 1)$, and
shift $a = (1/2, 0, 0)$, the anchored-at-$0$ Riemann–Liouville derivative `rlPartialT` satisfies
`rlPartialT (1/2) (fun q ↦ u (q - a)) p ≠ rlPartialT (1/2) u (p - a)`. -/
theorem not_translation_invariant_rlPartialT :
    let u : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
    let p : ℝ × ℝ × ℝ := (1, 1, 1)
    let a : ℝ × ℝ × ℝ := (1 / 2, 0, 0)
    rlPartialT (1 / 2) (fun q ↦ u (q - a)) p ≠ rlPartialT (1 / 2) u (p - a) := by
  dsimp only
  rw [rlPartialT_def, rlPartialT_def, Prod.fst_sub,
    rlDeriv0_const_one (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1),
    rlDeriv0_const_one (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
  intro h
  have hGamma : Real.Gamma (1 - (1 / 2 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)).ne'
  have hrpow : (1 : ℝ) ^ (-(1 / 2 : ℝ)) = (1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    div_left_inj₀ hGamma |>.mp h
  have hsq : (1 : ℝ) ^ (2 : ℝ) = ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) := by
    norm_num at hrpow
    exact congrArg (fun x : ℝ ↦ x ^ (2 : ℝ)) hrpow
  rw [Real.one_rpow, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-! ### Non-Trivial Homogeneous Solutions and $\alpha \neq \beta$ Counterexamples -/

private lemma deriv_const_mul_add_inv (a b x : ℝ) : deriv (fun s : ℝ ↦ a * s + b) x = a := by simp

private lemma rlDeriv0_add_of_Ioo_one {ν z : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {f g : ℝ → ℝ} (hf_int : ∀ᶠ y in 𝓝 z, RiemannLiouvilleIntegrable ((1 : ℕ) - ν) 0 f y)
    (hg_int : ∀ᶠ y in 𝓝 z, RiemannLiouvilleIntegrable ((1 : ℕ) - ν) 0 g y)
    (hf_cd : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((1 : ℕ) - ν) 0 f) z)
    (hg_cd : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((1 : ℕ) - ν) 0 g) z) :
    rlDeriv0 ν (f + g) z = rlDeriv0 ν f z + rlDeriv0 ν g z := by
  have hlo : ((1 : ℕ) : ℝ) - 1 < ν := by simpa using hν0
  have hhi : ν < ((1 : ℕ) : ℝ) := by simpa using hν1
  rw [rlDeriv0_of_Ioo hlo hhi, rlDeriv0_of_Ioo hlo hhi, rlDeriv0_of_Ioo hlo hhi]
  exact MeasureTheory.riemannLiouvilleDerivOrder_add hf_int hg_int hf_cd hg_cd

private lemma rlDeriv0_rpow_two_sub_one {ν z : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hz : 0 < z) :
    rlDeriv0 ν (fun s : ℝ ↦ (Real.Gamma ν / Real.Gamma (2 * ν)) * s ^ (2 * ν - 1)) z =
      z ^ (ν - 1) := by
  rw [rlDeriv0_const_mul,
    rlDeriv0_rpow_of_Ioo (n := 1) (by simpa using hν0) (by simpa using hν1) hz
      (by linarith) (fun k ↦ by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith)]
  have hG1 : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν0).ne'
  have hG2 : Real.Gamma (2 * ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show 2 * ν - 1 + 1 = 2 * ν by ring,
    show 2 * ν - ν = ν by ring, show 2 * ν - 1 - ν = ν - 1 by ring]
  field_simp [hG1, hG2]

/-- Explicit non-trivial homogeneous fractional heat solution on `posOctant` for
$0 < \alpha \le 1$ and $0 < \beta < 1$ with $D_t^\alpha u = D_x^\beta u > 0$ and
$D_y^\beta u = 0$. -/
noncomputable def nontrivHomogSolX (α β : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦
    (Real.Gamma α / Real.Gamma (2 * α)) *
        (p.1 ^ (2 * α - 1) * p.2.1 ^ (β - 1) * p.2.2 ^ (β - 1)) +
      (Real.Gamma β / Real.Gamma (2 * β)) *
        (p.1 ^ (α - 1) * p.2.1 ^ (2 * β - 1) * p.2.2 ^ (β - 1))

/-- Explicit non-trivial homogeneous fractional heat solution on `posOctant` for
$0 < \alpha \le 1$ and $0 < \beta < 1$ with $D_t^\alpha u = D_y^\beta u > 0$ and
$D_x^\beta u = 0$. -/
noncomputable def nontrivHomogSolY (α β : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ nontrivHomogSolX α β (p.1, p.2.2, p.2.1)

private lemma riemannLiouvilleIntegrable_const_mul_rpow {ν γ : ℝ} (hν : 0 < ν) (hγ : -1 < γ)
    (c y : ℝ) : RiemannLiouvilleIntegrable ν 0 (fun s : ℝ ↦ c * s ^ γ) y := by
  have h1 : (fun s : ℝ ↦ c * s ^ γ) = c • fun s : ℝ ↦ (s - 0) ^ γ := by ext s; simp
  rw [h1]
  exact (riemannLiouvilleIntegrable_sub_rpow hν hγ 0 y).smul c

private lemma contDiffAt_riemannLiouvilleIntegral_const_mul_rpow {ν γ z : ℝ} (hν : 0 < ν)
    (hγ : -1 < γ) (hz : 0 < z) (c : ℝ) :
    ContDiffAt ℝ 1 (riemannLiouvilleIntegral ν 0 (fun s : ℝ ↦ c * s ^ γ)) z := by
  have hev : riemannLiouvilleIntegral ν 0 (fun s : ℝ ↦ c * s ^ γ) =ᶠ[𝓝 z]
      c • riemannLiouvilleIntegral ν 0 (fun s : ℝ ↦ (s - 0) ^ γ) :=
    Eventually.of_forall fun y ↦ by
      have h1 : (fun s : ℝ ↦ c * s ^ γ) = c • fun s : ℝ ↦ (s - 0) ^ γ := by ext s; simp
      rw [h1, riemannLiouvilleIntegral_const_smul, Pi.smul_apply]
  exact ((contDiffAt_riemannLiouvilleIntegral_sub_rpow hν hγ hz).const_smul c).congr_of_eventuallyEq
    hev

private lemma nontrivHomogSolX_partials {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialT α (nontrivHomogSolX α β) p =
        p.1 ^ (α - 1) * p.2.1 ^ (β - 1) * p.2.2 ^ (β - 1) ∧
      rlPartialX β (nontrivHomogSolX α β) p =
        p.1 ^ (α - 1) * p.2.1 ^ (β - 1) * p.2.2 ^ (β - 1) ∧
      rlPartialY β (nontrivHomogSolX α β) p = 0 := by
  obtain ⟨ht, hx, hy⟩ := hp
  set cx : ℝ := p.2.1 ^ (β - 1) * p.2.2 ^ (β - 1)
  have ht_eq : rlPartialT α (nontrivHomogSolX α β) p =
      p.1 ^ (α - 1) * p.2.1 ^ (β - 1) * p.2.2 ^ (β - 1) := by
    rw [rlPartialT_def]
    rcases eq_or_lt_of_le hα1 with rfl | hαlt
    · have hG1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
      have hG2 : Real.Gamma (2 * (1 : ℝ)) = 1 := by norm_num
      have hfn : (fun s ↦ nontrivHomogSolX 1 β (s, p.2.1, p.2.2)) =
          fun s ↦ cx * s + (Real.Gamma β / Real.Gamma (2 * β)) *
            (p.2.1 ^ (2 * β - 1) * p.2.2 ^ (β - 1)) := by
        ext s; simp only [nontrivHomogSolX, hG1, hG2, sub_self, Real.rpow_zero, cx]
        rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.rpow_one]; ring
      rw [hfn, rlDeriv0_one, deriv_const_mul_add_inv]
      simp [cx]
    · set c₁ : ℝ := cx * (Real.Gamma α / Real.Gamma (2 * α))
      set c₂ : ℝ := (Real.Gamma β / Real.Gamma (2 * β)) * (p.2.1 ^ (2 * β - 1) * p.2.2 ^ (β - 1))
      set f₁ : ℝ → ℝ := fun s ↦ c₁ * s ^ (2 * α - 1)
      set f₂ : ℝ → ℝ := fun s ↦ c₂ * s ^ (α - 1)
      have hfn : (fun s ↦ nontrivHomogSolX α β (s, p.2.1, p.2.2)) = f₁ + f₂ := by
        ext s; simp only [nontrivHomogSolX, Pi.add_apply, f₁, f₂, c₁, c₂, cx]; ring
      have h1a : 0 < ((1 : ℕ) : ℝ) - α := by simpa using sub_pos.mpr hαlt
      have hf₁_int : ∀ᶠ y in 𝓝 p.1, RiemannLiouvilleIntegrable ((1 : ℕ) - α) 0 f₁ y :=
        Eventually.of_forall fun y ↦
          riemannLiouvilleIntegrable_const_mul_rpow h1a (by linarith : -1 < 2 * α - 1) c₁ y
      have hf₂_int : ∀ᶠ y in 𝓝 p.1, RiemannLiouvilleIntegrable ((1 : ℕ) - α) 0 f₂ y :=
        Eventually.of_forall fun y ↦
          riemannLiouvilleIntegrable_const_mul_rpow h1a (by linarith : -1 < α - 1) c₂ y
      have hf₁_cd : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((1 : ℕ) - α) 0 f₁) p.1 :=
        contDiffAt_riemannLiouvilleIntegral_const_mul_rpow h1a (by linarith : -1 < 2 * α - 1) ht c₁
      have hf₂_cd : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((1 : ℕ) - α) 0 f₂) p.1 :=
        contDiffAt_riemannLiouvilleIntegral_const_mul_rpow h1a (by linarith : -1 < α - 1) ht c₂
      have hf₁_eq : f₁ = fun s ↦ cx * ((Real.Gamma α / Real.Gamma (2 * α)) * s ^ (2 * α - 1)) := by
        ext s; simp only [f₁, c₁]; ring
      have hD1 : rlDeriv0 α f₁ p.1 = cx * p.1 ^ (α - 1) := by
        rw [hf₁_eq, rlDeriv0_const_mul, rlDeriv0_rpow_two_sub_one hα0 hαlt ht]
      rw [hfn, rlDeriv0_add_of_Ioo_one hα0 hαlt hf₁_int hf₂_int hf₁_cd hf₂_cd, hD1,
        rlDeriv0_const_mul, rlDeriv0_rpow_sub_one_eq_zero hα0 hαlt ht]
      simp only [cx]; ring
  have hx_eq : rlPartialX β (nontrivHomogSolX α β) p =
      p.1 ^ (α - 1) * p.2.1 ^ (β - 1) * p.2.2 ^ (β - 1) := by
    rw [rlPartialX_def]
    set d₁ : ℝ := (Real.Gamma α / Real.Gamma (2 * α)) * (p.1 ^ (2 * α - 1) * p.2.2 ^ (β - 1))
    set d₂ : ℝ := p.1 ^ (α - 1) * p.2.2 ^ (β - 1)
    set c₂ : ℝ := d₂ * (Real.Gamma β / Real.Gamma (2 * β))
    set g₁ : ℝ → ℝ := fun s ↦ d₁ * s ^ (β - 1)
    set g₂ : ℝ → ℝ := fun s ↦ c₂ * s ^ (2 * β - 1)
    have hfn : (fun s ↦ nontrivHomogSolX α β (p.1, s, p.2.2)) = g₁ + g₂ := by
      ext s; simp only [nontrivHomogSolX, Pi.add_apply, g₁, g₂, d₁, c₂, d₂]; ring
    have h1b : 0 < ((1 : ℕ) : ℝ) - β := by simpa using sub_pos.mpr hβ1
    have hg₁_int : ∀ᶠ y in 𝓝 p.2.1, RiemannLiouvilleIntegrable ((1 : ℕ) - β) 0 g₁ y :=
      Eventually.of_forall fun y ↦
        riemannLiouvilleIntegrable_const_mul_rpow h1b (by linarith : -1 < β - 1) d₁ y
    have hg₂_int : ∀ᶠ y in 𝓝 p.2.1, RiemannLiouvilleIntegrable ((1 : ℕ) - β) 0 g₂ y :=
      Eventually.of_forall fun y ↦
        riemannLiouvilleIntegrable_const_mul_rpow h1b (by linarith : -1 < 2 * β - 1) c₂ y
    have hg₁_cd : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((1 : ℕ) - β) 0 g₁) p.2.1 :=
      contDiffAt_riemannLiouvilleIntegral_const_mul_rpow h1b (by linarith : -1 < β - 1) hx d₁
    have hg₂_cd : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((1 : ℕ) - β) 0 g₂) p.2.1 :=
      contDiffAt_riemannLiouvilleIntegral_const_mul_rpow h1b (by linarith : -1 < 2 * β - 1) hx c₂
    have hg₂_eq : g₂ = fun s ↦ d₂ * ((Real.Gamma β / Real.Gamma (2 * β)) * s ^ (2 * β - 1)) := by
      ext s; simp only [g₂, c₂]; ring
    have hD2 : rlDeriv0 β g₂ p.2.1 = d₂ * p.2.1 ^ (β - 1) := by
      rw [hg₂_eq, rlDeriv0_const_mul, rlDeriv0_rpow_two_sub_one hβ0 hβ1 hx]
    rw [hfn, rlDeriv0_add_of_Ioo_one hβ0 hβ1 hg₁_int hg₂_int hg₁_cd hg₂_cd,
      rlDeriv0_const_mul, rlDeriv0_rpow_sub_one_eq_zero hβ0 hβ1 hx, hD2]
    simp only [d₂]; ring
  have hy_eq : rlPartialY β (nontrivHomogSolX α β) p = 0 := by
    rw [rlPartialY_def]
    set C : ℝ :=
      (Real.Gamma α / Real.Gamma (2 * α)) * (p.1 ^ (2 * α - 1) * p.2.1 ^ (β - 1)) +
      (Real.Gamma β / Real.Gamma (2 * β)) * (p.1 ^ (α - 1) * p.2.1 ^ (2 * β - 1))
    have hfn : (fun s ↦ nontrivHomogSolX α β (p.1, p.2.1, s)) = fun s ↦ C * s ^ (β - 1) := by
      ext s; simp only [nontrivHomogSolX, C]; ring
    rw [hfn, rlDeriv0_const_mul, rlDeriv0_rpow_sub_one_eq_zero hβ0 hβ1 hy, mul_zero]
  exact ⟨ht_eq, hx_eq, hy_eq⟩

/-- For $0 < \alpha \le 1$ and $0 < \beta < 1$, `nontrivHomogSolX α β` solves
`IsHomogFracHeatSolution α β (nontrivHomogSolX α β) posOctant`. -/
theorem isHomogFracHeatSolution_nontrivHomogSolX {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsHomogFracHeatSolution α β (nontrivHomogSolX α β) posOctant := by
  rw [isHomogFracHeatSolution_iff]
  intro p hp
  obtain ⟨hT, hX, hY⟩ := nontrivHomogSolX_partials hα0 hα1 hβ0 hβ1 hp
  rw [hT, hX, hY, add_zero]

/-- For $0 < \alpha \le 1$ and $0 < \beta < 1$, `nontrivHomogSolY α β` solves
`IsHomogFracHeatSolution α β (nontrivHomogSolY α β) posOctant`. -/
theorem isHomogFracHeatSolution_nontrivHomogSolY {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsHomogFracHeatSolution α β (nontrivHomogSolY α β) posOctant := by
  rw [isHomogFracHeatSolution_iff]
  intro p hp
  have hp' : (p.1, p.2.2, p.2.1) ∈ posOctant := ⟨hp.1, hp.2.2, hp.2.1⟩
  obtain ⟨hT, hX, hY⟩ := nontrivHomogSolX_partials hα0 hα1 hβ0 hβ1 hp'
  have hT' : rlPartialT α (nontrivHomogSolY α β) p = rlPartialT α (nontrivHomogSolX α β)
      (p.1, p.2.2, p.2.1) := rfl
  have hX' : rlPartialX β (nontrivHomogSolY α β) p = rlPartialY β (nontrivHomogSolX α β)
      (p.1, p.2.2, p.2.1) := rfl
  have hY' : rlPartialY β (nontrivHomogSolY α β) p = rlPartialX β (nontrivHomogSolX α β)
      (p.1, p.2.2, p.2.1) := rfl
  rw [hT', hX', hY', hT, hX, hY, zero_add]

/-- **Counterexample to Eq. `(eq:vectorfield2)` scaling $\mathbf{X}_5$ when $\alpha \neq \beta$**:
for any $0 < \alpha \le 1$, $0 < \beta < 1$ with $\alpha \neq \beta$ and any $\varepsilon \neq 0$,
`nontrivHomogSolX α β` is a homogeneous solution on `posOctant` whose $\mathbf{X}_5$-dilation
$(t, x, y) \mapsto u(e^{-\alpha\varepsilon} t, e^{-\beta\varepsilon} x, e^{-\beta\varepsilon} y)$
fails `IsHomogFracHeatSolution α β _ posOctant`. -/
theorem not_isHomogFracHeatSolution_dilation_of_ne {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α ≠ β) (hε : ε ≠ 0) :
    ∃ u : ℝ × ℝ × ℝ → ℝ, IsHomogFracHeatSolution α β u posOctant ∧
      ¬ IsHomogFracHeatSolution α β
        (fun p ↦ u (Real.exp (-α * ε) * p.1, Real.exp (-β * ε) * p.2.1,
          Real.exp (-β * ε) * p.2.2)) posOctant := by
  refine ⟨nontrivHomogSolX α β, isHomogFracHeatSolution_nontrivHomogSolX hα0 hα1 hβ0 hβ1, ?_⟩
  intro hsol
  have hp1 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := ⟨one_pos, one_pos, one_pos⟩
  have heq := (isHomogFracHeatSolution_iff.mp hsol) (1, 1, 1) hp1
  set c₁ := Real.exp (-α * ε)
  set c₂ := Real.exp (-β * ε)
  have hp' : (c₁ * 1, c₂ * 1, c₂ * 1) ∈ posOctant :=
    ⟨mul_pos (Real.exp_pos _) one_pos, mul_pos (Real.exp_pos _) one_pos,
      mul_pos (Real.exp_pos _) one_pos⟩
  obtain ⟨hT, hX, hY⟩ := nontrivHomogSolX_partials hα0 hα1 hβ0 hβ1 hp'
  rw [rlPartialT_dilation (Real.exp_pos _), rlPartialX_dilation (Real.exp_pos _),
    rlPartialY_dilation (Real.exp_pos _)] at heq
  dsimp only at heq
  rw [hT, hX, hY, mul_zero, add_zero] at heq
  set val : ℝ := (c₁ * 1) ^ (α - 1) * (c₂ * 1) ^ (β - 1) * (c₂ * 1) ^ (β - 1)
  have hval : 0 < val := by positivity
  have hpow : c₁ ^ α = c₂ ^ β := by
    have hdiff : (c₁ ^ α - c₂ ^ β) * val = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hval.ne')
  have hexp : -α * ε * α = -β * ε * β := by
    have h1 : Real.exp (-α * ε * α) = Real.exp (-β * ε * β) := by
      simpa [c₁, c₂, ← Real.exp_mul] using hpow
    exact Real.exp_injective h1
  have hsq : (α - β) * (α + β) = 0 := by
    have hmul : (α ^ 2 - β ^ 2) * ε = 0 := by linear_combination -hexp
    have h2 : α ^ 2 - β ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hε
    linear_combination h2
  rcases mul_eq_zero.mp hsq with hab1 | hab2
  · exact hαβ (sub_eq_zero.mp hab1)
  · linarith

/-- **Counterexample to Eq. `(eq:vectorfield2)` determining equations for $\mathbf{X}_5$ when
$\alpha \neq \beta$**: for any $0 < \alpha \le 1$, $0 < \beta < 1$ with $\alpha \neq \beta$,
`¬ SatisfiesDeterminingEqsRL α β (symGen5 α β) posOctant`. -/
theorem not_satisfiesDeterminingEqsRL_symGen5_of_ne {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α ≠ β) :
    ¬ SatisfiesDeterminingEqsRL α β (symGen5 α β) posOctant := by
  intro hdet
  have hp1 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := ⟨one_pos, one_pos, one_pos⟩
  have heq := hdet.2.2 (nontrivHomogSolX α β)
    (isHomogFracHeatSolution_nontrivHomogSolX hα0 hα1 hβ0 hβ1) (1, 1, 1) hp1
  have hsym : symGen5 α β = symInfinitesimal α β 0 0 0 0 1 0 := by
    ext q <;> simp
  rw [hsym] at heq
  obtain ⟨hT, hX, hY⟩ := prolongReducedRL_symInfinitesimal α β α β 0 0 0 0 1 0
    (nontrivHomogSolX α β) (1, 1, 1)
  obtain ⟨hpT, hpX, hpY⟩ := nontrivHomogSolX_partials hα0 hα1 hβ0 hβ1 hp1
  rw [hT, hX, hY, hpT, hpX, hpY] at heq
  simp only [rlPartialT_zero, rlPartialX_zero, rlPartialY_zero, zero_add, zero_sub, mul_one,
    Real.one_rpow, sub_neg_eq_add] at heq
  have hsq : (α - β) * (α + β) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hsq with hab1 | hab2
  · exact hαβ (sub_eq_zero.mp hab1)
  · linarith

/-- Concrete counterexample at $(\alpha, \beta) = (1/2, 1/3)$: `symGen5 (1/2) (1/3)` fails
`SatisfiesDeterminingEqsRL` on `posOctant` (whereas the swapped-weight generator
`symInfinitesimal (1/3) (1/2) 0 0 0 c₄ c₅ g` satisfies it). -/
theorem not_satisfiesDeterminingEqsRL_symGen5_half_third :
    ¬ SatisfiesDeterminingEqsRL (1 / 2) (1 / 3) (symGen5 (1 / 2) (1 / 3)) posOctant :=
  not_satisfiesDeterminingEqsRL_symGen5_of_ne (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### Complete Classification ("Spanned By") of `SatisfiesDeterminingEqsRL` on `posOctant` -/

private lemma affine_of_deriv_eq_zero {f : ℝ → ℝ} (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) (h2 : ∀ x, deriv (deriv f) x = 0) :
    ∃ a b : ℝ, ∀ x, f x = a * x + b := by
  refine ⟨deriv f 0, f 0, fun x ↦ ?_⟩
  have hd : ∀ y, deriv f y = deriv f 0 := fun y ↦ is_const_of_deriv_eq_zero hf2 h2 y 0
  have hdiff : Differentiable ℝ (fun y ↦ f y - (deriv f 0 * y + f 0)) :=
    hf1.sub (((differentiable_id.const_mul (deriv f 0))).add_const (f 0))
  have hzero : ∀ y, deriv (fun y ↦ f y - (deriv f 0 * y + f 0)) y = 0 := by
    intro y
    have h1 : HasDerivAt f (deriv f 0) y := hd y ▸ (hf1 y).hasDerivAt
    have h2' : HasDerivAt (fun z : ℝ ↦ deriv f 0 * z + f 0) (deriv f 0) y := by
      simpa using ((hasDerivAt_id y).const_mul (deriv f 0)).add_const (f 0)
    have hsub : HasDerivAt (fun z ↦ f z - (deriv f 0 * z + f 0)) (deriv f 0 - deriv f 0) y :=
      h1.sub h2'
    simpa using hsub.deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero x 0
  simp only [mul_zero, zero_add, sub_self] at hconst
  linarith

private lemma fun4_eq_proj1 {F : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hX : ∀ q, partialX4 F q = 0) (hY : ∀ q, partialY4 F q = 0) (hU : ∀ q, partialU4 F q = 0)
    (dX : ∀ t y u, Differentiable ℝ (fun x ↦ F (t, x, y, u)))
    (dY : ∀ t x u, Differentiable ℝ (fun y ↦ F (t, x, y, u)))
    (dU : ∀ t x y, Differentiable ℝ (fun u ↦ F (t, x, y, u)))
    (q : ℝ × ℝ × ℝ × ℝ) : F q = F (q.1, 0, 0, 0) := by
  rcases q with ⟨t, x, y, u⟩
  have h1 : F (t, x, y, u) = F (t, 0, y, u) :=
    is_const_of_deriv_eq_zero (dX t y u) (fun s ↦ hX (t, s, y, u)) x 0
  have h2 : F (t, 0, y, u) = F (t, 0, 0, u) :=
    is_const_of_deriv_eq_zero (dY t 0 u) (fun s ↦ hY (t, 0, s, u)) y 0
  have h3 : F (t, 0, 0, u) = F (t, 0, 0, 0) :=
    is_const_of_deriv_eq_zero (dU t 0 0) (fun s ↦ hU (t, 0, 0, s)) u 0
  rw [h1, h2, h3]

private lemma fun4_eq_proj2 {F : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hT : ∀ q, partialT4 F q = 0) (hY : ∀ q, partialY4 F q = 0) (hU : ∀ q, partialU4 F q = 0)
    (dT : ∀ x y u, Differentiable ℝ (fun t ↦ F (t, x, y, u)))
    (dY : ∀ t x u, Differentiable ℝ (fun y ↦ F (t, x, y, u)))
    (dU : ∀ t x y, Differentiable ℝ (fun u ↦ F (t, x, y, u)))
    (q : ℝ × ℝ × ℝ × ℝ) : F q = F (0, q.2.1, 0, 0) := by
  rcases q with ⟨t, x, y, u⟩
  have h1 : F (t, x, y, u) = F (0, x, y, u) :=
    is_const_of_deriv_eq_zero (dT x y u) (fun s ↦ hT (s, x, y, u)) t 0
  have h2 : F (0, x, y, u) = F (0, x, 0, u) :=
    is_const_of_deriv_eq_zero (dY 0 x u) (fun s ↦ hY (0, x, s, u)) y 0
  have h3 : F (0, x, 0, u) = F (0, x, 0, 0) :=
    is_const_of_deriv_eq_zero (dU 0 x 0) (fun s ↦ hU (0, x, 0, s)) u 0
  rw [h1, h2, h3]

private lemma fun4_eq_proj3 {F : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hT : ∀ q, partialT4 F q = 0) (hX : ∀ q, partialX4 F q = 0) (hU : ∀ q, partialU4 F q = 0)
    (dT : ∀ x y u, Differentiable ℝ (fun t ↦ F (t, x, y, u)))
    (dX : ∀ t y u, Differentiable ℝ (fun x ↦ F (t, x, y, u)))
    (dU : ∀ t x y, Differentiable ℝ (fun u ↦ F (t, x, y, u)))
    (q : ℝ × ℝ × ℝ × ℝ) : F q = F (0, 0, q.2.2.1, 0) := by
  rcases q with ⟨t, x, y, u⟩
  have h1 : F (t, x, y, u) = F (0, x, y, u) :=
    is_const_of_deriv_eq_zero (dT x y u) (fun s ↦ hT (s, x, y, u)) t 0
  have h2 : F (0, x, y, u) = F (0, 0, y, u) :=
    is_const_of_deriv_eq_zero (dX 0 y u) (fun s ↦ hX (0, s, y, u)) x 0
  have h3 : F (0, 0, y, u) = F (0, 0, y, 0) :=
    is_const_of_deriv_eq_zero (dU 0 0 y) (fun s ↦ hU (0, 0, y, s)) u 0
  rw [h1, h2, h3]

/-- **Theorem 1 (Full Infinitesimal Classification / "Spanned By" Theorem on `posOctant`)**:
for $0 < \alpha \le 1$, $0 < \beta < 1$, and any point vector field `V : PointVectorField` whose
components are differentiable along coordinate lines and whose diagonal partials `partialT4 V.T`,
`partialX4 V.X`, `partialY4 V.Y`, `partialU4 V.U` are differentiable along the relevant coordinate
lines, `SatisfiesDeterminingEqsRL α β V posOctant` holds if and only if there exist constants
$c_4, c_5 \in \mathbb{R}$ and a homogeneous solution `g` (`IsHomogFracHeatSolution α β g posOctant`)
such that `V = symInfinitesimal β α 0 0 0 c₄ c₅ g`. -/
theorem satisfiesDeterminingEqsRL_iff_exists_symInfinitesimal {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (V : PointVectorField)
    (dTT : ∀ x y u, Differentiable ℝ (fun t ↦ V.T (t, x, y, u)))
    (dTX : ∀ t y u, Differentiable ℝ (fun x ↦ V.T (t, x, y, u)))
    (dTY : ∀ t x u, Differentiable ℝ (fun y ↦ V.T (t, x, y, u)))
    (dTU : ∀ t x y, Differentiable ℝ (fun u ↦ V.T (t, x, y, u)))
    (dXT : ∀ x y u, Differentiable ℝ (fun t ↦ V.X (t, x, y, u)))
    (dXX : ∀ t y u, Differentiable ℝ (fun x ↦ V.X (t, x, y, u)))
    (dXY : ∀ t x u, Differentiable ℝ (fun y ↦ V.X (t, x, y, u)))
    (dXU : ∀ t x y, Differentiable ℝ (fun u ↦ V.X (t, x, y, u)))
    (dYT : ∀ x y u, Differentiable ℝ (fun t ↦ V.Y (t, x, y, u)))
    (dYX : ∀ t y u, Differentiable ℝ (fun x ↦ V.Y (t, x, y, u)))
    (dYY : ∀ t x u, Differentiable ℝ (fun y ↦ V.Y (t, x, y, u)))
    (dYU : ∀ t x y, Differentiable ℝ (fun u ↦ V.Y (t, x, y, u)))
    (dUU : ∀ t x y, Differentiable ℝ (fun u ↦ V.U (t, x, y, u)))
    (d2TT : Differentiable ℝ (fun t ↦ partialT4 V.T (t, 0, 0, 0)))
    (d2XX : Differentiable ℝ (fun x ↦ partialX4 V.X (0, x, 0, 0)))
    (d2YY : Differentiable ℝ (fun y ↦ partialY4 V.Y (0, 0, y, 0)))
    (d2UT : ∀ x y u, Differentiable ℝ (fun t ↦ partialU4 V.U (t, x, y, u)))
    (d2UX : ∀ t y u, Differentiable ℝ (fun x ↦ partialU4 V.U (t, x, y, u)))
    (d2UY : ∀ t x u, Differentiable ℝ (fun y ↦ partialU4 V.U (t, x, y, u)))
    (d2UU : ∀ t x y, Differentiable ℝ (fun u ↦ partialU4 V.U (t, x, y, u))) :
    SatisfiesDeterminingEqsRL α β V posOctant ↔
      ∃ c₄ c₅ : ℝ, ∃ g : ℝ × ℝ × ℝ → ℝ,
        IsHomogFracHeatSolution α β g posOctant ∧
          V = symInfinitesimal β α 0 0 0 c₄ c₅ g := by
  constructor
  · rintro ⟨hjet, hbc, hpde⟩
    have hT0 : ∀ q, V.T q = V.T (q.1, 0, 0, 0) :=
      fun4_eq_proj1 (fun q ↦ (hjet q).1) (fun q ↦ (hjet q).2.1) (fun q ↦ (hjet q).2.2.1)
        dTX dTY dTU
    have hX0 : ∀ q, V.X q = V.X (0, q.2.1, 0, 0) :=
      fun4_eq_proj2 (fun q ↦ (hjet q).2.2.2.1) (fun q ↦ (hjet q).2.2.2.2.1)
        (fun q ↦ (hjet q).2.2.2.2.2.1) dXT dXY dXU
    have hY0 : ∀ q, V.Y q = V.Y (0, 0, q.2.2.1, 0) :=
      fun4_eq_proj3 (fun q ↦ (hjet q).2.2.2.2.2.2.1) (fun q ↦ (hjet q).2.2.2.2.2.2.2.1)
        (fun q ↦ (hjet q).2.2.2.2.2.2.2.2.1) dYT dYX dYU
    have hT_aff : ∃ aT bT : ℝ, ∀ t, V.T (t, 0, 0, 0) = aT * t + bT := by
      refine affine_of_deriv_eq_zero (dTT 0 0 0) ?_ (fun t ↦ (hjet (t, 0, 0,
        0)).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      simpa only [partialT4_def] using d2TT
    obtain ⟨aT, bT, haT⟩ := hT_aff
    have hbT : bT = 0 := by
      have h0 := (hbc (0, 0, 0, 0)).1
      simpa [haT 0] using h0
    have hX_aff : ∃ aX bX : ℝ, ∀ x, V.X (0, x, 0, 0) = aX * x + bX := by
      refine affine_of_deriv_eq_zero (dXX 0 0 0) ?_ (fun x ↦ (hjet (0, x, 0,
        0)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      simpa only [partialX4_def] using d2XX
    obtain ⟨aX, bX, haX⟩ := hX_aff
    have hbX : bX = 0 := by
      have h0 := (hbc (0, 0, 0, 0)).2.1
      simpa [haX 0] using h0
    have hY_aff : ∃ aY bY : ℝ, ∀ y, V.Y (0, 0, y, 0) = aY * y + bY := by
      refine affine_of_deriv_eq_zero (dYY 0 0 0) ?_ (fun y ↦ (hjet (0, 0, y,
        0)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      simpa only [partialY4_def] using d2YY
    obtain ⟨aY, bY, haY⟩ := hY_aff
    have hbY : bY = 0 := by
      have h0 := (hbc (0, 0, 0, 0)).2.2
      simpa [haY 0] using h0
    set c₄ : ℝ := partialU4 V.U (0, 0, 0, 0)
    have hUu : ∀ q, partialU4 V.U q = c₄ := fun q ↦
      fun4_eq_proj1 (fun r ↦ (hjet r).2.2.2.2.2.2.2.2.2.2.2.1)
        (fun r ↦ (hjet r).2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun r ↦ (hjet r).2.2.2.2.2.2.2.2.2.1) d2UX d2UY d2UU q |>.trans
        (is_const_of_deriv_eq_zero (d2UT 0 0 0)
          (fun t ↦ (hjet (t, 0, 0, 0)).2.2.2.2.2.2.2.2.2.2.1) q.1 0)
    set g : ℝ × ℝ × ℝ → ℝ := fun p ↦ V.U (p.1, p.2.1, p.2.2, 0)
    have hU : ∀ q : ℝ × ℝ × ℝ × ℝ, V.U q = g (q.1, q.2.1, q.2.2.1) + c₄ * q.2.2.2 := by
      rintro ⟨t, x, y, u⟩
      have hdiff : Differentiable ℝ (fun s ↦ V.U (t, x, y, s) - (c₄ * s + g (t, x, y))) :=
        (dUU t x y).sub ((differentiable_id.const_mul c₄).add_const (g (t, x, y)))
      have hzero : ∀ s, deriv (fun z ↦ V.U (t, x, y, z) - (c₄ * z + g (t, x, y))) s = 0 := by
        intro s
        have h1 : HasDerivAt (fun z ↦ V.U (t, x, y, z)) c₄ s :=
          hUu (t, x, y, s) ▸ (dUU t x y s).hasDerivAt
        have h2 : HasDerivAt (fun z : ℝ ↦ c₄ * z + g (t, x, y)) c₄ s := by
          simpa using ((hasDerivAt_id s).const_mul c₄).add_const (g (t, x, y))
        have hsub : HasDerivAt (fun z ↦ V.U (t, x, y, z) - (c₄ * z + g (t, x, y))) (c₄ - c₄) s :=
          h1.sub h2
        simpa using hsub.deriv
      have hconst := is_const_of_deriv_eq_zero hdiff hzero u 0
      simp only [mul_zero, zero_add, sub_self, g] at hconst
      linarith
    have hV_shape : V =
        { T := fun q ↦ aT * q.1
          X := fun q ↦ aX * q.2.1
          Y := fun q ↦ aY * q.2.2.1
          U := fun q ↦ g (q.1, q.2.1, q.2.2.1) + c₄ * q.2.2.2 } := by
      ext q
      · rw [hT0 q, haT q.1, hbT, add_zero]
      · rw [hX0 q, haX q.2.1, hbX, add_zero]
      · rw [hY0 q, haY q.2.2.1, hbY, add_zero]
      · exact hU q
    have hg_sol : IsHomogFracHeatSolution α β g posOctant := by
      rw [isHomogFracHeatSolution_iff]
      intro p hp
      have h0 : IsHomogFracHeatSolution α β 0 posOctant := by
        rw [isHomogFracHeatSolution_iff]; intro q _; simp
      have hp0 := hpde 0 h0 p hp
      have hg0 : (fun r : ℝ × ℝ × ℝ ↦ V.U (r.1, r.2.1, r.2.2, 0)) = g := by
        ext r; rw [hU]; simp [g]
      rw [prolongReducedRLT_def, prolongReducedRLX_def, prolongReducedRLY_def, hg0] at hp0
      simp only [rlPartialT_zero, rlPartialX_zero, rlPartialY_zero, mul_zero, add_zero] at hp0
      linarith
    have hTt_val : ∀ q, partialT4 V.T q = aT := fun q ↦ by
      rw [partialT4_def, show (fun s ↦ V.T (s, q.2.1, q.2.2.1, q.2.2.2)) = fun s ↦ aT * s from
        funext fun s ↦ by rw [hV_shape]]
      simp
    have hXx_val : ∀ q, partialX4 V.X q = aX := fun q ↦ by
      rw [partialX4_def, show (fun s ↦ V.X (q.1, s, q.2.2.1, q.2.2.2)) = fun s ↦ aX * s from
        funext fun s ↦ by rw [hV_shape]]
      simp
    have hYy_val : ∀ q, partialY4 V.Y q = aY := fun q ↦ by
      rw [partialY4_def, show (fun s ↦ V.Y (q.1, q.2.1, s, q.2.2.2)) = fun s ↦ aY * s from
        funext fun s ↦ by rw [hV_shape]]
      simp
    have hUu_val : ∀ q, partialU4 V.U q = c₄ := fun q ↦ by
      rw [partialU4_def, show (fun s ↦ V.U (q.1, q.2.1, q.2.2.1, s)) =
        fun s ↦ c₄ * s + g (q.1, q.2.1, q.2.2.1) from funext fun s ↦ by rw [hV_shape]; ring]
      exact deriv_const_mul_add_inv c₄ (g (q.1, q.2.1, q.2.2.1)) q.2.2.2
    have hVU0 : (fun r : ℝ × ℝ × ℝ ↦ V.U (r.1, r.2.1, r.2.2, 0)) = g := by
      ext r; rw [hV_shape]; simp
    have hp1 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := ⟨one_pos, one_pos, one_pos⟩
    have hgp1 : rlPartialT α g (1, 1, 1) - rlPartialX β g (1, 1, 1) -
        rlPartialY β g (1, 1, 1) = 0 := by
      linarith [(isHomogFracHeatSolution_iff.mp hg_sol) (1, 1, 1) hp1]
    have haTX : α * aT = β * aX := by
      have hx_pde := hpde (nontrivHomogSolX α β)
        (isHomogFracHeatSolution_nontrivHomogSolX hα0 hα1 hβ0 hβ1) (1, 1, 1) hp1
      obtain ⟨hT, hX, hY⟩ := nontrivHomogSolX_partials hα0 hα1 hβ0 hβ1 hp1
      simp only [Real.one_rpow, mul_one] at hT hX
      rw [prolongReducedRLT_def, prolongReducedRLX_def, prolongReducedRLY_def, hVU0,
        hUu_val, hTt_val, hXx_val, hYy_val, hT, hX, hY] at hx_pde
      linear_combination -hx_pde + hgp1
    have haTY : α * aT = β * aY := by
      have hy_pde := hpde (nontrivHomogSolY α β)
        (isHomogFracHeatSolution_nontrivHomogSolY hα0 hα1 hβ0 hβ1) (1, 1, 1) hp1
      obtain ⟨hT, hX, hY⟩ := nontrivHomogSolX_partials hα0 hα1 hβ0 hβ1 hp1
      simp only [Real.one_rpow, mul_one] at hT hX
      have hT' : rlPartialT α (nontrivHomogSolY α β) (1, 1, 1) = 1 := hT
      have hX' : rlPartialX β (nontrivHomogSolY α β) (1, 1, 1) = 0 := hY
      have hY' : rlPartialY β (nontrivHomogSolY α β) (1, 1, 1) = 1 := hX
      rw [prolongReducedRLT_def, prolongReducedRLX_def, prolongReducedRLY_def, hVU0,
        hUu_val, hTt_val, hXx_val, hYy_val, hT', hX', hY'] at hy_pde
      linear_combination -hy_pde + hgp1
    set c₅ : ℝ := aT / β
    have haT_eq : c₅ * β = aT := div_mul_cancel₀ aT hβ0.ne'
    have haX_eq : c₅ * α = aX := by
      apply mul_left_cancel₀ hβ0.ne'
      calc β * (c₅ * α) = α * (c₅ * β) := by ring
        _ = α * aT := by rw [haT_eq]
        _ = β * aX := haTX
    have haY_eq : c₅ * α = aY := by
      apply mul_left_cancel₀ hβ0.ne'
      calc β * (c₅ * α) = α * (c₅ * β) := by ring
        _ = α * aT := by rw [haT_eq]
        _ = β * aY := haTY
    refine ⟨c₄, c₅, g, hg_sol, ?_⟩
    rw [hV_shape]
    ext q
    · simp [haT_eq]
    · simp [haX_eq]
    · simp [haY_eq]
    · simp
  · rintro ⟨c₄, c₅, g, hg, rfl⟩
    exact symInfinitesimal_coeff_satisfiesDeterminingEqsRL hg

end Papers.arxiv_2204_08028

end
