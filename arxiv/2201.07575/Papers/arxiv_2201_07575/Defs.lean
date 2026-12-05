module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhi Jaiswal, Thomas Berger, Nutan Kumar
   Tomar, "Partial impulse observability of linear descriptor systems", arXiv:2201.07575v1,
   https://arxiv.org/abs/2201.07575, DOI: https://doi.org/10.1016/j.sysconle.2022.105352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Piecewise-Smooth Distributions and Partial Impulse Observability

This module formalizes the foundational definitions from Section 1 and Section 2 of Jaiswal,
Berger, and Tomar (`arXiv:2201.07575v1`):

- Piecewise-smooth functions `IsPwSmooth`, left limits `leftLim`, and right-continuous piecewise
  derivatives `pwDeriv`.
- Real and complex piecewise-smooth distributions `PwSmoothDist` and `PwSmoothDistC`
  ($\mathscr{D}'_{pw\mathscr{C}^{\infty}}$), their impulsive parts `D.impulse t` ($D[t]$), and
  their distributional derivatives `PwSmoothDist.deriv` and `PwSmoothDistC.deriv`.
- Shifted Dirac delta impulses `diracImpulse` ($\delta_s^{(j)}$), the Heaviside distribution
  `heavisideDist`, polynomial step distributions `polyStepDist`, and the distributional
  convolution formula  (Equation 16).
- Multivariable linear descriptor systems  (Equation 1), the ITP-behavior
  `itpBehavior` ($\mathscr{B}$), partial impulse observability `IsPartiallyImpulseObservable`
  (Definition 1  and Definition 2), complex partial impulse observability
  `IsPartiallyImpulseObservableC`, and impulse observability `IsImpulseObservable`.

## Main declarations

- `Papers.arxiv_2201_07575.IsPwSmooth`: Piecewise-smooth ($pw\mathscr{C}^{\infty}$) functions.
- `Papers.arxiv_2201_07575.PwSmoothDist`, `Papers.arxiv_2201_07575.PwSmoothDistC`: Real and
  complex piecewise-smooth distributions $\mathscr{D}'_{pw\mathscr{C}^{\infty}}$ on $\mathbb{R}$.
- `Papers.arxiv_2201_07575.PwSmoothDist.deriv`, `Papers.arxiv_2201_07575.PwSmoothDistC.deriv`:
  Distributional derivatives on $\mathscr{D}'_{pw\mathscr{C}^{\infty}}$.
- `Papers.arxiv_2201_07575.polyConvDirac`: Convolution of $\frac{t^i}{i!} \mathbf{1}_{[0,\infty)}$
  with $\delta_s^{(j)}$ (Equation 16, ).
- `Papers.arxiv_2201_07575.itpBehavior`: The ITP-behavior $\mathscr{B}$ of distributional
  solutions on $[0, \infty)$ to the descriptor system (1).
- `Papers.arxiv_2201_07575.IsPartiallyImpulseObservable`: Partial impulse observability of
  $(E, A, C)$ with respect to $L$ (Definition 1 and Definition 2).
- `Papers.arxiv_2201_07575.IsImpulseObservable`: Impulse observability (I-observability) of
  $(E, A, C)$.

## Source correspondence

- `main.tex:77-116` (, , Definition 2): Descriptor system,
  $\mathscr{D}'_{pw\mathscr{C}^{\infty}}$, ITP-behavior $\mathscr{B}$, and partial impulse
  observability.
- `main.tex:194-201`: Impulse observability (`IsImpulseObservable`).
- `main.tex:308-313`: Convolution of polynomial kernels with Dirac delta derivatives.

See `Papers/arxiv_2201_07575/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2201_07575

open Filter Topology Matrix Set
open scoped ContDiff BigOperators

/-! ### Piecewise-smooth functions -/

/-- A function `f : ℝ → ℝ` is piecewise smooth (`pw C^∞`, Trenn 2009) if at every point `t : ℝ`,
`f` agrees with a smooth (`C^∞`) function on some open interval `(t - ε, t)` to the left of `t`
and with a smooth (`C^∞`) function on some half-open interval `[t, t + ε)` to the right of `t`. -/
def IsPwSmooth (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∃ ε > 0, ∃ fMinus fPlus : ℝ → ℝ,
    ContDiff ℝ ∞ fMinus ∧ ContDiff ℝ ∞ fPlus ∧
    (∀ s ∈ Ioo (t - ε) t, f s = fMinus s) ∧
    (∀ s ∈ Ico t (t + ε), f s = fPlus s)

theorem isPwSmooth_def (f : ℝ → ℝ) :
    IsPwSmooth f =
      ∀ t : ℝ, ∃ ε > 0, ∃ fMinus fPlus : ℝ → ℝ,
        ContDiff ℝ ∞ fMinus ∧ ContDiff ℝ ∞ fPlus ∧
        (∀ s ∈ Ioo (t - ε) t, f s = fMinus s) ∧
        (∀ s ∈ Ico t (t + ε), f s = fPlus s) := by rfl

/-- The left-hand limit `f(t-)` of a function `f : ℝ → ℝ` at `t : ℝ`. -/
noncomputable def leftLim (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[<] t) f

theorem leftLim_def (f : ℝ → ℝ) (t : ℝ) : leftLim f t = limUnder (𝓝[<] t) f := by rfl

/-- The right-continuous piecewise derivative of `f : ℝ → ℝ` at `t : ℝ`. -/
noncomputable def pwDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin f (Ici t) t

theorem pwDeriv_def (f : ℝ → ℝ) (t : ℝ) : pwDeriv f t = derivWithin f (Ici t) t := by rfl

/-- If `f` agrees with a continuous function `g` on `(t - ε, t)` for `ε > 0`, then
`leftLim f t = g t`. -/
theorem leftLim_eq_of_eqOn_Ioo {f g : ℝ → ℝ} {t ε : ℝ} (hε : 0 < ε)
    (hg : ContinuousAt g t) (hfg : ∀ s ∈ Ioo (t - ε) t, f s = g s) :
    leftLim f t = g t := by
  have hmem : Ioo (t - ε) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
  have hcongr : f =ᶠ[𝓝[<] t] g := eventuallyEq_of_mem hmem hfg
  have htd : Tendsto f (𝓝[<] t) (𝓝 (g t)) :=
    hg.tendsto.mono_left inf_le_left |>.congr' hcongr.symm
  exact htd.limUnder_eq

/-- If `f` agrees with a differentiable function `g` on `[t, b)` with `t < b`, then
`pwDeriv f t = deriv g t`. -/
theorem pwDeriv_eq_of_eqOn_Ico {f g : ℝ → ℝ} {t b : ℝ} (htb : t < b)
    (hg : DifferentiableAt ℝ g t) (hfg : ∀ s ∈ Ico t b, f s = g s) :
    pwDeriv f t = deriv g t := by
  have hmem : Ico t b ∈ 𝓝[≥] t := Ico_mem_nhdsGE htb
  have hcongr : f =ᶠ[𝓝[≥] t] g := eventuallyEq_of_mem hmem hfg
  have hft : f t = g t := hfg t (left_mem_Ico.mpr htb)
  have hderiv : HasDerivWithinAt f (deriv g t) (Ici t) t :=
    hg.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hcongr hft
  exact hderiv.derivWithin (uniqueDiffWithinAt_Ici t)

/-- Every globally smooth (`C^∞`) function is piecewise smooth. -/
theorem IsPwSmooth.of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : IsPwSmooth f := by
  intro t
  exact ⟨1, zero_lt_one, f, f, hf, hf, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The zero function is piecewise smooth. -/
theorem isPwSmooth_zero : IsPwSmooth 0 :=
  IsPwSmooth.of_contDiff contDiff_const

/-- Any constant function is piecewise smooth. -/
theorem isPwSmooth_const (c : ℝ) : IsPwSmooth (fun _ ↦ c) :=
  IsPwSmooth.of_contDiff contDiff_const

/-- A two-piece function glued at `t₀` from two smooth functions is piecewise smooth. -/
theorem isPwSmooth_ite {fMinus fPlus : ℝ → ℝ} (t₀ : ℝ)
    (hMinus : ContDiff ℝ ∞ fMinus) (hPlus : ContDiff ℝ ∞ fPlus) :
    IsPwSmooth (fun t ↦ if t < t₀ then fMinus t else fPlus t) := by
  intro t
  rcases lt_trichotomy t t₀ with ht | rfl | ht
  · refine ⟨t₀ - t, sub_pos.mpr ht, fMinus, fMinus, hMinus, hMinus, ?_, ?_⟩
    · intro s hs
      have hst₀ : s < t₀ := hs.2.trans ht
      simp [hst₀]
    · intro s hs
      have hst₀ : s < t₀ := by linarith [hs.2]
      simp [hst₀]
  · refine ⟨1, zero_lt_one, fMinus, fPlus, hMinus, hPlus, ?_, ?_⟩
    · intro s hs
      have hst : s < t := hs.2
      simp [hst]
    · intro s hs
      have hst : ¬ s < t := not_lt.mpr hs.1
      simp [hst]
  · refine ⟨t - t₀, sub_pos.mpr ht, fPlus, fPlus, hPlus, hPlus, ?_, ?_⟩
    · intro s hs
      have hst₀ : ¬ s < t₀ := not_lt.mpr (by linarith [hs.1])
      simp [hst₀]
    · intro s hs
      have hst₀ : ¬ s < t₀ := not_lt.mpr (le_of_lt (ht.trans_le hs.1))
      simp [hst₀]

/-- Piecewise-smooth functions are closed under addition. -/
theorem IsPwSmooth.add {f g : ℝ → ℝ} (hf : IsPwSmooth f) (hg : IsPwSmooth g) :
    IsPwSmooth (f + g) := by
  intro t
  rcases hf t with ⟨ε₁, hε₁, fM, fP, hfM, hfP, hfM_eq, hfP_eq⟩
  rcases hg t with ⟨ε₂, hε₂, gM, gP, hgM, hgP, hgM_eq, hgP_eq⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fM + gM, fP + gP, hfM.add hgM, hfP.add hgP, ?_, ?_⟩
  · intro s hs
    have hs₁ : s ∈ Ioo (t - ε₁) t := ⟨by linarith [hs.1, min_le_left ε₁ ε₂], hs.2⟩
    have hs₂ : s ∈ Ioo (t - ε₂) t := ⟨by linarith [hs.1, min_le_right ε₁ ε₂], hs.2⟩
    change f s + g s = fM s + gM s
    rw [hfM_eq s hs₁, hgM_eq s hs₂]
  · intro s hs
    have hs₁ : s ∈ Ico t (t + ε₁) := ⟨hs.1, by linarith [hs.2, min_le_left ε₁ ε₂]⟩
    have hs₂ : s ∈ Ico t (t + ε₂) := ⟨hs.1, by linarith [hs.2, min_le_right ε₁ ε₂]⟩
    change f s + g s = fP s + gP s
    rw [hfP_eq s hs₁, hgP_eq s hs₂]

/-- Piecewise-smooth functions are closed under scalar multiplication. -/
theorem IsPwSmooth.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsPwSmooth f) :
    IsPwSmooth (c • f) := by
  intro t
  rcases hf t with ⟨ε, hε, fM, fP, hfM, hfP, hfM_eq, hfP_eq⟩
  refine ⟨ε, hε, c • fM, c • fP, contDiff_const.smul hfM, contDiff_const.smul hfP, ?_, ?_⟩
  · intro s hs
    change c * f s = c * fM s
    rw [hfM_eq s hs]
  · intro s hs
    change c * f s = c * fP s
    rw [hfP_eq s hs]

/-- Piecewise-smooth functions are closed under negation. -/
theorem IsPwSmooth.neg {f : ℝ → ℝ} (hf : IsPwSmooth f) : IsPwSmooth (-f) := by
  have h : (-f) = (-1 : ℝ) • f := by ext x; simp
  rw [h]
  exact hf.smul (-1)

/-- Piecewise-smooth functions are closed under subtraction. -/
theorem IsPwSmooth.sub {f g : ℝ → ℝ} (hf : IsPwSmooth f) (hg : IsPwSmooth g) :
    IsPwSmooth (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- The piecewise derivative of a piecewise-smooth function is piecewise smooth. -/
theorem IsPwSmooth.isPwSmooth_pwDeriv {f : ℝ → ℝ} (hf : IsPwSmooth f) :
    IsPwSmooth (pwDeriv f) := by
  intro t
  rcases hf t with ⟨ε, hε, fM, fP, hfM, hfP, hfM_eq, hfP_eq⟩
  have hdfM : ContDiff ℝ ∞ (deriv fM) := (contDiff_infty_iff_deriv.mp hfM).2
  have hdfP : ContDiff ℝ ∞ (deriv fP) := (contDiff_infty_iff_deriv.mp hfP).2
  refine ⟨ε, hε, deriv fM, deriv fP, hdfM, hdfP, ?_, ?_⟩
  · intro s hs
    refine pwDeriv_eq_of_eqOn_Ico hs.2 ((contDiff_infty_iff_deriv.mp hfM).1 s) ?_
    intro u hu
    exact hfM_eq u ⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩
  · intro s hs
    refine pwDeriv_eq_of_eqOn_Ico hs.2 ((contDiff_infty_iff_deriv.mp hfP).1 s) ?_
    intro u hu
    exact hfP_eq u ⟨le_trans hs.1 hu.1, hu.2⟩

@[simp]
theorem leftLim_zero (t : ℝ) : leftLim 0 t = 0 :=
  leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const (fun _ _ ↦ rfl)

@[simp]
theorem pwDeriv_zero (t : ℝ) : pwDeriv 0 t = 0 := by
  have h := pwDeriv_eq_of_eqOn_Ico (f := (0 : ℝ → ℝ)) (g := fun _ ↦ (0 : ℝ))
    (lt_add_one t) (differentiableAt_const (0 : ℝ)) (fun _ _ ↦ rfl)
  rw [h]
  exact deriv_const t (0 : ℝ)

/-- Left limits are additive on piecewise-smooth functions. -/
theorem IsPwSmooth.leftLim_add {f g : ℝ → ℝ} (hf : IsPwSmooth f) (hg : IsPwSmooth g) (t : ℝ) :
    leftLim (f + g) t = leftLim f t + leftLim g t := by
  rcases hf t with ⟨ε₁, hε₁, fM, _, hfM, _, hfM_eq, _⟩
  rcases hg t with ⟨ε₂, hε₂, gM, _, hgM, _, hgM_eq, _⟩
  have h1 : leftLim f t = fM t :=
    leftLim_eq_of_eqOn_Ioo hε₁ hfM.continuous.continuousAt hfM_eq
  have h2 : leftLim g t = gM t :=
    leftLim_eq_of_eqOn_Ioo hε₂ hgM.continuous.continuousAt hgM_eq
  have h12 : leftLim (f + g) t = (fM + gM) t := by
    refine leftLim_eq_of_eqOn_Ioo (lt_min hε₁ hε₂) (hfM.add hgM).continuous.continuousAt ?_
    intro s hs
    have hs₁ : s ∈ Ioo (t - ε₁) t := ⟨by linarith [hs.1, min_le_left ε₁ ε₂], hs.2⟩
    have hs₂ : s ∈ Ioo (t - ε₂) t := ⟨by linarith [hs.1, min_le_right ε₁ ε₂], hs.2⟩
    change f s + g s = fM s + gM s
    rw [hfM_eq s hs₁, hgM_eq s hs₂]
  rw [h12, h1, h2]
  rfl

/-- Left limits commute with scalar multiplication on piecewise-smooth functions. -/
theorem IsPwSmooth.leftLim_smul {f : ℝ → ℝ} (c : ℝ) (hf : IsPwSmooth f) (t : ℝ) :
    leftLim (c • f) t = c * leftLim f t := by
  rcases hf t with ⟨ε, hε, fM, _, hfM, _, hfM_eq, _⟩
  have h1 : leftLim f t = fM t :=
    leftLim_eq_of_eqOn_Ioo hε hfM.continuous.continuousAt hfM_eq
  have h2 : leftLim (c • f) t = (c • fM) t := by
    refine leftLim_eq_of_eqOn_Ioo hε (contDiff_const.smul hfM).continuous.continuousAt ?_
    intro s hs
    change c * f s = c * fM s
    rw [hfM_eq s hs]
  rw [h2, h1]
  rfl

/-- Right-continuous piecewise derivatives are additive on piecewise-smooth functions. -/
theorem IsPwSmooth.pwDeriv_add {f g : ℝ → ℝ} (hf : IsPwSmooth f) (hg : IsPwSmooth g) (t : ℝ) :
    pwDeriv (f + g) t = pwDeriv f t + pwDeriv g t := by
  rcases hf t with ⟨ε₁, hε₁, _, fP, _, hfP, _, hfP_eq⟩
  rcases hg t with ⟨ε₂, hε₂, _, gP, _, hgP, _, hgP_eq⟩
  have hdfP : DifferentiableAt ℝ fP t := (contDiff_infty_iff_deriv.mp hfP).1 t
  have hdgP : DifferentiableAt ℝ gP t := (contDiff_infty_iff_deriv.mp hgP).1 t
  have h1 : pwDeriv f t = deriv fP t :=
    pwDeriv_eq_of_eqOn_Ico (lt_add_of_pos_right t hε₁) hdfP hfP_eq
  have h2 : pwDeriv g t = deriv gP t :=
    pwDeriv_eq_of_eqOn_Ico (lt_add_of_pos_right t hε₂) hdgP hgP_eq
  have h12 : pwDeriv (f + g) t = deriv (fP + gP) t := by
    refine pwDeriv_eq_of_eqOn_Ico (lt_add_of_pos_right t (lt_min hε₁ hε₂)) (hdfP.add hdgP) ?_
    intro s hs
    have hs₁ : s ∈ Ico t (t + ε₁) := ⟨hs.1, by linarith [hs.2, min_le_left ε₁ ε₂]⟩
    have hs₂ : s ∈ Ico t (t + ε₂) := ⟨hs.1, by linarith [hs.2, min_le_right ε₁ ε₂]⟩
    change f s + g s = fP s + gP s
    rw [hfP_eq s hs₁, hgP_eq s hs₂]
  rw [h12, h1, h2]
  exact deriv_add hdfP hdgP

/-- Right-continuous piecewise derivatives commute with scalar multiplication. -/
theorem IsPwSmooth.pwDeriv_smul {f : ℝ → ℝ} (c : ℝ) (hf : IsPwSmooth f) (t : ℝ) :
    pwDeriv (c • f) t = c * pwDeriv f t := by
  rcases hf t with ⟨ε, hε, _, fP, _, hfP, _, hfP_eq⟩
  have hdfP : DifferentiableAt ℝ fP t := (contDiff_infty_iff_deriv.mp hfP).1 t
  have h1 : pwDeriv f t = deriv fP t :=
    pwDeriv_eq_of_eqOn_Ico (lt_add_of_pos_right t hε) hdfP hfP_eq
  have h2 : pwDeriv (c • f) t = deriv (c • fP) t := by
    refine pwDeriv_eq_of_eqOn_Ico (lt_add_of_pos_right t hε) (hdfP.const_smul c) ?_
    intro s hs
    change c * f s = c * fP s
    rw [hfP_eq s hs]
  rw [h2, h1]
  exact deriv_const_smul c hdfP

/-- The set of jump discontinuities `{s : ℝ | f s ≠ leftLim f s}` of a piecewise-smooth function
`f` is locally finite: near any `t`, at most `t` itself can be a jump point in `(t - ε, t + ε)`. -/
theorem IsPwSmooth.locallyFinite_jump {f : ℝ → ℝ} (hf : IsPwSmooth f) (t : ℝ) :
    ∃ ε > 0, (Ioo (t - ε) (t + ε) ∩ {s : ℝ | f s ≠ leftLim f s}).Finite := by
  rcases hf t with ⟨ε, hε, fM, fP, hfM, hfP, hfM_eq, hfP_eq⟩
  refine ⟨ε, hε, (finite_singleton t).subset ?_⟩
  intro s ⟨hsIoo, hsJump⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hδ : 0 < s - (t - ε) := sub_pos.mpr hsIoo.1
    have hfl : leftLim f s = fM s := by
      refine leftLim_eq_of_eqOn_Ioo hδ hfM.continuous.continuousAt ?_
      intro u hu
      exact hfM_eq u ⟨by linarith [hu.1], hu.2.trans hlt⟩
    exact hsJump (by rw [hfl, hfM_eq s ⟨hsIoo.1, hlt⟩])
  · have hδ : 0 < s - t := sub_pos.mpr hgt
    have hfl : leftLim f s = fP s := by
      refine leftLim_eq_of_eqOn_Ioo hδ hfP.continuous.continuousAt ?_
      intro u hu
      exact hfP_eq u ⟨by linarith [hu.1], hu.2.trans hsIoo.2⟩
    exact hsJump (by rw [hfl, hfP_eq s ⟨le_of_lt hgt, hsIoo.2⟩])

/-! ### Piecewise-smooth distributions $\mathscr{D}'_{pw\mathscr{C}^{\infty}}$ -/

/-- A piecewise-smooth distribution $\mathcal{D} \in \mathscr{D}'_{pw\mathscr{C}^{\infty}}$
(Trenn 2009), uniquely represented by its regular piecewise-smooth function part `reg : ℝ → ℝ`
and its impulsive part `impulse : ℝ → (ℕ →₀ ℝ)` (where `impulse t k` is the coefficient of
$\delta_t^{(k)}$ in $\mathcal{D}[t]$) with locally finite support in `ℝ`. -/
@[ext]
structure PwSmoothDist where
  /-- The regular piecewise-smooth function part of the distribution. -/
  reg : ℝ → ℝ
  /-- The impulsive part `D[t]` at each `t : ℝ`, represented as a finitely supported combination
  of Dirac delta derivatives $\delta_t^{(k)}$. -/
  impulse : ℝ → (ℕ →₀ ℝ)
  /-- The regular part is piecewise smooth. -/
  reg_pwSmooth : IsPwSmooth reg
  /-- The set of impulse times `{s : ℝ | impulse s ≠ 0}` is locally finite in `ℝ`. -/
  locallyFinite_impulse :
    ∀ t : ℝ, ∃ ε > 0, (Ioo (t - ε) (t + ε) ∩ {s : ℝ | impulse s ≠ 0}).Finite

namespace PwSmoothDist

instance : Zero PwSmoothDist where
  zero :=
    { reg := 0
      impulse := 0
      reg_pwSmooth := isPwSmooth_zero
      locallyFinite_impulse := fun t ↦
        ⟨1, zero_lt_one, by simp⟩ }

@[simp] theorem zero_reg : (0 : PwSmoothDist).reg = 0 := by rfl
@[simp] theorem zero_impulse : (0 : PwSmoothDist).impulse = 0 := by rfl

noncomputable instance : Add PwSmoothDist where
  add D₁ D₂ :=
    { reg := D₁.reg + D₂.reg
      impulse := D₁.impulse + D₂.impulse
      reg_pwSmooth := D₁.reg_pwSmooth.add D₂.reg_pwSmooth
      locallyFinite_impulse := fun t ↦ by
        rcases D₁.locallyFinite_impulse t with ⟨ε₁, hε₁, hfin₁⟩
        rcases D₂.locallyFinite_impulse t with ⟨ε₂, hε₂, hfin₂⟩
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (hfin₁.union hfin₂).subset ?_⟩
        intro s ⟨hsIoo, hsNe⟩
        have hs₁ : s ∈ Ioo (t - ε₁) (t + ε₁) :=
          ⟨by linarith [hsIoo.1, min_le_left ε₁ ε₂], by linarith [hsIoo.2, min_le_left ε₁ ε₂]⟩
        have hs₂ : s ∈ Ioo (t - ε₂) (t + ε₂) :=
          ⟨by linarith [hsIoo.1, min_le_right ε₁ ε₂], by linarith [hsIoo.2, min_le_right ε₁ ε₂]⟩
        by_contra hnot
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and, not_not] at hnot
        exact hsNe (by simp [Pi.add_apply, hnot.1 hs₁, hnot.2 hs₂]) }

@[simp] theorem add_reg (D₁ D₂ : PwSmoothDist) : (D₁ + D₂).reg = D₁.reg + D₂.reg := by rfl
@[simp] theorem add_impulse (D₁ D₂ : PwSmoothDist) :
    (D₁ + D₂).impulse = D₁.impulse + D₂.impulse := by rfl

noncomputable instance : SMul ℝ PwSmoothDist where
  smul c D :=
    { reg := c • D.reg
      impulse := c • D.impulse
      reg_pwSmooth := D.reg_pwSmooth.smul c
      locallyFinite_impulse := fun t ↦ by
        rcases D.locallyFinite_impulse t with ⟨ε, hε, hfin⟩
        refine ⟨ε, hε, hfin.subset ?_⟩
        intro s ⟨hsIoo, hsNe⟩
        exact ⟨hsIoo, fun h0 ↦ hsNe (by simp [Pi.smul_apply, h0])⟩ }

@[simp] theorem smul_reg (c : ℝ) (D : PwSmoothDist) : (c • D).reg = c • D.reg := by rfl
@[simp] theorem smul_impulse (c : ℝ) (D : PwSmoothDist) :
    (c • D).impulse = c • D.impulse := by rfl

noncomputable instance : Neg PwSmoothDist where
  neg D := (-1 : ℝ) • D

@[simp] theorem neg_reg (D : PwSmoothDist) : (-D).reg = -D.reg := by
  ext t; change (-1 : ℝ) * D.reg t = -D.reg t; ring

@[simp] theorem neg_impulse (D : PwSmoothDist) : (-D).impulse = -D.impulse := by
  ext t k; change (-1 : ℝ) * D.impulse t k = -D.impulse t k; ring

noncomputable instance : Sub PwSmoothDist where
  sub D₁ D₂ := D₁ + (-D₂)

@[simp] theorem sub_reg (D₁ D₂ : PwSmoothDist) : (D₁ - D₂).reg = D₁.reg - D₂.reg := by
  ext t; change D₁.reg t + (-D₂).reg t = D₁.reg t - D₂.reg t; rw [neg_reg]; rfl

@[simp] theorem sub_impulse (D₁ D₂ : PwSmoothDist) :
    (D₁ - D₂).impulse = D₁.impulse - D₂.impulse := by
  ext t k; change D₁.impulse t k + (-D₂).impulse t k = D₁.impulse t k - D₂.impulse t k
  rw [neg_impulse]; rfl

noncomputable instance : AddCommGroup PwSmoothDist where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := rfl
  add_comm a b := by ext <;> simp [add_comm]

noncomputable instance : Module ℝ PwSmoothDist where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

@[simp]
theorem sum_reg {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDist) (t : ℝ) :
    (∑ i ∈ s, f i).reg t = ∑ i ∈ s, (f i).reg t := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem sum_impulse {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDist) (t : ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).impulse t k = ∑ i ∈ s, (f i).impulse t k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Embed a piecewise-smooth function `f : ℝ → ℝ` as a regular distribution in
$\mathscr{D}'_{pw\mathscr{C}^{\infty}}$ with zero impulsive part. -/
def ofPwSmooth (f : ℝ → ℝ) (hf : IsPwSmooth f) : PwSmoothDist where
  reg := f
  impulse := 0
  reg_pwSmooth := hf
  locallyFinite_impulse := fun _ ↦ ⟨1, zero_lt_one, by simp⟩

@[simp] theorem ofPwSmooth_reg (f : ℝ → ℝ) (hf : IsPwSmooth f) :
    (ofPwSmooth f hf).reg = f := by rfl

@[simp] theorem ofPwSmooth_impulse (f : ℝ → ℝ) (hf : IsPwSmooth f) :
    (ofPwSmooth f hf).impulse = 0 := by rfl

/-- Shift an impulse `p : ℕ →₀ ℝ` at time `t` by one derivative order
($\delta_t^{(k)} \mapsto \delta_t^{(k+1)}$). -/
noncomputable def shiftImpulse (p : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  p.mapDomain Nat.succ

@[simp]
theorem shiftImpulse_zero (p : ℕ →₀ ℝ) : shiftImpulse p 0 = 0 := by
  rw [shiftImpulse, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨k, hk⟩
  exact Nat.succ_ne_zero k hk

@[simp]
theorem shiftImpulse_succ (p : ℕ →₀ ℝ) (k : ℕ) : shiftImpulse p (k + 1) = p k := by
  rw [shiftImpulse, Finsupp.mapDomain_apply]
  simpa [Finsupp.single_apply, Finsupp.sum] using (Eq.symm : p k = 0 → 0 = p k)

@[simp]
theorem shiftImpulse_zero_map : shiftImpulse 0 = 0 :=
  Finsupp.mapDomain_zero

theorem shiftImpulse_add (p q : ℕ →₀ ℝ) :
    shiftImpulse (p + q) = shiftImpulse p + shiftImpulse q :=
  Finsupp.mapDomain_add

theorem shiftImpulse_smul (c : ℝ) (p : ℕ →₀ ℝ) :
    shiftImpulse (c • p) = c • shiftImpulse p :=
  Finsupp.mapDomain_smul c p

/-- The distributional derivative $\dot{\mathcal{D}}$ of $\mathcal{D} \in
\mathscr{D}'_{pw\mathscr{C}^{\infty}}$ (Trenn 2009): its regular part is `pwDeriv D.reg`, and its
impulsive part at `t` adds the jump `(D.reg t - leftLim D.reg t) δ_t` to the shifted impulse
`shiftImpulse (D.impulse t)`. -/
noncomputable def deriv (D : PwSmoothDist) : PwSmoothDist where
  reg := pwDeriv D.reg
  impulse t := Finsupp.single 0 (D.reg t - leftLim D.reg t) + shiftImpulse (D.impulse t)
  reg_pwSmooth := D.reg_pwSmooth.isPwSmooth_pwDeriv
  locallyFinite_impulse := fun t ↦ by
    rcases D.reg_pwSmooth.locallyFinite_jump t with ⟨ε₁, hε₁, hfin₁⟩
    rcases D.locallyFinite_impulse t with ⟨ε₂, hε₂, hfin₂⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (hfin₁.union hfin₂).subset ?_⟩
    intro s ⟨hsIoo, hsNe⟩
    have hs₁ : s ∈ Ioo (t - ε₁) (t + ε₁) :=
      ⟨by linarith [hsIoo.1, min_le_left ε₁ ε₂], by linarith [hsIoo.2, min_le_left ε₁ ε₂]⟩
    have hs₂ : s ∈ Ioo (t - ε₂) (t + ε₂) :=
      ⟨by linarith [hsIoo.1, min_le_right ε₁ ε₂], by linarith [hsIoo.2, min_le_right ε₁ ε₂]⟩
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and, not_not] at hnot
    have hjump : D.reg s - leftLim D.reg s = 0 := sub_eq_zero.mpr (hnot.1 hs₁)
    have himp : D.impulse s = 0 := hnot.2 hs₂
    exact hsNe (by simp [hjump, himp])

@[simp]
theorem deriv_reg (D : PwSmoothDist) : D.deriv.reg = pwDeriv D.reg := by rfl

@[simp]
theorem deriv_impulse_zero (D : PwSmoothDist) (t : ℝ) :
    D.deriv.impulse t 0 = D.reg t - leftLim D.reg t := by
  have h : D.deriv.impulse t =
      Finsupp.single 0 (D.reg t - leftLim D.reg t) + shiftImpulse (D.impulse t) := rfl
  rw [h]
  simp

@[simp]
theorem deriv_impulse_succ (D : PwSmoothDist) (t : ℝ) (k : ℕ) :
    D.deriv.impulse t (k + 1) = D.impulse t k := by
  have h : D.deriv.impulse t =
      Finsupp.single 0 (D.reg t - leftLim D.reg t) + shiftImpulse (D.impulse t) := rfl
  rw [h]
  simp

@[simp]
theorem deriv_zero : (0 : PwSmoothDist).deriv = 0 := by
  ext t k
  · exact pwDeriv_zero t
  · cases k <;> simp

@[simp]
theorem deriv_add (D₁ D₂ : PwSmoothDist) : (D₁ + D₂).deriv = D₁.deriv + D₂.deriv := by
  ext t k
  · exact D₁.reg_pwSmooth.pwDeriv_add D₂.reg_pwSmooth t
  · cases k with
    | zero =>
      simp only [deriv_impulse_zero, add_reg, add_impulse, Finsupp.add_apply, Pi.add_apply]
      rw [D₁.reg_pwSmooth.leftLim_add D₂.reg_pwSmooth t]
      ring
    | succ k =>
      simp

@[simp]
theorem deriv_smul (c : ℝ) (D : PwSmoothDist) : (c • D).deriv = c • D.deriv := by
  ext t k
  · exact D.reg_pwSmooth.pwDeriv_smul c t
  · cases k with
    | zero =>
      simp only [deriv_impulse_zero, smul_reg, smul_impulse, Finsupp.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [D.reg_pwSmooth.leftLim_smul c t]
      ring
    | succ k =>
      simp

@[simp]
theorem deriv_neg (D : PwSmoothDist) : (-D).deriv = -D.deriv := by
  change ((-1 : ℝ) • D).deriv = (-1 : ℝ) • D.deriv
  exact deriv_smul (-1) D

@[simp]
theorem deriv_sub (D₁ D₂ : PwSmoothDist) : (D₁ - D₂).deriv = D₁.deriv - D₂.deriv := by
  change (D₁ + -D₂).deriv = D₁.deriv + -D₂.deriv
  rw [deriv_add, deriv_neg]

@[simp]
theorem deriv_sum {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDist) :
    (∑ i ∈ s, f i).deriv = ∑ i ∈ s, (f i).deriv := by
  classical
  induction s using Finset.induction_on with
  | empty => exact deriv_zero
  | @insert a s ha ih => rw [Finset.sum_insert ha, deriv_add, ih, Finset.sum_insert ha]

/-- Distributional equality on $[0, \infty)$ ($\mathcal{D}_1|_{[0, \infty)} =
\mathcal{D}_2|_{[0, \infty)}$, Trenn 2013): both the regular function part and the impulsive part
agree at all $t \ge 0$. -/
def EqOnIciZero (D₁ D₂ : PwSmoothDist) : Prop :=
  (∀ t ≥ 0, D₁.reg t = D₂.reg t) ∧ (∀ t ≥ 0, D₁.impulse t = D₂.impulse t)

@[simp]
theorem eqOnIciZero_iff (D₁ D₂ : PwSmoothDist) :
    EqOnIciZero D₁ D₂ ↔
      (∀ t ≥ 0, D₁.reg t = D₂.reg t) ∧ (∀ t ≥ 0, D₁.impulse t = D₂.impulse t) :=
  Iff.rfl

theorem EqOnIciZero.refl (D : PwSmoothDist) : EqOnIciZero D D :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem EqOnIciZero.symm {D₁ D₂ : PwSmoothDist} (h : EqOnIciZero D₁ D₂) :
    EqOnIciZero D₂ D₁ :=
  ⟨fun t ht ↦ (h.1 t ht).symm, fun t ht ↦ (h.2 t ht).symm⟩

theorem EqOnIciZero.trans {D₁ D₂ D₃ : PwSmoothDist}
    (h₁₂ : EqOnIciZero D₁ D₂) (h₂₃ : EqOnIciZero D₂ D₃) :
    EqOnIciZero D₁ D₃ :=
  ⟨fun t ht ↦ (h₁₂.1 t ht).trans (h₂₃.1 t ht),
   fun t ht ↦ (h₁₂.2 t ht).trans (h₂₃.2 t ht)⟩

end PwSmoothDist

/-! ### Dirac delta impulses, Heaviside step, and convolution formula (16) -/

/-- The $j$-th distributional derivative $\delta_s^{(j)}$ of the Dirac delta distribution at
time $s \in \mathbb{R}$. -/
noncomputable def diracImpulse (s : ℝ) (j : ℕ) : PwSmoothDist where
  reg := 0
  impulse t := if t = s then Finsupp.single j 1 else 0
  reg_pwSmooth := isPwSmooth_zero
  locallyFinite_impulse := fun _ ↦ by
    refine ⟨1, zero_lt_one, (finite_singleton s).subset ?_⟩
    intro u ⟨_, huNe⟩
    by_contra hus
    have hus' : u ≠ s := by simpa using hus
    exact huNe (by simp [hus'])

@[simp] theorem diracImpulse_reg (s : ℝ) (j : ℕ) : (diracImpulse s j).reg = 0 := by rfl

@[simp]
theorem diracImpulse_impulse_same (s : ℝ) (j : ℕ) :
    (diracImpulse s j).impulse s = Finsupp.single j 1 := by
  change (if s = s then Finsupp.single j 1 else 0) = _
  simp

@[simp]
theorem diracImpulse_impulse_ne {s t : ℝ} (h : t ≠ s) (j : ℕ) :
    (diracImpulse s j).impulse t = 0 := by
  change (if t = s then Finsupp.single j 1 else 0) = 0
  simp [h]

theorem diracImpulse_impulse_apply (s : ℝ) (j : ℕ) (t : ℝ) (k : ℕ) :
    (diracImpulse s j).impulse t k = if t = s ∧ j = k then 1 else 0 := by
  change (if t = s then Finsupp.single j (1 : ℝ) else 0) k = _
  by_cases hts : t = s
  · subst hts
    simp [Finsupp.single_apply]
  · simp [hts]

/-- The distributional derivative of $\delta_s^{(j)}$ is $\delta_s^{(j+1)}$. -/
@[simp]
theorem diracImpulse_deriv (s : ℝ) (j : ℕ) :
    (diracImpulse s j).deriv = diracImpulse s (j + 1) := by
  ext t k
  · exact pwDeriv_zero t
  · cases k with
    | zero =>
      simp [diracImpulse_impulse_apply]
    | succ k =>
      simp [diracImpulse_impulse_apply]

/-- The shifted Heaviside step distribution $\mathbf{1}_{[s, \infty)}$ at $s \in \mathbb{R}$. -/
noncomputable def heavisideDist (s : ℝ) : PwSmoothDist :=
  PwSmoothDist.ofPwSmooth (fun t ↦ if t < s then 0 else 1)
    (isPwSmooth_ite s contDiff_const contDiff_const)

@[simp]
theorem heavisideDist_reg (s t : ℝ) :
    (heavisideDist s).reg t = if t < s then 0 else 1 := by rfl

@[simp]
theorem heavisideDist_impulse (s : ℝ) : (heavisideDist s).impulse = 0 := by rfl

/-- The distributional derivative of the shifted Heaviside step $\mathbf{1}_{[s, \infty)}$ is
the Dirac delta $\delta_s = \delta_s^{(0)}$. -/
@[simp]
theorem heavisideDist_deriv (s : ℝ) : (heavisideDist s).deriv = diracImpulse s 0 := by
  have hreg : (heavisideDist s).reg = fun u ↦ if u < s then (0 : ℝ) else 1 := rfl
  ext t k
  · change pwDeriv (fun u ↦ if u < s then (0 : ℝ) else 1) t = 0
    rcases lt_or_ge t s with hts | hts
    · rw [pwDeriv_eq_of_eqOn_Ico hts (differentiableAt_const (0 : ℝ))]
      · exact deriv_const t (0 : ℝ)
      · intro u hu
        simp [hu.2]
    · rw [pwDeriv_eq_of_eqOn_Ico (lt_add_one t) (differentiableAt_const (1 : ℝ))]
      · exact deriv_const t (1 : ℝ)
      · intro u hu
        simp [not_lt.mpr (hts.trans hu.1)]
  · cases k with
    | zero =>
      simp only [PwSmoothDist.deriv_impulse_zero, diracImpulse_impulse_apply, and_true]
      rw [hreg]
      rcases lt_trichotomy t s with hts | rfl | hts
      · have hne : t ≠ s := ne_of_lt hts
        have hfl : leftLim (fun u ↦ if u < s then (0 : ℝ) else 1) t = 0 := by
          refine leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const ?_
          intro u hu
          simp [hu.2.trans hts]
        simp [hts, hne, hfl]
      · have hfl : leftLim (fun u ↦ if u < t then (0 : ℝ) else 1) t = 0 := by
          refine leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const ?_
          intro u hu
          simp [hu.2]
        simp [hfl]
      · have hne : t ≠ s := ne_of_gt hts
        have hnot : ¬ t < s := not_lt.mpr (le_of_lt hts)
        have hfl : leftLim (fun u ↦ if u < s then (0 : ℝ) else 1) t = 1 := by
          refine leftLim_eq_of_eqOn_Ioo (sub_pos.mpr hts) continuousAt_const ?_
          intro u hu
          simp [not_lt.mpr (le_of_lt (by linarith [hu.1] : s < u))]
        simp [hnot, hne, hfl]
    | succ k =>
      simp [diracImpulse_impulse_apply]

/-- The truncated polynomial step distribution $\frac{(t - s)^k}{k!} \mathbf{1}_{[s, \infty)}(t)$
in $\mathscr{D}'_{pw\mathscr{C}^{\infty}}$. -/
noncomputable def polyStepDist (s : ℝ) (k : ℕ) : PwSmoothDist :=
  PwSmoothDist.ofPwSmooth
    (fun t ↦ if t < s then 0 else (t - s) ^ k / (k.factorial : ℝ))
    (isPwSmooth_ite s contDiff_const
      (((contDiff_id.sub contDiff_const).pow k).div_const (k.factorial : ℝ)))

@[simp]
theorem polyStepDist_reg (s : ℝ) (k : ℕ) (t : ℝ) :
    (polyStepDist s k).reg t = if t < s then 0 else (t - s) ^ k / (k.factorial : ℝ) := by rfl

@[simp]
theorem polyStepDist_impulse (s : ℝ) (k : ℕ) : (polyStepDist s k).impulse = 0 := by rfl

@[simp]
theorem polyStepDist_zero (s : ℝ) : polyStepDist s 0 = heavisideDist s := by
  ext t k
  · simp [polyStepDist, heavisideDist]
  · rfl

/-- The distributional derivative of $\frac{(t - s)^{k+1}}{(k+1)!}\mathbf{1}_{[s, \infty)}(t)$ is
$\frac{(t - s)^k}{k!}\mathbf{1}_{[s, \infty)}(t)$. -/
@[simp]
theorem polyStepDist_deriv_succ (s : ℝ) (k : ℕ) :
    (polyStepDist s (k + 1)).deriv = polyStepDist s k := by
  let g : ℝ → ℝ := fun u ↦ (u - s) ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((u - s) ^ k / (k.factorial : ℝ)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - s) 1 u := (hasDerivAt_id u).sub_const s
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - s) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (u - s) ^ k * 1) u :=
      h1.pow (k + 1)
    have h3 : HasDerivAt g ((((k + 1 : ℕ) : ℝ) * (u - s) ^ k * 1) / ((k + 1).factorial : ℝ)) u :=
      h2.div_const ((k + 1).factorial : ℝ)
    convert h3 using 1
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac]
    field_simp [hk1]
  have hreg : (polyStepDist s (k + 1)).reg = fun u ↦ if u < s then 0 else g u := rfl
  ext t j
  · simp only [PwSmoothDist.deriv_reg, polyStepDist_reg]
    rw [hreg]
    rcases lt_or_ge t s with hts | hts
    · rw [pwDeriv_eq_of_eqOn_Ico hts (differentiableAt_const (0 : ℝ))]
      · simp [hts]
      · intro u hu
        simp [hu.2]
    · rw [pwDeriv_eq_of_eqOn_Ico (lt_add_one t) (hg_deriv t).differentiableAt]
      · rw [(hg_deriv t).deriv]
        simp [not_lt.mpr hts]
      · intro u hu
        simp [not_lt.mpr (hts.trans hu.1)]
  · cases j with
    | zero =>
      simp only [PwSmoothDist.deriv_impulse_zero, polyStepDist_impulse, Pi.zero_apply,
        Finsupp.zero_apply]
      rw [hreg]
      rcases lt_trichotomy t s with hts | rfl | hts
      · have hfl : leftLim (fun u ↦ if u < s then 0 else g u) t = 0 := by
          refine leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const ?_
          intro u hu
          simp [hu.2.trans hts]
        simp [hts, hfl]
      · have hfl : leftLim (fun u ↦ if u < t then 0 else g u) t = 0 := by
          refine leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const ?_
          intro u hu
          simp [hu.2]
        simp [hfl, g]
      · have hnot : ¬ t < s := not_lt.mpr (le_of_lt hts)
        have hfl : leftLim (fun u ↦ if u < s then 0 else g u) t = g t := by
          refine leftLim_eq_of_eqOn_Ioo (sub_pos.mpr hts) (hg_deriv t).continuousAt ?_
          intro u hu
          simp [not_lt.mpr (le_of_lt (by linarith [hu.1] : s < u))]
        simp [hnot, hfl]
    | succ j =>
      simp

/-- The convolution $\int_0^t \frac{(t - \tau)^i}{i!} \delta_s^{(j)}\,{\rm d}\tau$ on $[0, \infty)$
for $s \ge 0$, given by Equation (16) (, `main.tex:309-312`):
for $j \le i$ it equals $\frac{(t - s)^{i - j}}{(i - j)!} \mathbf{1}_{[s, \infty)}(t)$, and for
$j > i$ it equals $\delta_s^{(j - i - 1)}$. -/
noncomputable def polyConvDirac (s : ℝ) (i j : ℕ) : PwSmoothDist :=
  if j ≤ i then polyStepDist s (i - j) else diracImpulse s (j - i - 1)

theorem polyConvDirac_def (s : ℝ) (i j : ℕ) :
    polyConvDirac s i j =
      if j ≤ i then polyStepDist s (i - j) else diracImpulse s (j - i - 1) := by rfl

/-- Equation (16) (, `main.tex:309-312`), regular branch $j \le i$:
$\int_0^t \frac{(t - \tau)^i}{i!} \delta_s^{(j)}\,{\rm d}\tau = \frac{(t - s)^{i - j}}{(i - j)!}$
on $[s, \infty)$. -/
theorem polyConvDirac_of_le (s : ℝ) {i j : ℕ} (hij : j ≤ i) :
    polyConvDirac s i j = polyStepDist s (i - j) := by
  simp [polyConvDirac, hij]

/-- Equation (16) (, `main.tex:309-312`), impulsive branch $i < j$:
$\int_0^t \frac{(t - \tau)^i}{i!} \delta_s^{(j)}\,{\rm d}\tau = \delta_s^{(j - i - 1)}$. -/
theorem polyConvDirac_of_gt (s : ℝ) {i j : ℕ} (hij : i < j) :
    polyConvDirac s i j = diracImpulse s (j - i - 1) := by
  simp [polyConvDirac, not_le.mpr hij]

/-- Distributional derivative of `polyConvDirac s 0 j` is $\delta_s^{(j)}$. -/
@[simp]
theorem polyConvDirac_deriv_zero (s : ℝ) (j : ℕ) :
    (polyConvDirac s 0 j).deriv = diracImpulse s j := by
  cases j with
  | zero =>
    simp [polyConvDirac]
  | succ j =>
    simp [polyConvDirac]

/-- Distributional derivative of `polyConvDirac s (i + 1) j` is `polyConvDirac s i j`. -/
@[simp]
theorem polyConvDirac_deriv_succ (s : ℝ) (i j : ℕ) :
    (polyConvDirac s (i + 1) j).deriv = polyConvDirac s i j := by
  rcases lt_trichotomy j (i + 1) with hlt | rfl | hgt
  · have hle : j ≤ i := Nat.lt_succ_iff.mp hlt
    rw [polyConvDirac_of_le s (Nat.le_succ_of_le hle), polyConvDirac_of_le s hle]
    have hsub : i + 1 - j = (i - j) + 1 := by omega
    rw [hsub, polyStepDist_deriv_succ]
  · rw [polyConvDirac_of_le s (le_refl _), polyConvDirac_of_gt s (Nat.lt_succ_self i)]
    simp
  · have hgt' : i < j := lt_trans (Nat.lt_succ_self i) hgt
    rw [polyConvDirac_of_gt s hgt, polyConvDirac_of_gt s hgt', diracImpulse_deriv]
    congr 1
    omega

/-- At $t = s$, the impulsive part of `polyConvDirac s i j` is $\delta_s^{(j - i - 1)}$ when
$i < j$, and $0$ when $j \le i$. -/
theorem polyConvDirac_impulse_same (s : ℝ) (i j : ℕ) :
    (polyConvDirac s i j).impulse s =
      if j ≤ i then 0 else Finsupp.single (j - i - 1) 1 := by
  by_cases hij : j ≤ i
  · simp [polyConvDirac, hij]
  · simp [polyConvDirac, hij]

/-- At any $t \neq s$, the impulsive part of `polyConvDirac s i j` vanishes. -/
theorem polyConvDirac_impulse_ne {s t : ℝ} (h : t ≠ s) (i j : ℕ) :
    (polyConvDirac s i j).impulse t = 0 := by
  by_cases hij : j ≤ i
  · simp [polyConvDirac, hij]
  · simp [polyConvDirac, hij, h]

/-! ### Multivariable linear descriptor systems and partial impulse observability -/

/-- Matrix action on a vector of piecewise-smooth distributions
$x \in (\mathscr{D}'_{pw\mathscr{C}^{\infty}})^n$. -/
noncomputable def distVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) : Fin m → PwSmoothDist :=
  fun i ↦ ∑ j : Fin n, M i j • x j

theorem distVec_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) (i : Fin m) :
    distVec M x i = ∑ j : Fin n, M i j • x j := by rfl

@[simp]
theorem distVec_reg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) (i : Fin m) (t : ℝ) :
    (distVec M x i).reg t = (M *ᵥ fun j ↦ (x j).reg t) i := by
  simp [distVec, mulVec, dotProduct]

@[simp]
theorem distVec_impulse {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) (i : Fin m) (t : ℝ) (k : ℕ) :
    (distVec M x i).impulse t k = (M *ᵥ fun j ↦ (x j).impulse t k) i := by
  simp [distVec, mulVec, dotProduct]

@[simp]
theorem distVec_deriv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) (i : Fin m) :
    (distVec M x i).deriv = distVec M (fun j ↦ (x j).deriv) i := by
  simp [distVec, PwSmoothDist.deriv_sum, PwSmoothDist.deriv_smul]

@[simp]
theorem distVec_one {n : ℕ} (x : Fin n → PwSmoothDist) :
    distVec (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i t k
  · simp
  · simp

@[simp]
theorem distVec_zero_matrix {m n : ℕ} (x : Fin n → PwSmoothDist) :
    distVec (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext i t k <;> simp

@[simp]
theorem distVec_zero_vec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    distVec M (0 : Fin n → PwSmoothDist) = 0 := by
  ext i t k <;> simp [mulVec, dotProduct]

theorem distVec_mul {l m n : ℕ} (M₁ : Matrix (Fin l) (Fin m) ℝ)
    (M₂ : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → PwSmoothDist) :
    distVec (M₁ * M₂) x = distVec M₁ (distVec M₂ x) := by
  ext i t k
  · simp [mulVec_mulVec]
  · simp [mulVec_mulVec]

/-- A piecewise-smooth distribution vector $x \in (\mathscr{D}'_{pw\mathscr{C}^{\infty}})^n$
satisfies the homogeneous descriptor equation $\mathscr{E}\dot{x} = \mathscr{A}x$ on $[0, \infty)$
(Equation 3, , `main.tex:126-129`). -/
def SatisfiesDescriptorSysOnIciZero {m n : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → PwSmoothDist) : Prop :=
  ∀ i : Fin m, PwSmoothDist.EqOnIciZero (distVec E (fun j ↦ (x j).deriv) i) (distVec A x i)

theorem satisfiesDescriptorSysOnIciZero_iff {m n : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → PwSmoothDist) :
    SatisfiesDescriptorSysOnIciZero E A x ↔
      ∀ i : Fin m, PwSmoothDist.EqOnIciZero (distVec E (fun j ↦ (x j).deriv) i) (distVec A x i) :=
  Iff.rfl

/-- The ITP-behavior $\mathscr{B}$ of the linear time-invariant multivariable descriptor system (1)
(, `main.tex:78-84` and `main.tex:105`): the set of all triples
$(x, y, z) \in (\mathscr{D}'_{pw\mathscr{C}^{\infty}})^{n + p + r}$ satisfying
$E\dot{x} = Ax$, $y = Cx$, and $z = Lx$ on $[0, \infty)$. -/
def itpBehavior {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    Set ((Fin n → PwSmoothDist) × (Fin p → PwSmoothDist) × (Fin r → PwSmoothDist)) :=
  { w | SatisfiesDescriptorSysOnIciZero E A w.1 ∧
        (∀ i : Fin p, PwSmoothDist.EqOnIciZero (w.2.1 i) (distVec C w.1 i)) ∧
        (∀ i : Fin r, PwSmoothDist.EqOnIciZero (w.2.2 i) (distVec L w.1 i)) }

@[simp]
theorem mem_itpBehavior_iff {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) (y : Fin p → PwSmoothDist) (z : Fin r → PwSmoothDist) :
    (x, y, z) ∈ itpBehavior E A C L ↔
      SatisfiesDescriptorSysOnIciZero E A x ∧
      (∀ i : Fin p, PwSmoothDist.EqOnIciZero (y i) (distVec C x i)) ∧
      (∀ i : Fin r, PwSmoothDist.EqOnIciZero (z i) (distVec L x i)) :=
  Iff.rfl

/-- Definition 1 (, `main.tex:89-91`) and Definition 2 (`main.tex:111-116`):
The descriptor system (1) or the triplet $(E, A, C)$ is *partially impulse observable with respect
to $L$* if for all $(x, y, z) \in \mathscr{B}$,
$(\forall t \ge 0: y[t] = 0) \implies (\forall t \ge 0: z[t] = 0)$. -/
def IsPartiallyImpulseObservable {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → PwSmoothDist, ∀ y : Fin p → PwSmoothDist, ∀ z : Fin r → PwSmoothDist,
    (x, y, z) ∈ itpBehavior E A C L →
    (∀ t ≥ 0, ∀ i : Fin p, (y i).impulse t = 0) →
    (∀ t ≥ 0, ∀ i : Fin r, (z i).impulse t = 0)

theorem isPartiallyImpulseObservable_def {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L =
      ∀ x : Fin n → PwSmoothDist, ∀ y : Fin p → PwSmoothDist, ∀ z : Fin r → PwSmoothDist,
        (x, y, z) ∈ itpBehavior E A C L →
        (∀ t ≥ 0, ∀ i : Fin p, (y i).impulse t = 0) →
        (∀ t ≥ 0, ∀ i : Fin r, (z i).impulse t = 0) := by rfl

/-- Equivalent characterization of partial impulse observability directly in terms of solutions
$x$ of $E\dot{x} = Ax$ on $[0, \infty)$ (Definition 1, , `main.tex:89-91`):
$y = Cx$ is impulse free on $[0, \infty)$ only if $z = Lx$ is impulse free on $[0, \infty)$. -/
theorem isPartiallyImpulseObservable_iff_forall_sol {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L ↔
      ∀ x : Fin n → PwSmoothDist,
        SatisfiesDescriptorSysOnIciZero E A x →
        (∀ t ≥ 0, ∀ i : Fin p, (distVec C x i).impulse t = 0) →
        (∀ t ≥ 0, ∀ i : Fin r, (distVec L x i).impulse t = 0) := by
  constructor
  · intro h x hx hy
    exact h x (distVec C x) (distVec L x)
      ⟨hx, fun i ↦ PwSmoothDist.EqOnIciZero.refl _, fun i ↦ PwSmoothDist.EqOnIciZero.refl _⟩ hy
  · intro h x y z ⟨hx, hy, hz⟩ hy0 t ht i
    rw [(hz i).2 t ht]
    refine h x hx (fun s hs j ↦ ?_) t ht i
    rw [← (hy j).2 s hs]
    exact hy0 s hs j

/-- Impulse observability (I-observability) of a descriptor system $(E, A, C)$ (`main.tex:194`):
every distributional solution $x$ of $E\dot{x} = Ax$ on $[0, \infty)$ whose measured output
$y = Cx$ is impulse free on $[0, \infty)$ has impulse-free semistate $x$ on $[0, \infty)$. -/
def IsImpulseObservable {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → PwSmoothDist,
    SatisfiesDescriptorSysOnIciZero E A x →
    (∀ t ≥ 0, ∀ i : Fin p, (distVec C x i).impulse t = 0) →
    (∀ t ≥ 0, ∀ j : Fin n, (x j).impulse t = 0)

theorem isImpulseObservable_def {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsImpulseObservable E A C =
      ∀ x : Fin n → PwSmoothDist,
        SatisfiesDescriptorSysOnIciZero E A x →
        (∀ t ≥ 0, ∀ i : Fin p, (distVec C x i).impulse t = 0) →
        (∀ t ≥ 0, ∀ j : Fin n, (x j).impulse t = 0) := by rfl

/-- As stated in `main.tex:194`, $(E, A, C)$ is impulse observable (I-observable) if and only if
$(E, A, C)$ is partially impulse observable with respect to $L = I_n$. -/
@[simp]
theorem isPartiallyImpulseObservable_one_iff {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C (1 : Matrix (Fin n) (Fin n) ℝ) ↔
      IsImpulseObservable E A C := by
  rw [isPartiallyImpulseObservable_iff_forall_sol, isImpulseObservable_def]
  simp

/-! ### Complex piecewise-smooth distributions over $\mathbb{C}$ -/

/-- A complex-valued piecewise-smooth distribution, represented by its real and imaginary parts
in `PwSmoothDist`. -/
@[ext]
structure PwSmoothDistC where
  /-- The real part of the complex piecewise-smooth distribution. -/
  re : PwSmoothDist
  /-- The imaginary part of the complex piecewise-smooth distribution. -/
  im : PwSmoothDist

namespace PwSmoothDistC

instance : Zero PwSmoothDistC := ⟨⟨0, 0⟩⟩
@[simp] theorem zero_re : (0 : PwSmoothDistC).re = 0 := by rfl
@[simp] theorem zero_im : (0 : PwSmoothDistC).im = 0 := by rfl
noncomputable instance : Add PwSmoothDistC := ⟨fun D₁ D₂ ↦ ⟨D₁.re + D₂.re, D₁.im + D₂.im⟩⟩
@[simp] theorem add_re (D₁ D₂ : PwSmoothDistC) : (D₁ + D₂).re = D₁.re + D₂.re := by rfl
@[simp] theorem add_im (D₁ D₂ : PwSmoothDistC) : (D₁ + D₂).im = D₁.im + D₂.im := by rfl
noncomputable instance : Neg PwSmoothDistC := ⟨fun D ↦ ⟨-D.re, -D.im⟩⟩
@[simp] theorem neg_re (D : PwSmoothDistC) : (-D).re = -D.re := by rfl
@[simp] theorem neg_im (D : PwSmoothDistC) : (-D).im = -D.im := by rfl
noncomputable instance : Sub PwSmoothDistC := ⟨fun D₁ D₂ ↦ ⟨D₁.re - D₂.re, D₁.im - D₂.im⟩⟩
@[simp] theorem sub_re (D₁ D₂ : PwSmoothDistC) : (D₁ - D₂).re = D₁.re - D₂.re := by rfl
@[simp] theorem sub_im (D₁ D₂ : PwSmoothDistC) : (D₁ - D₂).im = D₁.im - D₂.im := by rfl

noncomputable instance : AddCommGroup PwSmoothDistC where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

noncomputable instance : SMul ℂ PwSmoothDistC :=
  ⟨fun c D ↦ ⟨c.re • D.re - c.im • D.im, c.im • D.re + c.re • D.im⟩⟩
@[simp] theorem smul_re (c : ℂ) (D : PwSmoothDistC) :
    (c • D).re = c.re • D.re - c.im • D.im := by rfl
@[simp] theorem smul_im (c : ℂ) (D : PwSmoothDistC) :
    (c • D).im = c.im • D.re + c.re • D.im := by rfl

noncomputable instance : Module ℂ PwSmoothDistC where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext t k <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext t k <;> simp <;> ring
  add_smul r s a := by ext t k <;> simp <;> ring
  zero_smul a := by ext <;> simp

@[simp] theorem sum_re {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDistC) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical induction s using Finset.induction_on with
  | empty => rfl | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
@[simp] theorem sum_im {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDistC) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical induction s using Finset.induction_on with
  | empty => rfl | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The complex regular function part of `D : PwSmoothDistC` at time `t`. -/
def reg (D : PwSmoothDistC) (t : ℝ) : ℂ := ⟨D.re.reg t, D.im.reg t⟩

theorem reg_def (D : PwSmoothDistC) (t : ℝ) : D.reg t = ⟨D.re.reg t, D.im.reg t⟩ := by rfl
@[simp] theorem reg_re (D : PwSmoothDistC) (t : ℝ) : (D.reg t).re = D.re.reg t := by rfl
@[simp] theorem reg_im (D : PwSmoothDistC) (t : ℝ) : (D.reg t).im = D.im.reg t := by rfl
@[simp] theorem reg_zero (t : ℝ) : (0 : PwSmoothDistC).reg t = 0 := by apply Complex.ext <;> simp
@[simp] theorem reg_add (D₁ D₂ : PwSmoothDistC) (t : ℝ) :
    (D₁ + D₂).reg t = D₁.reg t + D₂.reg t := by apply Complex.ext <;> simp
@[simp] theorem reg_neg (D : PwSmoothDistC) (t : ℝ) : (-D).reg t = -D.reg t := by
  apply Complex.ext <;> simp
@[simp] theorem reg_sub (D₁ D₂ : PwSmoothDistC) (t : ℝ) :
    (D₁ - D₂).reg t = D₁.reg t - D₂.reg t := by apply Complex.ext <;> simp
@[simp] theorem reg_smul (c : ℂ) (D : PwSmoothDistC) (t : ℝ) :
    (c • D).reg t = c * D.reg t := by apply Complex.ext <;> simp [add_comm]
@[simp] theorem reg_sum {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDistC) (t : ℝ) :
    (∑ i ∈ s, f i).reg t = ∑ i ∈ s, (f i).reg t := by
  classical induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The left-hand limit `D.reg(t-)` of the complex regular part of `D` at time `t`. -/
noncomputable def leftLimReg (D : PwSmoothDistC) (t : ℝ) : ℂ :=
  ⟨leftLim D.re.reg t, leftLim D.im.reg t⟩

theorem leftLimReg_def (D : PwSmoothDistC) (t : ℝ) :
    D.leftLimReg t = ⟨leftLim D.re.reg t, leftLim D.im.reg t⟩ := by rfl
@[simp] theorem leftLimReg_re (D : PwSmoothDistC) (t : ℝ) :
    (D.leftLimReg t).re = leftLim D.re.reg t := by rfl
@[simp] theorem leftLimReg_im (D : PwSmoothDistC) (t : ℝ) :
    (D.leftLimReg t).im = leftLim D.im.reg t := by rfl
@[simp] theorem leftLimReg_zero (t : ℝ) : (0 : PwSmoothDistC).leftLimReg t = 0 := by
  apply Complex.ext <;> simp

@[simp] theorem leftLimReg_add (D₁ D₂ : PwSmoothDistC) (t : ℝ) :
    (D₁ + D₂).leftLimReg t = D₁.leftLimReg t + D₂.leftLimReg t :=
  Complex.ext (by simp [D₁.re.reg_pwSmooth.leftLim_add D₂.re.reg_pwSmooth])
    (by simp [D₁.im.reg_pwSmooth.leftLim_add D₂.im.reg_pwSmooth])
@[simp] theorem leftLimReg_neg (D : PwSmoothDistC) (t : ℝ) :
    (-D).leftLimReg t = -D.leftLimReg t := by
  have h1 : (-D.re.reg) = (-1 : ℝ) • D.re.reg := by ext s; simp
  have h2 : (-D.im.reg) = (-1 : ℝ) • D.im.reg := by ext s; simp
  exact Complex.ext
    (by rw [leftLimReg_re, neg_re, PwSmoothDist.neg_reg, h1, D.re.reg_pwSmooth.leftLim_smul]; simp)
    (by rw [leftLimReg_im, neg_im, PwSmoothDist.neg_reg, h2, D.im.reg_pwSmooth.leftLim_smul]; simp)
@[simp] theorem leftLimReg_sub (D₁ D₂ : PwSmoothDistC) (t : ℝ) :
    (D₁ - D₂).leftLimReg t = D₁.leftLimReg t - D₂.leftLimReg t := by
  rw [sub_eq_add_neg, leftLimReg_add, leftLimReg_neg, sub_eq_add_neg]
@[simp] theorem leftLimReg_smul (c : ℂ) (D : PwSmoothDistC) (t : ℝ) :
    (c • D).leftLimReg t = c * D.leftLimReg t := by
  have hre : (c • D).re.reg = c.re • D.re.reg + (-c.im) • D.im.reg := by
    ext s; simp [sub_eq_add_neg]
  have him : (c • D).im.reg = c.im • D.re.reg + c.re • D.im.reg := by ext s; simp
  apply Complex.ext
  · simp only [leftLimReg_re, leftLimReg_im, hre, Complex.mul_re]
    rw [(D.re.reg_pwSmooth.smul c.re).leftLim_add (D.im.reg_pwSmooth.smul (-c.im)),
      D.re.reg_pwSmooth.leftLim_smul, D.im.reg_pwSmooth.leftLim_smul]; ring
  · simp only [leftLimReg_re, leftLimReg_im, him, Complex.mul_im]
    rw [(D.re.reg_pwSmooth.smul c.im).leftLim_add (D.im.reg_pwSmooth.smul c.re),
      D.re.reg_pwSmooth.leftLim_smul, D.im.reg_pwSmooth.leftLim_smul]; ring
@[simp] theorem leftLimReg_sum {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDistC) (t : ℝ) :
    (∑ i ∈ s, f i).leftLimReg t = ∑ i ∈ s, (f i).leftLimReg t := by
  classical induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The complex coefficient of $\delta_t^{(k)}$ in the impulsive part of `D` at time `t`. -/
def impulse (D : PwSmoothDistC) (t : ℝ) (k : ℕ) : ℂ := ⟨D.re.impulse t k, D.im.impulse t k⟩

theorem impulse_def (D : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    D.impulse t k = ⟨D.re.impulse t k, D.im.impulse t k⟩ := by rfl
@[simp] theorem impulse_re (D : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (D.impulse t k).re = D.re.impulse t k := by rfl
@[simp] theorem impulse_im (D : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (D.impulse t k).im = D.im.impulse t k := by rfl
@[simp] theorem impulse_zero (t : ℝ) (k : ℕ) : (0 : PwSmoothDistC).impulse t k = 0 := by
  apply Complex.ext <;> simp
@[simp] theorem impulse_add (D₁ D₂ : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (D₁ + D₂).impulse t k = D₁.impulse t k + D₂.impulse t k := by apply Complex.ext <;> simp
@[simp] theorem impulse_neg (D : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (-D).impulse t k = -D.impulse t k := by apply Complex.ext <;> simp
@[simp] theorem impulse_sub (D₁ D₂ : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (D₁ - D₂).impulse t k = D₁.impulse t k - D₂.impulse t k := by apply Complex.ext <;> simp
@[simp] theorem impulse_smul (c : ℂ) (D : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (c • D).impulse t k = c * D.impulse t k := by apply Complex.ext <;> simp [add_comm]
@[simp] theorem impulse_sum {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDistC) (t : ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).impulse t k = ∑ i ∈ s, (f i).impulse t k := by
  classical induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- At any time `t`, the impulsive part of `D : PwSmoothDistC` has finitely bounded order. -/
theorem impulse_finite (D : PwSmoothDistC) (t : ℝ) :
    ∃ M : ℕ, ∀ k ≥ M, D.impulse t k = 0 := by
  classical
  let s : Finset ℕ := (D.re.impulse t).support ∪ (D.im.impulse t).support
  refine ⟨s.sup id + 1, fun k hk ↦ ?_⟩
  have h : k ∉ s := fun hm ↦ by have : k ≤ s.sup id := Finset.le_sup (f := id) hm; omega
  simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
  exact Complex.ext (by simpa using h.1) (by simpa using h.2)

/-- The distributional derivative of a complex piecewise-smooth distribution. -/
noncomputable def deriv (D : PwSmoothDistC) : PwSmoothDistC := ⟨D.re.deriv, D.im.deriv⟩

@[simp] theorem deriv_re (D : PwSmoothDistC) : D.deriv.re = D.re.deriv := by rfl
@[simp] theorem deriv_im (D : PwSmoothDistC) : D.deriv.im = D.im.deriv := by rfl
@[simp] theorem deriv_reg (D : PwSmoothDistC) (t : ℝ) :
    D.deriv.reg t = ⟨pwDeriv D.re.reg t, pwDeriv D.im.reg t⟩ := by apply Complex.ext <;> simp
@[simp] theorem deriv_impulse_zero (D : PwSmoothDistC) (t : ℝ) :
    D.deriv.impulse t 0 = D.reg t - D.leftLimReg t := by apply Complex.ext <;> simp
@[simp] theorem deriv_impulse_succ (D : PwSmoothDistC) (t : ℝ) (k : ℕ) :
    D.deriv.impulse t (k + 1) = D.impulse t k := by apply Complex.ext <;> simp
@[simp] theorem deriv_zero : (0 : PwSmoothDistC).deriv = 0 := by ext <;> simp
@[simp] theorem deriv_add (D₁ D₂ : PwSmoothDistC) : (D₁ + D₂).deriv = D₁.deriv + D₂.deriv := by
  ext <;> simp
@[simp] theorem deriv_smul (c : ℂ) (D : PwSmoothDistC) : (c • D).deriv = c • D.deriv := by
  ext <;> simp
@[simp] theorem deriv_neg (D : PwSmoothDistC) : (-D).deriv = -D.deriv := by ext <;> simp
@[simp] theorem deriv_sub (D₁ D₂ : PwSmoothDistC) : (D₁ - D₂).deriv = D₁.deriv - D₂.deriv := by
  ext <;> simp
@[simp] theorem deriv_sum {ι : Type*} (s : Finset ι) (f : ι → PwSmoothDistC) :
    (∑ i ∈ s, f i).deriv = ∑ i ∈ s, (f i).deriv := by
  classical induction s using Finset.induction_on with
  | empty => exact deriv_zero
  | @insert a s ha ih => rw [Finset.sum_insert ha, deriv_add, ih, Finset.sum_insert ha]

/-- Embed a real piecewise-smooth distribution into `PwSmoothDistC`. -/
def ofReal (D : PwSmoothDist) : PwSmoothDistC := ⟨D, 0⟩

@[simp] theorem ofReal_re (D : PwSmoothDist) : (ofReal D).re = D := by rfl
@[simp] theorem ofReal_im (D : PwSmoothDist) : (ofReal D).im = 0 := by rfl
@[simp] theorem ofReal_zero : ofReal 0 = 0 := by rfl
@[simp] theorem ofReal_add (D₁ D₂ : PwSmoothDist) : ofReal (D₁ + D₂) = ofReal D₁ + ofReal D₂ := by
  ext <;> simp
@[simp] theorem ofReal_neg (D : PwSmoothDist) : ofReal (-D) = -ofReal D := by ext <;> simp
@[simp] theorem ofReal_sub (D₁ D₂ : PwSmoothDist) : ofReal (D₁ - D₂) = ofReal D₁ - ofReal D₂ := by
  ext <;> simp
theorem ofReal_smul (c : ℝ) (D : PwSmoothDist) :
    (c : ℂ) • ofReal D = ofReal (c • D) := by ext <;> simp
@[simp] theorem ofReal_deriv (D : PwSmoothDist) : (ofReal D).deriv = ofReal D.deriv := by
  ext <;> simp
@[simp] theorem ofReal_reg (D : PwSmoothDist) (t : ℝ) : (ofReal D).reg t = (D.reg t : ℂ) := by
  apply Complex.ext <;> simp
@[simp] theorem ofReal_leftLimReg (D : PwSmoothDist) (t : ℝ) :
    (ofReal D).leftLimReg t = (leftLim D.reg t : ℂ) := by apply Complex.ext <;> simp
@[simp] theorem ofReal_impulse (D : PwSmoothDist) (t : ℝ) (k : ℕ) :
    (ofReal D).impulse t k = (D.impulse t k : ℂ) := by apply Complex.ext <;> simp

/-- Equality of two complex piecewise-smooth distributions on `[0, ∞)`. -/
def EqOnIciZero (D₁ D₂ : PwSmoothDistC) : Prop :=
  D₁.re.EqOnIciZero D₂.re ∧ D₁.im.EqOnIciZero D₂.im

theorem eqOnIciZero_def (D₁ D₂ : PwSmoothDistC) :
    EqOnIciZero D₁ D₂ = (D₁.re.EqOnIciZero D₂.re ∧ D₁.im.EqOnIciZero D₂.im) := by rfl
theorem EqOnIciZero.refl (D : PwSmoothDistC) : EqOnIciZero D D :=
  ⟨PwSmoothDist.EqOnIciZero.refl _, PwSmoothDist.EqOnIciZero.refl _⟩
theorem EqOnIciZero.symm {D₁ D₂ : PwSmoothDistC} (h : EqOnIciZero D₁ D₂) :
    EqOnIciZero D₂ D₁ := ⟨h.1.symm, h.2.symm⟩
theorem EqOnIciZero.trans {D₁ D₂ D₃ : PwSmoothDistC}
    (h₁₂ : EqOnIciZero D₁ D₂) (h₂₃ : EqOnIciZero D₂ D₃) : EqOnIciZero D₁ D₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

theorem eqOnIciZero_iff_reg_impulse (D₁ D₂ : PwSmoothDistC) :
    EqOnIciZero D₁ D₂ ↔
      (∀ t ≥ 0, D₁.reg t = D₂.reg t) ∧ (∀ t ≥ 0, ∀ k : ℕ, D₁.impulse t k = D₂.impulse t k) := by
  rw [eqOnIciZero_def, PwSmoothDist.eqOnIciZero_iff, PwSmoothDist.eqOnIciZero_iff]
  constructor
  · rintro ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩
    exact ⟨fun t ht ↦ Complex.ext (hre1 t ht) (him1 t ht),
      fun t ht k ↦ Complex.ext (congrArg (· k) (hre2 t ht)) (congrArg (· k) (him2 t ht))⟩
  · rintro ⟨hreg, himp⟩
    exact ⟨⟨fun t ht ↦ congrArg Complex.re (hreg t ht),
            fun t ht ↦ Finsupp.ext fun k ↦ congrArg Complex.re (himp t ht k)⟩,
           ⟨fun t ht ↦ congrArg Complex.im (hreg t ht),
            fun t ht ↦ Finsupp.ext fun k ↦ congrArg Complex.im (himp t ht k)⟩⟩

end PwSmoothDistC

/-- Complex shifted Dirac delta derivative $\delta_s^{(j)}$. -/
noncomputable def diracImpulseC (s : ℝ) (j : ℕ) : PwSmoothDistC :=
  PwSmoothDistC.ofReal (diracImpulse s j)

@[simp] theorem diracImpulseC_reg (s : ℝ) (j : ℕ) (t : ℝ) : (diracImpulseC s j).reg t = 0 := by
  simp [diracImpulseC]
@[simp] theorem diracImpulseC_leftLimReg (s : ℝ) (j : ℕ) (t : ℝ) :
    (diracImpulseC s j).leftLimReg t = 0 := by simp [diracImpulseC]
@[simp] theorem diracImpulseC_impulse (s : ℝ) (j : ℕ) (t : ℝ) (k : ℕ) :
    (diracImpulseC s j).impulse t k = if t = s ∧ j = k then 1 else 0 := by
  simp only [diracImpulseC, PwSmoothDistC.ofReal_impulse, diracImpulse_impulse_apply]
  split_ifs <;> simp
@[simp] theorem diracImpulseC_deriv (s : ℝ) (j : ℕ) :
    (diracImpulseC s j).deriv = diracImpulseC s (j + 1) := by simp [diracImpulseC]

/-- Complex convolution $\int_0^t \frac{(t - \tau)^i}{i!} \delta_s^{(j)}\,{\rm d}\tau$
(Equation 16, ). -/
noncomputable def polyConvDiracC (s : ℝ) (i j : ℕ) : PwSmoothDistC :=
  PwSmoothDistC.ofReal (polyConvDirac s i j)

@[simp] theorem polyConvDiracC_deriv_zero (s : ℝ) (j : ℕ) :
    (polyConvDiracC s 0 j).deriv = diracImpulseC s j := by simp [polyConvDiracC, diracImpulseC]
@[simp] theorem polyConvDiracC_deriv_succ (s : ℝ) (i j : ℕ) :
    (polyConvDiracC s (i + 1) j).deriv = polyConvDiracC s i j := by simp [polyConvDiracC]
@[simp] theorem polyConvDiracC_impulse_same (s : ℝ) (i j k : ℕ) :
    (polyConvDiracC s i j).impulse s k =
      if j ≤ i then 0 else if j - i - 1 = k then 1 else 0 := by
  simp only [polyConvDiracC, PwSmoothDistC.ofReal_impulse, polyConvDirac_impulse_same]
  by_cases hij : j ≤ i
  · simp [hij]
  · simp only [hij, ↓reduceIte, Finsupp.single_apply]; split_ifs <;> simp
@[simp] theorem polyConvDiracC_impulse_ne {s t : ℝ} (h : t ≠ s) (i j k : ℕ) :
    (polyConvDiracC s i j).impulse t k = 0 := by
  simp [polyConvDiracC, polyConvDirac_impulse_ne h]

/-- The negative-half-line indicator distribution $\mathbf{1}_{(-\infty, 0)}$ in `PwSmoothDistC`:
`1` on `(-∞, 0)`, `0` on `[0, ∞)`, with left limit `1` at `0` and derivative $-\delta_0$. -/
noncomputable def negHeavisideC : PwSmoothDistC :=
  PwSmoothDistC.ofReal (PwSmoothDist.ofPwSmooth (fun t ↦ if t < 0 then 1 else 0)
    (isPwSmooth_ite 0 contDiff_const contDiff_const))

@[simp] theorem negHeavisideC_reg (t : ℝ) :
    negHeavisideC.reg t = if t < 0 then 1 else 0 := by
  simp only [negHeavisideC, PwSmoothDistC.ofReal_reg, PwSmoothDist.ofPwSmooth_reg]
  split_ifs <;> simp
@[simp] theorem negHeavisideC_impulse (t : ℝ) (k : ℕ) :
    negHeavisideC.impulse t k = 0 := by simp [negHeavisideC]
@[simp] theorem negHeavisideC_leftLimReg_zero : negHeavisideC.leftLimReg 0 = 1 := by
  simp only [negHeavisideC, PwSmoothDistC.ofReal_leftLimReg, PwSmoothDist.ofPwSmooth_reg]
  have hlim : leftLim (fun t : ℝ ↦ if t < 0 then (1 : ℝ) else 0) 0 = 1 :=
    leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const (fun s hs ↦ by simp [hs.2])
  simp [hlim]

@[simp] theorem negHeavisideC_deriv : negHeavisideC.deriv = -diracImpulseC 0 0 := by
  let c1 : PwSmoothDist := PwSmoothDist.ofPwSmooth (fun _ ↦ (1 : ℝ)) (isPwSmooth_const 1)
  have hc1 : c1.deriv = 0 := by
    ext t k
    · simp only [PwSmoothDist.deriv_reg, PwSmoothDist.zero_reg, Pi.zero_apply]
      rw [pwDeriv_eq_of_eqOn_Ico (f := c1.reg) (g := fun _ ↦ (1 : ℝ)) (lt_add_one t)
        (differentiableAt_const 1) (fun _ _ ↦ by simp [c1]), deriv_const]
    · cases k with
      | zero => simp [c1, leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const (fun _ _ ↦ rfl)]
      | succ k => simp [c1]
  have hsub : PwSmoothDist.ofPwSmooth (fun t ↦ if t < 0 then 1 else 0)
      (isPwSmooth_ite 0 contDiff_const contDiff_const) = c1 - heavisideDist 0 := by
    ext t k
    · simp only [PwSmoothDist.ofPwSmooth_reg, PwSmoothDist.sub_reg, Pi.sub_apply, c1,
        heavisideDist_reg]; split_ifs <;> norm_num
    · simp [c1]
  rw [negHeavisideC, hsub, PwSmoothDistC.ofReal_deriv, PwSmoothDist.deriv_sub, hc1,
    heavisideDist_deriv, zero_sub, PwSmoothDistC.ofReal_neg, diracImpulseC]

/-- Complex matrix action on a vector of complex piecewise-smooth distributions. -/
noncomputable def distVecC {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → PwSmoothDistC) : Fin m → PwSmoothDistC :=
  fun i ↦ ∑ j : Fin n, M i j • x j

theorem distVecC_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) : distVecC M x i = ∑ j : Fin n, M i j • x j := by rfl
@[simp] theorem distVecC_reg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) (t : ℝ) :
    (distVecC M x i).reg t = (M *ᵥ fun j ↦ (x j).reg t) i := by simp [distVecC, mulVec, dotProduct]
@[simp] theorem distVecC_leftLimReg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) (t : ℝ) :
    (distVecC M x i).leftLimReg t = (M *ᵥ fun j ↦ (x j).leftLimReg t) i := by
  simp [distVecC, mulVec, dotProduct]
@[simp] theorem distVecC_impulse {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) (t : ℝ) (k : ℕ) :
    (distVecC M x i).impulse t k = (M *ᵥ fun j ↦ (x j).impulse t k) i := by
  simp [distVecC, mulVec, dotProduct]
@[simp] theorem distVecC_deriv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) :
    (distVecC M x i).deriv = distVecC M (fun j ↦ (x j).deriv) i := by simp [distVecC]
@[simp] theorem distVecC_one {n : ℕ} (x : Fin n → PwSmoothDistC) :
    distVecC (1 : Matrix (Fin n) (Fin n) ℂ) x = x := by
  ext i t k <;> simp [distVecC, Matrix.one_apply]
@[simp] theorem distVecC_zero_matrix {m n : ℕ} (x : Fin n → PwSmoothDistC) :
    distVecC (0 : Matrix (Fin m) (Fin n) ℂ) x = 0 := by ext i t k <;> simp [distVecC]
@[simp] theorem distVecC_zero_vec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    distVecC M (0 : Fin n → PwSmoothDistC) = 0 := by ext i t k <;> simp [distVecC]
@[simp] theorem distVecC_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x y : Fin n → PwSmoothDistC) : distVecC M (x + y) = distVecC M x + distVecC M y := by
  funext i; simp [distVecC, Finset.sum_add_distrib]
@[simp] theorem distVecC_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x y : Fin n → PwSmoothDistC) : distVecC M (x - y) = distVecC M x - distVecC M y := by
  funext i; simp [distVecC, smul_sub, Finset.sum_sub_distrib]
@[simp] theorem distVecC_ofReal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDist) (i : Fin m) :
    distVecC (M.map Complex.ofReal) (fun j ↦ PwSmoothDistC.ofReal (x j)) i =
      PwSmoothDistC.ofReal (distVec M x i) := by ext t k <;> simp [distVecC, distVec_def]

@[simp] theorem distVecC_mul {l m n : ℕ} (M₁ : Matrix (Fin l) (Fin m) ℂ)
    (M₂ : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → PwSmoothDistC) :
    distVecC (M₁ * M₂) x = distVecC M₁ (distVecC M₂ x) := by
  funext i; ext t k
  · rw [← PwSmoothDistC.reg_re, ← PwSmoothDistC.reg_re]; simp [mulVec_mulVec]
  · rw [← PwSmoothDistC.impulse_re, ← PwSmoothDistC.impulse_re]; simp [mulVec_mulVec]
  · rw [← PwSmoothDistC.reg_im, ← PwSmoothDistC.reg_im]; simp [mulVec_mulVec]
  · rw [← PwSmoothDistC.impulse_im, ← PwSmoothDistC.impulse_im]; simp [mulVec_mulVec]

/-- A complex piecewise-smooth distribution vector `x` satisfies $E \dot{x} = A x$ on `[0, ∞)`. -/
def SatisfiesDescriptorSysOnIciZeroC {m n : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → PwSmoothDistC) : Prop :=
  ∀ i : Fin m, PwSmoothDistC.EqOnIciZero (distVecC E (fun j ↦ (x j).deriv) i) (distVecC A x i)

theorem satisfiesDescriptorSysOnIciZeroC_iff {m n : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → PwSmoothDistC) :
    SatisfiesDescriptorSysOnIciZeroC E A x ↔
      ∀ i : Fin m,
        PwSmoothDistC.EqOnIciZero (distVecC E (fun j ↦ (x j).deriv) i) (distVecC A x i) := Iff.rfl

/-- Complex partial impulse observability of `(E, A, C)` with respect to `L`. -/
def IsPartiallyImpulseObservableC {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin p) (Fin n) ℂ)
    (L : Matrix (Fin r) (Fin n) ℂ) : Prop :=
  ∀ x : Fin n → PwSmoothDistC,
    SatisfiesDescriptorSysOnIciZeroC E A x →
    (∀ t ≥ 0, ∀ i : Fin p, ∀ k : ℕ, (distVecC C x i).impulse t k = 0) →
    (∀ t ≥ 0, ∀ i : Fin r, ∀ k : ℕ, (distVecC L x i).impulse t k = 0)

theorem isPartiallyImpulseObservableC_def {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin p) (Fin n) ℂ)
    (L : Matrix (Fin r) (Fin n) ℂ) :
    IsPartiallyImpulseObservableC E A C L =
      ∀ x : Fin n → PwSmoothDistC,
        SatisfiesDescriptorSysOnIciZeroC E A x →
        (∀ t ≥ 0, ∀ i : Fin p, ∀ k : ℕ, (distVecC C x i).impulse t k = 0) →
        (∀ t ≥ 0, ∀ i : Fin r, ∀ k : ℕ, (distVecC L x i).impulse t k = 0) := by rfl

end Papers.arxiv_2201_07575
