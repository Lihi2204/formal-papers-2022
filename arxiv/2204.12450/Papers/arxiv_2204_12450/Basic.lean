module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Gholizadeh Zivlaei and Angelo B.
   Mingarelli, "On the basic theory of some generalized and fractional derivatives",
   arXiv:2204.12450, https://arxiv.org/abs/2204.12450. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.KernelDerivative
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Generalized (`p`-Derivative) Calculus Basics

Foundational definitions, Hypothesis `(H)`, calculus rules, weak extremum principle, and
generalized mean value theorems for `p`-derivatives on `ℝ`, following Section 3 of Zivlaei and
Mingarelli, *On the basic theory of some generalized and fractional derivatives*
(`arXiv:2204.12450`).

## Main declarations

- **Core API (`Eq. \eqref{eq005}`)**: `Papers.«arxiv-2204.12450».HasPDerivAtFilter`,
  `Papers.«arxiv-2204.12450».HasPDerivAt`, `Papers.«arxiv-2204.12450».HasPDerivRightAt`,
  `Papers.«arxiv-2204.12450».HasPDerivLeftAt`, `Papers.«arxiv-2204.12450».PDifferentiableAt`,
  `Papers.«arxiv-2204.12450».PDifferentiableOn`, `Papers.«arxiv-2204.12450».pDeriv`, uniqueness,
  one-sided split, congruence, linear rules, and `hasPDerivAt_comp_hasDerivAt`.
- **Hypothesis (H)**: `Papers.«arxiv-2204.12450».HasHypHAt`,
  `Papers.«arxiv-2204.12450».HasHypHOn`, `HasHypHAt.eq_self`, `HasHypHAt.differentiableAt`,
  `HasHypHAt.continuousAt`, `HasHypHAt.hasDerivAt`, `HasHypHAt.tendsto`,
  `HasHypHAt.exists_sol_plus_minus`, and `hasHypHAt_of_c1_deriv_ne_zero`.
- **Section 3 & Example**: `HasHypHAt.continuousAt_of_hasPDerivAt` (`\ref{th1x}`),
  `hasPDerivAt_add` / `hasPDerivAt_mul` / `hasPDerivAt_div` (`\ref{th2.2}`),
  `hasPDerivAt_comp` (`\ref{th2.4}`), `hasPDerivAt_eq_zero_of_isLocalMax` / `isLocalMin` /
  `isMaxOn` / `isMinOn` (`\ref{th3.3}`), `exists_hasPDerivAt_mvt` (`\ref{weakmvt}`),
  `exists_hasPDerivAt_mvt_deriv` (`\ref{th3.5y}`), and `exampleQuadCubicKernel`,
  `hasPDerivAt_exampleQuadCubicKernel_abs`, `exists_pDeriv_exampleQuadCubicKernel_abs_mvt`,
  `exampleQuadCubicKernel_abs_mvt_cases`.

## Source correspondence

* `main.tex`: Section 3 (`\eqref{eq005}`, `(H)`, `\ref{th1x}`,
  `\ref{th2.2}`, `\ref{th2.4}`, `\ref{th3.3}`, `\ref{weakmvt}`, `\ref{th3.5y}`) and Section 4
  Example (`p(t, h) = t + th + t^3 h^3`, `f(t) = |t|`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12450

open Filter Set
open scoped Topology

/-! ### 1. Core Definitions and Basic API -/

/-- `f : ℝ → ℝ` has `p`-derivative `L` at `t` along filter `F : Filter ℝ` if
`(f (p t h) - f t) / h → L` along `F`. -/
def HasPDerivAtFilter (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) (F : Filter ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ (f (p t h) - f t) / h) F (𝓝 L)

/-- Definitional unfolding of `HasPDerivAtFilter`. -/
theorem hasPDerivAtFilter_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) (F : Filter ℝ) :
    HasPDerivAtFilter p f L t F ↔
      Tendsto (fun h : ℝ ↦ (f (p t h) - f t) / h) F (𝓝 L) := Iff.rfl

/-- `f : ℝ → ℝ` has `p`-derivative `L` at `t` along the punctured neighborhood `𝓝[≠] 0`,
reusing `FractionalCalculus.HasPathDerivAt`. -/
abbrev HasPDerivAt (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) : Prop :=
  FractionalCalculus.HasPathDerivAt p f L t

/-- Characterization of `HasPDerivAt` directly via `Filter.Tendsto`. -/
theorem hasPDerivAt_iff (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivAt p f L t ↔
      Tendsto (fun h : ℝ ↦ (f (p t h) - f t) / h) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  rw [HasPDerivAt, FractionalCalculus.hasPathDerivAt_iff]
  exact tendsto_congr fun h ↦ by
    simp only [FractionalCalculus.pathDiffQuot_apply, smul_eq_mul, div_eq_inv_mul]

/-- Characterization of `HasPDerivAt` in terms of `HasPDerivAtFilter`. -/
theorem hasPDerivAt_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivAt p f L t ↔ HasPDerivAtFilter p f L t (𝓝[≠] (0 : ℝ)) :=
  hasPDerivAt_iff p f L t

/-- `f : ℝ → ℝ` has right `p`-derivative `L` at `t` along `𝓝[>] 0`. -/
def HasPDerivRightAt (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) : Prop :=
  HasPDerivAtFilter p f L t (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `HasPDerivRightAt`. -/
theorem hasPDerivRightAt_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivRightAt p f L t ↔ HasPDerivAtFilter p f L t (𝓝[>] (0 : ℝ)) := Iff.rfl

/-- Characterization of `HasPDerivRightAt` directly via `Filter.Tendsto`. -/
theorem hasPDerivRightAt_iff (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivRightAt p f L t ↔
      Tendsto (fun h : ℝ ↦ (f (p t h) - f t) / h) (𝓝[>] (0 : ℝ)) (𝓝 L) := Iff.rfl

/-- `f : ℝ → ℝ` has left `p`-derivative `L` at `t` along `𝓝[<] 0`. -/
def HasPDerivLeftAt (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) : Prop :=
  HasPDerivAtFilter p f L t (𝓝[<] (0 : ℝ))

/-- Definitional unfolding of `HasPDerivLeftAt`. -/
theorem hasPDerivLeftAt_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivLeftAt p f L t ↔ HasPDerivAtFilter p f L t (𝓝[<] (0 : ℝ)) := Iff.rfl

/-- Characterization of `HasPDerivLeftAt` directly via `Filter.Tendsto`. -/
theorem hasPDerivLeftAt_iff (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivLeftAt p f L t ↔
      Tendsto (fun h : ℝ ↦ (f (p t h) - f t) / h) (𝓝[<] (0 : ℝ)) (𝓝 L) := Iff.rfl

/-- `f : ℝ → ℝ` is `p`-differentiable at `t` if it admits some `p`-derivative `L` at `t`,
reusing `FractionalCalculus.PathDifferentiableAt`. -/
abbrev PDifferentiableAt (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  FractionalCalculus.PathDifferentiableAt p f t

/-- Definitional unfolding of `PDifferentiableAt`. -/
theorem pDifferentiableAt_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    PDifferentiableAt p f t ↔ ∃ L : ℝ, HasPDerivAt p f L t := Iff.rfl

/-- `f : ℝ → ℝ` is `p`-differentiable on `s` if it is `p`-differentiable at every `t ∈ s`. -/
def PDifferentiableOn (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, PDifferentiableAt p f t

/-- Equivalence unfolding `PDifferentiableOn`. -/
@[simp, grind =]
theorem pDifferentiableOn_iff (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    PDifferentiableOn p f s ↔ ∀ t ∈ s, PDifferentiableAt p f t := Iff.rfl

/-- Monotonicity of `PDifferentiableOn` under subset inclusion. -/
theorem PDifferentiableOn.mono {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s u : Set ℝ}
    (hf : PDifferentiableOn p f u) (hsu : s ⊆ u) : PDifferentiableOn p f s :=
  fun t ht ↦ hf t (hsu ht)

/-- The `p`-derivative of `f` at `t` (with `0` fallback when `¬ PDifferentiableAt p f t`),
reusing `FractionalCalculus.pathDeriv`. -/
noncomputable abbrev pDeriv (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  FractionalCalculus.pathDeriv p f t

/-- Explicit `if`-`then`-`else` unfolding formula for `pDeriv`. -/
theorem pDeriv_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) [Decidable (PDifferentiableAt p f t)] :
    pDeriv p f t = if h : PDifferentiableAt p f t then h.choose else 0 :=
  FractionalCalculus.pathDeriv_def p f t

/-- If `f` has `p`-derivative `L` at `t`, then `pDeriv p f t = L`. -/
theorem hasPDerivAt_pDeriv_eq {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t) : pDeriv p f t = L := hf.pathDeriv

/-- Uniqueness of the `p`-derivative at a point `t`. -/
theorem hasPDerivAt_unique {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L₁ L₂ t : ℝ}
    (h₁ : HasPDerivAt p f L₁ t) (h₂ : HasPDerivAt p f L₂ t) : L₁ = L₂ := h₁.unique h₂

/-- A function admitting a `p`-derivative at `t` is `p`-differentiable at `t`. -/
theorem hasPDerivAt_pDifferentiableAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t) : PDifferentiableAt p f t := ⟨L, hf⟩

/-- If `f` is `p`-differentiable at `t`, it has `p`-derivative `pDeriv p f t` at `t`. -/
theorem pDifferentiableAt_hasPDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) : HasPDerivAt p f (pDeriv p f t) t := by
  obtain ⟨L, hL⟩ := hf; rwa [hasPDerivAt_pDeriv_eq hL]

/-- Characterization of `HasPDerivAt` via `PDifferentiableAt` and `pDeriv`. -/
theorem hasPDerivAt_iff_pDifferentiableAt_and_pDeriv_eq {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} :
    HasPDerivAt p f L t ↔ PDifferentiableAt p f t ∧ pDeriv p f t = L :=
  ⟨fun h ↦ ⟨hasPDerivAt_pDifferentiableAt h, hasPDerivAt_pDeriv_eq h⟩,
    fun ⟨hf, hL⟩ ↦ hL ▸ pDifferentiableAt_hasPDerivAt hf⟩

/-- A `p`-derivative along `F` restricts to any smaller filter `F' ≤ F`. -/
theorem HasPDerivAtFilter.mono_left {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} {F F' : Filter ℝ}
    (hf : HasPDerivAtFilter p f L t F) (hF : F' ≤ F) : HasPDerivAtFilter p f L t F' :=
  Filter.Tendsto.mono_left hf hF

/-- Restriction of a two-sided `p`-derivative to `𝓝[>] 0`. -/
theorem hasPDerivAt_hasPDerivRightAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t) : HasPDerivRightAt p f L t :=
  ((hasPDerivAt_def p f L t).mp hf).mono_left (nhdsGT_le_nhdsNE 0)

/-- Restriction of a two-sided `p`-derivative to `𝓝[<] 0`. -/
theorem hasPDerivAt_hasPDerivLeftAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t) : HasPDerivLeftAt p f L t :=
  ((hasPDerivAt_def p f L t).mp hf).mono_left (nhdsLT_le_nhdsNE 0)

/-- Two-sided `p`-differentiability is equivalent to matching right and left `p`-derivatives. -/
theorem hasPDerivAt_iff_hasPDerivRightAt_and_hasPDerivLeftAt
    {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} :
    HasPDerivAt p f L t ↔ HasPDerivRightAt p f L t ∧ HasPDerivLeftAt p f L t := by
  simp only [hasPDerivAt_def, HasPDerivRightAt, HasPDerivLeftAt, HasPDerivAtFilter,
    ← nhdsLT_sup_nhdsGT (0 : ℝ), tendsto_sup, and_comm]

/-- Local congruence for `HasPDerivAtFilter`. -/
theorem HasPDerivAtFilter.congr_of_eventuallyEq {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {L t : ℝ}
    {F : Filter ℝ} (hf : HasPDerivAtFilter p f L t F)
    (hfg : (fun h ↦ f (p t h)) =ᶠ[F] (fun h ↦ g (p t h))) (ht : f t = g t) :
    HasPDerivAtFilter p g L t F := by
  refine hf.congr' ?_
  filter_upwards [hfg] with h hh; simp [hh, ht]

/-- Local congruence for `HasPDerivAt`. -/
theorem hasPDerivAt_congr_of_eventuallyEq {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t)
    (hfg : (fun h ↦ f (p t h)) =ᶠ[𝓝[≠] (0 : ℝ)] (fun h ↦ g (p t h))) (ht : f t = g t) :
    HasPDerivAt p g L t :=
  (hasPDerivAt_def p g L t).mpr
    (HasPDerivAtFilter.congr_of_eventuallyEq ((hasPDerivAt_def p f L t).mp hf) hfg ht)

/-- Local congruence for `HasPDerivAt` from `f =ᶠ[𝓝 t] g` when `p t h → t` along `𝓝[≠] 0`. -/
theorem hasPDerivAt_congr_of_eventuallyEq_nhds {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t) (hp : Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t))
    (hfg : f =ᶠ[𝓝 t] g) : HasPDerivAt p g L t :=
  hasPDerivAt_congr_of_eventuallyEq hf (hp.eventually hfg) hfg.eq_of_nhds

/-- Local congruence for `PDifferentiableAt`. -/
theorem pDifferentiableAt_congr_of_eventuallyEq {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t)
    (hfg : (fun h ↦ f (p t h)) =ᶠ[𝓝[≠] (0 : ℝ)] (fun h ↦ g (p t h))) (ht : f t = g t) :
    PDifferentiableAt p g t :=
  let ⟨L, hL⟩ := hf; ⟨L, hasPDerivAt_congr_of_eventuallyEq hL hfg ht⟩

/-- Every constant function has `p`-derivative `0` at every point for any kernel `p`. -/
theorem hasPDerivAt_const (p : ℝ → ℝ → ℝ) (c t : ℝ) : HasPDerivAt p (fun _ ↦ c) 0 t := by
  rw [hasPDerivAt_iff]; simp

/-- Every constant function is `p`-differentiable at every point for any kernel `p`. -/
theorem pDifferentiableAt_const (p : ℝ → ℝ → ℝ) (c t : ℝ) :
    PDifferentiableAt p (fun _ ↦ c) t := ⟨0, hasPDerivAt_const p c t⟩

/-- The `p`-derivative of any constant function is `0`. -/
theorem pDeriv_const (p : ℝ → ℝ → ℝ) (c t : ℝ) : pDeriv p (fun _ ↦ c) t = 0 :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_const p c t)

/-- If `p t 0 = t` and `HasDerivAt (p t) k 0`, then `s ↦ s - a` has `p`-derivative `k` at `t`. -/
theorem hasPDerivAt_sub_const_of_hasDerivAt {p : ℝ → ℝ → ℝ} {t a k : ℝ}
    (hp0 : p t 0 = t) (hpk : HasDerivAt (p t) k 0) : HasPDerivAt p (fun s ↦ s - a) k t := by
  rw [hasPDerivAt_iff]
  refine (hasDerivAt_iff_tendsto_slope.mp hpk).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [slope_def_field, hp0]

/-- Scaling a `p`-derivative along a filter on the left by `c`. -/
theorem HasPDerivAtFilter.const_mul {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} {F : Filter ℝ}
    (c : ℝ) (hf : HasPDerivAtFilter p f L t F) :
    HasPDerivAtFilter p (fun x ↦ c * f x) (c * L) t F :=
  (tendsto_const_nhds.mul hf).congr fun _ ↦ by ring

/-- Scaling a `p`-derivative on the left by a constant `c`. -/
theorem hasPDerivAt_const_mul {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} (c : ℝ)
    (hf : HasPDerivAt p f L t) : HasPDerivAt p (fun x ↦ c * f x) (c * L) t :=
  (hasPDerivAt_def _ _ _ _).mpr (HasPDerivAtFilter.const_mul c ((hasPDerivAt_def p f L t).mp hf))

/-- Scalar multiplication preserves `p`-differentiability. -/
theorem pDifferentiableAt_const_mul {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (c : ℝ) : PDifferentiableAt p (fun x ↦ c * f x) t :=
  let ⟨L, hL⟩ := hf; ⟨c * L, hasPDerivAt_const_mul c hL⟩

/-- The `p`-derivative of `c * f` equals `c * pDeriv p f t` when `f` is `p`-differentiable. -/
theorem pDeriv_const_mul {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (c : ℝ) :
    pDeriv p (fun x ↦ c * f x) t = c * pDeriv p f t :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_const_mul c (pDifferentiableAt_hasPDerivAt hf))

/-- Negating a `p`-derivative along a filter. -/
theorem HasPDerivAtFilter.neg {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} {F : Filter ℝ}
    (hf : HasPDerivAtFilter p f L t F) : HasPDerivAtFilter p (fun x ↦ -f x) (-L) t F :=
  (Filter.Tendsto.neg hf).congr fun _ ↦ by ring

/-- Negating a `p`-derivative. -/
theorem hasPDerivAt_neg {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hf : HasPDerivAt p f L t) : HasPDerivAt p (fun x ↦ -f x) (-L) t :=
  (hasPDerivAt_def _ _ _ _).mpr (HasPDerivAtFilter.neg ((hasPDerivAt_def p f L t).mp hf))

/-- Negation preserves `p`-differentiability. -/
theorem pDifferentiableAt_neg {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) : PDifferentiableAt p (fun x ↦ -f x) t :=
  let ⟨L, hL⟩ := hf; ⟨-L, hasPDerivAt_neg hL⟩

/-- The `p`-derivative of `-f` equals `-pDeriv p f t` when `f` is `p`-differentiable. -/
theorem pDeriv_neg {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) : pDeriv p (fun x ↦ -f x) t = -pDeriv p f t :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_neg (pDifferentiableAt_hasPDerivAt hf))

/-- Sum rule for `HasPDerivAtFilter`. -/
theorem HasPDerivAtFilter.add {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ} {F : Filter ℝ}
    (hf : HasPDerivAtFilter p f Lf t F) (hg : HasPDerivAtFilter p g Lg t F) :
    HasPDerivAtFilter p (fun x ↦ f x + g x) (Lf + Lg) t F :=
  (Filter.Tendsto.add hf hg).congr fun _ ↦ by ring

/-- Sum rule for `HasPDerivAt`. -/
theorem hasPDerivAt_add {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hf : HasPDerivAt p f Lf t) (hg : HasPDerivAt p g Lg t) :
    HasPDerivAt p (fun x ↦ f x + g x) (Lf + Lg) t :=
  (hasPDerivAt_def _ _ _ _).mpr
    (HasPDerivAtFilter.add ((hasPDerivAt_def p f Lf t).mp hf) ((hasPDerivAt_def p g Lg t).mp hg))

/-- Addition preserves `p`-differentiability. -/
theorem pDifferentiableAt_add {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) :
    PDifferentiableAt p (fun x ↦ f x + g x) t :=
  let ⟨Lf, hLf⟩ := hf; let ⟨Lg, hLg⟩ := hg; ⟨Lf + Lg, hasPDerivAt_add hLf hLg⟩

/-- Additivity of `pDeriv` for `p`-differentiable functions. -/
theorem pDeriv_add {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) :
    pDeriv p (fun x ↦ f x + g x) t = pDeriv p f t + pDeriv p g t :=
  hasPDerivAt_pDeriv_eq
    (hasPDerivAt_add (pDifferentiableAt_hasPDerivAt hf) (pDifferentiableAt_hasPDerivAt hg))

/-- Difference rule for `HasPDerivAtFilter`. -/
theorem HasPDerivAtFilter.sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ} {F : Filter ℝ}
    (hf : HasPDerivAtFilter p f Lf t F) (hg : HasPDerivAtFilter p g Lg t F) :
    HasPDerivAtFilter p (fun x ↦ f x - g x) (Lf - Lg) t F := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Difference rule for `HasPDerivAt`. -/
theorem hasPDerivAt_sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hf : HasPDerivAt p f Lf t) (hg : HasPDerivAt p g Lg t) :
    HasPDerivAt p (fun x ↦ f x - g x) (Lf - Lg) t :=
  (hasPDerivAt_def _ _ _ _).mpr
    (HasPDerivAtFilter.sub ((hasPDerivAt_def p f Lf t).mp hf) ((hasPDerivAt_def p g Lg t).mp hg))

/-- Subtraction preserves `p`-differentiability. -/
theorem pDifferentiableAt_sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) :
    PDifferentiableAt p (fun x ↦ f x - g x) t :=
  let ⟨Lf, hLf⟩ := hf; let ⟨Lg, hLg⟩ := hg; ⟨Lf - Lg, hasPDerivAt_sub hLf hLg⟩

/-- Linearity of `pDeriv` with respect to subtraction. -/
theorem pDeriv_sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) :
    pDeriv p (fun x ↦ f x - g x) t = pDeriv p f t - pDeriv p g t :=
  hasPDerivAt_pDeriv_eq
    (hasPDerivAt_sub (pDifferentiableAt_hasPDerivAt hf) (pDifferentiableAt_hasPDerivAt hg))

/-- Forward chain rule: if `p t 0 = t`, `HasDerivAt (p t) k 0`, and `HasDerivAt f f' t`, then
`HasPDerivAt p f (k * f') t`, reusing `FractionalCalculus.hasDerivAt_comp_hasPathDerivAt`. -/
theorem hasPDerivAt_comp_hasDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {k f' t : ℝ}
    (hp0 : p t 0 = t) (hpk : HasDerivAt (p t) k 0) (hf : HasDerivAt f f' t) :
    HasPDerivAt p f (k * f') t := by
  simpa only [smul_eq_mul] using FractionalCalculus.hasDerivAt_comp_hasPathDerivAt hpk hp0 hf

/-! ### 2. Hypothesis (H) -/

/-- Hypothesis `(H)` at `t : ℝ`: `p t` is $C^1$ on an open ball around `0`, and for every `δ > 0`,
for sufficiently small `ε > 0` both `p t h = t ± ε` admit solutions `h ∈ Metric.ball 0 δ`. -/
def HasHypHAt (p : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  (∃ δ > 0, (∀ h ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ (p t) h) ∧
      ContinuousOn (deriv (p t)) (Metric.ball (0 : ℝ) δ)) ∧
    (∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = t + ε) ∧
      (∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = t - ε))

/-- Hypothesis `(H)` on a set `s : Set ℝ`. -/
def HasHypHOn (p : ℝ → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasHypHAt p t

/-- Definitional unfolding of `HasHypHAt`. -/
theorem hasHypHAt_def (p : ℝ → ℝ → ℝ) (t : ℝ) :
    HasHypHAt p t ↔
      (∃ δ > 0, (∀ h ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ (p t) h) ∧
          ContinuousOn (deriv (p t)) (Metric.ball (0 : ℝ) δ)) ∧
        (∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = t + ε) ∧
          (∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = t - ε)) := Iff.rfl

/-- Unfolding equivalence for `HasHypHAt`. -/
@[simp, grind =]
theorem hasHypHAt_iff (p : ℝ → ℝ → ℝ) (t : ℝ) :
    HasHypHAt p t ↔
      (∃ δ > 0, (∀ h ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ (p t) h) ∧
          ContinuousOn (deriv (p t)) (Metric.ball (0 : ℝ) δ)) ∧
        (∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = t + ε) ∧
          (∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = t - ε)) := Iff.rfl

/-- Definitional unfolding of `HasHypHOn`. -/
theorem hasHypHOn_def (p : ℝ → ℝ → ℝ) (s : Set ℝ) :
    HasHypHOn p s ↔ ∀ t ∈ s, HasHypHAt p t := Iff.rfl

/-- Unfolding equivalence for `HasHypHOn`. -/
@[simp, grind =]
theorem hasHypHOn_iff (p : ℝ → ℝ → ℝ) (s : Set ℝ) :
    HasHypHOn p s ↔ ∀ t ∈ s, HasHypHAt p t := Iff.rfl

/-- Monotonicity of `HasHypHOn` under subset inclusion. -/
theorem HasHypHOn.mono {p : ℝ → ℝ → ℝ} {s u : Set ℝ} (hp : HasHypHOn p u) (hsu : s ⊆ u) :
    HasHypHOn p s := fun t ht ↦ hp t (hsu ht)

/-- Under Hypothesis `(H)` at `t`, `p t` is differentiable at `0`. -/
theorem HasHypHAt.differentiableAt {p : ℝ → ℝ → ℝ} {t : ℝ} (hp : HasHypHAt p t) :
    DifferentiableAt ℝ (p t) 0 := by
  obtain ⟨⟨δ, hδ, hdiff, -⟩, -⟩ := hp; exact hdiff 0 (Metric.mem_ball_self hδ)

/-- Under Hypothesis `(H)` at `t`, `p t` is continuous at `0`. -/
theorem HasHypHAt.continuousAt {p : ℝ → ℝ → ℝ} {t : ℝ} (hp : HasHypHAt p t) :
    ContinuousAt (p t) 0 := hp.differentiableAt.continuousAt

/-- Under Hypothesis `(H)` at `t`, `p t` has ordinary derivative `deriv (p t) 0` at `0`. -/
theorem HasHypHAt.hasDerivAt {p : ℝ → ℝ → ℝ} {t : ℝ} (hp : HasHypHAt p t) :
    HasDerivAt (p t) (deriv (p t) 0) 0 := hp.differentiableAt.hasDerivAt

/-- Under Hypothesis `(H)` at `t`, `p t 0 = t`. -/
theorem HasHypHAt.eq_self {p : ℝ → ℝ → ℝ} {t : ℝ} (hp : HasHypHAt p t) : p t 0 = t := by
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp.continuousAt (η / 2) (half_pos hη)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < η / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (half_pos hη))
  obtain ⟨ε, ⟨⟨⟨h, hh_ball, hh_eq⟩, -⟩, hε_small⟩, hε_pos⟩ :=
    (((hp.2 δ hδ).and hsmall).and self_mem_nhdsWithin).exists
  have hdist : dist (p t h) (p t 0) < η / 2 := hball hh_ball
  have ht_dist : dist t (p t h) < η / 2 := by
    rw [hh_eq, Real.dist_eq, show t - (t + ε) = -ε by ring, abs_neg,
      abs_of_pos (show 0 < ε from hε_pos)]; exact hε_small
  rw [dist_comm] at hdist ht_dist
  exact (lt_of_le_of_lt (dist_triangle (p t 0) (p t h) t) (add_lt_add hdist ht_dist)).le.trans_eq
    (add_halves η)

/-- Under Hypothesis `(H)` at `t`, `p t` tends to `t` along `𝓝[≠] 0`. -/
theorem HasHypHAt.tendsto {p : ℝ → ℝ → ℝ} {t : ℝ} (hp : HasHypHAt p t) :
    Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
  have hcont : ContinuousAt (p t) 0 := hp.continuousAt
  rw [ContinuousAt, hp.eq_self] at hcont; exact hcont.mono_left nhdsWithin_le_nhds

private lemma Ioo_mem_nhdsGT_zero {a : ℝ} (ha : 0 < a) : Set.Ioo (0 : ℝ) a ∈ 𝓝[>] (0 : ℝ) :=
  Filter.mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha))
    self_mem_nhdsWithin) fun _ h ↦ ⟨h.2, h.1⟩

private lemma exists_sol_tendsto_zero {p : ℝ → ℝ → ℝ} {t : ℝ} {g : ℝ → ℝ}
    (H : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h ∈ Metric.ball (0 : ℝ) δ, p t h = g ε) :
    ∃ sol : ℝ → ℝ, Tendsto sol (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (sol ε) = g ε := by
  classical
  have hr_ex : ∀ n : ℕ, ∃ r > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) r,
      ∃ h ∈ Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)), p t h = g ε := fun n ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (H _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    exact ⟨r, hr, fun ε hε ↦ hball (by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2) hε.1⟩
  let r : ℕ → ℝ := fun n ↦ Classical.choose (hr_ex n)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ (Classical.choose_spec (hr_ex n)).1
  have hr_spec : ∀ n : ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) (r n),
      ∃ h ∈ Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)), p t h = g ε :=
    fun n ↦ (Classical.choose_spec (hr_ex n)).2
  let u : ℕ → ℝ := Nat.rec (min 1 (r 0)) (fun n un ↦ min (un / 2) (r (n + 1)))
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    induction n with
    | zero => exact lt_min zero_lt_one (hr_pos 0)
    | succ n ih => exact lt_min (half_pos ih) (hr_pos (n + 1))
  have hu_le_r : ∀ n : ℕ, u n ≤ r n := fun n ↦ match n with
    | 0 => min_le_right 1 (r 0) | _ + 1 => min_le_right _ _
  have hu_strictAnti : StrictAnti u := strictAnti_nat_of_succ_lt fun n ↦
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hu_pos n))
  have hu_le_pow : ∀ n : ℕ, u n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => exact min_le_left (1 : ℝ) (r 0)
    | succ n ih => calc u (n + 1) ≤ u n / 2 := min_le_left _ _
        _ ≤ ((1 / 2 : ℝ) ^ n) / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hu_tendsto : Tendsto u atTop (𝓝 0) := squeeze_zero (fun n ↦ (hu_pos n).le) hu_le_pow
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hidx_ex : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, u (n + 1) ≤ ε := fun ε hε ↦
    (((hu_tendsto.comp (tendsto_add_atTop_nat 1)).eventually
      (Iio_mem_nhds hε)).mono fun _ hn ↦ hn.le).exists
  have hidx_lt : ∀ ε : ℝ, (hε : 0 < ε ∧ ε < u 0) → ε < u (Nat.find (hidx_ex ε hε.1)) :=
    fun ε hε ↦ by
      generalize hk : Nat.find (hidx_ex ε hε.1) = k
      cases k with
      | zero => exact hε.2
      | succ m => exact lt_of_not_ge (Nat.find_min (hidx_ex ε hε.1) (by omega))
  let sol : ℝ → ℝ := fun ε ↦ by
    by_cases hε : 0 < ε ∧ ε < u 0
    · let k := Nat.find (hidx_ex ε hε.1)
      exact Classical.choose (hr_spec k ε ⟨hε.1, lt_of_lt_of_le (hidx_lt ε hε) (hu_le_r k)⟩)
    · exact 0
  refine ⟨sol, Metric.tendsto_nhds.mpr fun η hη ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    filter_upwards [Ioo_mem_nhdsGT_zero (hu_pos N)] with ε hε
    have hε0 : 0 < ε ∧ ε < u 0 :=
      ⟨hε.1, lt_of_lt_of_le hε.2 (hu_strictAnti.antitone (Nat.zero_le N))⟩
    let k := Nat.find (hidx_ex ε hε0.1)
    have hk_le : u (k + 1) ≤ ε := Nat.find_spec (hidx_ex ε hε0.1)
    have hNk : N ≤ k := by
      by_contra hlt
      have : u N ≤ u (k + 1) := hu_strictAnti.antitone (Nat.lt_of_not_ge hlt); linarith [hε.2]
    have hmem := (Classical.choose_spec
      (hr_spec k ε ⟨hε0.1, lt_of_lt_of_le (hidx_lt ε hε0) (hu_le_r k)⟩)).1
    have hsol_eq : sol ε = Classical.choose
        (hr_spec k ε ⟨hε0.1, lt_of_lt_of_le (hidx_lt ε hε0) (hu_le_r k)⟩) := by
      dsimp only [sol]; rw [dite_eq_left_of_eq_true (eq_true hε0)]
    rw [hsol_eq]; exact lt_trans (lt_of_lt_of_le (Metric.mem_ball.mp hmem) (by gcongr)) hN
  · filter_upwards [Ioo_mem_nhdsGT_zero (hu_pos 0)] with ε hε
    have hε0 : 0 < ε ∧ ε < u 0 := hε
    let k := Nat.find (hidx_ex ε hε0.1)
    have heq := (Classical.choose_spec
      (hr_spec k ε ⟨hε0.1, lt_of_lt_of_le (hidx_lt ε hε0) (hu_le_r k)⟩)).2
    have hsol_eq : sol ε = Classical.choose
        (hr_spec k ε ⟨hε0.1, lt_of_lt_of_le (hidx_lt ε hε0) (hu_le_r k)⟩) := by
      dsimp only [sol]; rw [dite_eq_left_of_eq_true (eq_true hε0)]
    rwa [hsol_eq]

/-- Under Hypothesis `(H)` at `t`, there exist `hPlus, hMinus : ℝ → ℝ` tending to `0` along
`𝓝[>] 0` with `p t (hPlus ε) = t + ε` and `p t (hMinus ε) = t - ε` eventually. -/
theorem HasHypHAt.exists_sol_plus_minus {p : ℝ → ℝ → ℝ} {t : ℝ} (hp : HasHypHAt p t) :
    ∃ hPlus hMinus : ℝ → ℝ,
      Tendsto hPlus (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto hMinus (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (hPlus ε) = t + ε) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (hMinus ε) = t - ε) := by
  obtain ⟨hPlus, hhP_tend, hhP_eq⟩ := exists_sol_tendsto_zero (p := p) (t := t)
    (g := fun ε ↦ t + ε) fun δ hδ ↦ (hp.2 δ hδ).mono fun _ h ↦ h.1
  obtain ⟨hMinus, hhM_tend, hhM_eq⟩ := exists_sol_tendsto_zero (p := p) (t := t)
    (g := fun ε ↦ t - ε) fun δ hδ ↦ (hp.2 δ hδ).mono fun _ h ↦ h.2
  exact ⟨hPlus, hMinus, hhP_tend, hhM_tend, hhP_eq, hhM_eq⟩

/-- Sufficient $C^1$ condition for Hypothesis `(H)`: if `p t 0 = t`, `p t` is $C^1$ on an open
ball around `0`, and `deriv (p t) 0 ≠ 0`, then `HasHypHAt p t`. -/
theorem hasHypHAt_of_c1_deriv_ne_zero {p : ℝ → ℝ → ℝ} {t δ : ℝ}
    (hδ : 0 < δ) (hp0 : p t 0 = t)
    (hdiff : ∀ h ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ (p t) h)
    (hcont : ContinuousOn (deriv (p t)) (Metric.ball (0 : ℝ) δ))
    (hderiv : deriv (p t) 0 ≠ 0) : HasHypHAt p t := by
  refine ⟨⟨δ, hδ, hdiff, hcont⟩, fun δ' hδ' ↦ ?_⟩
  have hslope : Tendsto (fun h : ℝ ↦ (p t h - t) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (p t) 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp (hdiff 0 (Metric.mem_ball_self hδ)).hasDerivAt).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with h _; simp [slope_def_field, hp0]
  have hneg_within : Tendsto (fun r : ℝ ↦ -r) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hpos ↦ neg_ne_zero.mpr (ne_of_gt hpos)⟩
  have hprod_tend : Tendsto (fun r : ℝ ↦ ((p t r - t) / r) * ((p t (-r) - t) / (-r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (p t) 0 * deriv (p t) 0)) :=
    (hslope.mono_left (nhdsGT_le_nhdsNE 0)).mul (hslope.comp hneg_within)
  obtain ⟨r, hr_Ioo, hr_prod⟩ := (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsGT_zero (lt_min hδ hδ'),
    hprod_tend.eventually (Ioi_mem_nhds (mul_self_pos.mpr hderiv))⟩).exists
  have hr_opp : (p t r - t) * (p t (-r) - t) < 0 := by
    have heq : ((p t r - t) / r) * ((p t (-r) - t) / (-r)) =
        -((p t r - t) * (p t (-r) - t)) / r ^ 2 := by field_simp [hr_Ioo.1.ne']
    rw [heq] at hr_prod
    have hmul := mul_pos hr_prod (sq_pos_of_pos hr_Ioo.1)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hr_Ioo.1).ne'] at hmul; linarith
  have hIcc_ball : Set.Icc (-r) r ⊆ Metric.ball (0 : ℝ) (min δ δ') := fun h hh ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hh.1, hr_Ioo.2], by linarith [hh.2, hr_Ioo.2]⟩
  have hcont_Icc : ContinuousOn (p t) (Set.Icc (-r) r) := fun h hh ↦
    ((hdiff h (Metric.ball_subset_ball (min_le_left _ _)
      (hIcc_ball hh))).continuousAt).continuousWithinAt
  have hIVT : Set.uIcc (p t (-r)) (p t r) ⊆ p t '' Set.Icc (-r) r := by
    have hle : -r ≤ r := by linarith [hr_Ioo.1]
    simpa [Set.uIcc_of_le hle] using intermediate_value_uIcc (a := -r) (b := r) (f := p t)
      (by simpa [Set.uIcc_of_le hle] using hcont_Icc)
  let ε₀ : ℝ := min |p t r - t| |p t (-r) - t|
  have hε₀ : 0 < ε₀ := lt_min (abs_pos.mpr fun h0 ↦ by simp [h0] at hr_opp)
    (abs_pos.mpr fun h0 ↦ by simp [h0] at hr_opp)
  filter_upwards [Ioo_mem_nhdsGT_zero hε₀] with ε hε
  have h_mem_uIcc : ∀ y : ℝ, |y - t| ≤ ε → y ∈ Set.uIcc (p t (-r)) (p t r) := fun y hy ↦ by
    have hε_r : ε < |p t r - t| := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_nr : ε < |p t (-r) - t| := lt_of_lt_of_le hε.2 (min_le_right _ _)
    rw [abs_le] at hy; rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp hr_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1] at hε_r; rw [abs_of_neg h2] at hε_nr
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_neg h1] at hε_r; rw [abs_of_pos h2] at hε_nr
      exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨h₁, hh₁_Icc, hh₁_eq⟩ := hIVT (h_mem_uIcc (t + ε) (by simp [abs_of_pos hε.1]))
  obtain ⟨h₂, hh₂_Icc, hh₂_eq⟩ := hIVT (h_mem_uIcc (t - ε) (by simp [abs_neg, abs_of_pos hε.1]))
  exact ⟨⟨h₁, Metric.ball_subset_ball (min_le_right _ _) (hIcc_ball hh₁_Icc), hh₁_eq⟩,
    ⟨h₂, Metric.ball_subset_ball (min_le_right _ _) (hIcc_ball hh₂_Icc), hh₂_eq⟩⟩

/-! ### 3. Section 3 Theorems -/

private lemma tendsto_sub_zero_of_sol {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ} {s : ℝ → ℝ}
    {sol : ℝ → ℝ} (hp0 : p t 0 = t) (hf : HasPDerivAt p f L t)
    (hsol_tend : Tendsto sol (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsol_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (sol ε) = s ε)
    (hs_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ε ≠ t) :
    Tendsto (fun ε : ℝ ↦ f (s ε) - f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sol ε ≠ 0 := by
    filter_upwards [hsol_eq, hs_ne] with ε hε hs hzero
    rw [hzero, hp0] at hε; exact hs hε.symm
  have hmul := (((hasPDerivAt_def p f L t).mp hf).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hsol_tend, hne⟩)).mul hsol_tend
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [hsol_eq, hne] with ε hε hε_ne
  dsimp only [Function.comp_apply]
  rw [hε, div_mul_cancel₀ _ hε_ne]

/-- Under Hypothesis `(H)` at `t`, if `f` has a `p`-derivative `L` at `t`, then `f` is continuous
at `t`. -/
theorem HasHypHAt.continuousAt_of_hasPDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hp : HasHypHAt p t) (hf : HasPDerivAt p f L t) : ContinuousAt f t := by
  obtain ⟨hPlus, hMinus, hhP_tend, hhM_tend, hhP_eq, hhM_eq⟩ := hp.exists_sol_plus_minus
  have hp0 : p t 0 = t := hp.eq_self
  have hplus_sub := tendsto_sub_zero_of_sol hp0 hf hhP_tend hhP_eq <| by
    filter_upwards [self_mem_nhdsWithin] with ε hpos; exact ne_of_gt (lt_add_of_pos_right t hpos)
  have hminus_sub := tendsto_sub_zero_of_sol hp0 hf hhM_tend hhM_eq <| by
    filter_upwards [self_mem_nhdsWithin] with ε hpos; exact ne_of_lt (sub_lt_self t hpos)
  have hright : ContinuousWithinAt f (Set.Ioi t) t := by
    have hc : ContinuousAt (fun y : ℝ ↦ y - t) t := by fun_prop
    have hsub : Tendsto (fun y : ℝ ↦ y - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.mpr hy⟩
    simpa [ContinuousWithinAt] using (hplus_sub.comp hsub).add (tendsto_const_nhds (x := f t))
  have hleft : ContinuousWithinAt f (Set.Iio t) t := by
    have hc : ContinuousAt (fun y : ℝ ↦ t - y) t := by fun_prop
    have hsub : Tendsto (fun y : ℝ ↦ t - y) (𝓝[<] t) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.mpr hy⟩
    simpa [ContinuousWithinAt] using (hminus_sub.comp hsub).add (tendsto_const_nhds (x := f t))
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩

/-- Under Hypothesis `(H)` at `t`, if `f` is `p`-differentiable at `t`, then `f` is continuous at
`t`. -/
theorem HasHypHAt.continuousAt_of_pDifferentiableAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hp : HasHypHAt p t) (hf : PDifferentiableAt p f t) : ContinuousAt f t :=
  let ⟨_, hL⟩ := hf; hp.continuousAt_of_hasPDerivAt hL

/-- General product rule assuming only `Tendsto (p t) (𝓝[≠] 0) (𝓝 t)` and `ContinuousAt f t`. -/
theorem hasPDerivAt_mul_of_continuousAt {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hpt : Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t)) (hf_cont : ContinuousAt f t)
    (hf : HasPDerivAt p f Lf t) (hg : HasPDerivAt p g Lg t) :
    HasPDerivAt p (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t := by
  rw [hasPDerivAt_iff]
  have hf_lim : Tendsto (fun h : ℝ ↦ f (p t h)) (𝓝[≠] (0 : ℝ)) (𝓝 (f t)) :=
    hf_cont.tendsto.comp hpt
  have hlim := (hf_lim.mul ((hasPDerivAt_def p g Lg t).mp hg)).add
    (((hasPDerivAt_def p f Lf t).mp hf).mul (tendsto_const_nhds (x := g t)))
  rw [mul_comm (g t) Lf]
  exact hlim.congr fun _ ↦ by ring

/-- Product rule for `HasPDerivAt` under Hypothesis `(H)` at `t`. -/
theorem hasPDerivAt_mul {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hf : HasPDerivAt p f Lf t) (hg : HasPDerivAt p g Lg t) (hp : HasHypHAt p t) :
    HasPDerivAt p (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul_of_continuousAt hp.tendsto (hp.continuousAt_of_hasPDerivAt hf) hf hg

/-- Product rule for `PDifferentiableAt` under Hypothesis `(H)` at `t`. -/
theorem pDifferentiableAt_mul {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) (hp : HasHypHAt p t) :
    PDifferentiableAt p (fun x ↦ f x * g x) t :=
  let ⟨Lf, hLf⟩ := hf; let ⟨Lg, hLg⟩ := hg; ⟨f t * Lg + g t * Lf, hasPDerivAt_mul hLf hLg hp⟩

/-- Product rule for `pDeriv` under Hypothesis `(H)` at `t`. -/
theorem pDeriv_mul {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) (hp : HasHypHAt p t) :
    pDeriv p (fun x ↦ f x * g x) t = f t * pDeriv p g t + g t * pDeriv p f t :=
  hasPDerivAt_pDeriv_eq
    (hasPDerivAt_mul (pDifferentiableAt_hasPDerivAt hf) (pDifferentiableAt_hasPDerivAt hg) hp)

/-- General quotient rule assuming `Tendsto (p t) (𝓝[≠] 0) (𝓝 t)`, `ContinuousAt g t`, and
`g t ≠ 0`. -/
theorem hasPDerivAt_div_of_continuousAt {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hpt : Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t)) (hg_cont : ContinuousAt g t)
    (hf : HasPDerivAt p f Lf t) (hg : HasPDerivAt p g Lg t) (hg0 : g t ≠ 0) :
    HasPDerivAt p (fun x ↦ f x / g x) ((g t * Lf - f t * Lg) / g t ^ 2) t := by
  rw [hasPDerivAt_iff]
  have hg_lim : Tendsto (fun h : ℝ ↦ g (p t h)) (𝓝[≠] (0 : ℝ)) (𝓝 (g t)) :=
    hg_cont.tendsto.comp hpt
  have hdiv : Tendsto (fun h : ℝ ↦
      (g t * ((f (p t h) - f t) / h) - f t * ((g (p t h) - g t) / h)) / (g (p t h) * g t))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((g t * Lf - f t * Lg) / (g t * g t))) :=
    (((tendsto_const_nhds (x := g t)).mul ((hasPDerivAt_def p f Lf t).mp hf)).sub
      ((tendsto_const_nhds (x := f t)).mul ((hasPDerivAt_def p g Lg t).mp hg))).div
      (hg_lim.mul (tendsto_const_nhds (x := g t))) (mul_ne_zero hg0 hg0)
  rw [sq]
  refine hdiv.congr' ?_
  filter_upwards [hg_lim.eventually_ne hg0, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  field_simp [hh, hg0, hne']; ring

/-- Quotient rule for `HasPDerivAt` under Hypothesis `(H)` at `t` when `g t ≠ 0`. -/
theorem hasPDerivAt_div {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hf : HasPDerivAt p f Lf t) (hg : HasPDerivAt p g Lg t) (hp : HasHypHAt p t) (hg0 : g t ≠ 0) :
    HasPDerivAt p (fun x ↦ f x / g x) ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div_of_continuousAt hp.tendsto (hp.continuousAt_of_hasPDerivAt hg) hf hg hg0

/-- Quotient rule for `PDifferentiableAt` under Hypothesis `(H)` at `t`. -/
theorem pDifferentiableAt_div {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) (hp : HasHypHAt p t)
    (hg0 : g t ≠ 0) : PDifferentiableAt p (fun x ↦ f x / g x) t :=
  let ⟨Lf, hLf⟩ := hf; let ⟨Lg, hLg⟩ := hg
  ⟨(g t * Lf - f t * Lg) / g t ^ 2, hasPDerivAt_div hLf hLg hp hg0⟩

/-- Quotient rule for `pDeriv` under Hypothesis `(H)` at `t`. -/
theorem pDeriv_div {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : PDifferentiableAt p g t) (hp : HasHypHAt p t)
    (hg0 : g t ≠ 0) :
    pDeriv p (fun x ↦ f x / g x) t = (g t * pDeriv p f t - f t * pDeriv p g t) / g t ^ 2 :=
  hasPDerivAt_pDeriv_eq
    (hasPDerivAt_div (pDifferentiableAt_hasPDerivAt hf) (pDifferentiableAt_hasPDerivAt hg) hp hg0)

/-- General chain rule assuming `Tendsto (p t) (𝓝[≠] 0) (𝓝 t)` and `ContinuousAt f t` (without
requiring `f` to be non-constant). -/
theorem hasPDerivAt_comp_of_continuousAt {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {L g' t : ℝ}
    (hpt : Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t)) (hf_cont : ContinuousAt f t)
    (hf : HasPDerivAt p f L t) (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt p (fun x ↦ g (f x)) (g' * L) t := by
  classical
  rw [hasPDerivAt_iff]
  let φ : ℝ → ℝ := Function.update (fun y ↦ (g y - g (f t)) / (y - f t)) (f t) g'
  have hφ_lim : Tendsto (fun h : ℝ ↦ φ (f (p t h))) (𝓝[≠] (0 : ℝ)) (𝓝 g') := by
    have hlim := hg.continuousAt_div.tendsto.comp (hf_cont.tendsto.comp hpt)
    simpa [φ, Function.comp_def] using hlim
  refine (hφ_lim.mul ((hasPDerivAt_def p f L t).mp hf)).congr fun h ↦ ?_
  by_cases hy : f (p t h) = f t
  · simp [hy]
  · simp [φ, hy, mul_div_assoc', div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]

/-- Chain rule for `HasPDerivAt` under Hypothesis `(H)` at `t` (requiring neither non-constancy
of `f` nor continuity away from `t`). -/
theorem hasPDerivAt_comp {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {L g' t : ℝ}
    (hf : HasPDerivAt p f L t) (hg : HasDerivAt g g' (f t)) (hp : HasHypHAt p t) :
    HasPDerivAt p (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp_of_continuousAt hp.tendsto (hp.continuousAt_of_hasPDerivAt hf) hf hg

/-- Chain rule for `PDifferentiableAt` under Hypothesis `(H)` at `t`. -/
theorem pDifferentiableAt_comp {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : DifferentiableAt ℝ g (f t)) (hp : HasHypHAt p t) :
    PDifferentiableAt p (fun x ↦ g (f x)) t :=
  let ⟨L, hL⟩ := hf; ⟨deriv g (f t) * L, hasPDerivAt_comp hL hg.hasDerivAt hp⟩

/-- Chain rule for `pDeriv` under Hypothesis `(H)` at `t`. -/
theorem pDeriv_comp {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt p f t) (hg : DifferentiableAt ℝ g (f t)) (hp : HasHypHAt p t) :
    pDeriv p (fun x ↦ g (f x)) t = deriv g (f t) * pDeriv p f t :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_comp (pDifferentiableAt_hasPDerivAt hf) hg.hasDerivAt hp)

private lemma hasPDerivAt_eq_zero_of_eventually_le {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L c : ℝ}
    (hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), f (p c h) ≤ f c) (hf : HasPDerivAt p f L c) : L = 0 := by
  have hnonpos : L ≤ 0 := by
    refine le_of_tendsto (hasPDerivAt_hasPDerivRightAt hf) ?_
    filter_upwards [hev.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with h hf_le hpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf_le) (le_of_lt hpos)
  have hnonneg : 0 ≤ L := by
    refine ge_of_tendsto (hasPDerivAt_hasPDerivLeftAt hf) ?_
    filter_upwards [hev.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin] with h hf_le hneg
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hf_le) (le_of_lt hneg)
  exact le_antisymm hnonpos hnonneg

/-- Weak maximum principle: at a local maximum `c` of `f`, if `p c h → c` along `𝓝[≠] 0` and
`f` has `p`-derivative `L` at `c`, then `L = 0`. -/
theorem hasPDerivAt_eq_zero_of_isLocalMax {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L c : ℝ}
    (hmax : IsLocalMax f c) (hp : Tendsto (p c) (𝓝[≠] (0 : ℝ)) (𝓝 c))
    (hf : HasPDerivAt p f L c) : L = 0 :=
  hasPDerivAt_eq_zero_of_eventually_le (hp.eventually hmax) hf

/-- Weak minimum principle: at a local minimum `c` of `f`, if `p c h → c` along `𝓝[≠] 0` and
`f` has `p`-derivative `L` at `c`, then `L = 0`. -/
theorem hasPDerivAt_eq_zero_of_isLocalMin {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L c : ℝ}
    (hmin : IsLocalMin f c) (hp : Tendsto (p c) (𝓝[≠] (0 : ℝ)) (𝓝 c))
    (hf : HasPDerivAt p f L c) : L = 0 :=
  neg_eq_zero.mp <| hasPDerivAt_eq_zero_of_isLocalMax hmin.neg hp (hasPDerivAt_neg hf)

/-- Weak maximum principle under Hypothesis `(H)` at `c`. -/
theorem HasHypHAt.hasPDerivAt_eq_zero_of_isLocalMax {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L c : ℝ}
    (hp : HasHypHAt p c) (hmax : IsLocalMax f c) (hf : HasPDerivAt p f L c) : L = 0 :=
  Papers.arxiv_2204_12450.hasPDerivAt_eq_zero_of_isLocalMax hmax hp.tendsto hf

/-- Weak minimum principle under Hypothesis `(H)` at `c`. -/
theorem HasHypHAt.hasPDerivAt_eq_zero_of_isLocalMin {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L c : ℝ}
    (hp : HasHypHAt p c) (hmin : IsLocalMin f c) (hf : HasPDerivAt p f L c) : L = 0 :=
  Papers.arxiv_2204_12450.hasPDerivAt_eq_zero_of_isLocalMin hmin hp.tendsto hf

/-- Maximum principle on `Set.Icc a b` (or any set `s`): if `c` maximizes `f` on `s` and
eventually `p c h ∈ s` along `𝓝[≠] 0`, then any `p`-derivative of `f` at `c` vanishes. -/
theorem hasPDerivAt_eq_zero_of_isMaxOn {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {L c : ℝ}
    (hmax : IsMaxOn f s c) (hp : ∀ᶠ h in 𝓝[≠] (0 : ℝ), p c h ∈ s)
    (hf : HasPDerivAt p f L c) : L = 0 :=
  hasPDerivAt_eq_zero_of_eventually_le (hp.mono fun _ hh ↦ hmax hh) hf

/-- Minimum principle on `Set.Icc a b` (or any set `s`): if `c` minimizes `f` on `s` and
eventually `p c h ∈ s` along `𝓝[≠] 0`, then any `p`-derivative of `f` at `c` vanishes. -/
theorem hasPDerivAt_eq_zero_of_isMinOn {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {L c : ℝ}
    (hmin : IsMinOn f s c) (hp : ∀ᶠ h in 𝓝[≠] (0 : ℝ), p c h ∈ s)
    (hf : HasPDerivAt p f L c) : L = 0 :=
  neg_eq_zero.mp <| hasPDerivAt_eq_zero_of_isMaxOn hmin.neg hp (hasPDerivAt_neg hf)

/-- Counterexample showing that the continuity limit `p c h → c` cannot be omitted from the local
extremum principle even when `f` is continuous on `[-2, 2]`, `p t h ∈ [-2, 2]` for
`(t, h) ∈ [-2, 2] × (-1/2, 1/2)`, and `p t h < t` for `h ∈ (-1/2, 0)` and `t < p t h` for
`h ∈ (0, 1/2)` hold for all `t ∈ (-2, 2)`. -/
theorem exists_localMax_hasPDerivAt_ne_zero_of_sign_cond :
    ∃ (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ),
      IsLocalMax f 0 ∧ ContinuousOn f (Set.Icc (-2 : ℝ) 2) ∧
      PDifferentiableOn p f (Set.Ioo (-2) 2) ∧
      (∀ t ∈ Set.Ioo (-2) 2,
        (∀ h ∈ Set.Ioo (-1 / 2 : ℝ) 0, p t h < t) ∧
        (∀ h ∈ Set.Ioo (0 : ℝ) (1 / 2), t < p t h)) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ h ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        p t h ∈ Set.Icc (-2 : ℝ) 2) ∧
      pDeriv p f 0 ≠ 0 := by
  classical
  let p : ℝ → ℝ → ℝ := fun t h ↦
    if t = 0 then (if 0 < h then 1 + h else if h < 0 then -1 - h else 0)
    else t + (4 - t ^ 2) * h / 4
  let f : ℝ → ℝ := fun x ↦ x ^ 4 - x ^ 2
  have hpoly : Tendsto (fun h : ℝ ↦ h ^ 3 + 4 * h ^ 2 + 5 * h + 2) (𝓝 (0 : ℝ)) (𝓝 2) := by
    have hc : ContinuousAt (fun h : ℝ ↦ h ^ 3 + 4 * h ^ 2 + 5 * h + 2) 0 := by fun_prop
    simpa using hc.tendsto
  have hzero : HasPDerivAt p f 2 0 := by
    rw [hasPDerivAt_iff_hasPDerivRightAt_and_hasPDerivLeftAt,
      hasPDerivRightAt_iff, hasPDerivLeftAt_iff]
    refine ⟨(hpoly.mono_left nhdsWithin_le_nhds).congr' ?_,
      (hpoly.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with h hpos
      have hpos' : 0 < h := hpos
      simp only [p, f, ↓reduceIte, hpos']; norm_num; rw [eq_div_iff hpos'.ne']; ring
    · filter_upwards [self_mem_nhdsWithin] with h hneg
      have hneg' : h < 0 := hneg
      have hnotpos : ¬ 0 < h := not_lt.mpr hneg'.le
      simp only [p, f, ↓reduceIte, hnotpos, hneg']; norm_num; rw [eq_div_iff hneg'.ne]; ring
  refine ⟨p, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with x hx
    have hsq : x ^ 2 ≤ 1 := by
      have habs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      nlinarith [sq_abs x, abs_nonneg x]
    simpa [f] using show x ^ 4 - x ^ 2 ≤ 0 from by
      rw [show x ^ 4 - x ^ 2 = x ^ 2 * (x ^ 2 - 1) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr hsq)
  · exact (continuous_iff_continuousAt.mpr fun _ ↦ by fun_prop).continuousOn
  · intro t _
    by_cases ht0 : t = 0
    · subst ht0; exact hasPDerivAt_pDifferentiableAt hzero
    · have hlin : HasDerivAt (fun h : ℝ ↦ t + (4 - t ^ 2) / 4 * h) ((4 - t ^ 2) / 4) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((4 - t ^ 2) / 4)).const_add t
      have hpk : HasDerivAt (p t) ((4 - t ^ 2) / 4) 0 := hlin.congr_of_eventuallyEq
        (Eventually.of_forall fun h ↦ by simp only [p, ht0, ↓reduceIte]; ring)
      have hfderiv : HasDerivAt f (4 * t ^ 3 - 2 * t) t := by
        simpa using (hasDerivAt_pow 4 t).fun_sub (hasDerivAt_pow 2 t)
      exact hasPDerivAt_pDifferentiableAt
        (hasPDerivAt_comp_hasDerivAt (by simp [p, ht0]) hpk hfderiv)
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨fun h hh ↦ ?_, fun h hh ↦ ?_⟩
      · have hnp : ¬ 0 < h := not_lt.mpr hh.2.le
        simp only [p, ↓reduceIte, hnp, hh.2]; linarith [hh.1]
      · simp only [p, ↓reduceIte, hh.1]; linarith [hh.1]
    · have hpos4 : 0 < 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ⟨fun h hh ↦ ?_, fun h hh ↦ ?_⟩
      · simp only [p, ht0, ↓reduceIte]
        have hmul : (4 - t ^ 2) * h < 0 := mul_neg_of_pos_of_neg hpos4 hh.2
        linarith
      · simp only [p, ht0, ↓reduceIte]
        have hmul : 0 < (4 - t ^ 2) * h := mul_pos hpos4 hh.1
        linarith
  · intro t ht h hh
    by_cases ht0 : t = 0
    · subst ht0
      by_cases hpos : 0 < h
      · simp only [p, ↓reduceIte, hpos]; constructor <;> linarith [hh.1, hh.2]
      · by_cases hneg : h < 0
        · simp only [p, ↓reduceIte, hpos, hneg]; constructor <;> linarith [hh.1, hh.2]
        · simp only [p, ↓reduceIte, hpos, hneg]; norm_num
    · simp only [p, ht0, ↓reduceIte]
      have hnonneg4 : 0 ≤ 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hlo_mul : -(4 - t ^ 2) ≤ (4 - t ^ 2) * h := by nlinarith [hh.1]
      have hhi_mul : (4 - t ^ 2) * h ≤ 4 - t ^ 2 := by nlinarith [hh.2]
      have hsq_lo : 0 ≤ (t + 2) ^ 2 := sq_nonneg _
      have hsq_hi : 0 ≤ (2 - t) ^ 2 := sq_nonneg _
      constructor <;> linarith
  · rw [hasPDerivAt_pDeriv_eq hzero]; norm_num

/-- Generalized Mean Value Theorem: under continuity of `f` on `Set.Icc a b`, `p`-differentiability
of `f` and `t ↦ t - a` on `Set.Ioo a b`, and local containment
`∀ᶠ h in 𝓝[≠] 0, p t h ∈ Set.Icc a b` on `Set.Ioo a b`, there exists `c ∈ Set.Ioo a b` with
`pDeriv p f c = ((f b - f a) / (b - a)) * pDeriv p (fun t ↦ t - a) c`. -/
theorem exists_hasPDerivAt_mvt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hp_sub : PDifferentiableOn p (fun t ↦ t - a) (Set.Ioo a b))
    (hp_mem : ∀ t ∈ Set.Ioo a b, ∀ᶠ h in 𝓝[≠] (0 : ℝ), p t h ∈ Set.Icc a b) :
    ∃ c ∈ Set.Ioo a b,
      pDeriv p f c = ((f b - f a) / (b - a)) * pDeriv p (fun t ↦ t - a) c := by
  let slopeAB : ℝ := (f b - f a) / (b - a)
  let φ : ℝ → ℝ := fun t ↦ f t - f a - slopeAB * (t - a)
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    (hfc.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hφ_a : φ a = 0 := by simp [φ]
  have hφ_b : φ b = 0 := by
    simp only [φ, slopeAB, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]; ring
  have hφ_zero_at : ∀ c ∈ Set.Ioo a b, pDeriv p φ c = 0 →
      pDeriv p f c = slopeAB * pDeriv p (fun t ↦ t - a) c := fun c hc hzero ↦ by
    have h1 : HasPDerivAt p (fun s ↦ f s - f a) (pDeriv p f c) c := by
      simpa using hasPDerivAt_sub (pDifferentiableAt_hasPDerivAt (hf c hc))
        (hasPDerivAt_const p (f a) c)
    have h2 : HasPDerivAt p (fun s ↦ slopeAB * (s - a))
        (slopeAB * pDeriv p (fun s ↦ s - a) c) c :=
      hasPDerivAt_const_mul slopeAB (pDifferentiableAt_hasPDerivAt (hp_sub c hc))
    rw [hasPDerivAt_pDeriv_eq (hasPDerivAt_sub h1 h2)] at hzero; exact sub_eq_zero.mp hzero
  obtain ⟨c₁, hc₁_mem, hc₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hφ_cont
  obtain ⟨c₂, hc₂_mem, hc₂_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hφ_cont
  have hφ_diff : ∀ t ∈ Set.Ioo a b, PDifferentiableAt p φ t := fun t ht ↦
    pDifferentiableAt_sub (pDifferentiableAt_sub (hf t ht) (pDifferentiableAt_const p (f a) t))
      (pDifferentiableAt_const_mul (hp_sub t ht) slopeAB)
  have interior_of_ne : ∀ c ∈ Set.Icc a b, φ c ≠ 0 → c ∈ Set.Ioo a b := fun c hc hne ↦
    ⟨lt_of_le_of_ne hc.1 (by rintro rfl; exact hne hφ_a),
      lt_of_le_of_ne hc.2 (by rintro rfl; exact hne hφ_b)⟩
  by_cases hpos : 0 < φ c₁
  · have hc₁ := interior_of_ne c₁ hc₁_mem hpos.ne'
    exact ⟨c₁, hc₁, hφ_zero_at c₁ hc₁ (hasPDerivAt_eq_zero_of_isMaxOn hc₁_max (hp_mem c₁ hc₁)
      (pDifferentiableAt_hasPDerivAt (hφ_diff c₁ hc₁)))⟩
  · by_cases hneg : φ c₂ < 0
    · have hc₂ := interior_of_ne c₂ hc₂_mem hneg.ne
      exact ⟨c₂, hc₂, hφ_zero_at c₂ hc₂ (hasPDerivAt_eq_zero_of_isMinOn hc₂_min (hp_mem c₂ hc₂)
        (pDifferentiableAt_hasPDerivAt (hφ_diff c₂ hc₂)))⟩
    · have hc_Ioo : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have hc_max : IsMaxOn φ (Set.Icc a b) ((a + b) / 2) := fun x hx ↦
        le_trans (le_trans (hc₁_max hx) (not_lt.mp hpos))
          (le_trans (not_lt.mp hneg) (hc₂_min (Ioo_subset_Icc_self hc_Ioo)))
      exact ⟨(a + b) / 2, hc_Ioo, hφ_zero_at ((a + b) / 2) hc_Ioo
        (hasPDerivAt_eq_zero_of_isMaxOn hc_max (hp_mem ((a + b) / 2) hc_Ioo)
          (pDifferentiableAt_hasPDerivAt (hφ_diff ((a + b) / 2) hc_Ioo)))⟩

/-- Generalized Mean Value Theorem assuming `Tendsto (p t) (𝓝[≠] 0) (𝓝 t)` on `Set.Ioo a b`. -/
theorem exists_hasPDerivAt_mvt_of_tendsto {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hp_sub : PDifferentiableOn p (fun t ↦ t - a) (Set.Ioo a b))
    (hp_tend : ∀ t ∈ Set.Ioo a b, Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t)) :
    ∃ c ∈ Set.Ioo a b,
      pDeriv p f c = ((f b - f a) / (b - a)) * pDeriv p (fun t ↦ t - a) c :=
  exists_hasPDerivAt_mvt hab hfc hf hp_sub fun t ht ↦
    (hp_tend t ht).eventually (mem_nhds_iff.mpr ⟨Set.Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, ht⟩)

/-- Generalized Mean Value Theorem with explicit partial derivative `deriv (p c) 0` when
`p t 0 = t` and `DifferentiableAt ℝ (p t) 0` hold on `Set.Ioo a b`. -/
theorem exists_hasPDerivAt_mvt_deriv {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, p t 0 = t ∧ DifferentiableAt ℝ (p t) 0) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = ((f b - f a) / (b - a)) * deriv (p c) 0 := by
  have hp_sub : PDifferentiableOn p (fun t ↦ t - a) (Set.Ioo a b) := fun t ht ↦
    hasPDerivAt_pDifferentiableAt
      (hasPDerivAt_sub_const_of_hasDerivAt (hp t ht).1 (hp t ht).2.hasDerivAt)
  have hp_tend : ∀ t ∈ Set.Ioo a b, Tendsto (p t) (𝓝[≠] (0 : ℝ)) (𝓝 t) := fun t ht ↦ by
    have hcont : ContinuousAt (p t) 0 := (hp t ht).2.continuousAt
    rw [ContinuousAt, (hp t ht).1] at hcont; exact hcont.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc, hmv⟩ := exists_hasPDerivAt_mvt_of_tendsto hab hfc hf hp_sub hp_tend
  have hsub_eq : pDeriv p (fun t ↦ t - a) c = deriv (p c) 0 :=
    hasPDerivAt_pDeriv_eq
      (hasPDerivAt_sub_const_of_hasDerivAt (hp c hc).1 (hp c hc).2.hasDerivAt)
  exact ⟨c, hc, by rwa [hsub_eq] at hmv⟩

/-- Generalized Mean Value Theorem with explicit partial derivative `deriv (p c) 0` under
Hypothesis `(H)` on `Set.Ioo a b`. -/
theorem HasHypHOn.exists_hasPDerivAt_mvt_deriv {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hp : HasHypHOn p (Set.Ioo a b)) (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = ((f b - f a) / (b - a)) * deriv (p c) 0 :=
  Papers.arxiv_2204_12450.exists_hasPDerivAt_mvt_deriv hab hfc hf
    fun t ht ↦ ⟨(hp t ht).eq_self, (hp t ht).differentiableAt⟩

/-! ### 4. Section 4 Example (`p(t, h) = t + t h + t^3 h^3`, `f(t) = |t|`) -/

/-- The cubic-perturbation kernel `p(t, h) = t + t * h + t ^ 3 * h ^ 3`. -/
def exampleQuadCubicKernel (t h : ℝ) : ℝ := t + t * h + t ^ 3 * h ^ 3

/-- Evaluation formula for `exampleQuadCubicKernel`. -/
@[simp]
theorem exampleQuadCubicKernel_apply (t h : ℝ) :
    exampleQuadCubicKernel t h = t + t * h + t ^ 3 * h ^ 3 := rfl

/-- At `h = 0`, `exampleQuadCubicKernel t` has ordinary derivative `t`. -/
theorem hasDerivAt_exampleQuadCubicKernel (t : ℝ) :
    HasDerivAt (exampleQuadCubicKernel t) t 0 := by
  have h1 : HasDerivAt (fun h : ℝ ↦ t + t * h) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).const_add t
  have h2 : HasDerivAt (fun h : ℝ ↦ t ^ 3 * h ^ 3) 0 0 := by
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (t ^ 3))
  have h12 := h1.fun_add h2; rw [add_zero] at h12; exact h12

/-- Partial derivative `p_h(t, 0)` of `exampleQuadCubicKernel` equals `t`. -/
theorem deriv_exampleQuadCubicKernel_zero (t : ℝ) :
    deriv (exampleQuadCubicKernel t) 0 = t := (hasDerivAt_exampleQuadCubicKernel t).deriv

/-- For every `t : ℝ`, `abs` has `exampleQuadCubicKernel`-derivative `|t|` at `t` (in particular
`pDeriv exampleQuadCubicKernel abs 0 = 0`, even though `abs` is not differentiable at `0`). -/
theorem hasPDerivAt_exampleQuadCubicKernel_abs (t : ℝ) :
    HasPDerivAt exampleQuadCubicKernel abs |t| t := by
  have hpoly : Tendsto (fun h : ℝ ↦ 1 + h + t ^ 2 * h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ 1 + h + t ^ 2 * h ^ 3) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hq_pos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < 1 + h + t ^ 2 * h ^ 3 :=
    hpoly.eventually (Ioi_mem_nhds (zero_lt_one' ℝ))
  have hmul (h : ℝ) : exampleQuadCubicKernel t h = t * (1 + h + t ^ 2 * h ^ 3) := by
    simp [exampleQuadCubicKernel]; ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [hasPDerivAt_iff]
    have hlim : Tendsto (fun h : ℝ ↦ -(t + t ^ 3 * h ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 |t|) := by
      have hc : ContinuousAt (fun h : ℝ ↦ -(t + t ^ 3 * h ^ 2)) 0 := by fun_prop
      simpa [abs_of_neg ht_neg] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hq_pos, self_mem_nhdsWithin] with h hq hne
    have hneg : exampleQuadCubicKernel t h < 0 := hmul h ▸ mul_neg_of_neg_of_pos ht_neg hq
    rw [abs_of_neg hneg, abs_of_neg ht_neg]; simp only [exampleQuadCubicKernel]
    rw [eq_div_iff (show h ≠ 0 from hne)]; ring
  · rw [hasPDerivAt_iff]; simp [exampleQuadCubicKernel]
  · rw [hasPDerivAt_iff]
    have hlim : Tendsto (fun h : ℝ ↦ t + t ^ 3 * h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 |t|) := by
      have hc : ContinuousAt (fun h : ℝ ↦ t + t ^ 3 * h ^ 2) 0 := by fun_prop
      simpa [abs_of_pos ht_pos] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hq_pos, self_mem_nhdsWithin] with h hq hne
    have hpos : 0 < exampleQuadCubicKernel t h := hmul h ▸ mul_pos ht_pos hq
    rw [abs_of_pos hpos, abs_of_pos ht_pos]; simp only [exampleQuadCubicKernel]
    rw [eq_div_iff (show h ≠ 0 from hne)]; ring

/-- The `exampleQuadCubicKernel`-derivative of `abs` at every `t : ℝ` is `|t|`. -/
theorem pDeriv_exampleQuadCubicKernel_abs (t : ℝ) :
    pDeriv exampleQuadCubicKernel abs t = |t| :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_exampleQuadCubicKernel_abs t)

/-- Mean value identity for `abs` under `exampleQuadCubicKernel`: for any `a < b`, there exists
`c ∈ Set.Ioo a b` such that `pDeriv exampleQuadCubicKernel abs c` equals
`((|b| - |a|) / (b - a)) * deriv (exampleQuadCubicKernel c) 0`. -/
theorem exists_pDeriv_exampleQuadCubicKernel_abs_mvt {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      pDeriv exampleQuadCubicKernel abs c =
        ((|b| - |a|) / (b - a)) * deriv (exampleQuadCubicKernel c) 0 :=
  exists_hasPDerivAt_mvt_deriv hab continuous_abs.continuousOn
    (fun t _ ↦ hasPDerivAt_pDifferentiableAt (hasPDerivAt_exampleQuadCubicKernel_abs t))
    fun t _ ↦ ⟨by simp, (hasDerivAt_exampleQuadCubicKernel t).differentiableAt⟩

/-- Explicit three-case verification of the mean value identity for `abs` under
`exampleQuadCubicKernel`: on `(a, b)` with `b < 0` or `0 < a` every interior point `c ∈ (a, b)`
satisfies the mean value relation, while when `a < 0 < b` the origin `c = 0 ∈ (a, b)` satisfies
it. -/
theorem exampleQuadCubicKernel_abs_mvt_cases (a b : ℝ) :
    (a < b → b < 0 → ∀ c ∈ Set.Ioo a b,
      pDeriv exampleQuadCubicKernel abs c =
        ((|b| - |a|) / (b - a)) * deriv (exampleQuadCubicKernel c) 0) ∧
    (0 < a → a < b → ∀ c ∈ Set.Ioo a b,
      pDeriv exampleQuadCubicKernel abs c =
        ((|b| - |a|) / (b - a)) * deriv (exampleQuadCubicKernel c) 0) ∧
    (a < 0 → 0 < b →
      (0 : ℝ) ∈ Set.Ioo a b ∧
        pDeriv exampleQuadCubicKernel abs 0 =
          ((|b| - |a|) / (b - a)) * deriv (exampleQuadCubicKernel 0) 0) := by
  refine ⟨fun hab hb c hc ↦ ?_, fun ha hab c hc ↦ ?_, fun ha hb ↦ ?_⟩
  · have ha : a < 0 := lt_trans hab hb
    have hc_neg : c < 0 := lt_trans hc.2 hb
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [pDeriv_exampleQuadCubicKernel_abs, deriv_exampleQuadCubicKernel_zero,
      abs_of_neg hc_neg, abs_of_neg hb, abs_of_neg ha]
    field_simp [hba]; ring
  · have hb : 0 < b := lt_trans ha hab
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [pDeriv_exampleQuadCubicKernel_abs, deriv_exampleQuadCubicKernel_zero,
      abs_of_pos hc_pos, abs_of_pos hb, abs_of_pos ha]
    field_simp [hba]
  · refine ⟨⟨ha, hb⟩, ?_⟩
    simp [pDeriv_exampleQuadCubicKernel_abs, deriv_exampleQuadCubicKernel_zero]

end Papers.arxiv_2204_12450
