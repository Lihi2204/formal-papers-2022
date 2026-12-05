module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Notes on the complexity
   of coverings for Kronecker powers of symmetric matrices", arXiv:2212.01776,
   https://arxiv.org/abs/2212.01776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2212_01776.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Functions, Discretization Parameters, and Entropy Bounds

This module formalizes the analytic foundations of Section 2 of Igor S. Sergeev,
*Notes on the complexity of coverings for Kronecker powers of symmetric matrices*
(`arXiv:2212.01776`, original Russian text):

* Convexity, differentiability, compactness characterization (`χ'_F(0) > 0`), and root structure
  of the characteristic function `χ_F` (`main.tex` eq. `(\ref{char})`, lines 302–329).
* Properties of one-sided compensating coverings `G`, the coefficient `μ_G`, and the limit
  `π_G(x) → μ_G` as `x → 1⁺` (`main.tex` eq. `(\ref{pi_G})`, lines 331–346, 629–636).
* Existence of discretization parameters `(λ, τ, γ)` satisfying `(\ref{chi_app})` and
  `(\ref{gamma})` (`main.tex` lines 372–388, 638–647).
* The binary simplex entropy and multinomial bounds `C_n^{k₁,...,k_l} ≤ 2^{n H(k₁/n,...,k_l/n)}`
  and `H(x₁,...,x_l) + ∑ x_i log₂ c_i ≤ log₂(1 + ∑ c_i)` (`main.tex` eq. `(\ref{H+})`,
  lines 730–746).

## Main definitions

* `Papers.arxiv_2212_01776.dimSpectralWeight`, `Papers.arxiv_2212_01776.dimMuCoeff`,
  `Papers.arxiv_2212_01776.dimPiFun`: dimension-list counterparts of `σ`, `μ`, and `π` shared
  by Boolean and semiring coverings.
* `Papers.arxiv_2212_01776.simplexEntropy`: binary simplex entropy `H(x₁, ..., x_l)`.

## Main results

* `Papers.arxiv_2212_01776.isCompact_iff_deriv_pos`: `F` is compact iff `χ'_F(0) > 0`.
* `Papers.arxiv_2212_01776.charFun_lt_zero_iff`: for two-sided compact `F`,
  `χ_F(x) < 0 ↔ λ_F < x ∧ x < 0` with unique negative root `λ_F = lambdaRoot F`.
* `Papers.arxiv_2212_01776.charFun_lt_zero_of_isOneSided`: for one-sided compact `F`,
  `χ_F(x) < 0` for all `x < 0` and `lambdaInf F = ⊥`.
* `Papers.arxiv_2212_01776.tendsto_piFun_nhdsWithin_one`: `π_G(x) → μ_G` as `x → 1⁺`.
* `Papers.arxiv_2212_01776.exists_dim_synthesis_params`: parameter existence for the synthesis
  algorithm (`main.tex` eqs. `(\ref{chi_app})` and `(\ref{gamma})`).
* `Papers.arxiv_2212_01776.simplexEntropy_add_sum_logb_le` and
  `Papers.arxiv_2212_01776.multinomial_le_two_rpow_simplexEntropy`: entropy and multinomial
  inequalities (`main.tex` lines 730–746).
-/

public section

namespace Papers.arxiv_2212_01776

open Finset Filter Topology

/-! ### Characteristic function, compactness, one-sidedness, `μ_G`, and `π_G` -/

/-- Characteristic function `χ_F(x) = ∑_{R ∈ F} σ(R) (a_R / b_R)^x - σ(F)` for a list of
positive dimension pairs `(a_i, b_i)` (`main.tex` eq. `(\ref{char})`, line 304). -/
@[expose] noncomputable def dimCharFun (dims : List (ℕ × ℕ)) (x : ℝ) : ℝ :=
  (dims.map fun p ↦
    Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x).sum -
    (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum

/-- Characteristic function `χ_F(x) = ∑_{R ∈ F} σ(R) (a_R / b_R)^x - σ(F)` of a covering `F`
(`main.tex` eq. `(\ref{char})`, line 304). -/
@[expose] noncomputable def charFun {α β : Type*} (F : Finset (Rectangle α β)) (x : ℝ) : ℝ :=
  (∑ R ∈ F, R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ x) -
    coveringSpectralWeight F

theorem charFun_eq_sub {α β : Type*} (F : Finset (Rectangle α β)) (x : ℝ) :
    charFun F x =
      (∑ R ∈ F, R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ x) -
        coveringSpectralWeight F := rfl

/-- A covering `F` is *compact* if `χ_F` takes negative values on the negative half-line
(`main.tex` lines 306–308). -/
@[expose] def IsCompact {α β : Type*} (F : Finset (Rectangle α β)) : Prop :=
  ∃ x < 0, charFun F x < 0

/-- Extended-real infimum `λ_F ∈ [-∞, 0)` of `{x ∈ ℝ | χ_F(x) < 0}`. For two-sided compact
coverings this equals the unique negative root `lambdaRoot F`; for one-sided compact coverings
this equals `⊥ = -∞`. -/
@[expose] noncomputable def lambdaInf {α β : Type*} (F : Finset (Rectangle α β)) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | charFun F x < 0})

/-- Real minimal root `λ_F` of `χ_F` for a two-sided compact covering (`main.tex` lines 310–316).
When `F` is two-sided compact (`∃ R ∈ F, R.rows.card < R.cols.card`), `lambdaRoot F < 0` is the
unique negative real root of `χ_F` and `χ_F(x) < 0 ↔ lambdaRoot F < x < 0`. -/
@[expose] noncomputable def lambdaRoot {α β : Type*} (F : Finset (Rectangle α β)) : ℝ :=
  sInf {x : ℝ | charFun F x < 0}

/-- A covering `G` is *one-sided* if every rectangle satisfies `a_i ≥ b_i`
(`main.tex` lines 331–333). -/
@[expose] def IsOneSided {α β : Type*} (G : Finset (Rectangle α β)) : Prop :=
  ∀ R ∈ G, R.cols.card ≤ R.rows.card

/-- Quality coefficient `μ_G = (1 / σ(G)) ∑_{R ∈ G} σ(R) / √ρ(R)` (`main.tex` line 335). -/
@[expose] noncomputable def muCoeff {α β : Type*} (G : Finset (Rectangle α β)) : ℝ :=
  (1 / coveringSpectralWeight G) *
    ∑ R ∈ G, R.spectralWeight / Real.sqrt R.narrowness

/-- Discretized quality function `π_G(x) = (1 / σ(G)) ∑_{R ∈ G} σ(R) x^{-⌊log_x ρ(R)⌋ / 2}`
(`main.tex` eq. `(\ref{pi_G})`, line 339). -/
@[expose] noncomputable def piFun {α β : Type*} (G : Finset (Rectangle α β)) (x : ℝ) : ℝ :=
  (1 / coveringSpectralWeight G) *
    ∑ R ∈ G, R.spectralWeight * x ^ (-(⌊Real.logb x R.narrowness⌋ : ℝ) / 2)

/-- Extended-real exponentiation `μ^{2 λ}` for `μ ∈ (0, 1)` and `λ ∈ EReal`: equals `⊤` when
`λ = ⊥` (`-∞`), `(μ ^ (2 * r) : EReal)` when `λ = (r : ℝ)`, and `0` when `λ = ⊤`. -/
@[expose] noncomputable def muPowEReal (μ : ℝ) (lam : EReal) : EReal :=
  match lam with
  | ⊥ => ⊤
  | (r : ℝ) => ((μ ^ (2 * r) : ℝ) : EReal)
  | ⊤ => 0

/-- Characteristic function for a semiring covering `F`. -/
@[expose] noncomputable def semiringCharFun {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) (x : ℝ) : ℝ :=
  dimCharFun (F.map fun R ↦ (R.rows.card, R.cols.card)) x

theorem semiringCharFun_eq_dimCharFun {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) (x : ℝ) :
    semiringCharFun F x = dimCharFun (F.map fun R ↦ (R.rows.card, R.cols.card)) x := rfl

@[simp] theorem semiringCharFun_nil {α β S : Type*} [CommSemiring S] (x : ℝ) :
    semiringCharFun ([] : List (WeightedRectangle α β S)) x = 0 := by
  simp [semiringCharFun, dimCharFun]

/-- Compactness for a semiring covering `F`. -/
@[expose] def IsSemiringCompact {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) : Prop :=
  ∃ x < 0, semiringCharFun F x < 0

/-- One-sidedness for a semiring covering `G`. -/
@[expose] def IsSemiringOneSided {α β S : Type*} [CommSemiring S]
    (G : List (WeightedRectangle α β S)) : Prop :=
  ∀ R ∈ G, R.cols.card ≤ R.rows.card

/-- Quality coefficient `μ_G` for a semiring covering `G`. -/
@[expose] noncomputable def semiringMuCoeff {α β S : Type*} [CommSemiring S]
    (G : List (WeightedRectangle α β S)) : ℝ :=
  (1 / semiringCoveringSpectralWeight G) *
    (G.map fun R ↦ R.spectralWeight / Real.sqrt R.narrowness).sum

/-! ### Dimension-list functionals shared by Boolean and semiring coverings -/

/-- Spectral weight `∑ √(a_i b_i)` of a list of dimension pairs `(a_i, b_i)`. -/
@[expose] noncomputable def dimSpectralWeight (dims : List (ℕ × ℕ)) : ℝ :=
  (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum

theorem dimSpectralWeight_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    dimSpectralWeight (p :: ps) = Real.sqrt ((p.1 : ℝ) * p.2) + dimSpectralWeight ps := rfl

/-- Quality coefficient `μ_G = (1 / σ) ∑ b_i` for a list of dimension pairs with `a_i ≥ b_i`. -/
@[expose] noncomputable def dimMuCoeff (dims : List (ℕ × ℕ)) : ℝ :=
  (1 / dimSpectralWeight dims) *
    (dims.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) /
        Real.sqrt (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ))).sum

/-- Discretized quality function `π_G(x)` for a list of dimension pairs. -/
@[expose] noncomputable def dimPiFun (dims : List (ℕ × ℕ)) (x : ℝ) : ℝ :=
  (1 / dimSpectralWeight dims) *
    (dims.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) *
        x ^ (-(⌊Real.logb x (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ))⌋ : ℝ) / 2)).sum

theorem dimPiFun_eq_mul_sum (dims : List (ℕ × ℕ)) (x : ℝ) :
    dimPiFun dims x = (1 / dimSpectralWeight dims) *
      (dims.map fun p ↦
        Real.sqrt ((p.1 : ℝ) * p.2) *
          x ^ (-(⌊Real.logb x (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ))⌋ : ℝ) / 2)).sum :=
  rfl

theorem semiringCoveringSpectralWeight_eq_dimSpectralWeight {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) :
    semiringCoveringSpectralWeight F =
      dimSpectralWeight (F.map fun R ↦ (R.rows.card, R.cols.card)) := by
  rw [semiringCoveringSpectralWeight_eq_sum]
  unfold dimSpectralWeight
  rw [List.map_map]; rfl

theorem semiringMuCoeff_eq_dimMuCoeff {α β S : Type*} [CommSemiring S]
    (G : List (WeightedRectangle α β S)) :
    semiringMuCoeff G = dimMuCoeff (G.map fun R ↦ (R.rows.card, R.cols.card)) := by
  unfold semiringMuCoeff dimMuCoeff
  rw [semiringCoveringSpectralWeight_eq_dimSpectralWeight G, List.map_map]; rfl

/-- Sum of `R ↦ f (R.rows.card, R.cols.card)` over `F : Finset` equals list sum over `F.toList`. -/
theorem finset_sum_eq_list_map_dims {α β : Type*} (F : Finset (Rectangle α β))
    (f : ℕ × ℕ → ℝ) :
    (∑ R ∈ F, f (R.rows.card, R.cols.card)) =
      ((F.toList.map fun R ↦ (R.rows.card, R.cols.card)).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList F, List.map_map]
  simp

theorem coveringSpectralWeight_eq_dimSpectralWeight {α β : Type*} (F : Finset (Rectangle α β)) :
    coveringSpectralWeight F =
      dimSpectralWeight (F.toList.map fun R ↦ (R.rows.card, R.cols.card)) :=
  finset_sum_eq_list_map_dims F fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)

theorem charFun_eq_dimCharFun {α β : Type*} (F : Finset (Rectangle α β)) (x : ℝ) :
    charFun F x = dimCharFun (F.toList.map fun R ↦ (R.rows.card, R.cols.card)) x := by
  unfold charFun dimCharFun
  rw [← finset_sum_eq_list_map_dims F fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2),
    ← finset_sum_eq_list_map_dims F fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x]
  rfl

theorem muCoeff_eq_dimMuCoeff {α β : Type*} (G : Finset (Rectangle α β)) :
    muCoeff G = dimMuCoeff (G.toList.map fun R ↦ (R.rows.card, R.cols.card)) := by
  unfold muCoeff dimMuCoeff
  rw [← coveringSpectralWeight_eq_dimSpectralWeight G,
    ← finset_sum_eq_list_map_dims G fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) /
        Real.sqrt (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ))]
  rfl

theorem piFun_eq_dimPiFun {α β : Type*} (G : Finset (Rectangle α β)) (x : ℝ) :
    piFun G x = dimPiFun (G.toList.map fun R ↦ (R.rows.card, R.cols.card)) x := by
  unfold piFun dimPiFun
  rw [← coveringSpectralWeight_eq_dimSpectralWeight G,
    ← finset_sum_eq_list_map_dims G fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) *
        x ^ (-(⌊Real.logb x (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ))⌋ : ℝ) / 2)]
  rfl

/-! ### Private list-sum order helpers -/

private theorem list_sum_map_le {ι : Type*} (l : List ι) (f g : ι → ℝ)
    (hle : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle a (List.mem_cons_self ..))
      (ih fun x hx ↦ hle x (List.mem_cons_of_mem _ hx))

private theorem list_sum_map_lt {ι : Type*} (l : List ι) (f g : ι → ℝ)
    (hle : ∀ x ∈ l, f x ≤ g x) (hlt : ∃ x ∈ l, f x < g x) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil =>
    obtain ⟨_, hx, _⟩ := hlt
    nomatch hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have htail_le : (as.map f).sum ≤ (as.map g).sum :=
      list_sum_map_le as f g fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)
    obtain ⟨x, hx, hfx⟩ := hlt
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith
    · have hhead : f a ≤ g a := hle a (List.mem_cons_self ..)
      have htail := ih (fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)) ⟨x, hx', hfx⟩
      linarith

/-! ### Analytic properties of `dimCharFun` and `charFun` -/

private theorem hasDerivAt_rpow_base {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r ^ t) (Real.log r * r ^ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log r * t) (Real.log r) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log r)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log r * t))
      (Real.exp (Real.log r * x) * Real.log r) x :=
    (Real.hasDerivAt_exp (Real.log r * x)).comp x h1
  have hfun : (fun t : ℝ ↦ r ^ t) = (fun t : ℝ ↦ Real.exp (Real.log r * t)) :=
    funext fun t ↦ Real.rpow_def_of_pos hr t
  rw [hfun, Real.rpow_def_of_pos hr x, mul_comm]
  exact h2

/-- `dimCharFun dims 0 = 0` for positive dimensions. -/
theorem dimCharFun_zero (dims : List (ℕ × ℕ)) : dimCharFun dims 0 = 0 := by
  unfold dimCharFun
  have h : (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ (0 : ℝ)) =
      dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) := by
    refine List.map_congr_left fun p _ ↦ ?_
    simp
  rw [h, sub_self]

/-- `χ_F(0) = 0` (`main.tex` line 306). -/
@[simp] theorem charFun_zero {α β : Type*} (F : Finset (Rectangle α β)) : charFun F 0 = 0 := by
  rw [charFun_eq_dimCharFun, dimCharFun_zero]

/-- Derivative of `dimCharFun`. -/
theorem hasDerivAt_dimCharFun (dims : List (ℕ × ℕ))
    (hpos : ∀ p ∈ dims, 0 < p.1 ∧ 0 < p.2) (x : ℝ) :
    HasDerivAt (dimCharFun dims)
      (dims.map fun p ↦
        Real.sqrt ((p.1 : ℝ) * p.2) * Real.log ((p.1 : ℝ) / p.2) *
          ((p.1 : ℝ) / p.2) ^ x).sum x := by
  unfold dimCharFun
  suffices hsum : HasDerivAt
      (fun t : ℝ ↦ (dims.map fun p ↦
        Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ t).sum)
      (dims.map fun p ↦
        Real.sqrt ((p.1 : ℝ) * p.2) * Real.log ((p.1 : ℝ) / p.2) *
          ((p.1 : ℝ) / p.2) ^ x).sum x by
    exact hsum.sub_const _
  induction dims with
  | nil =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | cons p ps ih =>
    have hp := hpos p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 < q.1 ∧ 0 < q.2 := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    have hr : (0 : ℝ) < (p.1 : ℝ) / p.2 := div_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2)
    have hhead : HasDerivAt
        (fun t : ℝ ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ t)
        (Real.sqrt ((p.1 : ℝ) * p.2) * Real.log ((p.1 : ℝ) / p.2) *
          ((p.1 : ℝ) / p.2) ^ x) x := by
      simpa [mul_assoc] using (hasDerivAt_rpow_base hr x).const_mul (Real.sqrt ((p.1 : ℝ) * p.2))
    exact hhead.add (ih hps)

/-- `dimCharFun` is continuous on `ℝ`. -/
theorem continuous_dimCharFun (dims : List (ℕ × ℕ)) (hpos : ∀ p ∈ dims, 0 < p.1 ∧ 0 < p.2) :
    Continuous (dimCharFun dims) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_dimCharFun dims hpos x).continuousAt

/-- Derivative of `χ_F` (`main.tex` line 318). -/
theorem hasDerivAt_charFun {α β : Type*} (F : Finset (Rectangle α β)) (x : ℝ) :
    HasDerivAt (charFun F)
      (∑ R ∈ F, R.spectralWeight * Real.log ((R.rows.card : ℝ) / R.cols.card) *
        ((R.rows.card : ℝ) / R.cols.card) ^ x) x := by
  have hfun : charFun F = dimCharFun (F.toList.map fun R ↦ (R.rows.card, R.cols.card)) :=
    funext fun t ↦ charFun_eq_dimCharFun F t
  rw [hfun]
  have hpos : ∀ p ∈ F.toList.map fun R ↦ (R.rows.card, R.cols.card), 0 < p.1 ∧ 0 < p.2 := by
    rintro p hp
    obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨R.rows_card_pos, R.cols_card_pos⟩
  have hd := hasDerivAt_dimCharFun _ hpos x
  have heq : ((F.toList.map fun R ↦ (R.rows.card, R.cols.card)).map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) * Real.log ((p.1 : ℝ) / p.2) *
        ((p.1 : ℝ) / p.2) ^ x).sum =
      ∑ R ∈ F, R.spectralWeight * Real.log ((R.rows.card : ℝ) / R.cols.card) *
        ((R.rows.card : ℝ) / R.cols.card) ^ x := by
    rw [← finset_sum_eq_list_map_dims F fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) * Real.log ((p.1 : ℝ) / p.2) * ((p.1 : ℝ) / p.2) ^ x]
    rfl
  rwa [heq] at hd

/-- `χ_F` is continuous on `ℝ`. -/
theorem continuous_charFun {α β : Type*} (F : Finset (Rectangle α β)) :
    Continuous (charFun F) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_charFun F x).continuousAt

private theorem convex_rpow_term {w r : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    w * r ^ (a * x + b * y) ≤ a * (w * r ^ x) + b * (w * r ^ y) := by
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
  have hlin : Real.log r * (a * x + b * y) = a * (Real.log r * x) + b * (Real.log r * y) := by
    ring
  rw [hlin]
  have hexp : Real.exp (a * (Real.log r * x) + b * (Real.log r * y)) ≤
      a * Real.exp (Real.log r * x) + b * Real.exp (Real.log r * y) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  nlinarith

private theorem strictConvex_rpow_term {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (hr1 : r ≠ 1)
    {x y a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    w * r ^ (a * x + b * y) < a * (w * r ^ x) + b * (w * r ^ y) := by
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
  have hlog : Real.log r ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · linarith
    · exact hr1 h
    · linarith
  have hne : Real.log r * x ≠ Real.log r * y := fun h ↦ hxy (mul_left_cancel₀ hlog h)
  have hlin : Real.log r * (a * x + b * y) = a * (Real.log r * x) + b * (Real.log r * y) := by
    ring
  rw [hlin]
  have hexp : Real.exp (a * (Real.log r * x) + b * (Real.log r * y)) <
      a * Real.exp (Real.log r * x) + b * Real.exp (Real.log r * y) :=
    strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
  nlinarith

/-- `dimCharFun` is convex on `ℝ`. -/
theorem convexOn_dimCharFun (dims : List (ℕ × ℕ)) (hpos : ∀ p ∈ dims, 0 < p.1 ∧ 0 < p.2) :
    ConvexOn ℝ Set.univ (dimCharFun dims) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, dimCharFun]
  have hsum : (dims.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ (a * x + b * y)).sum ≤
      (dims.map fun p ↦
        a * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x) +
        b * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ y)).sum := by
    refine list_sum_map_le dims _ _ fun p hp ↦ ?_
    have hp' := hpos p hp
    exact convex_rpow_term (Real.sqrt_nonneg _)
      (div_pos (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2)) ha hb hab
  have hsplit : (dims.map fun p ↦
      a * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x) +
      b * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ y)).sum =
      a * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x).sum +
      b * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ y).sum := by
    clear hpos hsum
    induction dims with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit] at hsum
  have hconst : (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum =
      a * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum +
      b * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum := by
    linear_combination -hab * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum
  linarith

/-- `dimCharFun` is strictly convex on `ℝ` whenever at least one rectangle is non-square. -/
theorem strictConvexOn_dimCharFun (dims : List (ℕ × ℕ))
    (hpos : ∀ p ∈ dims, 0 < p.1 ∧ 0 < p.2) (hne : ∃ p ∈ dims, p.1 ≠ p.2) :
    StrictConvexOn ℝ Set.univ (dimCharFun dims) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, dimCharFun]
  have hsum : (dims.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ (a * x + b * y)).sum <
      (dims.map fun p ↦
        a * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x) +
        b * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ y)).sum := by
    refine list_sum_map_lt dims _ _ (fun p hp ↦ ?_) ?_
    · have hp' := hpos p hp
      exact convex_rpow_term (Real.sqrt_nonneg _)
        (div_pos (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2)) ha.le hb.le hab
    · obtain ⟨p, hp, hpne⟩ := hne
      have hp' := hpos p hp
      have hr : (0 : ℝ) < (p.1 : ℝ) / p.2 :=
        div_pos (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2)
      have hw : 0 < Real.sqrt ((p.1 : ℝ) * p.2) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2))
      have hr1 : (p.1 : ℝ) / p.2 ≠ 1 := fun h1 ↦
        hpne (Nat.cast_injective ((div_eq_one_iff_eq (Nat.cast_pos.mpr hp'.2).ne').mp h1))
      exact ⟨p, hp, strictConvex_rpow_term hw hr hr1 hxy ha hb hab⟩
  have hsplit : (dims.map fun p ↦
      a * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x) +
      b * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ y)).sum =
      a * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x).sum +
      b * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ y).sum := by
    clear hpos hne hsum
    induction dims with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit] at hsum
  have hconst : (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum =
      a * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum +
      b * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum := by
    linear_combination -hab * (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2)).sum
  linarith

/-- `χ_F` is convex on `ℝ`. -/
theorem convexOn_charFun {α β : Type*} (F : Finset (Rectangle α β)) :
    ConvexOn ℝ Set.univ (charFun F) := by
  have hfun : charFun F = dimCharFun (F.toList.map fun R ↦ (R.rows.card, R.cols.card)) :=
    funext fun t ↦ charFun_eq_dimCharFun F t
  rw [hfun]
  refine convexOn_dimCharFun _ fun p hp ↦ ?_
  obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨R.rows_card_pos, R.cols_card_pos⟩

/-- `χ_F` is strictly convex whenever `F` contains a non-square rectangle. -/
theorem strictConvexOn_charFun {α β : Type*} {F : Finset (Rectangle α β)}
    (hne : ∃ R ∈ F, R.rows.card ≠ R.cols.card) :
    StrictConvexOn ℝ Set.univ (charFun F) := by
  have hfun : charFun F = dimCharFun (F.toList.map fun R ↦ (R.rows.card, R.cols.card)) :=
    funext fun t ↦ charFun_eq_dimCharFun F t
  rw [hfun]
  refine strictConvexOn_dimCharFun _ (fun p hp ↦ ?_) ?_
  · obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨R.rows_card_pos, R.cols_card_pos⟩
  · obtain ⟨R, hRF, hRne⟩ := hne
    exact ⟨(R.rows.card, R.cols.card),
      List.mem_map.mpr ⟨R, Finset.mem_toList.mpr hRF, rfl⟩, hRne⟩

/-- Compactness is equivalent to `χ'_F(0) > 0` (`main.tex` line 318 proves sufficiency;
convexity gives necessity as well). -/
theorem isCompact_iff_deriv_pos {α β : Type*} (F : Finset (Rectangle α β)) :
    IsCompact F ↔
      0 < ∑ R ∈ F, R.spectralWeight * Real.log ((R.rows.card : ℝ) / R.cols.card) := by
  have hd : HasDerivAt (charFun F)
      (∑ R ∈ F, R.spectralWeight * Real.log ((R.rows.card : ℝ) / R.cols.card)) 0 := by
    simpa using hasDerivAt_charFun F 0
  constructor
  · rintro ⟨x, hx0, hfx⟩
    have hslope : slope (charFun F) x 0 ≤ deriv (charFun F) 0 :=
      (convexOn_charFun F).slope_le_deriv (Set.mem_univ x) (Set.mem_univ 0) hx0 hd.differentiableAt
    rw [hd.deriv, slope_def_field, charFun_zero] at hslope
    have hpos : 0 < (0 - charFun F x) / (0 - x) := div_pos (by linarith) (by linarith)
    linarith
  · intro hpos
    have htend := hd.tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (charFun F (0 + t) - charFun F 0) :=
      htend.eventually (Ioi_mem_nhds hpos)
    obtain ⟨t, htpos, htneg⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [zero_add, charFun_zero, sub_zero, smul_eq_mul] at htpos
    have hinv_neg : t⁻¹ < 0 := inv_lt_zero.mpr htneg
    have hft : charFun F t < 0 := by nlinarith
    exact ⟨t, htneg, hft⟩

/-- Every compact covering contains a tall rectangle (`b_i < a_i`, `main.tex` footnote 4). -/
theorem IsCompact.exists_gt {α β : Type*} {F : Finset (Rectangle α β)} (hF : IsCompact F) :
    ∃ R ∈ F, R.cols.card < R.rows.card := by
  have hd := (isCompact_iff_deriv_pos F).mp hF
  by_contra h
  push Not at h
  have hle : (∑ R ∈ F, R.spectralWeight * Real.log ((R.rows.card : ℝ) / R.cols.card)) ≤ 0 := by
    refine Finset.sum_nonpos fun R hR ↦ mul_nonpos_of_nonneg_of_nonpos R.spectralWeight_pos.le ?_
    refine Real.log_nonpos (by positivity) ?_
    exact (div_le_one (Nat.cast_pos.mpr R.cols_card_pos)).mpr (Nat.cast_le.mpr (h R hR))
  linarith

/-- Every compact covering is nonempty. -/
theorem IsCompact.nonempty {α β : Type*} {F : Finset (Rectangle α β)} (hF : IsCompact F) :
    F.Nonempty := by
  obtain ⟨R, hRF, _⟩ := hF.exists_gt
  exact ⟨R, hRF⟩

/-- Any compact covering of a matrix on `α × β` forces `2 ≤ Fintype.card α`. -/
theorem IsCompact.two_le_card {α β : Type*} [Fintype α] {F : Finset (Rectangle α β)}
    (hF : IsCompact F) : 2 ≤ Fintype.card α := by
  obtain ⟨R, _, hlt⟩ := hF.exists_gt
  have h1 : 1 ≤ R.cols.card := R.cols_card_pos
  have h2 : 2 ≤ R.rows.card := by omega
  exact h2.trans (Finset.card_le_univ R.rows)

/-- Compact coverings have `1 < σ(F)` (since some rectangle has `a ≥ 2, b ≥ 1`). -/
theorem IsCompact.one_lt_spectralWeight {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) : 1 < coveringSpectralWeight F := by
  obtain ⟨R, hRF, hlt⟩ := hF.exists_gt
  have h1 : 1 ≤ R.cols.card := R.cols_card_pos
  have h2 : 2 ≤ R.rows.card := by omega
  have hR : 1 < R.spectralWeight := by
    rw [Rectangle.spectralWeight_eq_sqrt]
    have hmul : (1 : ℝ) < (R.rows.card : ℝ) * R.cols.card := by
      have ha : (2 : ℝ) ≤ R.rows.card := by exact_mod_cast h2
      have hb : (1 : ℝ) ≤ R.cols.card := by exact_mod_cast h1
      nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((R.rows.card : ℝ) * R.cols.card) := Real.sqrt_lt_sqrt zero_le_one hmul
  have hle : R.spectralWeight ≤ coveringSpectralWeight F :=
    Finset.single_le_sum (fun R' _ ↦ R'.spectralWeight_pos.le) hRF
  linarith

/-! ### Roots of `χ_F`: two-sided vs. one-sided compact coverings -/

/-- When `F` contains a wide rectangle (`a_i < b_i`), `χ_F(x) → +∞` as `x → -∞`. -/
theorem tendsto_charFun_atBot {α β : Type*} {F : Finset (Rectangle α β)}
    (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card) :
    Tendsto (charFun F) atBot atTop := by
  obtain ⟨R₀, hR₀F, hlt⟩ := hTwo
  have ha : (0 : ℝ) < R₀.rows.card := Nat.cast_pos.mpr R₀.rows_card_pos
  have hb : (0 : ℝ) < R₀.cols.card := Nat.cast_pos.mpr R₀.cols_card_pos
  have hratio_pos : (0 : ℝ) < (R₀.rows.card : ℝ) / R₀.cols.card := div_pos ha hb
  have hratio_lt : (R₀.rows.card : ℝ) / R₀.cols.card < 1 :=
    (div_lt_one hb).mpr (Nat.cast_lt.mpr hlt)
  have hlog_neg : Real.log ((R₀.rows.card : ℝ) / R₀.cols.card) < 0 :=
    Real.log_neg hratio_pos hratio_lt
  have hlin : Tendsto (fun x : ℝ ↦ Real.log ((R₀.rows.card : ℝ) / R₀.cols.card) * x)
      atBot atTop := by
    have hneg : 0 < -Real.log ((R₀.rows.card : ℝ) / R₀.cols.card) := neg_pos.mpr hlog_neg
    have h1 : Tendsto (fun x : ℝ ↦ (-Real.log ((R₀.rows.card : ℝ) / R₀.cols.card)) * (-x))
        atBot atTop :=
      Tendsto.const_mul_atTop hneg tendsto_neg_atBot_atTop
    simpa [mul_neg, neg_mul] using h1
  have hterm : Tendsto
      (fun x : ℝ ↦ R₀.spectralWeight * ((R₀.rows.card : ℝ) / R₀.cols.card) ^ x -
        coveringSpectralWeight F) atBot atTop := by
    have hexp : Tendsto (fun x : ℝ ↦ ((R₀.rows.card : ℝ) / R₀.cols.card) ^ x) atBot atTop := by
      have heq : (fun x : ℝ ↦ ((R₀.rows.card : ℝ) / R₀.cols.card) ^ x) =
          fun x ↦ Real.exp (Real.log ((R₀.rows.card : ℝ) / R₀.cols.card) * x) :=
        funext fun x ↦ Real.rpow_def_of_pos hratio_pos x
      rw [heq]
      exact Real.tendsto_exp_atTop.comp hlin
    exact (Tendsto.const_mul_atTop R₀.spectralWeight_pos hexp).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun x ↦ ?_) hterm
  unfold charFun
  have hle : R₀.spectralWeight * ((R₀.rows.card : ℝ) / R₀.cols.card) ^ x ≤
      ∑ R ∈ F, R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ x :=
    Finset.single_le_sum
      (f := fun R : Rectangle α β ↦ R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ x)
      (fun R _ ↦ mul_nonneg R.spectralWeight_pos.le (Real.rpow_nonneg (by positivity) x)) hR₀F
  linarith

/-- For a two-sided compact covering `F`, `{x | χ_F(x) < 0}` is bounded below. -/
theorem bddBelow_charFun_lt_zero {α β : Type*} {F : Finset (Rectangle α β)}
    (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card) :
    BddBelow {x : ℝ | charFun F x < 0} := by
  have hev := tendsto_atTop.mp (tendsto_charFun_atBot hTwo) 1
  rw [eventually_atBot] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨M, fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : 1 ≤ charFun F x := hM x hlt.le
  linarith [show charFun F x < 0 from hx]

/-- For a two-sided compact covering `F`, `lambdaRoot F < 0`. -/
theorem lambdaRoot_lt_zero {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card) :
    lambdaRoot F < 0 := by
  obtain ⟨x₀, hx₀0, hfx₀⟩ := hF
  have hle : lambdaRoot F ≤ x₀ := csInf_le (bddBelow_charFun_lt_zero hTwo) hfx₀
  linarith

/-- For a two-sided compact covering `F`, `χ_F(λ_F) = 0`. -/
theorem charFun_lambdaRoot {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card) :
    charFun F (lambdaRoot F) = 0 := by
  have hne : {x : ℝ | charFun F x < 0}.Nonempty := by
    obtain ⟨x₀, _, hfx₀⟩ := hF
    exact ⟨x₀, hfx₀⟩
  have hbdd := bddBelow_charFun_lt_zero hTwo
  refine le_antisymm ?_ ?_
  · by_contra hpos
    push Not at hpos
    have hcont := (continuous_charFun F).continuousAt (x := lambdaRoot F)
    have hev := hcont.eventually (Ioi_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨x, hx, hlt⟩ :=
      exists_lt_of_csInf_lt hne (show lambdaRoot F < lambdaRoot F + ε by linarith)
    have hle : lambdaRoot F ≤ x := csInf_le hbdd hx
    have hdist : dist x (lambdaRoot F) < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hgt : 0 < charFun F x := hball hdist
    linarith [show charFun F x < 0 from hx]
  · by_contra hneg
    push Not at hneg
    have hcont := (continuous_charFun F).continuousAt (x := lambdaRoot F)
    have hev := hcont.eventually (Iio_mem_nhds hneg)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    have hdist : dist (lambdaRoot F - ε / 2) (lambdaRoot F) < ε := by
      rw [Real.dist_eq]
      have : lambdaRoot F - ε / 2 - lambdaRoot F = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hlt : charFun F (lambdaRoot F - ε / 2) < 0 := hball hdist
    have hle : lambdaRoot F ≤ lambdaRoot F - ε / 2 := csInf_le hbdd hlt
    linarith

/-- For a two-sided compact covering `F`, `χ_F(x) < 0 ↔ λ_F < x ∧ x < 0`
(`main.tex` lines 310–316). -/
theorem charFun_lt_zero_iff {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card) (x : ℝ) :
    charFun F x < 0 ↔ lambdaRoot F < x ∧ x < 0 := by
  have hsc : StrictConvexOn ℝ Set.univ (charFun F) := by
    obtain ⟨R, hRF, hlt⟩ := hF.exists_gt
    exact strictConvexOn_charFun ⟨R, hRF, hlt.ne'⟩
  have hlam_neg : lambdaRoot F < 0 := lambdaRoot_lt_zero hF hTwo
  have hlam_zero : charFun F (lambdaRoot F) = 0 := charFun_lambdaRoot hF hTwo
  constructor
  · intro hfx
    have hle : lambdaRoot F ≤ x := csInf_le (bddBelow_charFun_lt_zero hTwo) hfx
    have hne : lambdaRoot F ≠ x := fun h ↦ by rw [← h, hlam_zero] at hfx; exact lt_irrefl _ hfx
    refine ⟨lt_of_le_of_ne hle hne, ?_⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hxpos
    · rw [charFun_zero] at hfx
      exact lt_irrefl _ hfx
    · obtain ⟨x₀, hx₀_neg, hfx₀⟩ := hF
      let a : ℝ := x / (x - x₀)
      let b : ℝ := (-x₀) / (x - x₀)
      have hden : 0 < x - x₀ := by linarith
      have ha : 0 < a := div_pos hxpos hden
      have hb : 0 < b := div_pos (by linarith) hden
      have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
      have hcomb : a * x₀ + b * x = 0 := by simp only [a, b]; field_simp; ring
      have hlt0 := hsc.2 (Set.mem_univ x₀) (Set.mem_univ x) (by linarith) ha hb hab
      simp only [smul_eq_mul] at hlt0
      rw [hcomb, charFun_zero] at hlt0
      have hrhs : a * charFun F x₀ + b * charFun F x < 0 := by nlinarith
      linarith
  · rintro ⟨h1, h2⟩
    let a : ℝ := x / lambdaRoot F
    let b : ℝ := 1 - a
    have ha : 0 < a := div_pos_of_neg_of_neg h2 hlam_neg
    have ha1 : a < 1 := (div_lt_one_of_neg hlam_neg).mpr h1
    have hb : 0 < b := by linarith
    have hab : a + b = 1 := by ring
    have hcomb : a * lambdaRoot F + b * 0 = x := by
      simp only [a, mul_zero, add_zero]
      exact div_mul_cancel₀ x hlam_neg.ne
    have hlt := hsc.2 (Set.mem_univ (lambdaRoot F)) (Set.mem_univ 0) hlam_neg.ne ha hb hab
    simp only [smul_eq_mul] at hlt
    rw [hcomb, hlam_zero, charFun_zero] at hlt
    linarith

/-- For a two-sided compact covering `F`, `lambdaRoot F` is the unique negative real root
of `χ_F`. -/
theorem lambdaRoot_unique {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card)
    {x : ℝ} (hx0 : x < 0) (hfx : charFun F x = 0) : x = lambdaRoot F := by
  have hsc : StrictConvexOn ℝ Set.univ (charFun F) := by
    obtain ⟨R, hRF, hlt⟩ := hF.exists_gt
    exact strictConvexOn_charFun ⟨R, hRF, hlt.ne'⟩
  have hlam_neg := lambdaRoot_lt_zero hF hTwo
  have hlam_zero := charFun_lambdaRoot hF hTwo
  rcases lt_trichotomy x (lambdaRoot F) with hlt | rfl | hgt
  · let a : ℝ := lambdaRoot F / x
    let b : ℝ := 1 - a
    have ha : 0 < a := div_pos_of_neg_of_neg hlam_neg hx0
    have ha1 : a < 1 := (div_lt_one_of_neg hx0).mpr hlt
    have hb : 0 < b := by linarith
    have hab : a + b = 1 := by ring
    have hcomb : a * x + b * 0 = lambdaRoot F := by
      simp only [a, mul_zero, add_zero]
      exact div_mul_cancel₀ (lambdaRoot F) hx0.ne
    have hstrict := hsc.2 (Set.mem_univ x) (Set.mem_univ 0) hx0.ne ha hb hab
    simp only [smul_eq_mul] at hstrict
    rw [hcomb, hfx, charFun_zero, hlam_zero] at hstrict
    linarith
  · rfl
  · have hneg : charFun F x < 0 := (charFun_lt_zero_iff hF hTwo x).mpr ⟨hgt, hx0⟩
    linarith

/-- For a two-sided compact covering `F`, `lambdaInf F = (lambdaRoot F : EReal)`. -/
theorem lambdaInf_eq_lambdaRoot {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card) :
    lambdaInf F = (lambdaRoot F : EReal) := by
  have hne : {x : ℝ | charFun F x < 0}.Nonempty := by
    obtain ⟨x₀, _, hfx₀⟩ := hF
    exact ⟨x₀, hfx₀⟩
  unfold lambdaInf
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases EReal.exists_between_coe_real hy with ⟨r, hr1, hr2⟩
    rw [EReal.coe_lt_coe_iff] at hr1
    obtain ⟨x, hx, hxr⟩ := exists_lt_of_csInf_lt hne hr1
    have h1 : sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | charFun F x < 0}) ≤ (x : EReal) :=
      sInf_le ⟨x, hx, rfl⟩
    exact h1.trans ((EReal.coe_le_coe_iff.mpr hxr.le).trans hr2.le)
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le (bddBelow_charFun_lt_zero hTwo) hx)

/-- For a one-sided compact covering `F`, `χ_F(x) < 0` on the entire negative half-line. -/
theorem charFun_lt_zero_of_isOneSided {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hOne : IsOneSided F) {x : ℝ} (hx : x < 0) :
    charFun F x < 0 := by
  obtain ⟨R₀, hR₀F, hlt⟩ := hF.exists_gt
  unfold charFun
  rw [coveringSpectralWeight_eq_sum]
  have hle : ∀ R ∈ F, R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ x ≤
      R.spectralWeight := by
    intro R hR
    have hratio : 1 ≤ (R.rows.card : ℝ) / R.cols.card :=
      (one_le_div (Nat.cast_pos.mpr R.cols_card_pos)).mpr (Nat.cast_le.mpr (hOne R hR))
    have hpow : ((R.rows.card : ℝ) / R.cols.card) ^ x ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hratio hx.le
    nlinarith [R.spectralWeight_pos]
  have hstrict : R₀.spectralWeight * ((R₀.rows.card : ℝ) / R₀.cols.card) ^ x <
      R₀.spectralWeight := by
    have hratio : 1 < (R₀.rows.card : ℝ) / R₀.cols.card :=
      (one_lt_div (Nat.cast_pos.mpr R₀.cols_card_pos)).mpr (Nat.cast_lt.mpr hlt)
    have hpow : ((R₀.rows.card : ℝ) / R₀.cols.card) ^ x < 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt hratio hx
      simpa using this
    nlinarith [R₀.spectralWeight_pos]
  have hsum := Finset.sum_lt_sum hle ⟨R₀, hR₀F, hstrict⟩
  linarith

/-- For a one-sided compact covering `F`, `lambdaInf F = ⊥` (`-∞`). -/
theorem lambdaInf_eq_bot_of_isOneSided {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : IsCompact F) (hOne : IsOneSided F) :
    lambdaInf F = ⊥ := by
  cases hval : lambdaInf F with
  | bot => rfl
  | top =>
    have hle : lambdaInf F ≤ ((-1 : ℝ) : EReal) :=
      sInf_le ⟨-1, charFun_lt_zero_of_isOneSided hF hOne (by norm_num), rfl⟩
    rw [hval] at hle
    exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top (-1))
  | coe r =>
    let y : ℝ := min (r - 1) (-1)
    have hy0 : y < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hyr : y < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hle : lambdaInf F ≤ (y : EReal) :=
      sInf_le ⟨y, charFun_lt_zero_of_isOneSided hF hOne hy0, rfl⟩
    rw [hval, EReal.coe_le_coe_iff] at hle
    linarith

/-! ### Properties of `μ_G` and `π_G` for one-sided coverings -/

/-- For a one-sided covering `G`, `μ_G = (1 / σ(G)) ∑_{R ∈ G} b_R` (`main.tex` line 335). -/
theorem muCoeff_eq_sum_cols_div {α β : Type*} {G : Finset (Rectangle α β)} (hOne : IsOneSided G) :
    muCoeff G = (1 / coveringSpectralWeight G) * ∑ R ∈ G, (R.cols.card : ℝ) := by
  unfold muCoeff
  congr 1
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  rw [Rectangle.spectralWeight_eq_sqrt, Rectangle.narrowness_eq_div]
  have ha : (0 : ℝ) < R.rows.card := Nat.cast_pos.mpr R.rows_card_pos
  have hb : (0 : ℝ) < R.cols.card := Nat.cast_pos.mpr R.cols_card_pos
  have hle : (R.cols.card : ℝ) ≤ R.rows.card := Nat.cast_le.mpr (hOne R hR)
  rw [max_eq_left hle, min_eq_right hle, Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  have hsa : Real.sqrt (R.rows.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [hsa]
  exact Real.sq_sqrt hb.le

/-- Any nonempty covering has `0 < μ_G`. -/
theorem muCoeff_pos {α β : Type*} {G : Finset (Rectangle α β)} (hG : G.Nonempty) :
    0 < muCoeff G := by
  unfold muCoeff
  refine mul_pos (one_div_pos.mpr (coveringSpectralWeight_pos hG)) ?_
  refine Finset.sum_pos (fun R _ ↦ div_pos R.spectralWeight_pos ?_) hG
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one R.one_le_narrowness)

/-- Every compact one-sided covering satisfies `μ_G < 1` (`main.tex` line 635). -/
theorem muCoeff_lt_one_of_compact {α β : Type*} {G : Finset (Rectangle α β)}
    (hG : IsCompact G) : muCoeff G < 1 := by
  obtain ⟨R₀, hR₀G, hlt⟩ := hG.exists_gt
  have hsw : 0 < coveringSpectralWeight G := coveringSpectralWeight_pos hG.nonempty
  unfold muCoeff
  rw [one_div_mul_eq_div, div_lt_one hsw, coveringSpectralWeight_eq_sum]
  refine Finset.sum_lt_sum (fun R _ ↦ ?_) ⟨R₀, hR₀G, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt R.narrowness := by
      simpa using Real.sqrt_le_sqrt R.one_le_narrowness
    exact div_le_self R.spectralWeight_pos.le h1
  · have hnar : 1 < R₀.narrowness := by
      rw [Rectangle.narrowness_eq_max_div]
      refine lt_max_of_lt_left ?_
      exact (one_lt_div (Nat.cast_pos.mpr R₀.cols_card_pos)).mpr (Nat.cast_lt.mpr hlt)
    have h1 : (1 : ℝ) < Real.sqrt R₀.narrowness := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hnar
    exact div_lt_self R₀.spectralWeight_pos h1

/-- `μ_G ≤ π_G(x)` for all `x > 1` (`main.tex` line 341). -/
theorem muCoeff_le_piFun {α β : Type*} (G : Finset (Rectangle α β)) {x : ℝ} (hx : 1 < x) :
    muCoeff G ≤ piFun G x := by
  unfold muCoeff piFun
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (coveringSpectralWeight_nonneg G))
  refine Finset.sum_le_sum fun R _ ↦ ?_
  have hnar : 0 < R.narrowness := lt_of_lt_of_le zero_lt_one R.one_le_narrowness
  have hfl : (⌊Real.logb x R.narrowness⌋ : ℝ) ≤ Real.logb x R.narrowness := Int.floor_le _
  have hexp : -Real.logb x R.narrowness / 2 ≤ -(⌊Real.logb x R.narrowness⌋ : ℝ) / 2 := by
    linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le hx.le hexp
  have hrew : x ^ (-Real.logb x R.narrowness / 2) = (Real.sqrt R.narrowness)⁻¹ := by
    rw [show -Real.logb x R.narrowness / 2 = Real.logb x R.narrowness * (-(1 / 2)) by ring,
      Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hx.ne' hnar,
      Real.rpow_neg hnar.le, Real.sqrt_eq_rpow]
  rw [div_eq_mul_inv, ← hrew]
  exact mul_le_mul_of_nonneg_left hrpow R.spectralWeight_pos.le

/-- `π_G(x) ≤ √x · μ_G` for all `x > 1`. -/
theorem piFun_le_sqrt_mul_muCoeff {α β : Type*} (G : Finset (Rectangle α β)) {x : ℝ}
    (hx : 1 < x) : piFun G x ≤ Real.sqrt x * muCoeff G := by
  unfold muCoeff piFun
  rw [← mul_assoc, mul_comm (Real.sqrt x), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (coveringSpectralWeight_nonneg G))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  have hnar : 0 < R.narrowness := lt_of_lt_of_le zero_lt_one R.one_le_narrowness
  have hfl : Real.logb x R.narrowness - 1 < (⌊Real.logb x R.narrowness⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  have hexp : -(⌊Real.logb x R.narrowness⌋ : ℝ) / 2 ≤ (1 - Real.logb x R.narrowness) / 2 := by
    linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le hx.le hexp
  have hrew : x ^ ((1 - Real.logb x R.narrowness) / 2) =
      Real.sqrt x * (Real.sqrt R.narrowness)⁻¹ := by
    rw [show (1 - Real.logb x R.narrowness) / 2 = 1 / 2 + Real.logb x R.narrowness * (-(1 / 2))
        by ring,
      Real.rpow_add (by linarith), Real.rpow_mul (by linarith),
      Real.rpow_logb (by linarith) hx.ne' hnar, Real.rpow_neg hnar.le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [hrew] at hrpow
  calc R.spectralWeight * x ^ (-(⌊Real.logb x R.narrowness⌋ : ℝ) / 2)
      ≤ R.spectralWeight * (Real.sqrt x * (Real.sqrt R.narrowness)⁻¹) :=
        mul_le_mul_of_nonneg_left hrpow R.spectralWeight_pos.le
    _ = Real.sqrt x * (R.spectralWeight / Real.sqrt R.narrowness) := by
        rw [div_eq_mul_inv]; ring

/-- `π_G(x) → μ_G` as `x → 1⁺` (`main.tex` line 341). -/
theorem tendsto_piFun_nhdsWithin_one {α β : Type*} (G : Finset (Rectangle α β)) :
    Tendsto (piFun G) (𝓝[>] 1) (𝓝 (muCoeff G)) := by
  have hlower : ∀ᶠ x in 𝓝[>] (1 : ℝ), muCoeff G ≤ piFun G x :=
    eventually_nhdsWithin_of_forall fun _ hx ↦ muCoeff_le_piFun G hx
  have hupper : ∀ᶠ x in 𝓝[>] (1 : ℝ), piFun G x ≤ Real.sqrt x * muCoeff G :=
    eventually_nhdsWithin_of_forall fun _ hx ↦ piFun_le_sqrt_mul_muCoeff G hx
  have htend_hi : Tendsto (fun x : ℝ ↦ Real.sqrt x * muCoeff G) (𝓝[>] 1) (𝓝 (muCoeff G)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt x * muCoeff G) 1 :=
      Real.continuous_sqrt.continuousAt.mul continuousAt_const
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlower hupper

/-! ### Dimension-level parameter selection (`main.tex` eqs. `(\ref{chi_app})`, `(\ref{gamma})`) -/

private theorem list_chi_app_le (dims : List (ℕ × ℕ)) (hpos : ∀ p ∈ dims, 0 < p.1 ∧ 0 < p.2)
    {lam tau : ℝ} (hlam : lam < 0) (htau : 1 < tau) :
    (dims.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) *
        tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ))).sum ≤
      tau ^ (-lam) *
        (dims.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ lam).sum := by
  induction dims with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hp := hpos p (List.mem_cons_self ..)
    have hr : (0 : ℝ) < (p.1 : ℝ) / p.2 := div_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2)
    have hfl : Real.logb tau ((p.1 : ℝ) / p.2) - 1 < (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hexp : lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ) ≤
        (-lam) + Real.logb tau ((p.1 : ℝ) / p.2) * lam := by nlinarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le htau.le hexp
    have hrew : tau ^ ((-lam) + Real.logb tau ((p.1 : ℝ) / p.2) * lam) =
        tau ^ (-lam) * ((p.1 : ℝ) / p.2) ^ lam := by
      rw [Real.rpow_add (by linarith), Real.rpow_mul (by linarith),
        Real.rpow_logb (by linarith) htau.ne' hr]
    rw [hrew] at hrpow
    have hhead : Real.sqrt ((p.1 : ℝ) * p.2) *
        tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ)) ≤
        tau ^ (-lam) * (Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ lam) := by
      have := mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg ((p.1 : ℝ) * p.2))
      linarith
    exact add_le_add hhead (ih fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq))

private theorem dimPiFun_bounds (dimsG : List (ℕ × ℕ)) (hposG : ∀ p ∈ dimsG, 0 < p.1 ∧ 0 < p.2)
    (hσG_pos : 0 < dimSpectralWeight dimsG) {tau : ℝ} (htau : 1 < tau) :
    dimMuCoeff dimsG ≤ dimPiFun dimsG tau ∧
      dimPiFun dimsG tau ≤ Real.sqrt tau * dimMuCoeff dimsG := by
  unfold dimMuCoeff dimPiFun
  have hcoeff : 0 ≤ 1 / dimSpectralWeight dimsG := one_div_nonneg.mpr hσG_pos.le
  constructor
  · refine mul_le_mul_of_nonneg_left (list_sum_map_le dimsG _ _ fun p hp ↦ ?_) hcoeff
    have hp' := hposG p hp
    set r : ℝ := max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ)
    have hnar : 0 < r := div_pos (lt_max_of_lt_left (Nat.cast_pos.mpr hp'.1))
      (lt_min (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2))
    have hfl : (⌊Real.logb tau r⌋ : ℝ) ≤ Real.logb tau r := Int.floor_le _
    have hrpow := Real.rpow_le_rpow_of_exponent_le htau.le
      (show -Real.logb tau r / 2 ≤ -(⌊Real.logb tau r⌋ : ℝ) / 2 by linarith)
    have hrew : tau ^ (-Real.logb tau r / 2) = (Real.sqrt r)⁻¹ := by
      rw [show -Real.logb tau r / 2 = Real.logb tau r * (-(1 / 2)) by ring,
        Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) htau.ne' hnar,
        Real.rpow_neg hnar.le, Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv, ← hrew]
    exact mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg _)
  · rw [← mul_assoc, mul_comm (Real.sqrt tau), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    have hmul_sum : Real.sqrt tau * (dimsG.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) /
        Real.sqrt (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ))).sum =
        (dimsG.map fun p ↦ Real.sqrt tau * (Real.sqrt ((p.1 : ℝ) * p.2) /
          Real.sqrt (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ)))).sum := by
      clear hposG hσG_pos hcoeff
      induction dimsG with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hmul_sum]
    refine list_sum_map_le dimsG _ _ fun p hp ↦ ?_
    have hp' := hposG p hp
    set r : ℝ := max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ)
    have hnar : 0 < r := div_pos (lt_max_of_lt_left (Nat.cast_pos.mpr hp'.1))
      (lt_min (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2))
    have hfl : Real.logb tau r - 1 < (⌊Real.logb tau r⌋ : ℝ) := Int.sub_one_lt_floor _
    have hrpow := Real.rpow_le_rpow_of_exponent_le htau.le
      (show -(⌊Real.logb tau r⌋ : ℝ) / 2 ≤ (1 - Real.logb tau r) / 2 by linarith)
    have hrew : tau ^ ((1 - Real.logb tau r) / 2) = Real.sqrt tau * (Real.sqrt r)⁻¹ := by
      rw [show (1 - Real.logb tau r) / 2 = 1 / 2 + Real.logb tau r * (-(1 / 2)) by ring,
        Real.rpow_add (by linarith), Real.rpow_mul (by linarith),
        Real.rpow_logb (by linarith) htau.ne' hnar, Real.rpow_neg hnar.le,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [hrew] at hrpow
    calc Real.sqrt ((p.1 : ℝ) * p.2) * tau ^ (-(⌊Real.logb tau r⌋ : ℝ) / 2)
        ≤ Real.sqrt ((p.1 : ℝ) * p.2) * (Real.sqrt tau * (Real.sqrt r)⁻¹) :=
          mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg _)
      _ = Real.sqrt tau * (Real.sqrt ((p.1 : ℝ) * p.2) / Real.sqrt r) := by
          rw [div_eq_mul_inv]; ring

/-- Existence of synthesis parameters `(λ, τ, γ)` on dimension lists (`main.tex` lines 372–388,
630–647). -/
theorem exists_dim_synthesis_params
    (dimsF dimsG : List (ℕ × ℕ))
    (hposF : ∀ p ∈ dimsF, 0 < p.1 ∧ 0 < p.2)
    (hposG : ∀ p ∈ dimsG, 0 < p.1 ∧ 0 < p.2)
    (hFne : dimsF ≠ [])
    (hGne : dimsG ≠ [])
    (hGgt : ∃ p ∈ dimsG, p.2 < p.1)
    (hσle : dimSpectralWeight dimsF ≤ dimSpectralWeight dimsG)
    (hcond : ∃ lam < 0, dimCharFun dimsF lam < 0 ∧
      dimSpectralWeight dimsG / dimSpectralWeight dimsF < (dimMuCoeff dimsG) ^ (2 * lam)) :
    ∃ (lam tau gamma : ℝ),
      lam < 0 ∧ 1 < tau ∧ 0 < gamma ∧
      (dimsF.map fun p ↦
        Real.sqrt ((p.1 : ℝ) * p.2) *
          tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ))).sum ≤
        dimSpectralWeight dimsF ∧
      0 < dimPiFun dimsG tau ∧ dimPiFun dimsG tau < 1 ∧
      (dimSpectralWeight dimsG / dimSpectralWeight dimsF) * tau ^ (lam * gamma) < 1 ∧
      tau ^ (gamma / 2) * dimPiFun dimsG tau ≤ 1 := by
  obtain ⟨lam, hlam_neg, hchi_neg, hratio⟩ := hcond
  have hσF_pos : 0 < dimSpectralWeight dimsF := by
    cases dimsF with
    | nil => exact absurd rfl hFne
    | cons p ps =>
      have hp := hposF p (List.mem_cons_self ..)
      have hhead : 0 < Real.sqrt ((p.1 : ℝ) * p.2) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2))
      have htail : 0 ≤ (ps.map fun q ↦ Real.sqrt ((q.1 : ℝ) * q.2)).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          exact Real.sqrt_nonneg _
      simpa [dimSpectralWeight] using add_pos_of_pos_of_nonneg hhead htail
  have hσG_pos : 0 < dimSpectralWeight dimsG := lt_of_lt_of_le hσF_pos hσle
  have hμ_pos : 0 < dimMuCoeff dimsG := by
    unfold dimMuCoeff
    refine mul_pos (one_div_pos.mpr hσG_pos) ?_
    cases dimsG with
    | nil => exact absurd rfl hGne
    | cons p ps =>
      have hp := hposG p (List.mem_cons_self ..)
      have hhead : 0 < Real.sqrt ((p.1 : ℝ) * p.2) /
          Real.sqrt (max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ)) :=
        div_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2)))
          (Real.sqrt_pos.mpr (div_pos (lt_max_of_lt_left (Nat.cast_pos.mpr hp.1))
            (lt_min (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2))))
      have htail : 0 ≤ (ps.map fun q ↦
          Real.sqrt ((q.1 : ℝ) * q.2) /
            Real.sqrt (max (q.1 : ℝ) (q.2 : ℝ) / min (q.1 : ℝ) (q.2 : ℝ))).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      simpa using add_pos_of_pos_of_nonneg hhead htail
  have hμ_lt_one : dimMuCoeff dimsG < 1 := by
    obtain ⟨p₀, hp₀, hp₀_lt⟩ := hGgt
    unfold dimMuCoeff
    rw [one_div_mul_eq_div, div_lt_one hσG_pos]
    unfold dimSpectralWeight
    refine list_sum_map_lt dimsG _ _ (fun p hp ↦ ?_) ⟨p₀, hp₀, ?_⟩
    · have hp' := hposG p hp
      have h1 : (1 : ℝ) ≤ max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ) :=
        (one_le_div (lt_min (Nat.cast_pos.mpr hp'.1) (Nat.cast_pos.mpr hp'.2))).mpr min_le_max
      exact div_le_self (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt h1)
    · have hp' := hposG p₀ hp₀
      have ha : (0 : ℝ) < p₀.1 := Nat.cast_pos.mpr hp'.1
      have hb : (0 : ℝ) < p₀.2 := Nat.cast_pos.mpr hp'.2
      have hba : (p₀.2 : ℝ) < p₀.1 := Nat.cast_lt.mpr hp₀_lt
      have h1 : (1 : ℝ) < max (p₀.1 : ℝ) (p₀.2 : ℝ) / min (p₀.1 : ℝ) (p₀.2 : ℝ) := by
        rw [max_eq_left hba.le, min_eq_right hba.le]
        exact (one_lt_div hb).mpr hba
      exact div_lt_self (Real.sqrt_pos.mpr (mul_pos ha hb))
        (by simpa using Real.sqrt_lt_sqrt zero_le_one h1)
  -- Pick `tau > 1` sufficiently close to `1`.
  have hS_pos : 0 < dimCharFun dimsF lam + dimSpectralWeight dimsF := by
    have hsub : dimCharFun dimsF lam + dimSpectralWeight dimsF =
        (dimsF.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ lam).sum := by
      unfold dimCharFun dimSpectralWeight; ring
    rw [hsub]
    cases dimsF with
    | nil => exact absurd rfl hFne
    | cons p ps =>
      have hp := hposF p (List.mem_cons_self ..)
      have hhead : 0 < Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ lam :=
        mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2)))
          (Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2)) _)
      have htail : 0 ≤ (ps.map fun q ↦
          Real.sqrt ((q.1 : ℝ) * q.2) * ((q.1 : ℝ) / q.2) ^ lam).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
      simpa using add_pos_of_pos_of_nonneg hhead htail
  have h1_lt_chi : 1 <
      (dimSpectralWeight dimsF / (dimCharFun dimsF lam + dimSpectralWeight dimsF)) ^
        (1 / (-lam)) := by
    refine Real.one_lt_rpow ?_ (div_pos zero_lt_one (neg_pos.mpr hlam_neg))
    rw [one_lt_div hS_pos]
    linarith
  have h1_lt_mu : 1 < (1 / dimMuCoeff dimsG) ^ (2 : ℝ) := by
    refine Real.one_lt_rpow ?_ (by norm_num)
    exact (one_lt_div hμ_pos).mpr hμ_lt_one
  have h2lam_neg : 2 * lam < 0 := by linarith
  have hinv_2lam_neg : 1 / (2 * lam) < 0 := div_neg_of_pos_of_neg zero_lt_one h2lam_neg
  have hrpow_pos : 0 < dimSpectralWeight dimsG / dimSpectralWeight dimsF :=
    div_pos hσG_pos hσF_pos
  have h1_lt_cond : 1 <
      ((dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) / dimMuCoeff dimsG) ^
        (2 : ℝ) := by
    refine Real.one_lt_rpow ?_ (by norm_num)
    rw [one_lt_div hμ_pos]
    have hinv := (Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos hμ_pos _) hrpow_pos
      hinv_2lam_neg).mpr hratio
    have hright : ((dimMuCoeff dimsG) ^ (2 * lam)) ^ (1 / (2 * lam)) = dimMuCoeff dimsG := by
      rw [← Real.rpow_mul hμ_pos.le, mul_one_div_cancel h2lam_neg.ne, Real.rpow_one]
    rwa [hright] at hinv
  let B : ℝ := min
    ((dimSpectralWeight dimsF / (dimCharFun dimsF lam + dimSpectralWeight dimsF)) ^ (1 / (-lam)))
    (min ((1 / dimMuCoeff dimsG) ^ (2 : ℝ))
      (((dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) /
        dimMuCoeff dimsG) ^ (2 : ℝ)))
  have h1_lt_B : 1 < B := lt_min h1_lt_chi (lt_min h1_lt_mu h1_lt_cond)
  let tau : ℝ := (1 + B) / 2
  have htau_gt1 : 1 < tau := by dsimp [tau]; linarith
  have htau_ltB : tau < B := by dsimp [tau]; linarith
  have htau_chi : tau < (dimSpectralWeight dimsF /
      (dimCharFun dimsF lam + dimSpectralWeight dimsF)) ^ (1 / (-lam)) :=
    lt_of_lt_of_le htau_ltB (min_le_left _ _)
  have htau_mu : tau < (1 / dimMuCoeff dimsG) ^ (2 : ℝ) :=
    lt_of_lt_of_le htau_ltB ((min_le_right _ _).trans (min_le_left _ _))
  have htau_cond : tau <
      ((dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) /
        dimMuCoeff dimsG) ^ (2 : ℝ) :=
    lt_of_lt_of_le htau_ltB ((min_le_right _ _).trans (min_le_right _ _))
  -- Check `0 < dimPiFun dimsG tau < 1`.
  have hpi_b := dimPiFun_bounds dimsG hposG hσG_pos htau_gt1
  have hpi_pos : 0 < dimPiFun dimsG tau := lt_of_lt_of_le hμ_pos hpi_b.1
  have hsqrt_tau_lt_mu : Real.sqrt tau < 1 / dimMuCoeff dimsG := by
    rw [Real.sqrt_eq_rpow]
    have h2 := Real.rpow_lt_rpow (by linarith) htau_mu (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    have heq : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [heq, Real.rpow_one] at h2
    exact h2
  have hpi_lt_one : dimPiFun dimsG tau < 1 := by
    calc dimPiFun dimsG tau ≤ Real.sqrt tau * dimMuCoeff dimsG := hpi_b.2
      _ < (1 / dimMuCoeff dimsG) * dimMuCoeff dimsG :=
        mul_lt_mul_of_pos_right hsqrt_tau_lt_mu hμ_pos
      _ = 1 := by field_simp [hμ_pos.ne']
  -- Check `σG / σF < π_G(τ)^{2λ}`.
  have hsqrt_tau_lt_cond : Real.sqrt tau <
      (dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) / dimMuCoeff dimsG := by
    rw [Real.sqrt_eq_rpow]
    have h2 := Real.rpow_lt_rpow (by linarith) htau_cond (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    have heq : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [heq, Real.rpow_one] at h2
    exact h2
  have hpi_lt_pow : dimPiFun dimsG tau <
      (dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) := by
    calc dimPiFun dimsG tau ≤ Real.sqrt tau * dimMuCoeff dimsG := hpi_b.2
      _ < ((dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) /
            dimMuCoeff dimsG) * dimMuCoeff dimsG :=
          mul_lt_mul_of_pos_right hsqrt_tau_lt_cond hμ_pos
      _ = (dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam)) := by
          field_simp [hμ_pos.ne']
  have hcond_tau : dimSpectralWeight dimsG / dimSpectralWeight dimsF <
      (dimPiFun dimsG tau) ^ (2 * lam) := by
    have hlt := (Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos hrpow_pos _) hpi_pos
      h2lam_neg).mpr hpi_lt_pow
    have hleft : ((dimSpectralWeight dimsG / dimSpectralWeight dimsF) ^ (1 / (2 * lam))) ^
        (2 * lam) = dimSpectralWeight dimsG / dimSpectralWeight dimsF := by
      rw [← Real.rpow_mul hrpow_pos.le, one_div_mul_cancel h2lam_neg.ne, Real.rpow_one]
    rwa [hleft] at hlt
  -- Check eq. `(\ref{chi_app})`.
  have hchi_app : (dimsF.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) *
        tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ))).sum ≤
      dimSpectralWeight dimsF := by
    have htau_neg_lam : tau ^ (-lam) ≤
        dimSpectralWeight dimsF / (dimCharFun dimsF lam + dimSpectralWeight dimsF) := by
      have hpos_neg_lam : 0 < -lam := neg_pos.mpr hlam_neg
      have hlt := Real.rpow_lt_rpow (by linarith) htau_chi hpos_neg_lam
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos_neg_lam.ne',
        Real.rpow_one] at hlt
      exact hlt.le
    have hsum_eq : dimCharFun dimsF lam + dimSpectralWeight dimsF =
        (dimsF.map fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ lam).sum := by
      unfold dimCharFun dimSpectralWeight; ring
    have hterm_le := list_chi_app_le dimsF hposF hlam_neg htau_gt1
    rw [← hsum_eq] at hterm_le
    calc (dimsF.map fun p ↦
          Real.sqrt ((p.1 : ℝ) * p.2) *
            tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ))).sum
        ≤ tau ^ (-lam) * (dimCharFun dimsF lam + dimSpectralWeight dimsF) := hterm_le
      _ ≤ (dimSpectralWeight dimsF / (dimCharFun dimsF lam + dimSpectralWeight dimsF)) *
            (dimCharFun dimsF lam + dimSpectralWeight dimsF) :=
          mul_le_mul_of_nonneg_right htau_neg_lam hS_pos.le
      _ = dimSpectralWeight dimsF := div_mul_cancel₀ _ hS_pos.ne'
  -- Set `gamma = -2 * log_tau (dimPiFun dimsG tau) > 0`.
  let gamma : ℝ := -2 * Real.logb tau (dimPiFun dimsG tau)
  have hlog_pi_neg : Real.logb tau (dimPiFun dimsG tau) < 0 :=
    Real.logb_neg htau_gt1 hpi_pos hpi_lt_one
  have hgamma_pos : 0 < gamma := by dsimp [gamma]; linarith
  have hC0 : (dimSpectralWeight dimsG / dimSpectralWeight dimsF) * tau ^ (lam * gamma) < 1 := by
    have hpow : tau ^ (lam * gamma) = (dimPiFun dimsG tau) ^ (-(2 * lam)) := by
      have heq : lam * gamma = Real.logb tau (dimPiFun dimsG tau) * (-(2 * lam)) := by
        dsimp [gamma]; ring
      rw [heq, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) htau_gt1.ne' hpi_pos]
    rw [hpow, Real.rpow_neg hpi_pos.le, ← div_eq_mul_inv,
      div_lt_one (Real.rpow_pos_of_pos hpi_pos _)]
    exact hcond_tau
  have hC1 : tau ^ (gamma / 2) * dimPiFun dimsG tau ≤ 1 := by
    have heq : gamma / 2 = Real.logb tau (dimPiFun dimsG tau) * (-1) := by dsimp [gamma]; ring
    rw [heq, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) htau_gt1.ne' hpi_pos,
      Real.rpow_neg_one, inv_mul_cancel₀ hpi_pos.ne']
  exact ⟨lam, tau, gamma, hlam_neg, htau_gt1, hgamma_pos, hchi_app, hpi_pos, hpi_lt_one, hC0, hC1⟩

/-- Derive the existential `λ` condition from the real `lambdaRoot F` condition (`main.tex`
eq. `(\ref{cond})`) for a two-sided compact covering `F`. -/
theorem exists_lambda_of_lambdaRoot_cond {α β : Type*}
    {F G : Finset (Rectangle α β)}
    (hF : IsCompact F) (hTwo : ∃ R ∈ F, R.rows.card < R.cols.card)
    (hG : IsCompact G)
    (hcond : coveringSpectralWeight G / coveringSpectralWeight F <
      (muCoeff G) ^ (2 * lambdaRoot F)) :
    ∃ lam < 0, charFun F lam < 0 ∧
      coveringSpectralWeight G / coveringSpectralWeight F < (muCoeff G) ^ (2 * lam) := by
  have hμ_pos : 0 < muCoeff G := muCoeff_pos hG.nonempty
  have hlam_neg : lambdaRoot F < 0 := lambdaRoot_lt_zero hF hTwo
  have hcont : ContinuousAt (fun x : ℝ ↦ (muCoeff G) ^ (2 * x)) (lambdaRoot F) :=
    ContinuousAt.rpow continuousAt_const (continuousAt_const.mul continuousAt_id)
      (Or.inl hμ_pos.ne')
  have hev : ∀ᶠ x in 𝓝 (lambdaRoot F),
      coveringSpectralWeight G / coveringSpectralWeight F < (muCoeff G) ^ (2 * x) :=
    hcont.eventually (Ioi_mem_nhds hcond)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let δ : ℝ := min (ε / 2) ((-lambdaRoot F) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let lam : ℝ := lambdaRoot F + δ
  have hlam_gt : lambdaRoot F < lam := by dsimp [lam]; linarith
  have hlam_lt0 : lam < 0 := by
    have : δ ≤ (-lambdaRoot F) / 2 := min_le_right _ _
    dsimp [lam]; linarith
  have hdist : dist lam (lambdaRoot F) < ε := by
    rw [Real.dist_eq]
    have : lam - lambdaRoot F = δ := by dsimp [lam]; ring
    rw [this, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨lam, hlam_lt0, (charFun_lt_zero_iff hF hTwo lam).mpr ⟨hlam_gt, hlam_lt0⟩, hball hdist⟩

/-- Derive the existential `λ` condition from the `EReal` `lambdaInf F` condition for ANY
compact covering `F` (both two-sided and one-sided). -/
theorem exists_lambda_of_lambdaInf_cond {α β : Type*}
    {F G : Finset (Rectangle α β)}
    (hF : IsCompact F) (hG : IsCompact G)
    (hcond : ((coveringSpectralWeight G / coveringSpectralWeight F : ℝ) : EReal) <
      muPowEReal (muCoeff G) (lambdaInf F)) :
    ∃ lam < 0, charFun F lam < 0 ∧
      coveringSpectralWeight G / coveringSpectralWeight F < (muCoeff G) ^ (2 * lam) := by
  by_cases hTwo : ∃ R ∈ F, R.rows.card < R.cols.card
  · rw [lambdaInf_eq_lambdaRoot hF hTwo] at hcond
    have hcond' : coveringSpectralWeight G / coveringSpectralWeight F <
        (muCoeff G) ^ (2 * lambdaRoot F) :=
      EReal.coe_lt_coe_iff.mp hcond
    exact exists_lambda_of_lambdaRoot_cond hF hTwo hG hcond'
  · push Not at hTwo
    have hOneF : IsOneSided F := fun R hR ↦ hTwo R hR
    have hμ_pos : 0 < muCoeff G := muCoeff_pos hG.nonempty
    have hμ_lt1 : muCoeff G < 1 := muCoeff_lt_one_of_compact hG
    have hlog_neg : Real.log (muCoeff G) < 0 := Real.log_neg hμ_pos hμ_lt1
    have hrat_pos : 0 < coveringSpectralWeight G / coveringSpectralWeight F :=
      div_pos (coveringSpectralWeight_pos hG.nonempty) (coveringSpectralWeight_pos hF.nonempty)
    let lam : ℝ := min (-1) (Real.log (coveringSpectralWeight G / coveringSpectralWeight F) /
      (2 * Real.log (muCoeff G)) - 1)
    have hlam_neg : lam < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hlam_lt : lam < Real.log (coveringSpectralWeight G / coveringSpectralWeight F) /
        (2 * Real.log (muCoeff G)) :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmul : Real.log (coveringSpectralWeight G / coveringSpectralWeight F) <
        2 * lam * Real.log (muCoeff G) := by
      have h2log_neg : 2 * Real.log (muCoeff G) < 0 := by linarith
      have := (lt_div_iff_of_neg h2log_neg).mp hlam_lt
      linarith
    have hpow : coveringSpectralWeight G / coveringSpectralWeight F < (muCoeff G) ^ (2 * lam) := by
      rw [Real.rpow_def_of_pos hμ_pos, ← Real.exp_log hrat_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact ⟨lam, hlam_neg, charFun_lt_zero_of_isOneSided hF hOneF hlam_neg, hpow⟩

/-! ### Binary simplex entropy and multinomial bounds (`main.tex` lines 730–746) -/

/-- Binary entropy `H(x₁, ..., x_l) = - ∑_{i=0}^l x_i log₂ x_i` on the `l`-simplex, where
`x₀ = 1 - ∑_{i=1}^l x_i` and `0 · log₂ 0 = 0` (`main.tex` line 734). -/
@[expose] noncomputable def simplexEntropy {l : ℕ} (x : Fin l → ℝ) : ℝ :=
  -((1 - ∑ i, x i) * Real.logb 2 (1 - ∑ i, x i) + ∑ i, x i * Real.logb 2 (x i))

/-- Entropy-log inequality `H(x₁, ..., x_l) + ∑ x_i log₂ c_i ≤ log₂(1 + ∑ c_i)`
(`main.tex` eq. `(\ref{H+})`, lines 737–746). -/
theorem simplexEntropy_add_sum_logb_le {l : ℕ} (x c : Fin l → ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i ≤ 1) (hc_pos : ∀ i, 0 < c i) :
    simplexEntropy x + ∑ i, x i * Real.logb 2 (c i) ≤ Real.logb 2 (1 + ∑ i, c i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x₀ : ℝ := 1 - ∑ i, x i
  have hx₀ : 0 ≤ x₀ := by dsimp [x₀]; linarith
  let S : ℝ := 1 + ∑ i, c i
  have hS_pos : 0 < S := by
    dsimp [S]
    have : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ (hc_pos i).le
    linarith
  have hterm : ∀ u v : ℝ, 0 ≤ u → 0 < v → u * Real.log (v / S) - u * Real.log u ≤ v / S - u := by
    intro u v hu hv
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp only [zero_mul, sub_zero]
      exact div_nonneg hv.le hS_pos.le
    · have hdiv : 0 < (v / S) / u := div_pos (div_pos hv hS_pos) hu_pos
      have hlog := Real.log_le_sub_one_of_pos hdiv
      rw [Real.log_div (div_pos hv hS_pos).ne' hu_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hu_pos.ne'] at hmul
      linarith
  have h0 := hterm x₀ 1 hx₀ zero_lt_one
  have hi : ∑ i, (x i * Real.log (c i / S) - x i * Real.log (x i)) ≤
      ∑ i, (c i / S - x i) :=
    Finset.sum_le_sum fun i _ ↦ hterm (x i) (c i) (hx_nonneg i) (hc_pos i)
  have htot : (x₀ * Real.log (1 / S) - x₀ * Real.log x₀) +
      ∑ i, (x i * Real.log (c i / S) - x i * Real.log (x i)) ≤ 0 := by
    have hrhs : (1 / S - x₀) + ∑ i, (c i / S - x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      have hSne : S ≠ 0 := hS_pos.ne'
      have hSdef : 1 + ∑ i, c i = S := rfl
      have hx0def : x₀ + ∑ i, x i = 1 := by dsimp [x₀]; ring
      calc (1 / S - x₀) + ((∑ i, c i) / S - ∑ i, x i)
          = (1 + ∑ i, c i) / S - (x₀ + ∑ i, x i) := by ring
        _ = S / S - 1 := by rw [hSdef, hx0def]
        _ = 0 := by rw [div_self hSne, sub_self]
    linarith
  have hlhs_eq : (x₀ * Real.log (1 / S) - x₀ * Real.log x₀) +
      ∑ i, (x i * Real.log (c i / S) - x i * Real.log (x i)) =
      (-(x₀ * Real.log x₀ + ∑ i, x i * Real.log (x i)) + ∑ i, x i * Real.log (c i)) -
        Real.log S := by
    have hlog1 : Real.log (1 / S) = -Real.log S := by rw [one_div, Real.log_inv]
    have hlogi : ∀ i, x i * Real.log (c i / S) - x i * Real.log (x i) =
        x i * Real.log (c i) - x i * Real.log S - x i * Real.log (x i) := fun i ↦ by
      rw [Real.log_div (hc_pos i).ne' hS_pos.ne']; ring
    simp_rw [hlogi, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hlog1]
    dsimp [x₀]
    ring
  rw [hlhs_eq] at htot
  unfold simplexEntropy
  simp only [Real.logb, mul_div_assoc', ← Finset.sum_div]
  have hlhs_div :
      -((1 - ∑ i, x i) * Real.log (1 - ∑ i, x i) / Real.log 2 +
          (∑ i, x i * Real.log (x i)) / Real.log 2) +
        (∑ i, x i * Real.log (c i)) / Real.log 2 =
      (-((1 - ∑ i, x i) * Real.log (1 - ∑ i, x i) + ∑ i, x i * Real.log (x i)) +
        ∑ i, x i * Real.log (c i)) / Real.log 2 := by
    ring
  rw [hlhs_div, div_le_div_iff_of_pos_right hlog2]
  dsimp [x₀, S] at htot
  linarith

/-- Standard multinomial entropy upper bound
`C_n^{k₁, ..., k_l} ≤ 2^{n H(k₁/n, ..., k_l/n)}` (`main.tex` line 733). -/
theorem multinomial_le_two_rpow_simplexEntropy {l n : ℕ} (hn : 0 < n) (k : Fin l → ℕ)
    (hk : ∑ i, k i ≤ n) :
    (Nat.multinomial (univ : Finset (Fin (l + 1))) (Fin.cons (n - ∑ i, k i) k) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * simplexEntropy (fun i ↦ (k i : ℝ) / n)) := by
  let f : Fin (l + 1) → ℕ := Fin.cons (n - ∑ i, k i) k
  let p : Fin (l + 1) → ℝ := fun j ↦ (f j : ℝ) / n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_f : ∑ j : Fin (l + 1), f j = n := by
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    omega
  have hsum_p : ∑ j : Fin (l + 1), p j = 1 := by
    simp only [p, ← Finset.sum_div, ← Nat.cast_sum, hsum_f]
    exact div_self hnR.ne'
  have hmult_le : (Nat.multinomial (univ : Finset (Fin (l + 1))) f : ℝ) *
      ∏ j : Fin (l + 1), (p j) ^ (f j) ≤ 1 := by
    have hpow := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin (l + 1))) p n
    rw [hsum_p, one_pow] at hpow
    have hmem : f ∈ Finset.piAntidiag (univ : Finset (Fin (l + 1))) n :=
      Finset.mem_piAntidiag.mpr ⟨hsum_f, fun _ _ ↦ mem_univ _⟩
    have hle := Finset.single_le_sum
      (f := fun g : Fin (l + 1) → ℕ ↦
        (Nat.multinomial (univ : Finset (Fin (l + 1))) g : ℝ) *
          ∏ j : Fin (l + 1), (p j) ^ (g j))
      (fun g _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (div_nonneg (Nat.cast_nonneg _) hnR.le) _))
      hmem
    linarith
  have hprod_eq : ∏ j : Fin (l + 1), (p j) ^ (f j) =
      (2 : ℝ) ^ (-((n : ℝ) * simplexEntropy (fun i ↦ (k i : ℝ) / n))) := by
    have hterm : ∀ j : Fin (l + 1), (p j) ^ (f j) =
        (2 : ℝ) ^ ((n : ℝ) * (p j * Real.logb 2 (p j))) := by
      intro j
      rcases Nat.eq_zero_or_pos (f j) with h0 | hpos
      · simp [p, h0]
      · have hpj : 0 < p j := div_pos (Nat.cast_pos.mpr hpos) hnR
        have hexp : (n : ℝ) * (p j * Real.logb 2 (p j)) = (f j : ℝ) * Real.logb 2 (p j) := by
          dsimp [p]; field_simp [hnR.ne']
        rw [hexp, mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hpj, Real.rpow_natCast]
    simp_rw [hterm]
    rw [← Real.rpow_sum_of_pos (by norm_num), ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_succ]
    unfold simplexEntropy
    have hp0 : p 0 = 1 - ∑ i : Fin l, (k i : ℝ) / n := by
      simp only [p, f, Fin.cons_zero, ← Finset.sum_div, ← Nat.cast_sum]
      rw [Nat.cast_sub hk, sub_div, div_self hnR.ne']
    have hps : ∀ i : Fin l, p i.succ = (k i : ℝ) / n := fun i ↦ by
      simp [p, f]
    simp_rw [hp0, hps]
    ring
  rw [hprod_eq, Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_le_one (Real.rpow_pos_of_pos (by norm_num) _)] at hmult_le
  exact hmult_le

end Papers.arxiv_2212_01776
