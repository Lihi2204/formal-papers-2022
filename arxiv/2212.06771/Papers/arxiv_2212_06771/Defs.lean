module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Two
   types of the second Hankel determinant for the class $\mathcal{U}$ and the general class
   $\mathcal{S}$", arXiv:2212.06771, https://arxiv.org/abs/2212.06771. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.HankelToeplitz
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Core Definitions for Second-Order Hankel Determinants on Classes $\mathcal{U}$ and $\mathcal{S}$

This module defines the second-order Hankel determinant $H_2(n)(f) = a_n a_{n+2} - a_{n+1}^2$
as an abbreviation for `Complex.taylorSeqHankelDet f n 2`, the subclass $\mathcal{U} \subset
\mathcal{A}$ (`IsClassU`) as an abbreviation for the canonical `PaperLib` carrier
`Complex.IsAksentievClassU`, the extremal odd Koebe function $f(z) = z / (1 - z^2)$ with its
exact Taylor coefficients and Hankel determinants, and the Obradović–Tuneski conjecture
`ObradovicTuneskiHankelConjecture`.

## Main declarations

* `Papers.arxiv_2212_06771.secondHankelDet`: abbreviation for `Complex.taylorSeqHankelDet f n 2`.
* `Papers.arxiv_2212_06771.IsClassU`: abbreviation for `Complex.IsAksentievClassU`.
* `Papers.arxiv_2212_06771.oddKoebeFun`: $z \mapsto z / (1 - z^2)$, its membership in
  `IsClassU`, Taylor coefficients, and Hankel determinants $\|H_2(n)(f)\| = 1$.
* `Papers.arxiv_2212_06771.ObradovicTuneskiHankelConjecture`: open conjecture that
  $\|H_2(n)(f)\| \le 1$ for every $f \in \mathcal{U}$ with $a_2 = 0$ and every $n \ge 3$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2212.06771v1`):

* Section 1 (`\label{eq-1}` and display for $H_2(n)(f)$ and $\mathcal{U}$):
  `secondHankelDet`, `IsClassU`, `isClassU_iff_dslope`, `IsClassU.apply_ne_zero`.
* Section 2 (sharpness witness $f(z) = z / (1 - z^2)$ and `\label{conj}`):
  `oddKoebeFun`, `isClassU_oddKoebeFun`, `taylorCoeffZero_oddKoebeFun_even`,
  `taylorCoeffZero_oddKoebeFun_odd`, `norm_secondHankelDet_oddKoebeFun`,
  `ObradovicTuneskiHankelConjecture`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2212_06771

/-! ### Second-order Hankel determinant -/

/-- The second-order Hankel determinant $H_2(n)(f) = a_n a_{n+2} - a_{n+1}^2$ of a function
$f : \mathbb{C} \to \mathbb{C}$ at index $n \in \mathbb{N}$, defined via the canonical
`Complex.taylorSeqHankelDet f n 2` carrier. -/
noncomputable abbrev secondHankelDet (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorSeqHankelDet f n 2

/-- Definitional formula for `secondHankelDet`. -/
theorem secondHankelDet_def (f : ℂ → ℂ) (n : ℕ) :
    secondHankelDet f n =
      Complex.taylorCoeffZero f n * Complex.taylorCoeffZero f (n + 2) -
        Complex.taylorCoeffZero f (n + 1) ^ 2 :=
  Complex.taylorSeqHankelDet_two f n

/-- Explicit expansion of $H_2(3)(f) = a_3 a_5 - a_4^2$. -/
theorem secondHankelDet_three (f : ℂ → ℂ) :
    secondHankelDet f 3 =
      Complex.taylorCoeffZero f 3 * Complex.taylorCoeffZero f 5 -
        Complex.taylorCoeffZero f 4 ^ 2 :=
  secondHankelDet_def f 3

/-- Explicit expansion of $H_2(4)(f) = a_4 a_6 - a_5^2$. -/
theorem secondHankelDet_four (f : ℂ → ℂ) :
    secondHankelDet f 4 =
      Complex.taylorCoeffZero f 4 * Complex.taylorCoeffZero f 6 -
        Complex.taylorCoeffZero f 5 ^ 2 :=
  secondHankelDet_def f 4

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `secondHankelDet`. -/
theorem secondHankelDet_congr {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (n : ℕ) :
    secondHankelDet f₁ n = secondHankelDet f₂ n :=
  Complex.taylorSeqHankelDet_congr heq n 2

/-! ### The normalized analytic subclass $\mathcal{U}$ -/

/-- The class $\mathcal{U}$ of normalized analytic functions $f \in \mathcal{A}$ on the open unit
disc `Metric.ball (0 : ℂ) 1` satisfying $\|(z / f(z))^2 f'(z) - 1\| < 1$, identified with the
canonical `PaperLib` carrier `Complex.IsAksentievClassU`. -/
abbrev IsClassU (f : ℂ → ℂ) : Prop :=
  PaperLib.Complex.IsAksentievClassU f

/-- Characterization of `IsClassU` on the punctured open unit disc. -/
theorem isClassU_iff {f : ℂ → ℂ} :
    IsClassU f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1 := by
  rw [IsClassU, PaperLib.Complex.isAksentievClassU_iff_punctured]
  refine ⟨fun ⟨hfA, h⟩ ↦ ⟨hfA, fun z hz hz0 ↦ (h z hz hz0).2⟩,
    fun ⟨hfA, h⟩ ↦ ⟨hfA, fun z hz hz0 ↦ ⟨fun hfz ↦ ?_, h z hz hz0⟩⟩⟩
  have hlt := h z hz hz0
  simp [hfz] at hlt

/-- Definitional formula for `IsClassU` on the punctured open unit disc. -/
theorem isClassU_def (f : ℂ → ℂ) :
    IsClassU f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1 :=
  isClassU_iff

/-- Every function in `IsClassU` is nonvanishing on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsClassU.apply_ne_zero {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 :=
  ((PaperLib.Complex.isAksentievClassU_iff_punctured.mp hf).2 z hz hz0).1

/-- Equivalent formulation of `IsClassU` on all of `Metric.ball (0 : ℂ) 1` using `dslope f 0`. -/
theorem isClassU_iff_dslope {f : ℂ → ℂ} :
    IsClassU f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < 1 := by
  rw [IsClassU, PaperLib.Complex.isAksentievClassU_iff]
  refine ⟨fun ⟨hfA, _, h⟩ ↦ ⟨hfA, fun z hz ↦ by simpa [div_eq_mul_inv, mul_comm] using h z hz⟩,
    fun ⟨hfA, h⟩ ↦ ⟨hfA, fun z hz hdz ↦ ?_, fun z hz ↦ by
      simpa [div_eq_mul_inv, mul_comm] using h z hz⟩⟩
  have hlt := h z hz
  simp [hdz] at hlt

/-! ### Extremal odd Koebe function $f(z) = z / (1 - z^2)$ -/

/-- The extremal odd univalent function $f(z) = z / (1 - z^2) = z + z^3 + z^5 + \cdots$. -/
noncomputable def oddKoebeFun (z : ℂ) : ℂ := z / (1 - z ^ 2)

/-- Definitional formula for `oddKoebeFun`. -/
theorem oddKoebeFun_def : oddKoebeFun = fun z : ℂ ↦ z / (1 - z ^ 2) := by
  ext z; rw [oddKoebeFun]

/-- Pointwise evaluation of `oddKoebeFun`. -/
@[simp, grind =]
theorem oddKoebeFun_apply (z : ℂ) : oddKoebeFun z = z / (1 - z ^ 2) := by
  rw [oddKoebeFun]

/-- `oddKoebeFun` vanishes at `0`. -/
theorem oddKoebeFun_zero : oddKoebeFun 0 = 0 := by simp

private lemma one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ^ 2 ≠ 0 := by
  intro h
  have h1 : z ^ 2 = 1 := sub_eq_zero.mp h |>.symm
  have hn : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_one]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- Derivative of `oddKoebeFun` wherever $1 - z^2 \ne 0$. -/
theorem hasDerivAt_oddKoebeFun {z : ℂ} (hz : 1 - z ^ 2 ≠ 0) :
    HasDerivAt oddKoebeFun ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := by
  rw [oddKoebeFun_def]
  have d1 : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have d2 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℂ))
  exact (d1.div d2 hz).congr_deriv (by field_simp [hz]; ring)

/-- `oddKoebeFun` belongs to the class $\mathcal{U}$. -/
theorem isClassU_oddKoebeFun : IsClassU oddKoebeFun := by
  have hd0 : HasDerivAt oddKoebeFun 1 0 := by
    simpa using hasDerivAt_oddKoebeFun (one_sub_sq_ne_zero (mem_ball_self one_pos))
  refine isClassU_iff.mpr ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦ (hasDerivAt_oddKoebeFun
      (one_sub_sq_ne_zero hz)).differentiableAt.differentiableWithinAt,
    oddKoebeFun_zero, hd0.deriv⟩, fun z hz hz0 ↦ ?_⟩
  have h1z : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  have hderiv : deriv oddKoebeFun z = (1 + z ^ 2) / (1 - z ^ 2) ^ 2 :=
    (hasDerivAt_oddKoebeFun h1z).deriv
  rw [oddKoebeFun_apply, hderiv]
  have hquot : z / (z / (1 - z ^ 2)) = 1 - z ^ 2 := by field_simp [hz0, h1z]
  rw [hquot]
  have hid : (1 - z ^ 2) ^ 2 * ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) - 1 = z ^ 2 := by
    field_simp [h1z]; ring
  rw [hid, norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- Power series expansion $z / (1 - z^2) = \sum_{n=0}^\infty a_n z^n$ on `Metric.ball (0 : ℂ) 1`
with $a_{2k+1} = 1$ and $a_{2k} = 0$. -/
theorem hasSum_oddKoebeFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if Odd n then (1 : ℂ) else 0) * z ^ n) (oddKoebeFun z) := by
  have h1z : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  have hnorm : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hgeom : HasSum (fun k : ℕ ↦ z ^ (2 * k + 1)) (oddKoebeFun z) := by
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left z
    rw [oddKoebeFun_apply, div_eq_mul_inv]
    refine hg.congr_fun fun k ↦ ?_
    rw [← pow_mul, ← pow_succ']
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp at h; omega
  refine ((Function.Injective.hasSum_iff hinj (f := fun n : ℕ ↦
      (if Odd n then (1 : ℂ) else 0) * z ^ n) ?_).mp ?_)
  · intro n hn
    have heven : ¬ Odd n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [heven]
  · exact hgeom.congr_fun fun k ↦ by simp [Odd]

/-- Even Taylor coefficients of `oddKoebeFun` at `0` vanish. -/
theorem taylorCoeffZero_oddKoebeFun_even (k : ℕ) :
    Complex.taylorCoeffZero oddKoebeFun (2 * k) = 0 := by
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_oddKoebeFun hz)]
  simp

/-- Odd Taylor coefficients of `oddKoebeFun` at `0` equal `1`. -/
theorem taylorCoeffZero_oddKoebeFun_odd (k : ℕ) :
    Complex.taylorCoeffZero oddKoebeFun (2 * k + 1) = 1 := by
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_oddKoebeFun hz)]
  simp

/-- At every odd index $n = 2k + 1$, $H_2(2k + 1)(\mathrm{oddKoebeFun}) = 1$. -/
theorem secondHankelDet_oddKoebeFun_odd (k : ℕ) :
    secondHankelDet oddKoebeFun (2 * k + 1) = 1 := by
  rw [secondHankelDet_def,
    show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    taylorCoeffZero_oddKoebeFun_odd, taylorCoeffZero_oddKoebeFun_odd,
    taylorCoeffZero_oddKoebeFun_even]
  ring

/-- At every even index $n = 2k$, $H_2(2k)(\mathrm{oddKoebeFun}) = -1$. -/
theorem secondHankelDet_oddKoebeFun_even (k : ℕ) :
    secondHankelDet oddKoebeFun (2 * k) = -1 := by
  rw [secondHankelDet_def,
    show 2 * k + 2 = 2 * (k + 1) by omega,
    taylorCoeffZero_oddKoebeFun_even, taylorCoeffZero_oddKoebeFun_even,
    taylorCoeffZero_oddKoebeFun_odd]
  ring

/-- For every $n \in \mathbb{N}$, $\|H_2(n)(\mathrm{oddKoebeFun})\| = 1$. -/
theorem norm_secondHankelDet_oddKoebeFun (n : ℕ) :
    ‖secondHankelDet oddKoebeFun n‖ = 1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, secondHankelDet_oddKoebeFun_even, norm_neg, norm_one]
  · rw [secondHankelDet_oddKoebeFun_odd, norm_one]

/-- Sharpness value $H_2(3)(\mathrm{oddKoebeFun}) = 1$. -/
theorem secondHankelDet_three_oddKoebeFun :
    secondHankelDet oddKoebeFun 3 = 1 :=
  secondHankelDet_oddKoebeFun_odd 1

/-- Sharpness value $H_2(4)(\mathrm{oddKoebeFun}) = -1$ and
$\|H_2(4)(\mathrm{oddKoebeFun})\| = 1$. -/
theorem secondHankelDet_four_oddKoebeFun :
    secondHankelDet oddKoebeFun 4 = -1 ∧ ‖secondHankelDet oddKoebeFun 4‖ = 1 :=
  ⟨secondHankelDet_oddKoebeFun_even 2, norm_secondHankelDet_oddKoebeFun 4⟩

/-! ### Non-vacuity and non-tautology witnesses for `IsClassU` -/

/-- Positive non-vacuity witness: the class $\mathcal{U}$ is nonempty. -/
theorem exists_isClassU : ∃ f : ℂ → ℂ, IsClassU f := ⟨oddKoebeFun, isClassU_oddKoebeFun⟩

/-- Negative witness: $z \mapsto z + z^2$ belongs to $\mathcal{A}$ but not to $\mathcal{U}$. -/
theorem not_isClassU_id_add_sq : ¬ IsClassU (fun z : ℂ ↦ z + z ^ 2) := by
  intro hf
  have hlt := (isClassU_iff.mp hf).2 (-3 / 4 : ℂ) (by rw [mem_ball_zero_iff]; norm_num)
    (by norm_num)
  have hd : deriv (fun z : ℂ ↦ z + z ^ 2) (-3 / 4 : ℂ) = -1 / 2 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z + z ^ 2) (1 + 2 * (-3 / 4 : ℂ)) (-3 / 4 : ℂ) := by
      simpa using (hasDerivAt_id' (-3 / 4 : ℂ)).fun_add (hasDerivAt_pow 2 (-3 / 4 : ℂ))
    rw [h1.deriv]; norm_num
  rw [hd] at hlt
  norm_num at hlt

/-- Negative non-tautology witness: not every function belongs to $\mathcal{U}$. -/
theorem exists_not_isClassU : ∃ f : ℂ → ℂ, ¬ IsClassU f :=
  ⟨fun z : ℂ ↦ z + z ^ 2, not_isClassU_id_add_sq⟩

/-! ### Obradović–Tuneski conjecture for $H_2(n)$ on $\mathcal{U}$ with $a_2 = 0$ -/

/-- **Obradović–Tuneski conjecture** (`\label{conj}` in `arXiv:2212.06771`): if $f \in \mathcal{U}$
and $a_2 = f''(0)/2 = 0$, then $\|H_2(n)(f)\| \le 1$ for every integer $n \ge 3$. -/
def ObradovicTuneskiHankelConjecture : Prop :=
  ∀ f : ℂ → ℂ, IsClassU f → Complex.taylorCoeffZero f 2 = 0 →
    ∀ n : ℕ, 3 ≤ n → ‖secondHankelDet f n‖ ≤ 1

/-- Definitional formula for `ObradovicTuneskiHankelConjecture`. -/
theorem obradovicTuneskiHankelConjecture_def :
    ObradovicTuneskiHankelConjecture ↔
      ∀ f : ℂ → ℂ, IsClassU f → Complex.taylorCoeffZero f 2 = 0 →
        ∀ n : ℕ, 3 ≤ n → ‖secondHankelDet f n‖ ≤ 1 := Iff.rfl

/-- Characterization of `ObradovicTuneskiHankelConjecture`. -/
@[simp, grind =]
theorem obradovicTuneskiHankelConjecture_iff :
    ObradovicTuneskiHankelConjecture ↔
      ∀ f : ℂ → ℂ, IsClassU f → Complex.taylorCoeffZero f 2 = 0 →
        ∀ n : ℕ, 3 ≤ n → ‖secondHankelDet f n‖ ≤ 1 := Iff.rfl

/-- Sharpness check for `ObradovicTuneskiHankelConjecture`: `oddKoebeFun` satisfies all hypotheses
and achieves equality $\|H_2(n)(f)\| = 1$ for every $n \ge 3$. -/
theorem oddKoebeFun_sharp_for_conjecture :
    IsClassU oddKoebeFun ∧ Complex.taylorCoeffZero oddKoebeFun 2 = 0 ∧
      ∀ n : ℕ, 3 ≤ n → ‖secondHankelDet oddKoebeFun n‖ = 1 :=
  ⟨isClassU_oddKoebeFun, taylorCoeffZero_oddKoebeFun_even 1,
    fun n _ ↦ norm_secondHankelDet_oddKoebeFun n⟩

end Papers.arxiv_2212_06771
