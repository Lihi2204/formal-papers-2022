module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12472.CoveringTheorem
public import Papers.arxiv_2210_12472.Defs
public import Papers.arxiv_2210_12472.HermitePotential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Polarization Corollaries for Antipodal $2d$-Point Configurations on $S^{d-1}$

Formalizes Section 3 and Section 6 (`main.tex:181-190, 325-351`) of Sergiy Borodachov's paper
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`):

* `Papers.«arxiv-2210.12472».corollary_polarization`: Corollary `\ref{polarization}` (`\eqref{P}`)
  — for every antipodal $2d$-point configuration $\omega_{2d}$ on $S^{d-1}$ ($d \ge 2$) and any
  regular cross-polytope $\overline{\omega}_{2d}$,
  $P^g(\omega_{2d}, S^{d-1}) \le P^g(\overline{\omega}_{2d}, S^{d-1}) =
  d(g(1/\sqrt{d}) + g(-1/\sqrt{d}))$.
* `Papers.«arxiv-2210.12472».corollary_uniqueness`: Corollary `\ref{uniqueness}` — when $g'' > 0$
  on $(-1, 1)$, equality holds in `\eqref{P}` if and only if $\omega_{2d}$ is a regular
  cross-polytope inscribed in $S^{d-1}$.
* `Papers.«arxiv-2210.12472».corollary_polarization_dist`, `corollary_uniqueness_dist`:
  distance-squared Problem `\ref{P2}` formulations via $g(t) = f(2 - 2t)$.
* `Papers.«arxiv-2210.12472».nonvacuity_polarization_and_covering`: explicit non-vacuity witness
  verifying that all standing and local hypotheses of Theorem `\ref{covering}`,
  Theorem `\ref{mstiff}`, Corollary `\ref{polarization}`, and Corollary `\ref{uniqueness}` are
  jointly inhabited on a genuine regular cross-polytope and strictly convex potential.
-/

open scoped InnerProductSpace

namespace Papers.arxiv_2210_12472

public section

/-- Corollary `\ref{polarization}` (`\eqref{P}`, `main.tex:181-186, 332-345`):
if $g : [-1, 1] \to (-\infty, \infty]$ is finite and continuous on $[-1, 1)$ with
$g(1) = \lim_{t \to 1^-} g(t)$, twice differentiable on $(-1, 1)$, and $g''$ is non-negative and
convex on $(-1, 1)$, then every antipodal $2d$-point configuration $\omega_{2d}$ on $S^{d-1}$
($d \ge 2$) satisfies
$P^g(\omega_{2d}, S^{d-1}) \le P^g(\overline{\omega}_{2d}, S^{d-1}) =
d (g(1/\sqrt{d}) + g(-1/\sqrt{d}))$
for any regular cross-polytope $\overline{\omega}_{2d}$. -/
theorem corollary_polarization {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hnonneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv (deriv (fun t ↦ (g t).toReal)) t)
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal))))
    {ω ωBar : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω)
    (hrcp : IsRegularCrossPolytope (Set.range fun i ↦ (ωBar i : Euc d))) :
    configPolarization g ω ≤ configPolarization g ωBar ∧
      configPolarization g ωBar =
        (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) := by
  have hbar : configPolarization g ωBar = configPolarization g (stdCrossPolytope d) :=
    configPolarization_of_isRegularCrossPolytope g hrcp
  have hval : configPolarization g (stdCrossPolytope d) =
      (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) :=
    theorem_mstiff_polarization_eq hd hg hd1 hd2 hconv
  have hcent : IsCentered ω := corollary_centered hd hant
  have hle : configPolarization g ω ≤ configPolarization g (stdCrossPolytope d) :=
    configPolarization_le_of_isCentered hd hg hd1 hd2 hnonneg hconv hcent
  exact ⟨hbar.symm ▸ hle, hbar.trans hval⟩

/-- Corollary `\ref{uniqueness}` (`main.tex:188-190, 348-351`):
under the assumptions of Corollary `\ref{polarization}`, if $g''$ is strictly positive on $(-1, 1)$,
then equality holds in `\eqref{P}` if and only if $\omega_{2d}$ is the vertex set of a regular
cross-polytope inscribed in $S^{d-1}$. -/
theorem corollary_uniqueness {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < deriv (deriv (fun t ↦ (g t).toReal)) t)
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal))))
    {ω ωBar : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω)
    (hrcp : IsRegularCrossPolytope (Set.range fun i ↦ (ωBar i : Euc d))) :
    configPolarization g ω = configPolarization g ωBar ↔
      IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d)) := by
  have hbar : configPolarization g ωBar = configPolarization g (stdCrossPolytope d) :=
    configPolarization_of_isRegularCrossPolytope g hrcp
  have hval : configPolarization g (stdCrossPolytope d) =
      (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) :=
    theorem_mstiff_polarization_eq hd hg hd1 hd2 hconv
  constructor
  · intro heq
    have heq_val : configPolarization g ω =
        (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) :=
      heq.trans (hbar.trans hval)
    obtain ⟨xStar, hxStar, hsup⟩ := exists_centered_dotCovering_witness hd hant
    have habs : ∀ i : Fin (2 * d), |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| = 1 / Real.sqrt d :=
      abs_inner_eq_inv_sqrt_of_polarization_eq hd hg hd1 hd2 hpos xStar hxStar heq_val
    have hex_pos : ∃ k : Fin (2 * d), ⟪(xStar : Euc d), (ω k : Euc d)⟫_ℝ = 1 / Real.sqrt d := by
      let i₀ : Fin (2 * d) := ⟨0, by omega⟩
      rcases eq_or_eq_neg_of_abs_eq (habs i₀) with h | h
      · exact ⟨i₀, h⟩
      · obtain ⟨j₀, hj₀⟩ := (isAntipodal_iff ω).mp hant i₀
        refine ⟨j₀, ?_⟩
        rw [hj₀, inner_neg_right, h, neg_neg]
    obtain ⟨k, hk⟩ := hex_pos
    have hge : 1 / Real.sqrt d ≤ dotCovering ω := by
      rw [← hsup, ← hk]
      exact le_ciSup (f := fun i : Fin (2 * d) ↦ ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ)
        (Finite.bddAbove_range _) k
    have hdot_eq : dotCovering ω = 1 / Real.sqrt d := le_antisymm (theorem_covering_le hd hant) hge
    exact (theorem_covering_eq_iff hd hant).mp hdot_eq
  · intro hω
    rw [configPolarization_of_isRegularCrossPolytope g hω, hbar]

/-- Distance-squared Problem `\ref{P2}` formulation of Corollary `\ref{polarization}`
(`main.tex:133-149, 165-171, 181-186`): with $g(t) := f(2 - 2t)$, every antipodal $2d$-point
configuration $\omega_{2d}$ on $S^{d-1}$ ($d \ge 2$) satisfies
$P_f(\omega_{2d}, S^{d-1}) \le P_f(\overline{\omega}_{2d}, S^{d-1})$. -/
theorem corollary_polarization_dist {d : ℕ} (hd : 2 ≤ d) {f : ℝ → EReal}
    (hf : IsPotentialFun f)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (f (2 - 2 * t)).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (f (2 - 2 * t)).toReal)) (Set.Ioo (-1) 1))
    (hnonneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv (deriv (fun t ↦ (f (2 - 2 * t)).toReal)) t)
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (f (2 - 2 * t)).toReal))))
    {ω ωBar : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω)
    (hrcp : IsRegularCrossPolytope (Set.range fun i ↦ (ωBar i : Euc d))) :
    distPolarization f ω ≤ distPolarization f ωBar ∧
      distPolarization f ωBar =
        (d : EReal) * (f (2 - 2 / Real.sqrt d) + f (2 + 2 / Real.sqrt d)) := by
  have hg : IsDotPotentialFun (fun t ↦ f (2 - 2 * t)) :=
    (isPotentialFun_iff_isDotPotentialFun f).mp hf
  have hpol := corollary_polarization hd hg hd1 hd2 hnonneg hconv hant hrcp
  rw [distPolarization_eq_configPolarization f ω, distPolarization_eq_configPolarization f ωBar]
  refine ⟨hpol.1, ?_⟩
  rw [hpol.2]
  congr 2
  · congr 1; ring
  · congr 1; ring

/-- Distance-squared Problem `\ref{P2}` formulation of Corollary `\ref{uniqueness}`
(`main.tex:165-171, 188-190`): when $g'' > 0$ on $(-1, 1)$ for $g(t) := f(2 - 2t)$, equality
$P_f(\omega_{2d}, S^{d-1}) = P_f(\overline{\omega}_{2d}, S^{d-1})$ holds if and only if
$\omega_{2d}$ is a regular cross-polytope inscribed in $S^{d-1}$. -/
theorem corollary_uniqueness_dist {d : ℕ} (hd : 2 ≤ d) {f : ℝ → EReal}
    (hf : IsPotentialFun f)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (f (2 - 2 * t)).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (f (2 - 2 * t)).toReal)) (Set.Ioo (-1) 1))
    (hpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < deriv (deriv (fun t ↦ (f (2 - 2 * t)).toReal)) t)
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (f (2 - 2 * t)).toReal))))
    {ω ωBar : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω)
    (hrcp : IsRegularCrossPolytope (Set.range fun i ↦ (ωBar i : Euc d))) :
    distPolarization f ω = distPolarization f ωBar ↔
      IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d)) := by
  have hg : IsDotPotentialFun (fun t ↦ f (2 - 2 * t)) :=
    (isPotentialFun_iff_isDotPotentialFun f).mp hf
  rw [distPolarization_eq_configPolarization f ω, distPolarization_eq_configPolarization f ωBar]
  exact corollary_uniqueness hd hg hd1 hd2 hpos hconv hant hrcp

/-- Non-vacuity witness: in dimension $d = 3$ (strictly beyond $d = 2$), the standard regular
cross-polytope and the smooth potential $g(t) = t^4 / 12 + t^2 / 2$ (whose second derivative
$g''(t) = t^2 + 1$ is strictly positive and convex on $(-1, 1)$) jointly satisfy every hypothesis
of Theorem `\ref{covering}`, Theorem `\ref{mstiff}`, Corollary `\ref{polarization}`, and
Corollary `\ref{uniqueness}`. -/
theorem nonvacuity_polarization_and_covering :
    ∃ (d : ℕ) (_ : 2 ≤ d) (g : ℝ → EReal) (ω : Fin (2 * d) → UnitSphere d),
      IsAntipodal ω ∧
      IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d)) ∧
      IsDotPotentialFun g ∧
      DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1) ∧
      DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < deriv (deriv (fun t ↦ (g t).toReal)) t) ∧
      ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal))) := by
  let g₀ : ℝ → ℝ := fun t ↦ t ^ 4 / 12 + t ^ 2 / 2
  let g : ℝ → EReal := fun t ↦ (g₀ t : EReal)
  have htoReal : (fun t ↦ (g t).toReal) = g₀ := by
    ext t
    exact EReal.toReal_coe (g₀ t)
  have hderiv1 : ∀ t : ℝ, HasDerivAt g₀ (t ^ 3 / 3 + t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 12) (4 * t ^ 3 / 12) t :=
      (hasDerivAt_pow 4 t).div_const 12
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * t ^ 1 / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    convert h1.add h2 using 1
    ring
  have hderiv1_eq : deriv g₀ = fun t : ℝ ↦ t ^ 3 / 3 + t := by
    ext t
    exact (hderiv1 t).deriv
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 + x) (t ^ 2 + 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (3 * t ^ 2 / 3) t :=
      (hasDerivAt_pow 3 t).div_const 3
    have h2 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    convert h1.add h2 using 1
    ring
  have hderiv2_eq : deriv (deriv g₀) = fun t : ℝ ↦ t ^ 2 + 1 := by
    rw [hderiv1_eq]
    ext t
    exact (hderiv2 t).deriv
  refine ⟨3, by omega, g, stdCrossPolytope 3, isAntipodal_stdCrossPolytope 3,
    isRegularCrossPolytope_stdCrossPolytope 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDotPotentialFun_iff]
    refine ⟨fun t _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, EReal.coe_ne_bot _, ?_, ?_⟩
    · have hcont : Continuous g₀ := by fun_prop
      exact (EReal.continuous_coe_iff.mpr hcont).continuousOn
    · have hcont : Continuous g₀ := by fun_prop
      exact ((EReal.continuous_coe_iff.mpr hcont).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
  · rw [htoReal]
    exact fun t _ ↦ (hderiv1 t).differentiableAt.differentiableWithinAt
  · rw [htoReal, hderiv1_eq]
    exact fun t _ ↦ (hderiv2 t).differentiableAt.differentiableWithinAt
  · rw [htoReal, hderiv2_eq]
    intro t _
    nlinarith [sq_nonneg t]
  · rw [htoReal, hderiv2_eq]
    have hsq : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun t : ℝ ↦ t ^ 2) :=
      (even_two.convexOn_pow).subset (Set.subset_univ _) (convex_Ioo (-1) 1)
    exact hsq.add (convexOn_const 1 (convex_Ioo (-1) 1))

end

end Papers.arxiv_2210_12472
