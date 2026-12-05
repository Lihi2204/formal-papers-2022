module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Conserved currents from
   nonlocal constants in relativistic scalar field theories", arXiv:2208.04442 (v1),
   https://arxiv.org/abs/2208.04442. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04442.HomogeneousDissipative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Interacting Real Scalar Field Theory

Four-dimensional nonlinear interacting real scalar field theories on flat Minkowski spacetime
`EuclideanSpace ℝ (Fin 4)`: power-series self-interaction potentials `U_{(m,g)}`, canonical
Lagrangian `L_{(m,g)}`, Euler-Lagrange field equation, vanishing of the two trial nonlocal
constants on compact smooth-boundary domains, the conserved energy-momentum tensor `T^μ_ν`,
the free Klein-Gordon proportional-derivative degeneracy `K^μ_ν = T^μ_ν` with repaired parameter
`ρ = -(m²)⁻¹`, the scaling-current analysis selecting massless `φ⁴`-theory, the homogeneous
currents `J^μ` and `H^{μν}` with the repaired spacetime modulus identity for `|φ(x)|`, and
intended-domain non-vacuity witnesses for free Klein-Gordon and massless `φ⁴` solutions.

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`),
  Subsection `\ref{sub:KG}`:
  - Lagrangian `\eqref{eq:nl}`, potential `\eqref{eq:nl2}`, Euler-Lagrange equation
    `\eqref{eq:ninEOM}`
  - Trial nonlocal constants `\eqref{eq:asa}`, `\eqref{eq:asd}`, `\eqref{eq:asasdf}`,
    `\eqref{eq:asd234}`
  - Energy-momentum tensor `\eqref{eq:tT}` and free Klein-Gordon degeneracy `K^μ_ν = T^μ_ν`
    (repaired `ρ = -(m²)⁻¹`)
  - Scaling analysis `\eqref{eq:x11}`, massless `φ⁴` current `\eqref{eq:jv}`, homogeneous currents
    `\eqref{eq:jkly}` and `\eqref{eq:homHfdfd}`, and repaired modulus identity `\eqref{eq:DISTmass}`

## Formalization Notes

In Subsection `\ref{sub:KG}` of `arXiv:2208.04442v1`:
* Before `\eqref{eq:asasdf}`, the prose states `∂φ_ε/∂ε|_{ε=0} = ∂_μ φ` for `φ_ε = (1 + ε) φ`,
  whereas the derivative is `φ` (as used in `\eqref{eq:asasdf}` itself).
* For the free Klein-Gordon Lagrangian `L_{(m,0)}`, the proportional-derivative condition
  `δL/δ(∂^μ φ) = ρ ∂_μ(δL/δφ)` holds for `m ≠ 0` with `ρ = -(m²)⁻¹` (yielding `K^μ_ν = T^μ_ν`),
  not the printed `ρ = 1 / (2 m²)`; `not_satisfiesProportionalDerivCondOn_freeKG_printed_rho`
  exhibits a smooth on-shell counterexample to `ρ = 1 / (2 m²)`.
* In `\eqref{eq:x11}`, the variation is evaluated around `φ` as `φ + ε φ` (matching the repaired
  Corollary `\ref{teo:ssf3}`).
* In `\eqref{eq:DISTmass}`, the contraction term carries `+ 2 x_μ J^μ_{(0,g_4)}` rather than
  `- 2 x_μ J^μ_{(0,g_4)}` (inherited from `\eqref{eq:DIST}`).

## Main declarations

* `realNonlinearPotential`, `realNonlinearLagrangian`,
  `isEulerLagrangeSolOn_realNonlinearLagrangian_iff`: 4D real nonlinear interacting scalar field
  theory and Euler-Lagrange equation.
* `nonlocalConstant_realNonlinear_shift_neg_one_eq_zero`,
  `nonlocalConstant_realNonlinear_scale_eq_zero`: vanishing of the two trial nonlocal constants.
* `energyMomentumCurrent_realNonlinearLagrangian_conserved`,
  `proportionalDerivTensor_freeKG_eq_energyMomentum`, `proportionalDerivCurrent_freeKG_conserved`:
  conserved energy-momentum tensor and free Klein-Gordon degeneracy `K = T` with `ρ = -(m²)⁻¹`.
* `realPhi4Current_conserved`, `homCurrentJ_realPhi4_conserved`, `homCurrentH_realPhi4_conserved`,
  `abs_field_realPhi4_eq_sqrt`: massless `φ⁴` currents and repaired spacetime modulus identity.
* `freeKGPlaneWave_nonvacuity`, `masslessPhi4Sol_nonvacuity`: smooth non-vacuity witnesses.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2208_04442

/-! ### Nonlinear Interacting Real Potential and Lagrangian -/

section PotentialAndLagrangian

/-- Power-series self-interaction potential
`U_{(m,g)}(u) = (1/2) m² u² + ∑_{n ≥ 3} (1/n!) g_n uⁿ`. -/
def realNonlinearPotential (m : ℝ) (g : ℕ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m ^ 2 * u ^ 2 +
    ∑' n : ℕ, if 3 ≤ n then (1 / (n.factorial : ℝ)) * g n * u ^ n else 0

theorem realNonlinearPotential_def (m : ℝ) (g : ℕ → ℝ) (u : ℝ) :
    realNonlinearPotential m g u =
      (1 / 2 : ℝ) * m ^ 2 * u ^ 2 +
        ∑' n : ℕ, if 3 ≤ n then (1 / (n.factorial : ℝ)) * g n * u ^ n else 0 := by
  rw [realNonlinearPotential]

/-- Formal termwise derivative of `U_{(m,g)}`:
`U'_{(m,g)}(u) = m² u + ∑_{n ≥ 3} (1/(n-1)!) g_n u^{n-1}`. -/
def realNonlinearPotentialDeriv (m : ℝ) (g : ℕ → ℝ) (u : ℝ) : ℝ :=
  m ^ 2 * u +
    ∑' n : ℕ, if 3 ≤ n then (1 / ((n - 1).factorial : ℝ)) * g n * u ^ (n - 1) else 0

theorem realNonlinearPotentialDeriv_def (m : ℝ) (g : ℕ → ℝ) (u : ℝ) :
    realNonlinearPotentialDeriv m g u =
      m ^ 2 * u +
        ∑' n : ℕ, if 3 ≤ n then (1 / ((n - 1).factorial : ℝ)) * g n * u ^ (n - 1) else 0 := by
  rw [realNonlinearPotentialDeriv]

/-- Coupling sequence selecting the pure `φ⁴` self-interaction (`n = 4`, coupling `g₄`). -/
def realPhi4Coupling (g₄ : ℝ) : ℕ → ℝ := Function.update (0 : ℕ → ℝ) 4 g₄

theorem realPhi4Coupling_def (g₄ : ℝ) :
    realPhi4Coupling g₄ = Function.update (0 : ℕ → ℝ) 4 g₄ := by rw [realPhi4Coupling]

@[simp]
theorem realPhi4Coupling_apply (g₄ : ℝ) (n : ℕ) :
    realPhi4Coupling g₄ n = if n = 4 then g₄ else 0 := by
  rw [realPhi4Coupling_def, Function.update_apply]; simp

/-- Four-dimensional nonlinear interacting real scalar Lagrangian density
`L_{(m,g)}(x, u, p) = (1/2) η(p, p) - U_{(m,g)}(u)`. -/
def realNonlinearLagrangian (m : ℝ) (g : ℕ → ℝ) : Lagrangian 4 :=
  canonicalLagrangian (realNonlinearPotential m g)

theorem realNonlinearLagrangian_def (m : ℝ) (g : ℕ → ℝ) :
    realNonlinearLagrangian m g = canonicalLagrangian (realNonlinearPotential m g) := by
  rw [realNonlinearLagrangian]

@[simp]
theorem realNonlinearLagrangian_apply (m : ℝ) (g : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    realNonlinearLagrangian m g (x, u, p) =
      (1 / 2 : ℝ) * minkowskiInner p p - realNonlinearPotential m g u := by
  rw [realNonlinearLagrangian_def, canonicalLagrangian_apply]

/-- Spacetime independence of `realNonlinearLagrangian m g`. -/
theorem isSpacetimeIndependent_realNonlinearLagrangian (m : ℝ) (g : ℕ → ℝ) :
    IsSpacetimeIndependent (realNonlinearLagrangian m g) := by
  rw [realNonlinearLagrangian_def]
  exact isSpacetimeIndependent_canonicalLagrangian (realNonlinearPotential m g)

/-- Free massless theory specialization `U_{(0,0)}(u) = 0`. -/
theorem realNonlinearPotential_free (u : ℝ) : realNonlinearPotential 0 0 u = 0 := by
  simp [realNonlinearPotential_def]

/-- Free Klein-Gordon specialization `U_{(m,0)}(u) = (1/2) m² u²`. -/
theorem realNonlinearPotential_kleinGordon (m u : ℝ) :
    realNonlinearPotential m 0 u = (1 / 2 : ℝ) * m ^ 2 * u ^ 2 := by
  simp [realNonlinearPotential_def]

/-- `φ⁴`-theory specialization `U_{(m,g₄)}(u) = (1/2) m² u² + (1/24) g₄ u⁴`. -/
theorem realNonlinearPotential_phi4 (m g₄ u : ℝ) :
    realNonlinearPotential m (realPhi4Coupling g₄) u =
      (1 / 2 : ℝ) * m ^ 2 * u ^ 2 + (1 / 24 : ℝ) * g₄ * u ^ 4 := by
  rw [realNonlinearPotential_def, tsum_eq_single (4 : ℕ)]
  · norm_num [Nat.factorial]
  · intro n hn; simp [hn]

/-- Free massless derivative specialization `U'_{(0,0)}(u) = 0`. -/
theorem realNonlinearPotentialDeriv_free (u : ℝ) : realNonlinearPotentialDeriv 0 0 u = 0 := by
  simp [realNonlinearPotentialDeriv_def]

/-- Free Klein-Gordon derivative specialization `U'_{(m,0)}(u) = m² u`. -/
theorem realNonlinearPotentialDeriv_kleinGordon (m u : ℝ) :
    realNonlinearPotentialDeriv m 0 u = m ^ 2 * u := by
  simp [realNonlinearPotentialDeriv_def]

/-- `φ⁴`-theory derivative specialization `U'_{(m,g₄)}(u) = m² u + (1/6) g₄ u³`. -/
theorem realNonlinearPotentialDeriv_phi4 (m g₄ u : ℝ) :
    realNonlinearPotentialDeriv m (realPhi4Coupling g₄) u =
      m ^ 2 * u + (1 / 6 : ℝ) * g₄ * u ^ 3 := by
  rw [realNonlinearPotentialDeriv_def, tsum_eq_single (4 : ℕ)]
  · norm_num [Nat.factorial]
  · intro n hn; simp [hn]

private theorem realNonlinearPotential_eq_finset_sum (m : ℝ) {g : ℕ → ℝ} {N : ℕ}
    (hN : ∀ n, N ≤ n → g n = 0) :
    realNonlinearPotential m g = fun u ↦ (1 / 2 : ℝ) * m ^ 2 * u ^ 2 +
      ∑ n ∈ Finset.range N, if 3 ≤ n then (1 / (n.factorial : ℝ)) * g n * u ^ n else 0 := by
  funext u; rw [realNonlinearPotential_def]; congr 1
  rw [tsum_eq_sum (s := Finset.range N)]
  intro n hn; simp [hN n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn))]

/-- Termwise differentiability of `realNonlinearPotential` for any finitely supported coupling
sequence. -/
theorem hasDerivAt_realNonlinearPotential_of_finSupport (m : ℝ) {g : ℕ → ℝ}
    (hg : ∃ N : ℕ, ∀ n, N ≤ n → g n = 0) (u : ℝ) :
    HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g u) u := by
  rcases hg with ⟨N, hN⟩
  have hval : realNonlinearPotentialDeriv m g u = m ^ 2 * u +
      ∑ n ∈ Finset.range N,
        if 3 ≤ n then (1 / ((n - 1).factorial : ℝ)) * g n * u ^ (n - 1) else 0 := by
    rw [realNonlinearPotentialDeriv_def]; congr 1
    rw [tsum_eq_sum (s := Finset.range N)]
    intro n hn; simp [hN n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn))]
  rw [realNonlinearPotential_eq_finset_sum m hN, hval]
  have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * m ^ 2 * s ^ 2) (m ^ 2 * u) u := by
    have h1 := (hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * m ^ 2)
    have hc : (1 / 2 : ℝ) * m ^ 2 * ((2 : ℕ) * u ^ (2 - 1)) = m ^ 2 * u := by norm_num; ring
    rwa [hc] at h1
  refine hquad.fun_add (HasDerivAt.fun_sum fun n _ ↦ ?_)
  by_cases h3 : 3 ≤ n
  · simp only [h3, ↓reduceIte]
    have hterm := (hasDerivAt_pow n u).const_mul ((1 / (n.factorial : ℝ)) * g n)
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      simp [Nat.factorial_succ]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hfac0 : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
    have hc : (1 / (n.factorial : ℝ)) * g n * ((n : ℝ) * u ^ (n - 1)) =
        (1 / ((n - 1).factorial : ℝ)) * g n * u ^ (n - 1) := by rw [hfac]; field_simp
    rwa [hc] at hterm
  · simp only [h3, ↓reduceIte]; exact hasDerivAt_const u (0 : ℝ)

/-- Smoothness of `realNonlinearPotential` for any finitely supported coupling sequence. -/
theorem contDiff_realNonlinearPotential_of_finSupport {k : WithTop ℕ∞} (m : ℝ) {g : ℕ → ℝ}
    (hg : ∃ N : ℕ, ∀ n, N ≤ n → g n = 0) : ContDiff ℝ k (realNonlinearPotential m g) := by
  rcases hg with ⟨N, hN⟩
  rw [realNonlinearPotential_eq_finset_sum m hN]
  refine (contDiff_const.mul (contDiff_id.pow 2)).add (ContDiff.sum fun n _ ↦ ?_)
  by_cases h3 : 3 ≤ n
  · simp only [h3, ↓reduceIte]; exact contDiff_const.mul (contDiff_id.pow n)
  · simp only [h3, ↓reduceIte]; exact contDiff_const

/-- Differentiability of the free Klein-Gordon potential (`g = 0`). -/
theorem hasDerivAt_realNonlinearPotential_kleinGordon (m u : ℝ) :
    HasDerivAt (realNonlinearPotential m 0) (realNonlinearPotentialDeriv m 0 u) u :=
  hasDerivAt_realNonlinearPotential_of_finSupport m ⟨0, fun _ _ ↦ rfl⟩ u

/-- Smoothness of the free Klein-Gordon potential (`g = 0`). -/
theorem contDiff_realNonlinearPotential_kleinGordon {k : WithTop ℕ∞} (m : ℝ) :
    ContDiff ℝ k (realNonlinearPotential m 0) :=
  contDiff_realNonlinearPotential_of_finSupport m ⟨0, fun _ _ ↦ rfl⟩

/-- Differentiability of the `φ⁴` potential. -/
theorem hasDerivAt_realNonlinearPotential_phi4 (m g₄ u : ℝ) :
    HasDerivAt (realNonlinearPotential m (realPhi4Coupling g₄))
      (realNonlinearPotentialDeriv m (realPhi4Coupling g₄) u) u :=
  hasDerivAt_realNonlinearPotential_of_finSupport m
    ⟨5, fun n hn ↦ by simp [show n ≠ 4 by omega]⟩ u

/-- Smoothness of the `φ⁴` potential. -/
theorem contDiff_realNonlinearPotential_phi4 {k : WithTop ℕ∞} (m g₄ : ℝ) :
    ContDiff ℝ k (realNonlinearPotential m (realPhi4Coupling g₄)) :=
  contDiff_realNonlinearPotential_of_finSupport m
    ⟨5, fun n hn ↦ by simp [show n ≠ 4 by omega]⟩

private theorem differentiableAt_realNonlinearLagrangian {m : ℝ} {g : ℕ → ℝ}
    (x : EuclideanSpace ℝ (Fin 4)) {u : ℝ} (p : EuclideanSpace ℝ (Fin 4))
    (hU : DifferentiableAt ℝ (realNonlinearPotential m g) u) :
    DifferentiableAt ℝ (realNonlinearLagrangian m g) (x, u, p) := by
  have heq : realNonlinearLagrangian m g =
      fun z : EuclideanSpace ℝ (Fin 4) × ℝ × EuclideanSpace ℝ (Fin 4) ↦
        (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 - realNonlinearPotential m g z.2.1 :=
    funext fun z ↦ by rw [realNonlinearLagrangian_def, canonicalLagrangian_def]
  rw [heq]
  have h1 : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) × ℝ × EuclideanSpace ℝ (Fin 4) ↦
        minkowskiInner z.2.2 z.2.2) (x, u, p) :=
    ((contDiff_minkowskiInner_self (n := 1)).differentiable (by simp)).differentiableAt.comp
      (x, u, p) differentiableAt_id.snd.snd
  have hproj : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) × ℝ × EuclideanSpace ℝ (Fin 4) ↦ z.2.1) (x, u, p) :=
    differentiableAt_id.snd.fst
  have h2 : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) × ℝ × EuclideanSpace ℝ (Fin 4) ↦
        realNonlinearPotential m g z.2.1) (x, u, p) :=
    show DifferentiableAt ℝ (realNonlinearPotential m g ∘ _) (x, u, p) from hU.comp (x, u, p) hproj
  exact (h1.const_mul (1 / 2 : ℝ)).sub h2

end PotentialAndLagrangian

/-! ### Euler-Lagrange Equation -/

section EulerLagrange

/-- Explicit Euler-Lagrange operator for `realNonlinearLagrangian m g`:
`EL(L_{(m,g)}, φ) = -(□φ + U'_{(m,g)}(φ))`. -/
theorem eulerLagrangeOp_realNonlinearLagrangian {m : ℝ} {g : ℕ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hU : HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x)) :
    eulerLagrangeOp (realNonlinearLagrangian m g) φ x =
      -(dalembertian φ x + realNonlinearPotentialDeriv m g (φ x)) := by
  rw [realNonlinearLagrangian_def,
    eulerLagrangeOp_canonicalLagrangian hU.differentiableAt hφ, hU.deriv]

/-- Characterization of Euler-Lagrange solutions for `realNonlinearLagrangian m g` on `Ω`:
`□φ + m² φ + ∑_{n ≥ 3} (1/(n-1)!) g_n φ^{n-1} = 0`. -/
theorem isEulerLagrangeSolOn_realNonlinearLagrangian_iff {m : ℝ} {g : ℕ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hU : ∀ x ∈ Ω,
      HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x)) :
    IsEulerLagrangeSolOn (realNonlinearLagrangian m g) Ω φ ↔
      ∀ x ∈ Ω,
        dalembertian φ x + m ^ 2 * φ x +
          (∑' n : ℕ,
            if 3 ≤ n then (1 / ((n - 1).factorial : ℝ)) * g n * φ x ^ (n - 1) else 0) = 0 := by
  rw [isEulerLagrangeSolOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [eulerLagrangeOp_realNonlinearLagrangian (hφ x hx) (hU x hx),
    realNonlinearPotentialDeriv_def, neg_eq_zero, add_assoc]

end EulerLagrange

/-! ### Trivial Trial Nonlocal Constants -/

section TrialNonlocalConstants

/-- The constant-shift family `internalShiftFamily φ (fun _ ↦ -1)` is `Φ₁ ε x = φ x - ε`. -/
theorem internalShiftFamily_neg_one_eq_sub (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    internalShiftFamily φ (fun _ ↦ -1) ε x = φ x - ε := by
  rw [internalShiftFamily_def]; ring

/-- The scaling family `internalShiftFamily φ φ` is `Φ₂ ε x = (1 + ε) * φ x`. -/
theorem internalShiftFamily_self_eq_mul (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    internalShiftFamily φ φ ε x = (1 + ε) * φ x := by
  rw [internalShiftFamily_def]; ring

/-- Lagrangian variation along the constant shift `Φ₁ ε x = φ x - ε`:
`(∂L_ε/∂ε)|_{ε=0} = U'_{(m,g)}(φ)`. -/
theorem lagrangianVariationDeriv_realNonlinear_shift_neg_one {m : ℝ} {g : ℕ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hU : HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x)) :
    lagrangianVariationDeriv (realNonlinearLagrangian m g)
        (internalShiftFamily φ (fun _ ↦ -1)) x =
      realNonlinearPotentialDeriv m g (φ x) := by
  have hΦ : IsPerturbedFieldAt φ (internalShiftFamily φ (fun _ ↦ -1)) x :=
    isPerturbedFieldAt_internalShiftFamily hφ contDiffAt_const
  have hL := differentiableAt_realNonlinearLagrangian x (spacetimeGrad φ x) hU.differentiableAt
  rw [lagrangianVariationDeriv_eq_chain hL hΦ]
  have hvar : variationDeriv (internalShiftFamily φ (fun _ ↦ -1)) = fun _ ↦ (-1 : ℝ) :=
    funext (variationDeriv_internalShiftFamily φ (fun _ ↦ -1))
  rw [hvar, realNonlinearLagrangian_def,
    lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hU.differentiableAt, hU.deriv]
  simp

/-- On-shell evaluation of the constant-shift Lagrangian variation as `-□φ = -div(∂^μ φ)`. -/
theorem lagrangianVariationDeriv_realNonlinear_shift_neg_one_on_shell {m : ℝ} {g : ℕ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hU : HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x))
    (hsol : eulerLagrangeOp (realNonlinearLagrangian m g) φ x = 0) :
    lagrangianVariationDeriv (realNonlinearLagrangian m g)
        (internalShiftFamily φ (fun _ ↦ -1)) x = -dalembertian φ x ∧
      -dalembertian φ x = -TauCeti.PDE.divVec (fun y ↦ raiseIndex (spacetimeGrad φ y)) x := by
  rw [lagrangianVariationDeriv_realNonlinear_shift_neg_one hφ hU]
  rw [eulerLagrangeOp_realNonlinearLagrangian hφ hU, neg_eq_zero] at hsol
  exact ⟨by linarith, congrArg Neg.neg (dalembertian_eq_divVec_raiseIndex_spacetimeGrad hφ)⟩

/-- On any compact smooth-boundary domain `Ω ⊆ W`, the constant-shift trial nonlocal constant
equals its on-shell divergence form and vanishes identically. -/
theorem nonlocalConstant_realNonlinear_shift_neg_one_eq_zero {m : ℝ} {g : ℕ → ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin 4))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hU_cd : ∀ x ∈ W, ContDiffAt ℝ 2 (realNonlinearPotential m g) (φ x))
    (hU_deriv : ∀ x ∈ Ω,
      HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x))
    (hφ : ∀ x ∈ W, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian m g) Ω φ) :
    nonlocalConstant (realNonlinearLagrangian m g) Ω φ (internalShiftFamily φ (fun _ ↦ -1)) = 0 ∧
      (-(∫ x, ⟪raiseIndex (spacetimeGrad φ x),
            TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) -
          ∫ x in Ω, realNonlinearPotentialDeriv m g (φ x)) =
        -(∫ x, ⟪raiseIndex (spacetimeGrad φ x),
            TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) +
          ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ raiseIndex (spacetimeGrad φ y)) x ∧
      (-(∫ x, ⟪raiseIndex (spacetimeGrad φ x),
            TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) +
          ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ raiseIndex (spacetimeGrad φ y)) x) = 0 := by
  let S := ∫ x, ⟪raiseIndex (spacetimeGrad φ x),
    TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω
  let V₁ := ∫ x in Ω, realNonlinearPotentialDeriv m g (φ x)
  let V₂ := ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ raiseIndex (spacetimeGrad φ y)) x
  have hΦ : IsPerturbedFieldOn W φ (internalShiftFamily φ (fun _ ↦ -1)) := by
    rw [isPerturbedFieldOn_iff]
    exact ⟨fun x hx ↦ ((isPerturbedFieldAt_iff _ _ _).mp
      (isPerturbedFieldAt_internalShiftFamily (hφ x hx) contDiffAt_const)).1,
      fun x _ ↦ by simp [internalShiftFamily_def]⟩
  have hL : ∀ x ∈ W, ContDiffAt ℝ 2 (realNonlinearLagrangian m g) (x, φ x, spacetimeGrad φ x) :=
    fun x hx ↦ by
      rw [realNonlinearLagrangian_def]
      exact contDiffAt_canonicalLagrangian (hU_cd x hx)
  have hzero := nonlocalConstant_eq_zero (by decide) hΩ hW hsub hL hΦ hsol
  have hsurf :
      (∫ x, ⟪variationDeriv (internalShiftFamily φ (fun _ ↦ -1)) x •
          momentumDensity (realNonlinearLagrangian m g) φ x,
          TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) = -S := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [variationDeriv_internalShiftFamily, realNonlinearLagrangian_def,
      momentumDensity_canonicalLagrangian, neg_one_smul, inner_neg_left]
  have hvol1 : (∫ x in Ω, lagrangianVariationDeriv (realNonlinearLagrangian m g)
      (internalShiftFamily φ (fun _ ↦ -1)) x) = V₁ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦
      lagrangianVariationDeriv_realNonlinear_shift_neg_one (hφ x (hsub hx)) (hU_deriv x hx)
  have hvol2 : V₁ = -V₂ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have h1 := lagrangianVariationDeriv_realNonlinear_shift_neg_one (hφ x (hsub hx)) (hU_deriv x hx)
    have h2 := lagrangianVariationDeriv_realNonlinear_shift_neg_one_on_shell
      (hφ x (hsub hx)) (hU_deriv x hx) ((isEulerLagrangeSolOn_iff _ _ _).mp hsol x hx)
    rw [← h1, h2.1, h2.2]
  have hasa : -S - V₁ = 0 := by rw [← hsurf, ← hvol1, ← nonlocalConstant_def]; exact hzero
  have heq : -S - V₁ = -S + V₂ := by rw [hvol2, sub_neg_eq_add]
  exact ⟨hzero, heq, heq.symm.trans hasa⟩

/-- Lagrangian variation along the multiplicative scaling family `Φ₂ ε x = (1 + ε) φ x`:
`(∂L_ε/∂ε)|_{ε=0} = ∂^μ φ ∂_μ φ - φ U'_{(m,g)}(φ)`. -/
theorem lagrangianVariationDeriv_realNonlinear_scale {m : ℝ} {g : ℕ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hU : HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x)) :
    lagrangianVariationDeriv (realNonlinearLagrangian m g) (internalShiftFamily φ φ) x =
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
        φ x * realNonlinearPotentialDeriv m g (φ x) := by
  have hΦ := isPerturbedFieldAt_internalShiftFamily hφ hφ
  have hL := differentiableAt_realNonlinearLagrangian x (spacetimeGrad φ x) hU.differentiableAt
  rw [lagrangianVariationDeriv_eq_chain hL hΦ]
  have hvar : variationDeriv (internalShiftFamily φ φ) = φ :=
    funext (variationDeriv_internalShiftFamily φ φ)
  rw [hvar, realNonlinearLagrangian_def,
    lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hU.differentiableAt, hU.deriv]
  simp_rw [lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
  rw [minkowskiInner_def]; simp only [spacetimeGrad_apply]; ring

/-- On-shell evaluation of the scaling Lagrangian variation as
`∂^μ φ ∂_μ φ + φ □φ = div(φ ∂^μ φ)`. -/
theorem lagrangianVariationDeriv_realNonlinear_scale_on_shell {m : ℝ} {g : ℕ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hU : HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x))
    (hsol : eulerLagrangeOp (realNonlinearLagrangian m g) φ x = 0) :
    lagrangianVariationDeriv (realNonlinearLagrangian m g) (internalShiftFamily φ φ) x =
        minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) + φ x * dalembertian φ x ∧
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) + φ x * dalembertian φ x =
        TauCeti.PDE.divVec (fun y ↦ φ y • raiseIndex (spacetimeGrad φ y)) x := by
  rw [lagrangianVariationDeriv_realNonlinear_scale hφ hU]
  rw [eulerLagrangeOp_realNonlinearLagrangian hφ hU, neg_eq_zero] at hsol
  have h1 : minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
      φ x * realNonlinearPotentialDeriv m g (φ x) =
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) + φ x * dalembertian φ x := by
    rw [show realNonlinearPotentialDeriv m g (φ x) = -dalembertian φ x by linarith]; ring
  have hdiff : DifferentiableAt ℝ (fun y ↦ φ y • raiseIndex (spacetimeGrad φ y)) x :=
    (hφ.differentiableAt (by simp)).smul
      (differentiable_raiseIndex.differentiableAt.comp x (differentiableAt_spacetimeGrad hφ))
  have h2 : TauCeti.PDE.divVec (fun y ↦ φ y • raiseIndex (spacetimeGrad φ y)) x =
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) + φ x * dalembertian φ x := by
    rw [divVec_eq_sum_partialCoord hdiff, minkowskiInner_def, dalembertian_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcomp : (fun y ↦ (φ y • raiseIndex (spacetimeGrad φ y)) μ) =
        fun y ↦ φ y * (minkowskiSign μ * partialCoord μ φ y) :=
      funext fun y ↦ by simp [PiLp.smul_apply, smul_eq_mul]
    rw [hcomp, partialCoord_mul μ (hφ.differentiableAt (by simp))
        ((differentiableAt_partialCoord hφ μ).const_mul (minkowskiSign μ)),
      partialCoord_const_mul μ (minkowskiSign μ) (partialCoord μ φ)
        (differentiableAt_partialCoord hφ μ), spacetimeGrad_apply]
    ring
  exact ⟨h1, h2.symm⟩

/-- On any compact smooth-boundary domain `Ω ⊆ W`, the scaling trial nonlocal constant equals its
on-shell divergence form and vanishes identically. -/
theorem nonlocalConstant_realNonlinear_scale_eq_zero {m : ℝ} {g : ℕ → ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin 4))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hU_cd : ∀ x ∈ W, ContDiffAt ℝ 2 (realNonlinearPotential m g) (φ x))
    (hU_deriv : ∀ x ∈ Ω,
      HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x))
    (hφ : ∀ x ∈ W, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian m g) Ω φ) :
    nonlocalConstant (realNonlinearLagrangian m g) Ω φ (internalShiftFamily φ φ) = 0 ∧
      ((∫ x, ⟪φ x • raiseIndex (spacetimeGrad φ x),
            TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) -
          ∫ x in Ω,
            (minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
              φ x * realNonlinearPotentialDeriv m g (φ x))) =
        (∫ x, ⟪φ x • raiseIndex (spacetimeGrad φ x),
            TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) -
          ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ φ y • raiseIndex (spacetimeGrad φ y)) x ∧
      ((∫ x, ⟪φ x • raiseIndex (spacetimeGrad φ x),
            TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) -
          ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ φ y • raiseIndex (spacetimeGrad φ y)) x) = 0 := by
  let S := ∫ x, ⟪φ x • raiseIndex (spacetimeGrad φ x),
    TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω
  let V₁ := ∫ x in Ω,
    (minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
      φ x * realNonlinearPotentialDeriv m g (φ x))
  let V₂ := ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ φ y • raiseIndex (spacetimeGrad φ y)) x
  have hΦ : IsPerturbedFieldOn W φ (internalShiftFamily φ φ) := by
    rw [isPerturbedFieldOn_iff]
    exact ⟨fun x hx ↦ ((isPerturbedFieldAt_iff _ _ _).mp
      (isPerturbedFieldAt_internalShiftFamily (hφ x hx) (hφ x hx))).1,
      fun x _ ↦ by simp [internalShiftFamily_def]⟩
  have hL : ∀ x ∈ W, ContDiffAt ℝ 2 (realNonlinearLagrangian m g) (x, φ x, spacetimeGrad φ x) :=
    fun x hx ↦ by
      rw [realNonlinearLagrangian_def]
      exact contDiffAt_canonicalLagrangian (hU_cd x hx)
  have hzero := nonlocalConstant_eq_zero (by decide) hΩ hW hsub hL hΦ hsol
  have hsurf :
      (∫ x, ⟪variationDeriv (internalShiftFamily φ φ) x •
          momentumDensity (realNonlinearLagrangian m g) φ x,
          TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) = S := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [variationDeriv_internalShiftFamily, realNonlinearLagrangian_def,
      momentumDensity_canonicalLagrangian]
  have hvol1 : (∫ x in Ω, lagrangianVariationDeriv (realNonlinearLagrangian m g)
      (internalShiftFamily φ φ) x) = V₁ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦
      lagrangianVariationDeriv_realNonlinear_scale (hφ x (hsub hx)) (hU_deriv x hx)
  have hvol2 : V₁ = V₂ := setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
    have h1 := lagrangianVariationDeriv_realNonlinear_scale (hφ x (hsub hx)) (hU_deriv x hx)
    have h2 := lagrangianVariationDeriv_realNonlinear_scale_on_shell
      (hφ x (hsub hx)) (hU_deriv x hx) ((isEulerLagrangeSolOn_iff _ _ _).mp hsol x hx)
    rw [← h1, h2.1, h2.2]
  have hasasdf : S - V₁ = 0 := by rw [← hsurf, ← hvol1, ← nonlocalConstant_def]; exact hzero
  have heq : S - V₁ = S - V₂ := by rw [hvol2]
  exact ⟨hzero, heq, heq.symm.trans hasasdf⟩

end TrialNonlocalConstants

/-! ### Energy-Momentum Tensor and Free Klein-Gordon Degeneracy -/

section EnergyMomentumAndFreeKG

/-- Explicit mixed-index energy-momentum tensor `T^μ_{ν,(m,g)}` for
`realNonlinearLagrangian m g`. -/
theorem energyMomentumTensor_realNonlinearLagrangian (m : ℝ) (g : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    energyMomentumTensor (realNonlinearLagrangian m g) φ x μ ν =
      (minkowskiSign μ * partialCoord μ φ x) * partialCoord ν φ x -
        if μ = ν then
          (1 / 2 : ℝ) * minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
            (1 / 2 : ℝ) * m ^ 2 * φ x ^ 2 -
            (∑' n : ℕ, if 3 ≤ n then (1 / (n.factorial : ℝ)) * g n * φ x ^ n else 0)
        else 0 := by
  rw [energyMomentumTensor_def, realNonlinearLagrangian_def,
    lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply, lagrangianEval_def,
    canonicalLagrangian_apply, realNonlinearPotential_def]
  split_ifs <;> ring

/-- Conservation of every column `T^μ_{ν,(m,g)}` of the energy-momentum tensor along any `C²`
Euler-Lagrange solution of `realNonlinearLagrangian m g`. -/
theorem energyMomentumCurrent_realNonlinearLagrangian_conserved {m : ℝ} {g : ℕ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hU : ∀ x ∈ Ω, ContDiffAt ℝ 2 (realNonlinearPotential m g) (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian m g) Ω φ) :
    ∀ ν : Fin 4, IsConservedCurrentOn Ω (energyMomentumCurrent (realNonlinearLagrangian m g) φ ν) :=
  energyMomentumCurrent_conserved (isSpacetimeIndependent_realNonlinearLagrangian m g)
    (fun x hx ↦ by rw [realNonlinearLagrangian_def]; exact contDiffAt_canonicalLagrangian (hU x hx))
    hφ hsol

/-- The free Klein-Gordon Lagrangian `L_{(m,0)}` (`m ≠ 0`) satisfies the proportional-derivative
condition with repaired constant `ρ = -(m²)⁻¹` for every differentiable field `φ`. -/
theorem satisfiesProportionalDerivCondOn_freeKG {m : ℝ} (hm : m ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : ∀ x ∈ W, DifferentiableAt ℝ φ x) :
    SatisfiesProportionalDerivCondOn (realNonlinearLagrangian m 0) (-(m ^ 2)⁻¹) W φ := by
  rw [satisfiesProportionalDerivCondOn_iff]; intro x hx μ
  have hfield : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      lagrangianFieldDeriv (realNonlinearLagrangian m 0) y (φ y) (spacetimeGrad φ y)) =
      fun y ↦ (-m ^ 2) * φ y := funext fun y ↦ by
    have hd := hasDerivAt_realNonlinearPotential_kleinGordon m (φ y)
    rw [realNonlinearLagrangian_def,
      lagrangianFieldDeriv_canonicalLagrangian y (spacetimeGrad φ y) hd.differentiableAt,
      hd.deriv, realNonlinearPotentialDeriv_kleinGordon]; ring
  rw [realNonlinearLagrangian_def, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply,
    ← mul_assoc, minkowskiSign_mul_self, one_mul, ← realNonlinearLagrangian_def, hfield,
    partialCoord_const_mul μ (-m ^ 2) φ (hφ x hx)]
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm; field_simp [hm2]

/-- Degeneracy `K^μ_{ν,(m,0)} = T^μ_{ν,(m,0)}` for the free Klein-Gordon Lagrangian with `m ≠ 0`
and repaired proportionality constant `ρ = -(m²)⁻¹`. -/
theorem proportionalDerivTensor_freeKG_eq_energyMomentum {m : ℝ} (hm : m ≠ 0)
    (φ : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    proportionalDerivTensor (realNonlinearLagrangian m 0) (-(m ^ 2)⁻¹) φ x μ ν =
      energyMomentumTensor (realNonlinearLagrangian m 0) φ x μ ν := by
  have hd := hasDerivAt_realNonlinearPotential_kleinGordon m (φ x)
  rw [proportionalDerivTensor_def, energyMomentumTensor_def, realNonlinearLagrangian_def,
    lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hd.differentiableAt, hd.deriv,
    realNonlinearPotentialDeriv_kleinGordon, lagrangianEval_def, canonicalLagrangian_apply,
    realNonlinearPotential_kleinGordon]
  simp_rw [lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
  have hsum : (∑ α : Fin 4, minkowskiSign α * (minkowskiSign α * partialCoord α φ x) ^ 2) =
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) := by
    rw [minkowskiInner_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [spacetimeGrad_apply, mul_pow, minkowskiSign_sq α, one_mul]; ring
  have hfirst : minkowskiSign μ * partialCoord μ φ x *
      (minkowskiSign ν * (minkowskiSign ν * partialCoord ν φ x)) =
      minkowskiSign μ * partialCoord μ φ x * partialCoord ν φ x := by
    rw [← mul_assoc (minkowskiSign ν), minkowskiSign_mul_self ν, one_mul]
  rw [hsum, hfirst]; have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  split_ifs
  · field_simp [hm2]; ring
  · rfl

/-- Conservation of the proportional-derivative currents `K^μ_{ν,(m,0)}` along any `C³`
free Klein-Gordon solution (`m ≠ 0`), together with their identification with `T^μ_{ν,(m,0)}`. -/
theorem proportionalDerivCurrent_freeKG_conserved {m : ℝ} (hm : m ≠ 0)
    {Ω W : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hW : IsOpen W) (hsub : Ω ⊆ W) (hφ : ∀ x ∈ W, ContDiffAt ℝ 3 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian m 0) Ω φ) :
    ∀ ν : Fin 4,
      IsConservedCurrentOn Ω
          (proportionalDerivCurrent (realNonlinearLagrangian m 0) (-(m ^ 2)⁻¹) φ ν) ∧
        proportionalDerivCurrent (realNonlinearLagrangian m 0) (-(m ^ 2)⁻¹) φ ν =
          energyMomentumCurrent (realNonlinearLagrangian m 0) φ ν := by
  have hL : ∀ x ∈ W, ContDiffAt ℝ 3 (realNonlinearLagrangian m 0) (x, φ x, spacetimeGrad φ x) :=
    fun x _ ↦ by
      rw [realNonlinearLagrangian_def]
      exact contDiffAt_canonicalLagrangian
        (contDiff_realNonlinearPotential_kleinGordon (k := 3) m).contDiffAt
  have hcond := satisfiesProportionalDerivCondOn_freeKG hm
    (fun x hx ↦ (hφ x hx).differentiableAt (by simp))
  have hcons := proportionalDerivCurrent_conserved hW hsub hL hφ hcond hsol
  intro ν; refine ⟨hcons ν, funext fun x ↦ ?_⟩; ext μ
  rw [proportionalDerivCurrent_apply, energyMomentumCurrent_apply]
  exact proportionalDerivTensor_freeKG_eq_energyMomentum hm φ x μ ν

end EnergyMomentumAndFreeKG

/-! ### Scaling Analysis and Massless `φ⁴` Conserved Currents -/

section ScalingAndPhi4

private theorem four_mul_tsum (f : ℕ → ℝ) : (4 : ℝ) * (∑' n : ℕ, f n) = ∑' n : ℕ, 4 * f n := by
  by_cases hs : Summable f
  · exact (hs.tsum_mul_left (4 : ℝ)).symm
  · have hns : ¬ Summable (fun n ↦ (4 : ℝ) * f n) := fun h4 ↦
      hs (by simpa using h4.mul_left (4 : ℝ)⁻¹)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, mul_zero]

/-- Auxiliary variation identity for the dilatation perturbation `Ψ ε y = ε * φ y`
evaluated around `φ`:
`(∂/∂ε) L_{(m,g)}(φ + ε φ, ∂(φ + ε φ))|_{ε=0} = ∂^μ φ ∂_μ φ - φ U'_{(m,g)}(φ)`. -/
theorem lagrangianVariationDeriv_realNonlinear_dilatation_aux {m : ℝ} {g : ℕ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hU : HasDerivAt (realNonlinearPotential m g) (realNonlinearPotentialDeriv m g (φ x)) (φ x)) :
    lagrangianVariationDeriv (realNonlinearLagrangian m g) (fun ε y ↦ φ y + ε * φ y) x =
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
        φ x * realNonlinearPotentialDeriv m g (φ x) := by
  have heq : (fun ε y ↦ φ y + ε * φ y) = internalShiftFamily φ φ :=
    funext fun ε ↦ funext fun y ↦ (internalShiftFamily_def φ φ ε y).symm
  rw [heq]; exact lagrangianVariationDeriv_realNonlinear_scale hφ hU

/-- Energy-momentum trace identity for the identity vector field `f(y) = y`:
`∑_{μ,α} T^μ_{α,(m,g)} ∂_μ(y^α) = -Δ_4 ∂_μ φ ∂^μ φ + 2 m² φ² + ∑_{n ≥ 3} (4/n!) g_n φⁿ`. -/
theorem sum_energyMomentumTensor_realNonlinear_id (m : ℝ) (g : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ μ : Fin 4, ∑ α : Fin 4,
        energyMomentumTensor (realNonlinearLagrangian m g) φ x μ α *
          partialCoord μ (fun y ↦ y α) x =
      -scalingDim 4 * minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) +
        2 * m ^ 2 * φ x ^ 2 +
        ∑' n : ℕ, if 3 ≤ n then (4 / (n.factorial : ℝ)) * g n * φ x ^ n else 0 := by
  have hinner : ∀ μ : Fin 4, (∑ α : Fin 4,
      energyMomentumTensor (realNonlinearLagrangian m g) φ x μ α *
        partialCoord μ (fun y ↦ y α) x) =
      energyMomentumTensor (realNonlinearLagrangian m g) φ x μ μ := fun μ ↦ by
    simp [partialCoord_coord]
  simp_rw [hinner]
  simp only [energyMomentumTensor_realNonlinearLagrangian, ↓reduceIte]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkin : (∑ μ : Fin 4, minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) =
      minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) := by
    rw [minkowskiInner_def]; simp only [spacetimeGrad_apply]
  have htsum : (4 : ℝ) * (∑' n : ℕ, if 3 ≤ n then (1 / (n.factorial : ℝ)) * g n * φ x ^ n else 0) =
      ∑' n : ℕ, if 3 ≤ n then (4 / (n.factorial : ℝ)) * g n * φ x ^ n else 0 := by
    rw [four_mul_tsum]; congr 1; funext n; split_ifs <;> ring
  rw [hkin, scalingDim_four, Nat.cast_ofNat]; linarith

/-- Massless 4D `φ⁴`-theory satisfies the energy-momentum-generated current matching condition
for `f = id` and `Ψ ε y = ε * φ y`. -/
theorem realPhi4_satisfies_energyMomentumGenerated_cond (g₄ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    lagrangianVariationDeriv (realNonlinearLagrangian 0 (realPhi4Coupling g₄))
        (fun ε y ↦ φ y + ε * φ y) x =
      -∑ μ : Fin 4, ∑ α : Fin 4,
        energyMomentumTensor (realNonlinearLagrangian 0 (realPhi4Coupling g₄)) φ x μ α *
          partialCoord μ (fun y ↦ y α) x := by
  rw [lagrangianVariationDeriv_realNonlinear_dilatation_aux hφ
      (hasDerivAt_realNonlinearPotential_phi4 0 g₄ (φ x)),
    sum_energyMomentumTensor_realNonlinear_id, realNonlinearPotentialDeriv_phi4, scalingDim_four,
    tsum_eq_single (4 : ℕ)]
  · norm_num [Nat.factorial]; ring
  · intro n hn; simp [hn]

/-- Explicit component formula for the conserved current `j^μ_{(0,g₄)}` of massless 4D `φ⁴`-theory
generated by the energy-momentum tensor. -/
theorem realPhi4Current_eq_jv (g₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    energyMomentumGeneratedCurrent (realNonlinearLagrangian 0 (realPhi4Coupling g₄))
        φ id (fun ε y ↦ ε * φ y) x μ =
      (minkowskiSign μ * partialCoord μ φ x) *
          ((∑ α : Fin 4, x α * partialCoord α φ x) + φ x) -
        x μ * ((1 / 2 : ℝ) * minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
          (1 / 24 : ℝ) * g₄ * φ x ^ 4) := by
  have hvar : variationDeriv (fun ε y ↦ ε * φ y) x = φ x := by simp [variationDeriv_def]
  rw [energyMomentumGeneratedCurrent_apply, hvar, realNonlinearLagrangian_def,
    lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
  have hterm : ∀ α : Fin 4,
      energyMomentumTensor (canonicalLagrangian (realNonlinearPotential 0 (realPhi4Coupling g₄)))
          φ x μ α * x α =
        (minkowskiSign μ * partialCoord μ φ x) * (x α * partialCoord α φ x) -
          if μ = α then
            x α * ((1 / 2 : ℝ) * minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
              (1 / 24 : ℝ) * g₄ * φ x ^ 4)
          else 0 := fun α ↦ by
    rw [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply,
      lagrangianEval_def, canonicalLagrangian_apply, realNonlinearPotential_phi4]
    split_ifs <;> ring
  simp only [id_eq, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

/-- Conservation of `j^μ_{(0,g₄)}` for massless 4D `φ⁴`-theory via
`energyMomentumGeneratedCurrent_conserved`. -/
theorem realPhi4Current_conserved {g₄ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian 0 (realPhi4Coupling g₄)) Ω φ) :
    IsConservedCurrentOn Ω
      (energyMomentumGeneratedCurrent (realNonlinearLagrangian 0 (realPhi4Coupling g₄))
        φ id (fun ε y ↦ ε * φ y)) := by
  have hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 (realNonlinearLagrangian 0 (realPhi4Coupling g₄))
      (x, φ x, spacetimeGrad φ x) := fun x _ ↦ by
    rw [realNonlinearLagrangian_def]
    exact contDiffAt_canonicalLagrangian
      (contDiff_realNonlinearPotential_phi4 (k := 2) 0 g₄).contDiffAt
  have hΨ : ∀ x ∈ Ω, IsPerturbedFieldAt (fun _ ↦ 0) (fun ε y ↦ ε * φ y) x := fun x hx ↦ by
    rw [isPerturbedFieldAt_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun y ↦ by simp⟩
    exact contDiffAt_fst.mul ((hφ x hx).comp (0, x) contDiffAt_snd)
  exact energyMomentumGeneratedCurrent_conserved
    (isSpacetimeIndependent_realNonlinearLagrangian 0 (realPhi4Coupling g₄))
    hL hφ hΨ (fun _ _ ↦ contDiffAt_id)
    (fun x hx ↦ realPhi4_satisfies_energyMomentumGenerated_cond g₄ (hφ x hx)) hsol

/-- The massless 4D `φ⁴` potential `U_{(0,g₄)}` is positively homogeneous of scaling-critical
degree `4 · Δ_4⁻¹ = 4`. -/
theorem isPosHomogeneous_realPhi4Potential (g₄ : ℝ) :
    IsPosHomogeneous ((4 : ℝ) * (scalingDim 4)⁻¹)
      (realNonlinearPotential 0 (realPhi4Coupling g₄)) := by
  rw [isPosHomogeneous_iff]; intro u s _hs
  rw [realNonlinearPotential_phi4, realNonlinearPotential_phi4, scalingDim_four]
  have hpow : s ^ ((4 : ℝ) * (1 : ℝ)⁻¹) = s ^ (4 : ℕ) := by
    rw [inv_one, mul_one]; exact_mod_cast Real.rpow_natCast s 4
  rw [hpow]; ring

/-- Equality `J^μ_{(0,g₄)} = j^μ_{(0,g₄)}` between the homogeneous-potential dilatation current
and the energy-momentum-generated scaling current of massless 4D `φ⁴`-theory. -/
theorem homCurrentJ_realPhi4_eq_jv (g₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ) :
    homCurrentJ (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ =
      energyMomentumGeneratedCurrent (realNonlinearLagrangian 0 (realPhi4Coupling g₄))
        φ id (fun ε y ↦ ε * φ y) := by
  funext x; ext μ
  have hvar : variationDeriv (fun ε y ↦ ε * φ y) x = φ x := by simp [variationDeriv_def]
  rw [homCurrentJ_apply, energyMomentumGeneratedCurrent_apply, hvar, realNonlinearLagrangian_def,
    lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply, scalingDim_four]
  simp only [id_eq, one_mul]
  let L : Lagrangian 4 := canonicalLagrangian (realNonlinearPotential 0 (realPhi4Coupling g₄))
  have hsum : (∑ α : Fin 4, x α * energyMomentumTensor L φ x μ α) =
      ∑ α : Fin 4, energyMomentumTensor L φ x μ α * x α :=
    Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  change φ x * (minkowskiSign μ * partialCoord μ φ x) +
      ∑ α : Fin 4, x α * energyMomentumTensor L φ x μ α =
    (∑ α : Fin 4, energyMomentumTensor L φ x μ α * x α) +
      minkowskiSign μ * partialCoord μ φ x * φ x
  rw [hsum]; ring

/-- Explicit component formula for `H^{μν}_{(0,g₄)}` in massless 4D `φ⁴`-theory. -/
theorem homCurrentH_realPhi4_apply (g₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (ν : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    homCurrentH (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ ν x μ =
      (1 / 2 : ℝ) * minkowskiMetric 4 μ ν * φ x ^ 2 +
        (1 / 2 : ℝ) * minkowskiInner x x *
          energyMomentumTensorUpper (realNonlinearLagrangian 0 (realPhi4Coupling g₄)) φ x μ ν -
        x ν * homCurrentJ (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ x μ := by
  rw [homCurrentH_apply, scalingDim_four, realNonlinearLagrangian_def]; ring

/-- Conservation of the dilatation current `J^μ_{(0,g₄)}` in massless 4D `φ⁴`-theory via
`homCurrentJ_conserved`. -/
theorem homCurrentJ_realPhi4_conserved {g₄ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian 0 (realPhi4Coupling g₄)) Ω φ) :
    IsConservedCurrentOn Ω (homCurrentJ (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ) := by
  rw [realNonlinearLagrangian_def] at hsol
  exact homCurrentJ_conserved (by decide) (isPosHomogeneous_realPhi4Potential g₄)
    (fun _ _ ↦ (contDiff_realNonlinearPotential_phi4 (k := 2) 0 g₄).contDiffAt) hφ hsol

/-- Conservation of the tensor current `H^{μν}_{(0,g₄)}` in massless 4D `φ⁴`-theory via
`homCurrentH_conserved`. -/
theorem homCurrentH_realPhi4_conserved {g₄ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian 0 (realPhi4Coupling g₄)) Ω φ) :
    ∀ ν : Fin 4,
      IsConservedCurrentOn Ω
        (homCurrentH (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ ν) := by
  rw [realNonlinearLagrangian_def] at hsol
  exact homCurrentH_conserved (by decide) (isPosHomogeneous_realPhi4Potential g₄)
    (fun _ _ ↦ (contDiff_realNonlinearPotential_phi4 (k := 2) 0 g₄).contDiffAt) hφ hsol

/-- Repaired spacetime modulus formula for massless 4D `φ⁴`-theory:
`|φ(x)| = (1/2) √(2 H^μ_μ - (x · x) T^μ_μ + 2 x_μ J^μ)`. -/
theorem abs_field_realPhi4_eq_sqrt (g₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    |φ x| =
      (1 / 2 : ℝ) *
        Real.sqrt
          (2 * (∑ μ : Fin 4,
              minkowskiSign μ *
                homCurrentH (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ μ x μ) -
            minkowskiInner x x *
              (∑ μ : Fin 4,
                energyMomentumTensor (realNonlinearLagrangian 0 (realPhi4Coupling g₄)) φ x μ μ) +
            2 * minkowskiInner x
              (homCurrentJ (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ x)) := by
  rw [realNonlinearLagrangian_def,
    ← sq_field_eq_homCurrents_trace (realNonlinearPotential 0 (realPhi4Coupling g₄)) φ x,
    scalingDim_four]
  have hsq : ((4 : ℕ) : ℝ) * 1 * (φ x) ^ 2 = (2 * φ x) ^ 2 := by norm_num; ring
  rw [hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

end ScalingAndPhi4

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem differentiableAt_proj0 (x : EuclideanSpace ℝ (Fin 4)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) x :=
  (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt

/-- Unit-amplitude plane-wave solution `φ(x) = cos(x⁰)` of the 4D free Klein-Gordon equation with
mass `m = 1`. -/
def freeKGPlaneWave (x : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.cos (x 0)

theorem freeKGPlaneWave_def (x : EuclideanSpace ℝ (Fin 4)) :
    freeKGPlaneWave x = Real.cos (x 0) := by rw [freeKGPlaneWave]

private theorem partialCoord_freeKGPlaneWave (μ : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialCoord μ freeKGPlaneWave x = if μ = 0 then -Real.sin (x 0) else 0 := by
  rw [show freeKGPlaneWave = fun y ↦ Real.cos (y 0) from funext freeKGPlaneWave_def,
    partialCoord_comp_real μ (Real.differentiableAt_cos (x := x 0)) (differentiableAt_proj0 x),
    Real.deriv_cos, partialCoord_coord μ 0 x]
  split_ifs <;> ring

/-- Non-vacuity witness for the 4D free Klein-Gordon theory (`m = 1, g = 0`): `φ(x) = cos(x⁰)` is a
smooth global Euler-Lagrange solution whose trial nonlocal constants vanish on the closed unit
ball, whose currents `T^μ_ν` and `K^μ_ν` are conserved everywhere, and whose energy density at the
origin is `T^0_0(0) = 1 / 2 ≠ 0`. -/
theorem freeKGPlaneWave_nonvacuity :
    (∀ x, ContDiffAt ℝ 3 freeKGPlaneWave x) ∧
      IsEulerLagrangeSolOn (realNonlinearLagrangian 1 0) Set.univ freeKGPlaneWave ∧
      nonlocalConstant (realNonlinearLagrangian 1 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) freeKGPlaneWave
        (internalShiftFamily freeKGPlaneWave (fun _ ↦ -1)) = 0 ∧
      nonlocalConstant (realNonlinearLagrangian 1 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) freeKGPlaneWave
        (internalShiftFamily freeKGPlaneWave freeKGPlaneWave) = 0 ∧
      (∀ ν : Fin 4, IsConservedCurrentOn Set.univ
        (energyMomentumCurrent (realNonlinearLagrangian 1 0) freeKGPlaneWave ν)) ∧
      (∀ ν : Fin 4, IsConservedCurrentOn Set.univ
        (proportionalDerivCurrent (realNonlinearLagrangian 1 0) (-(1 ^ 2 : ℝ)⁻¹)
          freeKGPlaneWave ν)) ∧
      energyMomentumTensor (realNonlinearLagrangian 1 0) freeKGPlaneWave 0 0 0 = 1 / 2 := by
  have hcd : ∀ x, ContDiffAt ℝ 3 freeKGPlaneWave x := fun x ↦ by
    rw [show freeKGPlaneWave = fun y ↦ Real.cos (y 0) from funext freeKGPlaneWave_def]
    exact Real.contDiff_cos.contDiffAt.comp x
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt
  have hcd2 : ∀ x, ContDiffAt ℝ 2 freeKGPlaneWave x := fun x ↦ (hcd x).of_le (by norm_num)
  have hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian 1 0) Set.univ freeKGPlaneWave := by
    rw [isEulerLagrangeSolOn_realNonlinearLagrangian_iff (fun x _ ↦ hcd2 x)
      (fun x _ ↦ hasDerivAt_realNonlinearPotential_kleinGordon 1 (freeKGPlaneWave x))]
    intro x _
    have h2 : ∀ μ : Fin 4, partialCoord μ (partialCoord μ freeKGPlaneWave) x =
        if μ = 0 then -Real.cos (x 0) else 0 := fun μ ↦ by
      rw [show partialCoord μ freeKGPlaneWave = fun y ↦ if μ = 0 then -Real.sin (y 0) else 0 from
        funext (partialCoord_freeKGPlaneWave μ)]
      split_ifs with hμ
      · subst hμ
        rw [partialCoord_neg, partialCoord_comp_real 0 (Real.differentiableAt_sin (x := x 0))
          (differentiableAt_proj0 x), Real.deriv_sin, partialCoord_coord_self, mul_one]
      · exact partialCoord_const μ (0 : ℝ) x
    simp [dalembertian_def, h2, minkowskiSign_def, freeKGPlaneWave_def]
  have hball := TauCeti.PDE.isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin 4))
    zero_lt_one
  have hsol_ball : IsEulerLagrangeSolOn (realNonlinearLagrangian 1 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) freeKGPlaneWave :=
    (isEulerLagrangeSolOn_iff _ _ _).mpr fun x _ ↦
      (isEulerLagrangeSolOn_iff _ _ _).mp hsol x (Set.mem_univ x)
  have hU2 : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 4))),
      ContDiffAt ℝ 2 (realNonlinearPotential 1 0) (freeKGPlaneWave x) :=
    fun _ _ ↦ (contDiff_realNonlinearPotential_kleinGordon (k := 2) 1).contDiffAt
  have hnl1 := (nonlocalConstant_realNonlinear_shift_neg_one_eq_zero hball isOpen_univ
    (Set.subset_univ _) hU2
    (fun x _ ↦ hasDerivAt_realNonlinearPotential_kleinGordon 1 (freeKGPlaneWave x))
    (fun x _ ↦ hcd2 x) hsol_ball).1
  have hnl2 := (nonlocalConstant_realNonlinear_scale_eq_zero hball isOpen_univ
    (Set.subset_univ _) hU2
    (fun x _ ↦ hasDerivAt_realNonlinearPotential_kleinGordon 1 (freeKGPlaneWave x))
    (fun x _ ↦ hcd2 x) hsol_ball).1
  have hTcons := energyMomentumCurrent_realNonlinearLagrangian_conserved hU2
    (fun x _ ↦ hcd2 x) hsol
  have hKcons : ∀ ν : Fin 4, IsConservedCurrentOn Set.univ
      (proportionalDerivCurrent (realNonlinearLagrangian 1 0) (-(1 ^ 2 : ℝ)⁻¹)
        freeKGPlaneWave ν) :=
    fun ν ↦ (proportionalDerivCurrent_freeKG_conserved one_ne_zero isOpen_univ
      (Set.subset_univ _) (fun x _ ↦ hcd x) hsol ν).1
  have hT00 : energyMomentumTensor (realNonlinearLagrangian 1 0) freeKGPlaneWave 0 0 0 = 1 / 2 := by
    rw [energyMomentumTensor_realNonlinearLagrangian, minkowskiInner_def]
    simp [partialCoord_freeKGPlaneWave, freeKGPlaneWave_def]
  exact ⟨hcd, hsol, hnl1, hnl2, hTcons, hKcons, hT00⟩

/-- On-shell counterexample showing that the positive parameter `ρ = 1 / (2 m²)` does not satisfy
the proportional-derivative condition for the free real Klein-Gordon Lagrangian `L_{(1,0)}`. -/
theorem not_satisfiesProportionalDerivCondOn_freeKG_printed_rho :
    ¬ SatisfiesProportionalDerivCondOn (realNonlinearLagrangian 1 0) (1 / (2 * (1 : ℝ) ^ 2))
        Set.univ freeKGPlaneWave := by
  intro hcond
  have h0 := (satisfiesProportionalDerivCondOn_iff _ _ _ _).mp hcond
    (EuclideanSpace.single (0 : Fin 4) (Real.pi / 2)) (Set.mem_univ _) 0
  have hfield : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      lagrangianFieldDeriv (realNonlinearLagrangian 1 0) y
        (freeKGPlaneWave y) (spacetimeGrad freeKGPlaneWave y)) =
      fun y ↦ -freeKGPlaneWave y := funext fun y ↦ by
    have hd := hasDerivAt_realNonlinearPotential_kleinGordon 1 (freeKGPlaneWave y)
    rw [realNonlinearLagrangian_def,
      lagrangianFieldDeriv_canonicalLagrangian y (spacetimeGrad freeKGPlaneWave y)
        hd.differentiableAt, hd.deriv, realNonlinearPotentialDeriv_kleinGordon]; ring
  rw [realNonlinearLagrangian_def, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply,
    ← mul_assoc, minkowskiSign_mul_self, one_mul, ← realNonlinearLagrangian_def, hfield,
    partialCoord_neg, partialCoord_freeKGPlaneWave] at h0
  simp [Real.sin_pi_div_two] at h0; norm_num at h0

/-- Exact singular-at-`x⁰ = 0` solution `φ(x) = (x⁰)⁻¹` of massless 4D `φ⁴`-theory with coupling
`g₄ = -12` on the half-space `{x | 0 < x⁰}`. -/
def masslessPhi4Sol (x : EuclideanSpace ℝ (Fin 4)) : ℝ := (x 0)⁻¹

theorem masslessPhi4Sol_def (x : EuclideanSpace ℝ (Fin 4)) :
    masslessPhi4Sol x = (x 0)⁻¹ := by rw [masslessPhi4Sol]

private theorem partialCoord_masslessPhi4Sol (μ : Fin 4) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 0 ≠ 0) : partialCoord μ masslessPhi4Sol x = if μ = 0 then -(x 0 ^ 2)⁻¹ else 0 := by
  rw [show masslessPhi4Sol = fun y ↦ (y 0)⁻¹ from funext masslessPhi4Sol_def,
    partialCoord_comp_real μ (hasDerivAt_inv hx).differentiableAt (differentiableAt_proj0 x),
    (hasDerivAt_inv hx).deriv, partialCoord_coord μ 0 x]
  split_ifs <;> ring

/-- Non-vacuity witness for massless 4D `φ⁴`-theory (`m = 0, g₄ = -12`): on the open half-space
`Ω = {x | 0 < x⁰}`, `φ(x) = (x⁰)⁻¹` is a `C²` exact Euler-Lagrange solution with `φ(e₀) = 1 ≠ 0`
for which all three currents `T^μ_ν`, `J^μ`, and `H^{μν}` are conserved on `Ω`. -/
theorem masslessPhi4Sol_nonvacuity :
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 0}
    let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
    e₀ ∈ Ω ∧ masslessPhi4Sol e₀ = 1 ∧
      (∀ x ∈ Ω, ContDiffAt ℝ 2 masslessPhi4Sol x) ∧
      IsEulerLagrangeSolOn (realNonlinearLagrangian 0 (realPhi4Coupling (-12))) Ω masslessPhi4Sol ∧
      (∀ ν : Fin 4, IsConservedCurrentOn Ω
        (energyMomentumCurrent (realNonlinearLagrangian 0 (realPhi4Coupling (-12)))
          masslessPhi4Sol ν)) ∧
      IsConservedCurrentOn Ω
        (homCurrentJ (realNonlinearPotential 0 (realPhi4Coupling (-12))) masslessPhi4Sol) ∧
      (∀ ν : Fin 4, IsConservedCurrentOn Ω
        (homCurrentH (realNonlinearPotential 0 (realPhi4Coupling (-12))) masslessPhi4Sol ν)) := by
  intro Ω e₀
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
  have hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 masslessPhi4Sol x := fun x hx ↦ by
    rw [show masslessPhi4Sol = fun y ↦ (y 0)⁻¹ from funext masslessPhi4Sol_def]
    exact (EuclideanSpace.proj (0 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt.inv (ne_of_gt hx)
  have hsol : IsEulerLagrangeSolOn (realNonlinearLagrangian 0 (realPhi4Coupling (-12))) Ω
      masslessPhi4Sol := by
    rw [isEulerLagrangeSolOn_realNonlinearLagrangian_iff hcd
      (fun x _ ↦ hasDerivAt_realNonlinearPotential_phi4 0 (-12) (masslessPhi4Sol x))]
    intro x hx
    have hx0 : x 0 ≠ 0 := ne_of_gt hx
    have h2 : ∀ μ : Fin 4, partialCoord μ (partialCoord μ masslessPhi4Sol) x =
        if μ = 0 then 2 * (x 0)⁻¹ ^ 3 else 0 := fun μ ↦ by
      have hev : partialCoord μ masslessPhi4Sol =ᶠ[𝓝 x]
          fun y ↦ if μ = 0 then -(y 0 ^ 2)⁻¹ else 0 := by
        filter_upwards [hΩ_open.mem_nhds hx] with y hy
        exact partialCoord_masslessPhi4Sol μ (ne_of_gt hy)
      rw [partialCoord_congr_eventuallyEq μ hev]
      split_ifs with hμ
      · subst hμ
        have hd_inv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 * (x 0)⁻¹ ^ 3) (x 0) := by
          have h1 := (hasDerivAt_pow 2 (x 0)).inv (pow_ne_zero 2 hx0)
          have hval : -((2 : ℕ) * x 0 ^ (2 - 1)) / (x 0 ^ 2) ^ 2 = -2 * (x 0)⁻¹ ^ 3 := by
            norm_num; field_simp [hx0]
          rwa [hval] at h1
        rw [partialCoord_neg,
          partialCoord_comp_real 0 hd_inv.differentiableAt (differentiableAt_proj0 x),
          hd_inv.deriv, partialCoord_coord_self]; ring
      · exact partialCoord_const μ (0 : ℝ) x
    have hbox : dalembertian masslessPhi4Sol x = 2 * (x 0)⁻¹ ^ 3 := by
      simp [dalembertian_def, h2, minkowskiSign_def]
    rw [hbox, tsum_eq_single (4 : ℕ)]
    · rw [masslessPhi4Sol_def]; norm_num [Nat.factorial]
    · intro n hn; simp [hn]
  exact ⟨by simp [Ω, e₀], by simp [masslessPhi4Sol_def, e₀], hcd, hsol,
    energyMomentumCurrent_realNonlinearLagrangian_conserved
      (fun _ _ ↦ (contDiff_realNonlinearPotential_phi4 (k := 2) 0 (-12)).contDiffAt) hcd hsol,
    homCurrentJ_realPhi4_conserved hcd hsol, homCurrentH_realPhi4_conserved hcd hsol⟩

end NonVacuityWitnesses

end Papers.arxiv_2208_04442
