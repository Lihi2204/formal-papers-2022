module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Sirendaoreji, "A method for constructing
   Weierstrass elliptic function solutions and their degenerated solutions of the mKdV
   equation", arXiv:2210.03302 (v1), https://arxiv.org/abs/2210.03302. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03302.DegenerateWeierstrass

/-!
# The mKdV Equation, Wave Reduction, and Projective Riccati Reduction

This module formalizes the general PDE/ODE framework for Section 2 Steps 1–5
(–) and Section 3 (–) of
`arXiv:2210.03302v1`:
- `IsMKdVPDE`: the mKdV partial differential equation `u_t + α u² u_x + β u_{xxx} = 0`,
- `IsMKdVTravelingWaveODE`: the reduced traveling-wave ordinary differential equation
  `-ω φ' + α φ² φ' + β φ''' = 0`,
- `isMKdVPDE_travelingWave_iff`: the exact equivalence between `IsMKdVPDE` and
  `IsMKdVTravelingWaveODE` under the wave transformation `u(x, t) = φ(x - ω t)`, and
- `mkdvODE_of_projectiveRiccati_poly`: the general polynomial-coefficient reduction theorem for
  an ansatz `φ(ξ) = a₀ + a₁ F(ξ) + b₁ G(ξ)` satisfying `IsProjectiveRiccati` and a quadratic
  first integral `G(ξ)² = -q / p + (2 r / p) F(ξ) + c₂ F(ξ)²`.

## Main declarations

- `IsMKdVPDE`: mKdV PDE predicate.
- `IsMKdVTravelingWaveODE`: mKdV traveling-wave ODE predicate.
- `isMKdVPDE_travelingWave_iff`: wave reduction (,
   ↔ ).
- `mkdvAnsatz`, `mkdvODE_of_projectiveRiccati_poly`: general algebraic reduction.

## Source correspondence

- , , : `IsMKdVPDE`, `IsMKdVTravelingWaveODE`,
  `travelingWave`, `isMKdVPDE_travelingWave_iff`, `isMKdVPDE_of_travelingWaveODE`.
- , , Steps 2–4: `mkdvAnsatz`, `mkdvODE_of_projectiveRiccati_poly`.

## Formalization notes

None in the general framework formalized in this module.
-/

public section

namespace Papers.arxiv_2210_03302

/-- The third derivative operator `φ ↦ φ'''` via nested `deriv`. -/
noncomputable def deriv3 (φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv (deriv (deriv φ)) ξ

lemma deriv3_def (φ : ℝ → ℝ) (ξ : ℝ) :
    deriv3 φ ξ = deriv (deriv (deriv φ)) ξ := by
  unfold deriv3; rfl

/-- The modified Korteweg--de Vries (mKdV) equation `u_t + α u² u_x + β u_{xxx} = 0` on a
space-time domain `Ω ⊆ ℝ × ℝ`. -/
structure IsMKdVPDE (α β : ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop where
  differentiableAt_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2
  differentiableAt_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun ξ ↦ u ξ p.2) p.1
  differentiableAt_x2 : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv fun ξ ↦ u ξ p.2) p.1
  differentiableAt_x3 : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv (deriv fun ξ ↦ u ξ p.2)) p.1
  pde : ∀ p ∈ Ω,
    deriv (fun τ ↦ u p.1 τ) p.2 +
      α * u p.1 p.2 ^ 2 * deriv (fun ξ ↦ u ξ p.2) p.1 +
      β * deriv3 (fun ξ ↦ u ξ p.2) p.1 = 0

/-- The reduced traveling-wave mKdV ordinary differential equation
`-ω φ'(ξ) + α φ(ξ)² φ'(ξ) + β φ'''(ξ) = 0` on a domain `s ⊆ ℝ`. -/
structure IsMKdVTravelingWaveODE (α β ω : ℝ) (φ : ℝ → ℝ) (s : Set ℝ) : Prop where
  differentiableOn : DifferentiableOn ℝ φ s
  differentiableOn_deriv : DifferentiableOn ℝ (deriv φ) s
  differentiableOn_deriv2 : DifferentiableOn ℝ (deriv (deriv φ)) s
  ode : ∀ ξ ∈ s, -ω * deriv φ ξ + α * φ ξ ^ 2 * deriv φ ξ + β * deriv3 φ ξ = 0

/-- Traveling-wave profile `u(x, t) = φ(x - ω t)`. -/
def travelingWave (ω : ℝ) (φ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  φ (x - ω * t)

@[simp]
lemma travelingWave_apply (ω : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    travelingWave ω φ x t = φ (x - ω * t) := by
  unfold travelingWave; rfl

/-- Wave reduction theorem (,  ↔ ):
on an open domain `s ⊆ ℝ`, `u(x, t) = φ(x - ω t)` solves `IsMKdVPDE α β` on
`{(x, t) | x - ω t ∈ s}` if and only if `φ` solves `IsMKdVTravelingWaveODE α β ω` on `s`. -/
theorem isMKdVPDE_travelingWave_iff {α β ω : ℝ} {φ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) :
    IsMKdVPDE α β (travelingWave ω φ) {p : ℝ × ℝ | p.1 - ω * p.2 ∈ s} ↔
      IsMKdVTravelingWaveODE α β ω φ s := by
  constructor
  · intro h
    have hmem : ∀ ξ ∈ s, (ξ, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 - ω * p.2 ∈ s} := by
      intro ξ hξ
      simpa using hξ
    have hdiff0 : DifferentiableOn ℝ φ s := by
      intro ξ hξ
      have hd := h.differentiableAt_x (ξ, 0) (hmem ξ hξ)
      have hfn : (fun x ↦ travelingWave ω φ x 0) = φ := by
        ext x; simp [travelingWave]
      rw [hfn] at hd
      exact hd.differentiableWithinAt
    have hdiff1 : DifferentiableOn ℝ (deriv φ) s := by
      intro ξ hξ
      have hd := h.differentiableAt_x2 (ξ, 0) (hmem ξ hξ)
      have hfn : (fun x ↦ travelingWave ω φ x 0) = φ := by
        ext x; simp [travelingWave]
      rw [hfn] at hd
      exact hd.differentiableWithinAt
    have hdiff2 : DifferentiableOn ℝ (deriv (deriv φ)) s := by
      intro ξ hξ
      have hd := h.differentiableAt_x3 (ξ, 0) (hmem ξ hξ)
      have hfn : (fun x ↦ travelingWave ω φ x 0) = φ := by
        ext x; simp [travelingWave]
      rw [hfn] at hd
      exact hd.differentiableWithinAt
    refine ⟨hdiff0, hdiff1, hdiff2, ?_⟩
    intro ξ hξ
    have hpde := h.pde (ξ, 0) (hmem ξ hξ)
    have ht : HasDerivAt (fun τ ↦ travelingWave ω φ ξ τ) (-ω * deriv φ ξ) 0 := by
      have hφ : HasDerivAt φ (deriv φ (ξ - ω * 0)) (ξ - ω * 0) := by
        simpa using (hdiff0.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
      have harg : HasDerivAt (fun τ ↦ ξ - ω * τ) (-ω) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).const_sub ξ
      convert hφ.comp 0 harg using 1
      · ext τ; simp [travelingWave]
      · simp [mul_comm]
    have hx_fn : (fun x ↦ travelingWave ω φ x 0) = φ := by
      ext x; simp [travelingWave]
    rw [ht.deriv, hx_fn] at hpde
    rw [deriv3_def] at hpde ⊢
    simpa [travelingWave] using hpde
  · intro h
    have hx_deriv1 : ∀ (x t : ℝ), x - ω * t ∈ s →
        HasDerivAt (fun ξ ↦ travelingWave ω φ ξ t) (deriv φ (x - ω * t)) x := by
      intro x t hxt
      have hφ : HasDerivAt φ (deriv φ (x - ω * t)) (x - ω * t) :=
        (h.differentiableOn.differentiableAt (hs.mem_nhds hxt)).hasDerivAt
      have harg : HasDerivAt (fun ξ ↦ ξ - ω * t) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (ω * t)
      convert hφ.comp x harg using 1
      · ext ξ; simp [travelingWave]
      · ring
    have hx_ev1 : ∀ (x t : ℝ), x - ω * t ∈ s →
        (fun ξ ↦ deriv (fun z ↦ travelingWave ω φ z t) ξ) =ᶠ[nhds x]
          fun ξ ↦ deriv φ (ξ - ω * t) := by
      intro x t hxt
      have hopen : IsOpen {ξ : ℝ | ξ - ω * t ∈ s} :=
        hs.preimage (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds hxt] with ξ hξ
      exact (hx_deriv1 ξ t hξ).deriv
    have hx_deriv2 : ∀ (x t : ℝ), x - ω * t ∈ s →
        HasDerivAt (deriv fun ξ ↦ travelingWave ω φ ξ t) (deriv (deriv φ) (x - ω * t)) x := by
      intro x t hxt
      have hφ1 : HasDerivAt (deriv φ) (deriv (deriv φ) (x - ω * t)) (x - ω * t) :=
        (h.differentiableOn_deriv.differentiableAt (hs.mem_nhds hxt)).hasDerivAt
      have harg : HasDerivAt (fun ξ ↦ ξ - ω * t) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (ω * t)
      have hcomp : HasDerivAt (fun ξ ↦ deriv φ (ξ - ω * t)) (deriv (deriv φ) (x - ω * t)) x := by
        convert hφ1.comp x harg using 1
        · ext ξ; simp
        · ring
      exact hcomp.congr_of_eventuallyEq (hx_ev1 x t hxt)
    have hx_ev2 : ∀ (x t : ℝ), x - ω * t ∈ s →
        (fun ξ ↦ deriv (deriv fun z ↦ travelingWave ω φ z t) ξ) =ᶠ[nhds x]
          fun ξ ↦ deriv (deriv φ) (ξ - ω * t) := by
      intro x t hxt
      have hopen : IsOpen {ξ : ℝ | ξ - ω * t ∈ s} :=
        hs.preimage (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds hxt] with ξ hξ
      exact (hx_deriv2 ξ t hξ).deriv
    have hx_deriv3 : ∀ (x t : ℝ), x - ω * t ∈ s →
        HasDerivAt (deriv (deriv fun ξ ↦ travelingWave ω φ ξ t)) (deriv3 φ (x - ω * t)) x := by
      intro x t hxt
      have hφ2 : HasDerivAt (deriv (deriv φ)) (deriv3 φ (x - ω * t)) (x - ω * t) :=
        (h.differentiableOn_deriv2.differentiableAt (hs.mem_nhds hxt)).hasDerivAt
      have harg : HasDerivAt (fun ξ ↦ ξ - ω * t) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (ω * t)
      have hcomp :
          HasDerivAt (fun ξ ↦ deriv (deriv φ) (ξ - ω * t)) (deriv3 φ (x - ω * t)) x := by
        convert hφ2.comp x harg using 1
        · ext ξ; simp
        · ring
      exact hcomp.congr_of_eventuallyEq (hx_ev2 x t hxt)
    have ht_deriv : ∀ (x t : ℝ), x - ω * t ∈ s →
        HasDerivAt (fun τ ↦ travelingWave ω φ x τ) (-ω * deriv φ (x - ω * t)) t := by
      intro x t hxt
      have hφ : HasDerivAt φ (deriv φ (x - ω * t)) (x - ω * t) :=
        (h.differentiableOn.differentiableAt (hs.mem_nhds hxt)).hasDerivAt
      have harg : HasDerivAt (fun τ ↦ x - ω * τ) (-ω) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).const_sub x
      convert hφ.comp t harg using 1
      · ext τ; simp [travelingWave]
      · ring
    refine
      { differentiableAt_t := fun p hp ↦ (ht_deriv p.1 p.2 hp).differentiableAt
        differentiableAt_x := fun p hp ↦ (hx_deriv1 p.1 p.2 hp).differentiableAt
        differentiableAt_x2 := fun p hp ↦ (hx_deriv2 p.1 p.2 hp).differentiableAt
        differentiableAt_x3 := fun p hp ↦ (hx_deriv3 p.1 p.2 hp).differentiableAt
        pde := ?_ }
    intro p hp
    rw [(ht_deriv p.1 p.2 hp).deriv, (hx_deriv1 p.1 p.2 hp).deriv]
    have h3 := (hx_deriv3 p.1 p.2 hp).deriv
    change deriv (fun y ↦ deriv (deriv fun z ↦ travelingWave ω φ z p.2) y) p.1 =
      deriv3 φ (p.1 - ω * p.2) at h3
    have hode := h.ode (p.1 - ω * p.2) hp
    rw [deriv3_def] at h3 hode ⊢
    rw [h3]
    simpa [travelingWave] using hode

/-- Forward lift: any solution `φ` of `IsMKdVTravelingWaveODE α β ω φ s` on an open set `s`
yields a solution `travelingWave ω φ` of `IsMKdVPDE α β`. -/
theorem isMKdVPDE_of_travelingWaveODE {α β ω : ℝ} {φ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h : IsMKdVTravelingWaveODE α β ω φ s) :
    IsMKdVPDE α β (travelingWave ω φ) {p : ℝ × ℝ | p.1 - ω * p.2 ∈ s} :=
  (isMKdVPDE_travelingWave_iff hs).mpr h

/-- General truncated projective Riccati series expansion:
`u(ξ) = a₀ + ∑_{i=1}^n F^{i-1}(ξ) (a_i F(ξ) + b_i G(ξ))`. -/
def projectiveRiccatiExpansion (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (F G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  a₀ + ∑ i ∈ Finset.Icc 1 n, F ξ ^ (i - 1) * (a i * F ξ + b i * G ξ)

@[simp]
lemma projectiveRiccatiExpansion_apply (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    projectiveRiccatiExpansion n a₀ a b F G ξ =
      a₀ + ∑ i ∈ Finset.Icc 1 n, F ξ ^ (i - 1) * (a i * F ξ + b i * G ξ) := by
  unfold projectiveRiccatiExpansion; rfl

/-- Truncated projective Riccati ansatz:
`φ(ξ) = a₀ + a₁ F(ξ) + b₁ G(ξ)`. -/
def mkdvAnsatz (a₀ a₁ b₁ : ℝ) (F G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  a₀ + a₁ * F ξ + b₁ * G ξ

@[simp]
lemma mkdvAnsatz_apply (a₀ a₁ b₁ : ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    mkdvAnsatz a₀ a₁ b₁ F G ξ = a₀ + a₁ * F ξ + b₁ * G ξ := by
  unfold mkdvAnsatz; rfl

/-- For `n = 1`, the general expansion specializes to `mkdvAnsatz`. -/
lemma projectiveRiccatiExpansion_one (a₀ : ℝ) (a b : ℕ → ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    projectiveRiccatiExpansion 1 a₀ a b F G ξ = mkdvAnsatz a₀ (a 1) (b 1) F G ξ := by
  simp [projectiveRiccatiExpansion, mkdvAnsatz, add_assoc]

private lemma hasDerivAt_poly_sq {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun x ↦ f x ^ 2) (2 * f ξ * f') ξ := by
  convert hf.mul hf using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · ring

private lemma hasDerivAt_poly_cube {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun x ↦ f x ^ 3) (3 * f ξ ^ 2 * f') ξ := by
  convert (hf.mul hf).mul hf using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · simp only [Pi.mul_apply]; ring

/-- Polynomial reduction theorem for `mkdvAnsatz a₀ a₁ b₁ F G` when `(F, G)`
solves `IsProjectiveRiccati p q r F G s` with `p ≠ 0` and satisfies the quadratic
first integral `G(ξ)² = -q / p + (2 r / p) F(ξ) + c₂ F(ξ)²`. Expresses `-ω φ' + α φ² φ' + β φ'''`
explicitly in the basis `F^i G^j` (`i ∈ {1..4}, j ∈ {0, 1}`). -/
theorem mkdvODE_poly_identity {α β ω p q r a₀ a₁ b₁ c₂ : ℝ} (hp : p ≠ 0)
    {F G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hFG : IsProjectiveRiccati p q r F G s)
    (hquad : ∀ ξ ∈ s, G ξ ^ 2 = -q / p + 2 * r / p * F ξ + c₂ * F ξ ^ 2) :
    DifferentiableOn ℝ (mkdvAnsatz a₀ a₁ b₁ F G) s ∧
      DifferentiableOn ℝ (deriv (mkdvAnsatz a₀ a₁ b₁ F G)) s ∧
      DifferentiableOn ℝ (deriv (deriv (mkdvAnsatz a₀ a₁ b₁ F G))) s ∧
      ∀ ξ ∈ s,
        -ω * deriv (mkdvAnsatz a₀ a₁ b₁ F G) ξ +
            α * mkdvAnsatz a₀ a₁ b₁ F G ξ ^ 2 * deriv (mkdvAnsatz a₀ a₁ b₁ F G) ξ +
            β * deriv3 (mkdvAnsatz a₀ a₁ b₁ F G) ξ =
          (b₁ * (-ω * r - β * p * q * r + α * a₀ ^ 2 * r - 2 * α * a₀ * a₁ * q -
              α * b₁ ^ 2 * q * r / p)) * F ξ +
          (b₁ * ((-ω + α * a₀ ^ 2 - 4 * β * p * q - α * b₁ ^ 2 * q / p) * p * c₂ +
              3 * β * p * r ^ 2 + 2 * α * b₁ ^ 2 * r ^ 2 / p +
              6 * α * a₀ * a₁ * r - 2 * α * a₁ ^ 2 * q)) * F ξ ^ 2 +
          (5 * α * a₁ ^ 2 * b₁ * r + p * b₁ * c₂ *
              (12 * β * p * r + 3 * α * b₁ ^ 2 * r / p + 4 * α * a₀ * a₁)) * F ξ ^ 3 +
          (6 * β * p ^ 3 * b₁ * c₂ ^ 2 + α * p * b₁ ^ 3 * c₂ ^ 2 +
              3 * α * p * a₁ ^ 2 * b₁ * c₂) * F ξ ^ 4 +
          (a₁ * (α * a₀ ^ 2 * p - ω * p - β * p ^ 2 * q - α * b₁ ^ 2 * q) +
              2 * α * a₀ * b₁ ^ 2 * r) * (F ξ * G ξ) +
          (a₁ * (6 * β * p ^ 2 * r + 4 * α * b₁ ^ 2 * r + 2 * α * a₀ * a₁ * p) +
              2 * α * p * a₀ * b₁ ^ 2 * c₂) * (F ξ ^ 2 * G ξ) +
          (a₁ * (6 * β * p ^ 3 * c₂ + 3 * α * p * b₁ ^ 2 * c₂ + α * p * a₁ ^ 2)) *
              (F ξ ^ 3 * G ξ) := by
  have hGp_val : ∀ ξ ∈ s, deriv G ξ = r * F ξ + p * c₂ * F ξ ^ 2 := by
    intro ξ hξ
    rw [hFG.deriv_G ξ hξ, hquad ξ hξ]
    field_simp [hp]
    ring
  have hφ_deriv1 : ∀ ξ ∈ s, HasDerivAt (mkdvAnsatz a₀ a₁ b₁ F G)
      (a₁ * (p * F ξ * G ξ) + b₁ * (r * F ξ + p * c₂ * F ξ ^ 2)) ξ := by
    intro ξ hξ
    have hF : HasDerivAt F (p * F ξ * G ξ) ξ := by
      simpa [hFG.deriv_F ξ hξ] using
        (hFG.differentiableOn_F.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hG : HasDerivAt G (r * F ξ + p * c₂ * F ξ ^ 2) ξ := by
      simpa [hGp_val ξ hξ] using
        (hFG.differentiableOn_G.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    convert ((hasDerivAt_const ξ a₀).add (hF.const_mul a₁)).add (hG.const_mul b₁) using 1
    · ext x; simp [mkdvAnsatz]
    · ring
  have hφ_ev1 : ∀ ξ ∈ s, deriv (mkdvAnsatz a₀ a₁ b₁ F G) =ᶠ[nhds ξ]
      fun x ↦ a₁ * p * F x * G x + b₁ * r * F x + b₁ * p * c₂ * F x ^ 2 := by
    intro ξ hξ
    filter_upwards [hs.mem_nhds hξ] with x hx
    rw [(hφ_deriv1 x hx).deriv]
    ring
  have hφ_deriv2 : ∀ ξ ∈ s, HasDerivAt (deriv (mkdvAnsatz a₀ a₁ b₁ F G))
      ((-a₁ * p * q * F ξ + 3 * a₁ * p * r * F ξ ^ 2 + 2 * a₁ * p ^ 2 * c₂ * F ξ ^ 3) +
        (b₁ * p * r * F ξ + 2 * b₁ * p ^ 2 * c₂ * F ξ ^ 2) * G ξ) ξ := by
    intro ξ hξ
    have hF : HasDerivAt F (p * F ξ * G ξ) ξ := by
      simpa [hFG.deriv_F ξ hξ] using
        (hFG.differentiableOn_F.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hG : HasDerivAt G (r * F ξ + p * c₂ * F ξ ^ 2) ξ := by
      simpa [hGp_val ξ hξ] using
        (hFG.differentiableOn_G.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hF2 : HasDerivAt (fun x ↦ F x ^ 2) (2 * F ξ * (p * F ξ * G ξ)) ξ :=
      hasDerivAt_poly_sq hF
    have hFGp : HasDerivAt (fun x ↦ a₁ * p * F x * G x)
        (a₁ * p * ((p * F ξ * G ξ) * G ξ + F ξ * (r * F ξ + p * c₂ * F ξ ^ 2))) ξ := by
      have h1 := ((hF.const_mul (a₁ * p)).mul hG)
      convert h1 using 1
      ring
    have hcomb := (hFGp.add (hF.const_mul (b₁ * r))).add (hF2.const_mul (b₁ * p * c₂))
    refine (HasDerivAt.congr_of_eventuallyEq ?_ (hφ_ev1 ξ hξ))
    convert hcomb using 1
    have hG2 := hquad ξ hξ
    have hpG2 : p ^ 2 * G ξ ^ 2 = -p * q + 2 * p * r * F ξ + p ^ 2 * c₂ * F ξ ^ 2 := by
      rw [hG2]
      field_simp [hp]
    calc
      (-a₁ * p * q * F ξ + 3 * a₁ * p * r * F ξ ^ 2 + 2 * a₁ * p ^ 2 * c₂ * F ξ ^ 3) +
          (b₁ * p * r * F ξ + 2 * b₁ * p ^ 2 * c₂ * F ξ ^ 2) * G ξ
        = a₁ * F ξ * (-p * q + 2 * p * r * F ξ + p ^ 2 * c₂ * F ξ ^ 2) +
            a₁ * p * F ξ * (r * F ξ + p * c₂ * F ξ ^ 2) +
            (b₁ * p * r * F ξ + 2 * b₁ * p ^ 2 * c₂ * F ξ ^ 2) * G ξ := by ring
      _ = a₁ * F ξ * (p ^ 2 * G ξ ^ 2) +
            a₁ * p * F ξ * (r * F ξ + p * c₂ * F ξ ^ 2) +
            (b₁ * p * r * F ξ + 2 * b₁ * p ^ 2 * c₂ * F ξ ^ 2) * G ξ := by rw [hpG2]
      _ = a₁ * p * (p * F ξ * G ξ * G ξ + F ξ * (r * F ξ + p * c₂ * F ξ ^ 2)) +
            b₁ * r * (p * F ξ * G ξ) + b₁ * p * c₂ * (2 * F ξ * (p * F ξ * G ξ)) := by ring
  have hφ_ev2 : ∀ ξ ∈ s, deriv (deriv (mkdvAnsatz a₀ a₁ b₁ F G)) =ᶠ[nhds ξ]
      fun x ↦ (-a₁ * p * q * F x + 3 * a₁ * p * r * F x ^ 2 + 2 * a₁ * p ^ 2 * c₂ * F x ^ 3) +
        (b₁ * p * r * F x + 2 * b₁ * p ^ 2 * c₂ * F x ^ 2) * G x := by
    intro ξ hξ
    filter_upwards [hs.mem_nhds hξ] with x hx using (hφ_deriv2 x hx).deriv
  have hφ_deriv3 : ∀ ξ ∈ s, HasDerivAt (deriv (deriv (mkdvAnsatz a₀ a₁ b₁ F G)))
      ((-a₁ * p * q + 6 * a₁ * p * r * F ξ + 6 * a₁ * p ^ 2 * c₂ * F ξ ^ 2) * (p * F ξ * G ξ) +
        (b₁ * p * r + 4 * b₁ * p ^ 2 * c₂ * F ξ) * (p * F ξ * G ξ) * G ξ +
        (b₁ * p * r * F ξ + 2 * b₁ * p ^ 2 * c₂ * F ξ ^ 2) *
          (r * F ξ + p * c₂ * F ξ ^ 2)) ξ := by
    intro ξ hξ
    have hF : HasDerivAt F (p * F ξ * G ξ) ξ := by
      simpa [hFG.deriv_F ξ hξ] using
        (hFG.differentiableOn_F.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hG : HasDerivAt G (r * F ξ + p * c₂ * F ξ ^ 2) ξ := by
      simpa [hGp_val ξ hξ] using
        (hFG.differentiableOn_G.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hF2 : HasDerivAt (fun x ↦ F x ^ 2) (2 * F ξ * (p * F ξ * G ξ)) ξ :=
      hasDerivAt_poly_sq hF
    have hF3 : HasDerivAt (fun x ↦ F x ^ 3) (3 * F ξ ^ 2 * (p * F ξ * G ξ)) ξ :=
      hasDerivAt_poly_cube hF
    have hA : HasDerivAt
        (fun x ↦ -a₁ * p * q * F x + 3 * a₁ * p * r * F x ^ 2 + 2 * a₁ * p ^ 2 * c₂ * F x ^ 3)
        (-a₁ * p * q * (p * F ξ * G ξ) + 3 * a₁ * p * r * (2 * F ξ * (p * F ξ * G ξ)) +
          2 * a₁ * p ^ 2 * c₂ * (3 * F ξ ^ 2 * (p * F ξ * G ξ))) ξ :=
      ((hF.const_mul (-a₁ * p * q)).add (hF2.const_mul (3 * a₁ * p * r))).add
        (hF3.const_mul (2 * a₁ * p ^ 2 * c₂))
    have hB : HasDerivAt (fun x ↦ b₁ * p * r * F x + 2 * b₁ * p ^ 2 * c₂ * F x ^ 2)
        (b₁ * p * r * (p * F ξ * G ξ) +
          2 * b₁ * p ^ 2 * c₂ * (2 * F ξ * (p * F ξ * G ξ))) ξ :=
      (hF.const_mul (b₁ * p * r)).add (hF2.const_mul (2 * b₁ * p ^ 2 * c₂))
    refine (HasDerivAt.congr_of_eventuallyEq ?_ (hφ_ev2 ξ hξ))
    convert hA.add (hB.mul hG) using 1
    ring
  refine
    ⟨fun ξ hξ ↦ (hφ_deriv1 ξ hξ).differentiableAt.differentiableWithinAt,
     fun ξ hξ ↦ (hφ_deriv2 ξ hξ).differentiableAt.differentiableWithinAt,
     fun ξ hξ ↦ (hφ_deriv3 ξ hξ).differentiableAt.differentiableWithinAt, ?_⟩
  intro ξ hξ
  have hd1 := (hφ_deriv1 ξ hξ).deriv
  have hd3 : deriv3 (mkdvAnsatz a₀ a₁ b₁ F G) ξ =
      (-a₁ * p * q + 6 * a₁ * p * r * F ξ + 6 * a₁ * p ^ 2 * c₂ * F ξ ^ 2) * (p * F ξ * G ξ) +
      (b₁ * p * r + 4 * b₁ * p ^ 2 * c₂ * F ξ) * (p * F ξ * G ξ) * G ξ +
      (b₁ * p * r * F ξ + 2 * b₁ * p ^ 2 * c₂ * F ξ ^ 2) * (r * F ξ + p * c₂ * F ξ ^ 2) := by
    rw [deriv3_def]
    exact (hφ_deriv3 ξ hξ).deriv
  have hG2 := hquad ξ hξ
  set f := F ξ
  set g := G ξ
  have hG3 : g ^ 3 = (-q / p + 2 * r / p * f + c₂ * f ^ 2) * g := by
    calc
      g ^ 3 = g ^ 2 * g := by ring
      _ = (-q / p + 2 * r / p * f + c₂ * f ^ 2) * g := by rw [hG2]
  have hG4 : g ^ 4 = (-q / p + 2 * r / p * f + c₂ * f ^ 2) ^ 2 := by
    calc
      g ^ 4 = (g ^ 2) ^ 2 := by ring
      _ = (-q / p + 2 * r / p * f + c₂ * f ^ 2) ^ 2 := by rw [hG2]
  rw [hd1, hd3]
  simp only [mkdvAnsatz_apply]
  change -ω * (a₁ * (p * f * g) + b₁ * (r * f + p * c₂ * f ^ 2)) +
      α * (a₀ + a₁ * f + b₁ * g) ^ 2 * (a₁ * (p * f * g) + b₁ * (r * f + p * c₂ * f ^ 2)) +
      β * ((-a₁ * p * q + 6 * a₁ * p * r * f + 6 * a₁ * p ^ 2 * c₂ * f ^ 2) * (p * f * g) +
        (b₁ * p * r + 4 * b₁ * p ^ 2 * c₂ * f) * (p * f * g) * g +
        (b₁ * p * r * f + 2 * b₁ * p ^ 2 * c₂ * f ^ 2) * (r * f + p * c₂ * f ^ 2)) = _
  have h_red :
      -ω * (a₁ * (p * f * g) + b₁ * (r * f + p * c₂ * f ^ 2)) +
          α * (a₀ + a₁ * f + b₁ * g) ^ 2 * (a₁ * (p * f * g) + b₁ * (r * f + p * c₂ * f ^ 2)) +
          β * ((-a₁ * p * q + 6 * a₁ * p * r * f + 6 * a₁ * p ^ 2 * c₂ * f ^ 2) * (p * f * g) +
            (b₁ * p * r + 4 * b₁ * p ^ 2 * c₂ * f) * (p * f * g) * g +
            (b₁ * p * r * f + 2 * b₁ * p ^ 2 * c₂ * f ^ 2) * (r * f + p * c₂ * f ^ 2)) =
        b₁ * (r * f + p * c₂ * f ^ 2) * (-ω + α * (a₀ + a₁ * f) ^ 2 + α * b₁ ^ 2 * g ^ 2) +
          2 * α * a₁ * b₁ * (a₀ + a₁ * f) * p * f * g ^ 2 +
          β * ((b₁ * p * r + 4 * b₁ * p ^ 2 * c₂ * f) * p * f * g ^ 2 +
            (b₁ * p * r * f + 2 * b₁ * p ^ 2 * c₂ * f ^ 2) * (r * f + p * c₂ * f ^ 2)) +
          (a₁ * p * f * (-ω + α * (a₀ + a₁ * f) ^ 2 + α * b₁ ^ 2 * g ^ 2) +
            2 * α * b₁ ^ 2 * (a₀ + a₁ * f) * (r * f + p * c₂ * f ^ 2) +
            β * (-a₁ * p * q + 6 * a₁ * p * r * f + 6 * a₁ * p ^ 2 * c₂ * f ^ 2) * p * f) * g := by
    ring
  rw [h_red, hG2]
  field_simp [hp]
  ring

/-- Convenience corollary of `mkdvODE_poly_identity`: if all seven polynomial coefficients vanish,
then `mkdvAnsatz a₀ a₁ b₁ F G` solves `IsMKdVTravelingWaveODE α β ω` on `s`. -/
theorem mkdvODE_of_projectiveRiccati_poly {α β ω p q r a₀ a₁ b₁ c₂ : ℝ} (hp : p ≠ 0)
    {F G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hFG : IsProjectiveRiccati p q r F G s)
    (hquad : ∀ ξ ∈ s, G ξ ^ 2 = -q / p + 2 * r / p * F ξ + c₂ * F ξ ^ 2)
    (hc10 : b₁ * (-ω * r - β * p * q * r + α * a₀ ^ 2 * r - 2 * α * a₀ * a₁ * q -
        α * b₁ ^ 2 * q * r / p) = 0)
    (hc20 : b₁ * ((-ω + α * a₀ ^ 2 - 4 * β * p * q - α * b₁ ^ 2 * q / p) * p * c₂ +
        3 * β * p * r ^ 2 + 2 * α * b₁ ^ 2 * r ^ 2 / p +
        6 * α * a₀ * a₁ * r - 2 * α * a₁ ^ 2 * q) = 0)
    (hc30 : 5 * α * a₁ ^ 2 * b₁ * r + p * b₁ * c₂ *
        (12 * β * p * r + 3 * α * b₁ ^ 2 * r / p + 4 * α * a₀ * a₁) = 0)
    (hc40 : 6 * β * p ^ 3 * b₁ * c₂ ^ 2 + α * p * b₁ ^ 3 * c₂ ^ 2 +
        3 * α * p * a₁ ^ 2 * b₁ * c₂ = 0)
    (hc11 : a₁ * (α * a₀ ^ 2 * p - ω * p - β * p ^ 2 * q - α * b₁ ^ 2 * q) +
        2 * α * a₀ * b₁ ^ 2 * r = 0)
    (hc21 : a₁ * (6 * β * p ^ 2 * r + 4 * α * b₁ ^ 2 * r + 2 * α * a₀ * a₁ * p) +
        2 * α * p * a₀ * b₁ ^ 2 * c₂ = 0)
    (hc31 : a₁ * (6 * β * p ^ 3 * c₂ + 3 * α * p * b₁ ^ 2 * c₂ + α * p * a₁ ^ 2) = 0) :
    IsMKdVTravelingWaveODE α β ω (mkdvAnsatz a₀ a₁ b₁ F G) s := by
  obtain ⟨hd0, hd1, hd2, hpoly⟩ := mkdvODE_poly_identity hp hs hFG hquad
  refine ⟨hd0, hd1, hd2, ?_⟩
  intro ξ hξ
  rw [hpoly ξ hξ, hc10, hc20, hc30, hc40, hc11, hc21, hc31]
  ring

end Papers.arxiv_2210_03302
