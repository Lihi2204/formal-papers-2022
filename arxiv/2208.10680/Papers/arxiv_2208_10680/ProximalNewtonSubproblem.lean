module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10680.Defs
public import Papers.arxiv_2208_10680.ResolventDisplacement
public import Papers.arxiv_2208_10680.SmoothPerturbation

/-!
# Proximal-Newton Step-Size Subproblem and Reduction to Shifted Resolvent Gauges

Formulation of the coupled proximal-Newton step-size subproblem (Problem A), maximal monotonicity
and resolvent calculus of the shifted linearized operator $\widehat{T}$, and exact reduction of
Problem A to Problem B under standard Lean axioms:

1. **Shifted linearized operator and subproblem carriers**: `probAShiftedOp`,
   `probAResolventPoint`, `probADualPoint`, `probAGauge`, `probAGaugeEReal`, `IsProbASol`, and
   `algProcTestFun`.
2. **Shifted linearized resolvent calculus**: maximal monotonicity of $\widehat{T}$
   (`isMaximalMonotone_probAShiftedOp`), fixed-point/inclusion equivalence
   $0 \in \widehat{T}(G z) \iff w \in (A + B + C + D)(G z)$ (`zero_mem_probAShiftedOp_iff`,
   `gz_mem_zeroSet_probAShiftedOp_iff`), resolvent identity
   $J_{\rho \widehat{T}}(G z) = \mathrm{probAResolventPoint}$ (`resolvent_probAShiftedOp_eq`), and
   dual shadow inclusion $y - (B(x) + C(G z) + D(x)) \in A(x)$ (`probADualPoint_sub_mem`).
3. **Reduction of Problem A to Problem B**: shifted-resolvent equivalence `isProbASol_iff_cafe`,
   exact $m^2$-rescaled reduction `isProbASol_iff_isProbBSol_of_m_pos` for $m > 0$, and
   unconditional reduction `exists_isProbBSol_iff_isProbASol` for arbitrary $m \ge 0$ when
   $\beta > 0$.

## Main declarations

* `probAShiftedOp`, `probAShiftedOp_def`, `probAShiftedOp_apply`, `mem_probAShiftedOp_iff`
* `probAResolventPoint`, `probAResolventPoint_def`, `probADualPoint`, `probADualPoint_def`
* `probAGauge`, `probAGauge_def`, `probAGauge_apply`, `probAGaugeEReal`, `probAGaugeEReal_def`,
  `probAGaugeEReal_zero_of_pos`, `probAGaugeEReal_eq_coe_probAGauge`, `IsProbASol`,
  `isProbASol_def`, `isProbASol_iff`, `not_isProbASol_zero`, `isProbASol_iff_of_pos`,
  `algProcTestFun`, `algProcTestFun_def`, `algProcTestFun_apply`
* `zero_mem_probAShiftedOp_iff`, `gz_mem_zeroSet_probAShiftedOp_iff`,
  `isMaximalMonotone_probAShiftedOp`, `resolvent_probAShiftedOp_eq`, `probADualPoint_sub_mem`
* `isProbASol_iff_cafe`, `algProcTestFun_eq_mul_probBTestFun`,
  `isProbASol_iff_isProbBSol_of_m_pos`, `exists_isProbBSol_iff_isProbASol`

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`, Section 5):
* Problem A:
  `probAResolventPoint`, `probADualPoint`, `probAGauge`, `probAGaugeEReal`, `IsProbASol`,
  `not_isProbASol_zero`, `isProbASol_iff_of_pos`, `algProcTestFun`.
* , : `probAShiftedOp`, `isMaximalMonotone_probAShiftedOp`,
  `zero_mem_probAShiftedOp_iff`, `gz_mem_zeroSet_probAShiftedOp_iff`,
  `resolvent_probAShiftedOp_eq`.
* , : `isProbASol_iff_cafe`.
* : `isProbASol_iff_isProbBSol_of_m_pos`, `exists_isProbBSol_iff_isProbASol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

section ProblemA

section PreHilbert

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifted linearized operator $\widehat{T}(x) = A(x) + D_{(G z)}(x) + (B + C)(G z) - w$
associated to operators $A, B, C, D$ on $H$, coupling map $G : H_0 \to H$, primal point $z \in H_0$,
and dual vector $w \in H$. -/
noncomputable def probAShiftedOp (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (z : H₀) (w : H) : H → Set H :=
  MonotoneOperator.shiftValOp
    (MonotoneOperator.opAdd A
      (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (G z))))
    (B (G z) + C (G z) - w)

/-- Definitional unfolding of `probAShiftedOp`. -/
theorem probAShiftedOp_def (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (z : H₀) (w : H) :
    probAShiftedOp A B C D G z w =
      MonotoneOperator.shiftValOp
        (MonotoneOperator.opAdd A
          (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (G z))))
        (B (G z) + C (G z) - w) :=
  rfl

/-- Pointwise evaluation of `probAShiftedOp`. -/
theorem probAShiftedOp_apply (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (z : H₀) (w x : H) :
    probAShiftedOp A B C D G z w x =
      MonotoneOperator.shiftValOp
        (MonotoneOperator.opAdd A
          (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (G z))))
        (B (G z) + C (G z) - w) x :=
  rfl

/-- Membership characterization $u \in \widehat{T}(x) \iff u + w - (B(G z) + C(G z) +
D_{(G z)}(x)) \in A(x)$. -/
@[simp, grind =]
theorem mem_probAShiftedOp_iff {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {z : H₀} {w x u : H} :
    u ∈ probAShiftedOp A B C D G z w x ↔
      u + w - (B (G z) + C (G z) +
        MonotoneOperator.linearization D (fderiv ℝ D) (G z) x) ∈ A x := by
  rw [probAShiftedOp_apply, MonotoneOperator.mem_shiftValOp_iff_sub,
    MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hb
    subst hb
    have hu : u = a + MonotoneOperator.linearization D (fderiv ℝ D) (G z) x +
        (B (G z) + C (G z) - w) := eq_add_of_sub_eq hab.symm
    have heq : u + w - (B (G z) + C (G z) +
        MonotoneOperator.linearization D (fderiv ℝ D) (G z) x) = a := by
      rw [hu]
      abel
    rwa [heq]
  · intro ha
    refine ⟨_, ha, _, rfl, ?_⟩
    abel

/-- Candidate primal resolvent point
$x = J_{\rho(A + D_{(G z)})}(G z + \rho w - \rho(B + C)(G z))$. -/
noncomputable def probAResolventPoint (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (z : H₀) (w : H) (ρ : ℝ) : H :=
  MonotoneOperator.resolvent
    (MonotoneOperator.opAdd A
      (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (G z))))
    ρ (G z + ρ • w - ρ • (B (G z) + C (G z)))

/-- Definitional unfolding of `probAResolventPoint`. -/
theorem probAResolventPoint_def (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (z : H₀) (w : H) (ρ : ℝ) :
    probAResolventPoint A B C D G z w ρ =
      MonotoneOperator.resolvent
        (MonotoneOperator.opAdd A
          (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (G z))))
        ρ (G z + ρ • w - ρ • (B (G z) + C (G z))) :=
  rfl

/-- Candidate dual shadow vector
$y = \rho^{-1}(G z - x) + w + (B(x) - B(G z)) + (D(x) - D_{(G z)}(x))$. -/
noncomputable def probADualPoint (B D : H → H) (G : H₀ →L[ℝ] H)
    (z : H₀) (w : H) (ρ : ℝ) (x : H) : H :=
  ρ⁻¹ • (G z - x) + w + (B x - B (G z)) +
    (D x - MonotoneOperator.linearization D (fderiv ℝ D) (G z) x)

/-- Definitional unfolding of `probADualPoint`. -/
theorem probADualPoint_def (B D : H → H) (G : H₀ →L[ℝ] H)
    (z : H₀) (w : H) (ρ : ℝ) (x : H) :
    probADualPoint B D G z w ρ x =
      ρ⁻¹ • (G z - x) + w + (B x - B (G z)) +
        (D x - MonotoneOperator.linearization D (fderiv ℝ D) (G z) x) :=
  rfl

/-- Scalar proximal-Newton line-search expression
$4 \ell^2 \rho^2 + (\beta^{-1} + \hat{\delta}) \rho + (m \rho \|x - G z\|)^2$. -/
noncomputable def probAGauge (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (G : H₀ →L[ℝ] H) (z : H₀) (ρ : ℝ) (x : H) : ℝ :=
  4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + (invBeta β + δHat) * ρ + ((m : ℝ) * ρ * ‖x - G z‖) ^ 2

/-- Definitional unfolding of `probAGauge`. -/
theorem probAGauge_def (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (G : H₀ →L[ℝ] H) (z : H₀) (ρ : ℝ) (x : H) :
    probAGauge ℓ β m δHat G z ρ x =
      4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + (invBeta β + δHat) * ρ + ((m : ℝ) * ρ * ‖x - G z‖) ^ 2 :=
  rfl

@[simp]
theorem probAGauge_apply (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (G : H₀ →L[ℝ] H) (z : H₀) (ρ : ℝ) (x : H) :
    probAGauge ℓ β m δHat G z ρ x =
      4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + (invBeta β + δHat) * ρ + ((m : ℝ) * ρ * ‖x - G z‖) ^ 2 :=
  rfl

/-- Extended-real proximal-Newton line-search expression
$4 \ell^2 \rho^2 + (\beta^{-1} + \hat{\delta}) \rho + (m \rho \|x - G z\|)^2 \in [-\infty, \infty]$,
evaluating $\beta^{-1} \rho = \infty$ when $\beta = 0$ and $\rho > 0$ in accordance with
$1 / 0 = \infty$ and $r \cdot \infty = \infty$ ($r > 0$). -/
noncomputable def probAGaugeEReal (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (G : H₀ →L[ℝ] H) (z : H₀) (ρ : ℝ) (x : H) : EReal :=
  ((4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + δHat * ρ + ((m : ℝ) * ρ * ‖x - G z‖) ^ 2 : ℝ) : EReal) +
    ((β⁻¹ : ℝ≥0∞) : EReal) * (ρ : EReal)

/-- Definitional unfolding of `probAGaugeEReal`. -/
theorem probAGaugeEReal_def (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (G : H₀ →L[ℝ] H) (z : H₀) (ρ : ℝ) (x : H) :
    probAGaugeEReal ℓ β m δHat G z ρ x =
      ((4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + δHat * ρ + ((m : ℝ) * ρ * ‖x - G z‖) ^ 2 : ℝ) : EReal) +
        ((β⁻¹ : ℝ≥0∞) : EReal) * (ρ : EReal) :=
  rfl

/-- At $\beta = 0$ and $\rho > 0$, the extended-real line-search gauge evaluates to $\infty$. -/
theorem probAGaugeEReal_zero_of_pos (ℓ : ℝ≥0) (m : ℝ≥0) (δHat : ℝ)
    (G : H₀ →L[ℝ] H) (z : H₀) {ρ : ℝ} (hρ : 0 < ρ) (x : H) :
    probAGaugeEReal ℓ 0 m δHat G z ρ x = ⊤ := by
  rw [probAGaugeEReal_def, ENNReal.inv_zero, EReal.coe_ennreal_top,
    EReal.top_mul_coe_of_pos hρ, EReal.coe_add_top]

/-- For $\beta > 0$, `probAGaugeEReal` coincides with the real coercion of `probAGauge`. -/
theorem probAGaugeEReal_eq_coe_probAGauge (ℓ : ℝ≥0) {β : ℝ≥0∞} (hβ : 0 < β)
    (m : ℝ≥0) (δHat : ℝ) (G : H₀ →L[ℝ] H) (z : H₀) (ρ : ℝ) (x : H) :
    probAGaugeEReal ℓ β m δHat G z ρ x =
      ((probAGauge ℓ β m δHat G z ρ x : ℝ) : EReal) := by
  have hne : β⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hβ.ne'
  rw [probAGaugeEReal_def, ← EReal.coe_ennreal_toReal hne, ← invBeta_def,
    ← EReal.coe_mul, ← EReal.coe_add, probAGauge_apply]
  congr 1
  ring

/-- Solution predicate for the coupled proximal-Newton step-size subproblem: $\rho > 0$,
$x = J_{\rho(A + D_{(G z)})}(G z + \rho w - \rho(B + C)(G z))$, and `probAGaugeEReal` lies in
$[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]$. -/
def IsProbASol (A : H → Set H) (B C D : H → H) (G : H₀ →L[ℝ] H)
    (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat θLow θHigh : ℝ)
    (z : H₀) (w : H) (ρ : ℝ) (x : H) : Prop :=
  0 < ρ ∧ x = probAResolventPoint A B C D G z w ρ ∧
    ((θLow : ℝ) : EReal) ≤ probAGaugeEReal ℓ β m δHat G z ρ x ∧
    probAGaugeEReal ℓ β m δHat G z ρ x ≤ ((θHigh : ℝ) : EReal)

/-- Definitional unfolding of `IsProbASol`. -/
theorem isProbASol_def (A : H → Set H) (B C D : H → H) (G : H₀ →L[ℝ] H)
    (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat θLow θHigh : ℝ)
    (z : H₀) (w : H) (ρ : ℝ) (x : H) :
    IsProbASol A B C D G ℓ β m δHat θLow θHigh z w ρ x ↔
      0 < ρ ∧ x = probAResolventPoint A B C D G z w ρ ∧
        ((θLow : ℝ) : EReal) ≤ probAGaugeEReal ℓ β m δHat G z ρ x ∧
        probAGaugeEReal ℓ β m δHat G z ρ x ≤ ((θHigh : ℝ) : EReal) :=
  Iff.rfl

@[simp, grind =]
theorem isProbASol_iff {A : H → Set H} {B C D : H → H} {G : H₀ →L[ℝ] H}
    {ℓ : ℝ≥0} {β : ℝ≥0∞} {m : ℝ≥0} {δHat θLow θHigh : ℝ}
    {z : H₀} {w : H} {ρ : ℝ} {x : H} :
    IsProbASol A B C D G ℓ β m δHat θLow θHigh z w ρ x ↔
      0 < ρ ∧ x = probAResolventPoint A B C D G z w ρ ∧
        ((θLow : ℝ) : EReal) ≤ probAGaugeEReal ℓ β m δHat G z ρ x ∧
        probAGaugeEReal ℓ β m δHat G z ρ x ≤ ((θHigh : ℝ) : EReal) :=
  Iff.rfl

/-- At $\beta = 0$, Problem A has no solution for any finite upper threshold
$\theta_{\mathrm{high}}$. -/
theorem not_isProbASol_zero (A : H → Set H) (B C D : H → H) (G : H₀ →L[ℝ] H)
    (ℓ : ℝ≥0) (m : ℝ≥0) (δHat θLow θHigh : ℝ) (z : H₀) (w : H) (ρ : ℝ) (x : H) :
    ¬ IsProbASol A B C D G ℓ 0 m δHat θLow θHigh z w ρ x := by
  rintro ⟨hρ, _, _, hHigh⟩
  rw [probAGaugeEReal_zero_of_pos ℓ m δHat G z hρ x, top_le_iff] at hHigh
  exact EReal.coe_ne_top θHigh hHigh

/-- For $\beta > 0$, `IsProbASol` is equivalent to the finite real gauge inequalities on
`probAGauge`. -/
theorem isProbASol_iff_of_pos {A : H → Set H} {B C D : H → H} {G : H₀ →L[ℝ] H}
    {ℓ : ℝ≥0} {β : ℝ≥0∞} {m : ℝ≥0} {δHat θLow θHigh : ℝ}
    {z : H₀} {w : H} {ρ : ℝ} {x : H} (hβ : 0 < β) :
    IsProbASol A B C D G ℓ β m δHat θLow θHigh z w ρ x ↔
      0 < ρ ∧ x = probAResolventPoint A B C D G z w ρ ∧
        θLow ≤ probAGauge ℓ β m δHat G z ρ x ∧
        probAGauge ℓ β m δHat G z ρ x ≤ θHigh := by
  rw [isProbASol_iff, probAGaugeEReal_eq_coe_probAGauge ℓ hβ, EReal.coe_le_coe_iff,
    EReal.coe_le_coe_iff]

/-- At the basepoint $G z$, $0 \in \widehat{T}(G z)$ holds if and only if
$w \in (A + B + C + D)(G z)$. -/
theorem zero_mem_probAShiftedOp_iff {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {z : H₀} {w : H} :
    (0 : H) ∈ probAShiftedOp A B C D G z w (G z) ↔
      w ∈ MonotoneOperator.opAdd A
        (MonotoneOperator.ofFun fun u ↦ B u + C u + D u) (G z) := by
  rw [mem_probAShiftedOp_iff, zero_add, MonotoneOperator.linearization_self,
    MonotoneOperator.mem_opAdd_iff]
  constructor
  · intro ha
    exact ⟨_, ha, _, rfl, sub_add_cancel _ _⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hb
    subst hb
    simpa using ha

/-- Basepoint zero-set reformulation: $G z \in \mathrm{zer}(\widehat{T})$ holds if and only if
$w \in (A + B + C + D)(G z)$. -/
theorem gz_mem_zeroSet_probAShiftedOp_iff {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {z : H₀} {w : H} :
    G z ∈ MonotoneOperator.zeroSet (probAShiftedOp A B C D G z w) ↔
      w ∈ MonotoneOperator.opAdd A
        (MonotoneOperator.ofFun fun u ↦ B u + C u + D u) (G z) := by
  rw [MonotoneOperator.mem_zeroSet_iff, zero_mem_probAShiftedOp_iff]

/-- Step-size test function evaluating `probAGauge` along `probAResolventPoint`. -/
noncomputable def algProcTestFun (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (z : H₀) (w : H) (ρ : ℝ) : ℝ :=
  probAGauge ℓ β m δHat G z ρ (probAResolventPoint A B C D G z w ρ)

/-- Definitional unfolding of `algProcTestFun`. -/
theorem algProcTestFun_def (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (z : H₀) (w : H) (ρ : ℝ) :
    algProcTestFun A B C D G ℓ β m δHat z w ρ =
      probAGauge ℓ β m δHat G z ρ (probAResolventPoint A B C D G z w ρ) :=
  rfl

@[simp]
theorem algProcTestFun_apply (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat : ℝ)
    (z : H₀) (w : H) (ρ : ℝ) :
    algProcTestFun A B C D G ℓ β m δHat z w ρ =
      probAGauge ℓ β m δHat G z ρ (probAResolventPoint A B C D G z w ρ) :=
  rfl

end PreHilbert

section Hilbert

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $A$ is maximally monotone on a real Hilbert space and $D$ is $C^1$ and monotone, then the
shifted linearized operator $\widehat{T}$ is maximally monotone. -/
theorem isMaximalMonotone_probAShiftedOp {A : H → Set H} {D : H → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (B C : H → H) (G : H₀ →L[ℝ] H) (z : H₀) (w : H) :
    MonotoneOperator.IsMaximalMonotone (probAShiftedOp A B C D G z w) := by
  rw [probAShiftedOp_def]
  exact (isMaximalMonotone_opAdd_linearization hA hD_diff hD_mono (G z)).shiftValOp _

/-- For $\rho > 0$, the resolvent $J_{\rho \widehat{T}}(G z)$ of the shifted linearized operator
coincides with `probAResolventPoint`. -/
theorem resolvent_probAShiftedOp_eq {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {z : H₀} {w : H} {ρ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hρ : 0 < ρ) :
    MonotoneOperator.resolvent (probAShiftedOp A B C D G z w) ρ (G z) =
      probAResolventPoint A B C D G z w ρ := by
  rw [probAShiftedOp_def, probAResolventPoint_def,
    (isMaximalMonotone_opAdd_linearization hA hD_diff hD_mono (G z)).resolvent_shiftValOp
      (B (G z) + C (G z) - w) hρ (G z)]
  congr 1
  rw [smul_sub]
  abel

/-- For $\rho > 0$ and $x = \mathrm{probAResolventPoint}$, the dual shadow vector
$y = \mathrm{probADualPoint}$ satisfies $y - (B(x) + C(G z) + D(x)) \in A(x)$. -/
theorem probADualPoint_sub_mem {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {z : H₀} {w : H} {ρ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hρ : 0 < ρ) :
    let x := probAResolventPoint A B C D G z w ρ
    probADualPoint B D G z w ρ x - (B x + C (G z) + D x) ∈ A x := by
  intro x
  have hmax := isMaximalMonotone_opAdd_linearization hA hD_diff hD_mono (G z)
  have hmem := hmax.sub_resolvent_mem hρ (G z + ρ • w - ρ • (B (G z) + C (G z)))
  change ρ⁻¹ • (G z + ρ • w - ρ • (B (G z) + C (G z)) - x) ∈
    MonotoneOperator.opAdd A
      (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (G z))) x at hmem
  rw [MonotoneOperator.mem_opAdd_iff] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  rw [MonotoneOperator.mem_ofFun_iff] at hb
  subst hb
  have hsmul : ρ⁻¹ • (G z + ρ • w - ρ • (B (G z) + C (G z)) - x) =
      ρ⁻¹ • (G z - x) + w - (B (G z) + C (G z)) := by
    have harg : G z + ρ • w - ρ • (B (G z) + C (G z)) - x =
        (G z - x) + ρ • (w - (B (G z) + C (G z))) := by
      rw [smul_sub]
      abel
    rw [harg, smul_add, inv_smul_smul₀ hρ.ne']
    abel
  rw [hsmul] at hab
  have ha_eq : a = ρ⁻¹ • (G z - x) + w - (B (G z) + C (G z)) -
      MonotoneOperator.linearization D (fderiv ℝ D) (G z) x := eq_sub_of_add_eq hab
  have heq : probADualPoint B D G z w ρ x - (B x + C (G z) + D x) = a := by
    rw [probADualPoint_def, ha_eq]
    abel
  rwa [heq]

/-- Reformulation of `IsProbASol` for $\beta > 0$ solely in terms of the shifted resolvent
$J_{\rho \widehat{T}}(G z)$. -/
theorem isProbASol_iff_cafe {A : H → Set H} {B C D : H → H} {G : H₀ →L[ℝ] H}
    {ℓ : ℝ≥0} {β : ℝ≥0∞} {m : ℝ≥0} {δHat θLow θHigh : ℝ}
    {z : H₀} {w : H} {ρ : ℝ} {x : H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hβ : 0 < β) :
    IsProbASol A B C D G ℓ β m δHat θLow θHigh z w ρ x ↔
      0 < ρ ∧
        x = MonotoneOperator.resolvent (probAShiftedOp A B C D G z w) ρ (G z) ∧
        θLow ≤ 4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + (invBeta β + δHat) * ρ +
          ((m : ℝ) * ρ * ‖MonotoneOperator.resolvent (probAShiftedOp A B C D G z w) ρ (G z) -
            G z‖) ^ 2 ∧
        4 * (ℓ : ℝ) ^ 2 * ρ ^ 2 + (invBeta β + δHat) * ρ +
          ((m : ℝ) * ρ * ‖MonotoneOperator.resolvent (probAShiftedOp A B C D G z w) ρ (G z) -
            G z‖) ^ 2 ≤ θHigh := by
  rw [isProbASol_iff_of_pos hβ, probAGauge_apply]
  constructor
  · rintro ⟨hρ, rfl, hLow, hHigh⟩
    have hres : probAResolventPoint A B C D G z w ρ =
        MonotoneOperator.resolvent (probAShiftedOp A B C D G z w) ρ (G z) :=
      (resolvent_probAShiftedOp_eq hA hD_diff hD_mono hρ).symm
    exact ⟨hρ, hres, hres ▸ hLow, hres ▸ hHigh⟩
  · rintro ⟨hρ, rfl, hLow, hHigh⟩
    exact ⟨hρ, resolvent_probAShiftedOp_eq hA hD_diff hD_mono hρ, hLow, hHigh⟩

/-- Rescaling identity relating `probAGaugeEReal` and `algProcTestFun` to
$m^2 \psi_{\widehat{T}}(\rho, G z)$ when $\beta > 0$, $m > 0$, and $\rho > 0$. -/
theorem algProcTestFun_eq_mul_probBTestFun {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {ℓ : ℝ≥0} {β : ℝ≥0∞} {m : ℝ≥0} {δHat : ℝ}
    {z : H₀} {w : H} {ρ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hβ : 0 < β) (hm : 0 < m) (hρ : 0 < ρ) :
    probAGaugeEReal ℓ β m δHat G z ρ (probAResolventPoint A B C D G z w ρ) =
        ((algProcTestFun A B C D G ℓ β m δHat z w ρ : ℝ) : EReal) ∧
      algProcTestFun A B C D G ℓ β m δHat z w ρ =
        (m : ℝ) ^ 2 *
          probBTestFun (probAShiftedOp A B C D G z w)
            (4 * (ℓ : ℝ) ^ 2 / (m : ℝ) ^ 2)
            ((invBeta β + δHat) / (m : ℝ) ^ 2)
            ρ (G z) := by
  refine ⟨probAGaugeEReal_eq_coe_probAGauge ℓ hβ m δHat G z ρ _, ?_⟩
  have hm_ne : (m : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hm).ne'
  rw [algProcTestFun_apply, probAGauge_apply,
    ← resolvent_probAShiftedOp_eq hA hD_diff hD_mono hρ,
    probBTestFun_apply, resDisplacement_apply]
  field_simp [hm_ne]

/-- Exact reduction of `IsProbASol` with $\beta > 0$ and $m > 0$ to `IsProbBSol` for the shifted
linearized operator $\widehat{T}$ at $G z$ with rescaled parameters $a = 4 \ell^2 / m^2$,
$b = (\beta^{-1} + \hat{\delta}) / m^2$, $\theta_- = \theta_{\mathrm{low}} / m^2$, and
$\theta_+ = \theta_{\mathrm{high}} / m^2$. -/
theorem isProbASol_iff_isProbBSol_of_m_pos {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {ℓ : ℝ≥0} {β : ℝ≥0∞} {m : ℝ≥0} {δHat θLow θHigh : ℝ}
    {z : H₀} {w : H} {ρ : ℝ} {x : H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hβ : 0 < β) (hm : 0 < m) :
    IsProbASol A B C D G ℓ β m δHat θLow θHigh z w ρ x ↔
      x = MonotoneOperator.resolvent (probAShiftedOp A B C D G z w) ρ (G z) ∧
        IsProbBSol (probAShiftedOp A B C D G z w)
          (4 * (ℓ : ℝ) ^ 2 / (m : ℝ) ^ 2)
          ((invBeta β + δHat) / (m : ℝ) ^ 2)
          (θLow / (m : ℝ) ^ 2)
          (θHigh / (m : ℝ) ^ 2)
          (G z) ρ := by
  have hm_sq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hm)
  rw [isProbASol_iff_cafe hA hD_diff hD_mono hβ, isProbBSol_iff]
  constructor
  · rintro ⟨hρ, hx, hLow, hHigh⟩
    have eq_g := (algProcTestFun_eq_mul_probBTestFun hA hD_diff hD_mono hβ hm hρ
      (B := B) (C := C) (G := G) (ℓ := ℓ) (δHat := δHat) (z := z) (w := w)).2
    rw [algProcTestFun_apply, probAGauge_apply,
      ← resolvent_probAShiftedOp_eq hA hD_diff hD_mono hρ] at eq_g
    rw [eq_g] at hLow hHigh
    refine ⟨hx, hρ, ?_, ?_⟩
    · rw [div_le_iff₀ hm_sq]
      linarith
    · rw [le_div_iff₀ hm_sq]
      linarith
  · rintro ⟨hx, hρ, hLow, hHigh⟩
    have eq_g := (algProcTestFun_eq_mul_probBTestFun hA hD_diff hD_mono hβ hm hρ
      (B := B) (C := C) (G := G) (ℓ := ℓ) (δHat := δHat) (z := z) (w := w)).2
    rw [algProcTestFun_apply, probAGauge_apply,
      ← resolvent_probAShiftedOp_eq hA hD_diff hD_mono hρ] at eq_g
    rw [div_le_iff₀ hm_sq] at hLow
    rw [le_div_iff₀ hm_sq] at hHigh
    refine ⟨hρ, hx, ?_, ?_⟩ <;> linarith

/-- Reduction showing Problem A with $\beta > 0$ is an instance of Problem B for every $m \ge 0$
(including $m = 0$): given Problem A data with $\beta > 0$, $\hat{\delta} \ge 0$, and
$0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$, there exist a maximally monotone operator
$T' : H \to \mathcal{P}(H)$, scalars $a', b' \ge 0$, $0 < \theta_- < \theta_+$, and $z' \in H$
such that $(\rho, x)$ solves Problem A if and only if $x = \mathrm{probAResolventPoint}\;\rho$ and
$\rho$ solves Problem B for $(T', a', b', \theta_-, \theta_+, z')$. -/
theorem exists_isProbBSol_iff_isProbASol {A : H → Set H} {D : H → H}
    {β : ℝ≥0∞} {δHat θLow θHigh : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (B C : H → H) (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (m : ℝ≥0)
    (z : H₀) (w : H)
    (hβ : 0 < β) (hδ : 0 ≤ δHat) (hθLow : 0 < θLow) (hθ : θLow < θHigh) :
    ∃ (T' : H → Set H) (a' b' θLow' θHigh' : ℝ) (z' : H),
      MonotoneOperator.IsMaximalMonotone T' ∧
        0 ≤ a' ∧ 0 ≤ b' ∧ 0 < θLow' ∧ θLow' < θHigh' ∧
        ∀ ρ : ℝ, ∀ x : H,
          IsProbASol A B C D G ℓ β m δHat θLow θHigh z w ρ x ↔
            x = probAResolventPoint A B C D G z w ρ ∧
              IsProbBSol T' a' b' θLow' θHigh' z' ρ := by
  rcases eq_zero_or_pos m with rfl | hm
  · let T0 : H → Set H := MonotoneOperator.ofFun (0 : H →L[ℝ] H)
    have hT0 : MonotoneOperator.IsMaximalMonotone T0 :=
      MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap (S := (0 : H →L[ℝ] H))
        fun _ ↦ by simp
    refine ⟨T0, 4 * (ℓ : ℝ) ^ 2, invBeta β + δHat, θLow, θHigh, 0, hT0,
      by positivity, add_nonneg (invBeta_nonneg β) hδ, hθLow, hθ, fun ρ x ↦ ?_⟩
    rw [isProbASol_iff_of_pos hβ, isProbBSol_iff]
    constructor
    · rintro ⟨hρ, rfl, hLow, hHigh⟩
      have hres0 : MonotoneOperator.resolvent T0 ρ 0 = 0 :=
        ((hT0.eq_resolvent_iff hρ).mpr ⟨0, rfl, by simp⟩).symm
      refine ⟨rfl, hρ, ?_, ?_⟩
      · simpa [probBTestFun_apply, resDisplacement_apply, hres0] using hLow
      · simpa [probBTestFun_apply, resDisplacement_apply, hres0] using hHigh
    · rintro ⟨rfl, hρ, hLow, hHigh⟩
      have hres0 : MonotoneOperator.resolvent T0 ρ 0 = 0 :=
        ((hT0.eq_resolvent_iff hρ).mpr ⟨0, rfl, by simp⟩).symm
      refine ⟨hρ, rfl, ?_, ?_⟩
      · simpa [probBTestFun_apply, resDisplacement_apply, hres0] using hLow
      · simpa [probBTestFun_apply, resDisplacement_apply, hres0] using hHigh
  · have hm_sq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hm)
    refine ⟨probAShiftedOp A B C D G z w,
      4 * (ℓ : ℝ) ^ 2 / (m : ℝ) ^ 2,
      (invBeta β + δHat) / (m : ℝ) ^ 2,
      θLow / (m : ℝ) ^ 2,
      θHigh / (m : ℝ) ^ 2,
      G z,
      isMaximalMonotone_probAShiftedOp hA hD_diff hD_mono B C G z w,
      by positivity,
      div_nonneg (add_nonneg (invBeta_nonneg β) hδ) hm_sq.le,
      div_pos hθLow hm_sq,
      div_lt_div_of_pos_right hθ hm_sq,
      fun ρ x ↦ ?_⟩
    rw [isProbASol_iff_isProbBSol_of_m_pos hA hD_diff hD_mono hβ hm]
    constructor
    · rintro ⟨hx, hB⟩
      exact ⟨hx.trans (resolvent_probAShiftedOp_eq hA hD_diff hD_mono hB.1), hB⟩
    · rintro ⟨hx, hB⟩
      exact ⟨hx.trans (resolvent_probAShiftedOp_eq hA hD_diff hD_mono hB.1).symm, hB⟩

end Hilbert

end ProblemA

end Papers.arxiv_2208_10680
