module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, "The
   Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101v3, https://arxiv.org/abs/2204.06101v3, DOI:
   https://doi.org/10.1007/s00454-023-00487-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Deltoid Line Arrangement Construction

Formalization of Section 4, Lemma 3, and
Theorem 10 from Adrian Dumitrescu, *The Dirac–Goodman–Pollack Conjecture* (`arXiv:2204.06101v3`):

- For each parameter $\theta \in \mathbb{R}$, `deltoidLine θ` is the line joining
  $e^{i\theta} = (\cos \theta, \sin \theta)$ and
  $e^{i(\pi - 2\theta)} = (\cos(\pi - 2\theta), \sin(\pi - 2\theta))$ on the unit circle (or the
  tangent line to the unit circle at $e^{i\theta}$ when these two points coincide), defined by
  $x \sin(\theta/2) + y \cos(\theta/2) = \sin(3\theta/2)$.
- `deltoidLine_concurrent_iff`: for pairwise distinct $\alpha, \beta, \gamma \in [0, 2\pi)$, the
  three lines `deltoidLine α`, `deltoidLine β`, `deltoidLine γ` are concurrent if and only if
  $\alpha + \beta + \gamma = 2\pi k$ for some $k \in \mathbb{Z}$.
- `deltoidArrangement_theorem`: for every even $n \ge 4$, the $n$-line arrangement
  `deltoidArrangement n` determined by $\theta_i = 2\pi i / n$ ($0 \le i < n$) is a finite
  incidence line arrangement in $\mathbb{R}^2$ (`LineArrangement.IsLineArrangement`) whose
  vertices all have multiplicity at most $3$, every line is incident to at most $n / 2 + 1$
  vertices, the number of double points is $n - 3 + \delta(n)$ ($\delta(n) = 0$ if $3 \mid n$,
  else $2$), and the number of triple points is $1 + \lfloor n(n - 3) / 6 \rfloor$.
- `deltoidArrangement_four_triple_count_ne_ceil`: explicit $n = 4$ witness verifying that the
  triple-point count is $1 + \lfloor n(n - 3) / 6 \rfloor = 1$ rather than
  $1 + \lceil n(n - 3) / 6 \rceil = 2$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_06101

/-! ### Unit circle parametrization and deltoid tangent/chord lines -/

/-- The point $(\cos \theta, \sin \theta)$ on the unit circle in $\mathbb{R}^2$. -/
@[expose] noncomputable def unitCirclePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- The linear functional $(x, y) \mapsto x \sin(\theta / 2) + y \cos(\theta / 2)$ defining the
direction of the deltoid line at angle $\theta$. -/
@[expose] noncomputable def deltoidLinearForm (θ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := p 0 * Real.sin (θ / 2) + p 1 * Real.cos (θ / 2)
  map_add' p q := by simp; ring
  map_smul' r p := by simp; ring

/-- The deltoid line $\ell(\theta)$ in $\mathbb{R}^2$, defined as the locus of points
$(x, y)$ satisfying $x \sin(\theta / 2) + y \cos(\theta / 2) = \sin(3\theta / 2)$. -/
@[expose] noncomputable def deltoidLine (θ : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (unitCirclePoint θ) (LinearMap.ker (deltoidLinearForm θ))

private lemma deltoidLinearForm_unitCirclePoint (θ : ℝ) :
    deltoidLinearForm θ (unitCirclePoint θ) = Real.sin (3 * θ / 2) := by
  simp only [deltoidLinearForm, LinearMap.coe_mk, AddHom.coe_mk, unitCirclePoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h : Real.cos θ * Real.sin (θ / 2) + Real.sin θ * Real.cos (θ / 2) =
      Real.sin (θ / 2 + θ) := by
    rw [Real.sin_add]; ring
  rw [h]
  congr 1
  ring

/-- Membership characterization for `deltoidLine θ`. -/
@[simp]
theorem mem_deltoidLine_iff {θ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ deltoidLine θ ↔ p 0 * Real.sin (θ / 2) + p 1 * Real.cos (θ / 2) = Real.sin (3 * θ / 2) := by
  rw [deltoidLine, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub,
    deltoidLinearForm_unitCirclePoint, sub_eq_zero]
  rfl

/-- The point $e^{i\theta}$ lies on `deltoidLine θ`. -/
theorem unitCirclePoint_mem_deltoidLine (θ : ℝ) : unitCirclePoint θ ∈ deltoidLine θ := by
  rw [mem_deltoidLine_iff]
  simpa [deltoidLinearForm] using deltoidLinearForm_unitCirclePoint θ

/-- The point $e^{i(\pi - 2\theta)}$ lies on `deltoidLine θ`. -/
theorem unitCirclePoint_pi_sub_two_mul_mem_deltoidLine (θ : ℝ) :
    unitCirclePoint (Real.pi - 2 * θ) ∈ deltoidLine θ := by
  rw [mem_deltoidLine_iff]
  simp only [unitCirclePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : Real.cos (Real.pi - 2 * θ) * Real.sin (θ / 2) +
      Real.sin (Real.pi - 2 * θ) * Real.cos (θ / 2) =
      Real.sin (Real.pi - 3 * θ / 2) := by
    have hadd : Real.sin (θ / 2 + (Real.pi - 2 * θ)) =
        Real.sin (θ / 2) * Real.cos (Real.pi - 2 * θ) +
          Real.cos (θ / 2) * Real.sin (Real.pi - 2 * θ) :=
      Real.sin_add _ _
    have harg : θ / 2 + (Real.pi - 2 * θ) = Real.pi - 3 * θ / 2 := by ring
    rw [harg] at hadd
    linarith
  rw [h1, Real.sin_pi_sub]

/-- When $e^{i\theta} \neq e^{i(\pi - 2\theta)}$, `deltoidLine θ` is the secant line spanned by
those two unit-circle points. -/
theorem deltoidLine_eq_affineSpan {θ : ℝ}
    (hne : unitCirclePoint θ ≠ unitCirclePoint (Real.pi - 2 * θ)) :
    deltoidLine θ = affineSpan ℝ {unitCirclePoint θ, unitCirclePoint (Real.pi - 2 * θ)} := by
  apply le_antisymm
  · intro p hp
    let p₁ := unitCirclePoint θ
    let p₂ := unitCirclePoint (Real.pi - 2 * θ)
    let u := p₂ - p₁
    let v := p - p₁
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne.symm
    have hp₁ := mem_deltoidLine_iff.mp (unitCirclePoint_mem_deltoidLine θ)
    have hp₂ := mem_deltoidLine_iff.mp (unitCirclePoint_pi_sub_two_mul_mem_deltoidLine θ)
    have hp₀ := mem_deltoidLine_iff.mp hp
    set s := Real.sin (θ / 2)
    set c := Real.cos (θ / 2)
    have hu_orth : u 0 * s + u 1 * c = 0 := by
      change (p₂ - p₁) 0 * s + (p₂ - p₁) 1 * c = 0
      simp only [PiLp.sub_apply]
      linarith
    have hv_orth : v 0 * s + v 1 * c = 0 := by
      change (p - p₁) 0 * s + (p - p₁) 1 * c = 0
      simp only [PiLp.sub_apply]
      linarith
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hu_sq_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
      have hcoord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hu_ne
        ext i
        fin_cases i
        · exact hboth.1
        · exact hboth.2
      rcases hcoord with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0)]
    let t : ℝ := (v 0 * u 0 + v 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)
    have hv_eq : v = t • u := by
      have hcross : v 0 * u 1 - v 1 * u 0 = 0 := by
        have h1 : (v 0 * u 1 - v 1 * u 0) * s =
            (v 0 * s + v 1 * c) * u 1 - (u 0 * s + u 1 * c) * v 1 := by ring
        have h2 : (v 0 * u 1 - v 1 * u 0) * c =
            (u 0 * s + u 1 * c) * v 0 - (v 0 * s + v 1 * c) * u 0 := by ring
        rw [hu_orth, hv_orth] at h1 h2
        have hsq : (v 0 * u 1 - v 1 * u 0) ^ 2 * (s ^ 2 + c ^ 2) =
            ((v 0 * u 1 - v 1 * u 0) * s) ^ 2 + ((v 0 * u 1 - v 1 * u 0) * c) ^ 2 := by ring
        rw [hsc] at hsq
        nlinarith
      have h0 : v 0 = t * u 0 := by
        dsimp [t]
        field_simp [ne_of_gt hu_sq_pos]
        linear_combination u 1 * hcross
      have h1 : v 1 = t * u 1 := by
        dsimp [t]
        field_simp [ne_of_gt hu_sq_pos]
        linear_combination -u 0 * hcross
      ext i
      fin_cases i
      · simp [h0]
      · simp [h1]
    have hp1_mem : p₁ ∈ affineSpan ℝ ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_affineSpan ℝ _ (by simp)
    have hp2_mem : p₂ ∈ affineSpan ℝ ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_affineSpan ℝ _ (by simp)
    have hp_eq : t • (p₂ -ᵥ p₁) +ᵥ p₁ = p := by
      rw [vsub_eq_sub, vadd_eq_add]
      change t • u + p₁ = p
      rw [← hv_eq]
      simp [v]
    rw [← hp_eq]
    exact (affineSpan ℝ ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))).smul_vsub_vadd_mem
      t hp2_mem hp1_mem hp1_mem
  · refine affineSpan_le.mpr ?_
    rintro p (rfl | rfl)
    · exact unitCirclePoint_mem_deltoidLine θ
    · simpa using unitCirclePoint_pi_sub_two_mul_mem_deltoidLine θ

/-- When $e^{i\theta} = e^{i(\pi - 2\theta)}$, `deltoidLine θ` coincides with the tangent line
$x \cos \theta + y \sin \theta = 1$ to the unit circle at $e^{i\theta}$. -/
theorem coe_deltoidLine_eq_tangent {θ : ℝ}
    (heq : unitCirclePoint θ = unitCirclePoint (Real.pi - 2 * θ)) :
    (deltoidLine θ : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | p 0 * Real.cos θ + p 1 * Real.sin θ = 1} := by
  have hcos_eq : Real.cos θ = Real.cos (Real.pi - 2 * θ) := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simpa [unitCirclePoint] using h0
  have hsin_eq : Real.sin θ = Real.sin (Real.pi - 2 * θ) := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    simpa [unitCirclePoint] using h1
  have hcos3 : Real.cos (3 * θ / 2) = 0 := by
    have h1 : Real.cos (3 * θ / 2) = -Real.cos (Real.pi - 3 * θ / 2) := by
      rw [Real.cos_pi_sub]; ring
    have h2 : Real.pi - 3 * θ / 2 = (Real.pi - 2 * θ) + θ / 2 := by ring
    rw [h2, Real.cos_add, ← hcos_eq, ← hsin_eq] at h1
    have h3 : Real.cos (3 * θ / 2) =
        Real.cos θ * Real.cos (θ / 2) - Real.sin θ * Real.sin (θ / 2) := by
      have harg : 3 * θ / 2 = θ + θ / 2 := by ring
      rw [harg, Real.cos_add]
    linarith
  have hsin3_sq : Real.sin (3 * θ / 2) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq (3 * θ / 2)
    rw [hcos3] at h
    linarith
  have hsin3_ne : Real.sin (3 * θ / 2) ≠ 0 := by
    intro h0
    rw [h0] at hsin3_sq
    norm_num at hsin3_sq
  have hsin_id : Real.sin (3 * θ / 2) * Real.sin (θ / 2) = Real.cos θ := by
    have hsin3 : Real.sin (3 * θ / 2) =
        Real.sin θ * Real.cos (θ / 2) + Real.cos θ * Real.sin (θ / 2) := by
      have harg : 3 * θ / 2 = θ + θ / 2 := by ring
      rw [harg, Real.sin_add]
    have hcos3' : Real.cos θ * Real.cos (θ / 2) = Real.sin θ * Real.sin (θ / 2) := by
      have harg : 3 * θ / 2 = θ + θ / 2 := by ring
      rw [harg, Real.cos_add] at hcos3
      linarith
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    calc Real.sin (3 * θ / 2) * Real.sin (θ / 2)
        = (Real.sin θ * Real.cos (θ / 2) + Real.cos θ * Real.sin (θ / 2)) * Real.sin (θ / 2) := by
          rw [hsin3]
      _ = (Real.sin θ * Real.sin (θ / 2)) * Real.cos (θ / 2) +
            Real.cos θ * Real.sin (θ / 2) ^ 2 := by ring
      _ = (Real.cos θ * Real.cos (θ / 2)) * Real.cos (θ / 2) +
            Real.cos θ * Real.sin (θ / 2) ^ 2 := by rw [← hcos3']
      _ = Real.cos θ * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
      _ = Real.cos θ := by rw [hsc]; ring
  have hcos_id : Real.sin (3 * θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have hsin3 : Real.sin (3 * θ / 2) =
        Real.sin θ * Real.cos (θ / 2) + Real.cos θ * Real.sin (θ / 2) := by
      have harg : 3 * θ / 2 = θ + θ / 2 := by ring
      rw [harg, Real.sin_add]
    have hcos3' : Real.cos θ * Real.cos (θ / 2) = Real.sin θ * Real.sin (θ / 2) := by
      have harg : 3 * θ / 2 = θ + θ / 2 := by ring
      rw [harg, Real.cos_add] at hcos3
      linarith
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    calc Real.sin (3 * θ / 2) * Real.cos (θ / 2)
        = (Real.sin θ * Real.cos (θ / 2) + Real.cos θ * Real.sin (θ / 2)) * Real.cos (θ / 2) := by
          rw [hsin3]
      _ = Real.sin θ * Real.cos (θ / 2) ^ 2 +
            (Real.cos θ * Real.cos (θ / 2)) * Real.sin (θ / 2) := by ring
      _ = Real.sin θ * Real.cos (θ / 2) ^ 2 +
            (Real.sin θ * Real.sin (θ / 2)) * Real.sin (θ / 2) := by rw [hcos3']
      _ = Real.sin θ * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
      _ = Real.sin θ := by rw [hsc]; ring
  ext p
  simp only [SetLike.mem_coe, mem_deltoidLine_iff, Set.mem_ofPred_eq]
  constructor
  · intro hp
    have hmul := congrArg (fun x ↦ Real.sin (3 * θ / 2) * x) hp
    calc p 0 * Real.cos θ + p 1 * Real.sin θ
        = p 0 * (Real.sin (3 * θ / 2) * Real.sin (θ / 2)) +
            p 1 * (Real.sin (3 * θ / 2) * Real.cos (θ / 2)) := by rw [hsin_id, hcos_id]
      _ = Real.sin (3 * θ / 2) * (p 0 * Real.sin (θ / 2) + p 1 * Real.cos (θ / 2)) := by ring
      _ = Real.sin (3 * θ / 2) ^ 2 := by linear_combination hmul
      _ = 1 := hsin3_sq
  · intro hp
    apply mul_left_cancel₀ hsin3_ne
    calc Real.sin (3 * θ / 2) * (p 0 * Real.sin (θ / 2) + p 1 * Real.cos (θ / 2))
        = p 0 * (Real.sin (3 * θ / 2) * Real.sin (θ / 2)) +
            p 1 * (Real.sin (3 * θ / 2) * Real.cos (θ / 2)) := by ring
      _ = p 0 * Real.cos θ + p 1 * Real.sin θ := by rw [hsin_id, hcos_id]
      _ = 1 := hp
      _ = Real.sin (3 * θ / 2) * Real.sin (3 * θ / 2) := by linarith

/-! ### Pairwise intersections and triple concurrency (Lemma 3) -/

/-- Explicit hypocycloid formula for the intersection point of `deltoidLine α` and
`deltoidLine β`: $(\cos \alpha + \cos \beta + \cos(\alpha + \beta),
\sin \alpha + \sin \beta - \sin(\alpha + \beta))$. -/
@[expose] noncomputable def deltoidInterPoint (α β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos α + Real.cos β + Real.cos (α + β),
     Real.sin α + Real.sin β - Real.sin (α + β)]

private lemma deltoidInterPoint_eval (α β γ : ℝ) :
    deltoidInterPoint α β 0 * Real.sin (γ / 2) +
      deltoidInterPoint α β 1 * Real.cos (γ / 2) - Real.sin (3 * γ / 2) =
    4 * Real.sin ((α - γ) / 2) * Real.sin ((β - γ) / 2) *
      Real.sin ((α + β + γ) / 2) := by
  simp only [deltoidInterPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set a := α / 2
  set b := β / 2
  set c := γ / 2
  have habc : (α + β + γ) / 2 = (a + b) + c := by dsimp [a, b, c]; ring
  have hαβ : α + β = 2 * (a + b) := by dsimp [a, b]; ring
  have h3γ : 3 * γ / 2 = 2 * c + c := by dsimp [c]; ring
  have hac : (α - γ) / 2 = a - c := by dsimp [a, c]; ring
  have hbc : (β - γ) / 2 = b - c := by dsimp [b, c]; ring
  have hα : α = 2 * a := by dsimp [a]; ring
  have hβ : β = 2 * b := by dsimp [b]; ring
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  have hcc : Real.cos c ^ 2 = 1 - Real.sin c ^ 2 := by linarith [Real.sin_sq_add_cos_sq c]
  rw [habc, hαβ, h3γ, hac, hbc, hα, hβ,
    Real.cos_two_mul' a, Real.sin_two_mul a,
    Real.cos_two_mul' b, Real.sin_two_mul b,
    Real.cos_two_mul' (a + b), Real.sin_two_mul (a + b),
    Real.sin_add (2 * c) c, Real.sin_two_mul c, Real.cos_two_mul' c,
    Real.sin_add a b, Real.cos_add a b,
    Real.sin_sub a c, Real.sin_sub b c,
    Real.sin_add (a + b) c, Real.sin_add a b, Real.cos_add a b]
  ring_nf
  rw [hca, hcb, hcc]
  linear_combination
    (Real.cos a * Real.sin a * Real.sin b ^ 2 * Real.cos c * 4 +
      Real.sin a ^ 2 * Real.cos b * Real.sin b * Real.cos c * 4) *
    (Real.sin_sq_add_cos_sq c).symm

/-- `deltoidInterPoint α β` lies on `deltoidLine α`. -/
theorem deltoidInterPoint_mem_left (α β : ℝ) : deltoidInterPoint α β ∈ deltoidLine α := by
  rw [mem_deltoidLine_iff, ← sub_eq_zero, deltoidInterPoint_eval]
  simp

/-- `deltoidInterPoint α β` lies on `deltoidLine β`. -/
theorem deltoidInterPoint_mem_right (α β : ℝ) : deltoidInterPoint α β ∈ deltoidLine β := by
  rw [mem_deltoidLine_iff, ← sub_eq_zero, deltoidInterPoint_eval]
  simp

/-- When $\sin((\alpha - \beta) / 2) \neq 0$, `deltoidLine α` and `deltoidLine β` intersect in
the unique point `deltoidInterPoint α β`. -/
theorem deltoidLine_inter_unique {α β : ℝ} (hne : Real.sin ((α - β) / 2) ≠ 0) :
    ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ deltoidLine α ∧ p ∈ deltoidLine β := by
  refine ⟨deltoidInterPoint α β,
    ⟨deltoidInterPoint_mem_left α β, deltoidInterPoint_mem_right α β⟩, ?_⟩
  rintro p ⟨hpα, hpβ⟩
  let q := deltoidInterPoint α β
  have hqα := mem_deltoidLine_iff.mp (deltoidInterPoint_mem_left α β)
  have hqβ := mem_deltoidLine_iff.mp (deltoidInterPoint_mem_right α β)
  rw [mem_deltoidLine_iff] at hpα hpβ
  have hdiffα : (p 0 - q 0) * Real.sin (α / 2) + (p 1 - q 1) * Real.cos (α / 2) = 0 := by
    linarith
  have hdiffβ : (p 0 - q 0) * Real.sin (β / 2) + (p 1 - q 1) * Real.cos (β / 2) = 0 := by
    linarith
  have hdet : Real.sin (α / 2) * Real.cos (β / 2) - Real.cos (α / 2) * Real.sin (β / 2) =
      Real.sin ((α - β) / 2) := by
    have harg : (α - β) / 2 = α / 2 - β / 2 := by ring
    rw [harg, Real.sin_sub]
  have h0 : p 0 = q 0 := by
    have hmul : (p 0 - q 0) * Real.sin ((α - β) / 2) = 0 := by
      rw [← hdet]
      linear_combination Real.cos (β / 2) * hdiffα - Real.cos (α / 2) * hdiffβ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
  have h1 : p 1 = q 1 := by
    have hmul : (p 1 - q 1) * Real.sin ((α - β) / 2) = 0 := by
      rw [← hdet]
      linear_combination Real.sin (α / 2) * hdiffβ - Real.sin (β / 2) * hdiffα
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two deltoid lines `deltoidLine α` and `deltoidLine β` are equal if and only if
$\sin((\alpha - \beta) / 2) = 0$. -/
theorem deltoidLine_eq_iff_sin_half_sub_eq_zero (α β : ℝ) :
    deltoidLine α = deltoidLine β ↔ Real.sin ((α - β) / 2) = 0 := by
  constructor
  · intro heq
    let p₀ := unitCirclePoint α
    let q : EuclideanSpace ℝ (Fin 2) := !₂[-Real.cos (α / 2), Real.sin (α / 2)]
    have hp₀α : p₀ ∈ deltoidLine α := unitCirclePoint_mem_deltoidLine α
    have hp₀β : p₀ ∈ deltoidLine β := heq ▸ hp₀α
    have hqα : p₀ + q ∈ deltoidLine α := by
      rw [mem_deltoidLine_iff]
      have hp₀_eq := mem_deltoidLine_iff.mp hp₀α
      simp only [PiLp.add_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    have hqβ : p₀ + q ∈ deltoidLine β := heq ▸ hqα
    have hp₀_eqβ := mem_deltoidLine_iff.mp hp₀β
    have hq_eqβ := mem_deltoidLine_iff.mp hqβ
    simp only [PiLp.add_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hq_eqβ
    have harg : (α - β) / 2 = α / 2 - β / 2 := by ring
    rw [harg, Real.sin_sub]
    linarith
  · intro hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hα : α = β + 2 * (k : ℝ) * Real.pi := by linarith
    ext p
    simp only [mem_deltoidLine_iff]
    have hs1 : Real.sin (α / 2) = (-1 : ℝ) ^ k * Real.sin (β / 2) := by
      have harg : α / 2 = β / 2 + (k : ℝ) * Real.pi := by linarith
      rw [harg, Real.sin_add_int_mul_pi, mul_comm]
    have hc1 : Real.cos (α / 2) = (-1 : ℝ) ^ k * Real.cos (β / 2) := by
      have harg : α / 2 = β / 2 + (k : ℝ) * Real.pi := by linarith
      rw [harg, Real.cos_add_int_mul_pi, mul_comm]
    have hs3 : Real.sin (3 * α / 2) = (-1 : ℝ) ^ k * Real.sin (3 * β / 2) := by
      have harg : 3 * α / 2 = 3 * β / 2 + ((3 * k : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith
      have hpow : (-1 : ℝ) ^ (3 * k) = (-1 : ℝ) ^ k := by
        have h3 : (3 * k : ℤ) = 2 * k + k := by ring
        rw [h3, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, one_mul]
      rw [harg, Real.sin_add_int_mul_pi, hpow, mul_comm]
    have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
    rw [hs1, hc1, hs3]
    constructor
    · intro h
      apply mul_left_cancel₀ hne
      linarith
    · intro h
      linear_combination (-1 : ℝ) ^ k * h

private lemma sin_half_sub_ne_zero_of_mem_Ico {α β : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi)) (hne : α ≠ β) :
    Real.sin ((α - β) / 2) ≠ 0 := by
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · have hneg : (α - β) / 2 < 0 := by linarith
    have hgt_pi : -Real.pi < (α - β) / 2 := by linarith [hα.1, hβ.2]
    exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt_pi)
  · exact (hne rfl).elim
  · have hpos : 0 < (α - β) / 2 := by linarith
    have hlt_pi : (α - β) / 2 < Real.pi := by linarith [hα.2, hβ.1]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi)

/-- **Lemma 3 (Rigby 1980; Füredi–Palásti 1984)**: For pairwise distinct
angles $\alpha, \beta, \gamma \in [0, 2\pi)$, the lines `deltoidLine α`, `deltoidLine β`, and
`deltoidLine γ` are concurrent if and only if $\alpha + \beta + \gamma = 2\pi k$ for some
$k \in \mathbb{Z}$. -/
theorem deltoidLine_concurrent_iff {α β γ : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi))
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hγα : γ ≠ α) :
    (∃ p : EuclideanSpace ℝ (Fin 2),
        p ∈ deltoidLine α ∧ p ∈ deltoidLine β ∧ p ∈ deltoidLine γ) ↔
      ∃ k : ℤ, α + β + γ = 2 * Real.pi * k := by
  have hsαβ : Real.sin ((α - β) / 2) ≠ 0 := sin_half_sub_ne_zero_of_mem_Ico hα hβ hαβ
  have hsαγ : Real.sin ((α - γ) / 2) ≠ 0 := sin_half_sub_ne_zero_of_mem_Ico hα hγ hγα.symm
  have hsβγ : Real.sin ((β - γ) / 2) ≠ 0 := sin_half_sub_ne_zero_of_mem_Ico hβ hγ hβγ
  obtain ⟨w, ⟨hwα, hwβ⟩, huniq⟩ := deltoidLine_inter_unique hsαβ
  have hwq : w = deltoidInterPoint α β :=
    (huniq (deltoidInterPoint α β)
      ⟨deltoidInterPoint_mem_left α β, deltoidInterPoint_mem_right α β⟩).symm
  have hconcur :
      (∃ p : EuclideanSpace ℝ (Fin 2),
          p ∈ deltoidLine α ∧ p ∈ deltoidLine β ∧ p ∈ deltoidLine γ) ↔
        deltoidInterPoint α β ∈ deltoidLine γ := by
    refine ⟨fun ⟨p, hpα, hpβ, hpγ⟩ ↦ ?_,
      fun hγ' ↦ ⟨deltoidInterPoint α β,
        deltoidInterPoint_mem_left α β, deltoidInterPoint_mem_right α β, hγ'⟩⟩
    have hpq : p = deltoidInterPoint α β := (huniq p ⟨hpα, hpβ⟩).trans hwq
    rwa [← hpq]
  rw [hconcur, mem_deltoidLine_iff, ← sub_eq_zero, deltoidInterPoint_eval]
  have hprod :
      4 * Real.sin ((α - γ) / 2) * Real.sin ((β - γ) / 2) *
          Real.sin ((α + β + γ) / 2) = 0 ↔
        Real.sin ((α + β + γ) / 2) = 0 := by
    simp [hsαγ, hsβγ]
  rw [hprod, Real.sin_eq_zero_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-! ### The regular $n$-gon deltoid arrangement (Theorem 10) -/

/-- The angle $2\pi i / n$ associated with vertex index $i \in \mathrm{Fin}\,n$. -/
@[expose] noncomputable def deltoidAngle (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i : ℝ) / n

/-- The $n$-line deltoid arrangement in $\mathbb{R}^2$, consisting of the lines `deltoidLine` at
angles $2\pi i / n$ for $i \in \mathrm{Fin}\,n$. -/
@[expose] noncomputable def deltoidArrangement (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  Set.range (fun i : Fin n ↦
    (deltoidLine (2 * Real.pi * (i : ℝ) / n) : Set (EuclideanSpace ℝ (Fin 2))))

private lemma mod_eq_zero_lt_three_mul {x d : ℕ} (hx : x < 3 * d) :
    x % d = 0 ↔ x = 0 ∨ x = d ∨ x = 2 * d := by
  constructor
  · intro h
    have hq : x = d * (x / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    match hq_val : x / d with
    | 0 => left; rw [hq, hq_val]; ring
    | 1 => right; left; rw [hq, hq_val]; ring
    | 2 => right; right; rw [hq, hq_val]; ring
    | k + 3 =>
      have : x = d * (k + 3) := by rw [hq, hq_val]
      nlinarith
  · rintro (rfl | rfl | rfl) <;> simp

private lemma deltoidAngle_mem_Ico {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    deltoidAngle n i ∈ Set.Ico 0 (2 * Real.pi) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hi_nonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi_lt : (i : ℝ) < n := Nat.cast_lt.mpr i.2
  refine ⟨div_nonneg (mul_nonneg (by positivity) hi_nonneg) (le_of_lt hn_pos), ?_⟩
  rw [deltoidAngle, div_lt_iff₀ hn_pos]
  nlinarith [Real.pi_pos]

private lemma deltoidAngle_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (deltoidAngle n) := by
  intro i j hij
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  dsimp [deltoidAngle] at hij
  rw [div_eq_div_iff hn_ne hn_ne] at hij
  have hcast : (i : ℝ) = (j : ℝ) := mul_left_cancel₀ hpi_ne (mul_right_cancel₀ hn_ne hij)
  exact Fin.ext (Nat.cast_injective hcast)

private lemma deltoidLine_deltoidAngle_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun i : Fin n ↦
      (deltoidLine (deltoidAngle n i) : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i j hij
  have hline : deltoidLine (deltoidAngle n i) = deltoidLine (deltoidAngle n j) :=
    SetLike.coe_injective hij
  by_contra hne
  have hsne : Real.sin ((deltoidAngle n i - deltoidAngle n j) / 2) ≠ 0 :=
    sin_half_sub_ne_zero_of_mem_Ico (deltoidAngle_mem_Ico hn i) (deltoidAngle_mem_Ico hn j)
      (fun h ↦ hne (deltoidAngle_injective hn h))
  exact hsne ((deltoidLine_eq_iff_sin_half_sub_eq_zero _ _).mp hline)

/-- `deltoidArrangement n` is finite for every $n$. -/
theorem deltoidArrangement_finite (n : ℕ) : (deltoidArrangement n).Finite :=
  Set.finite_range _

/-- For $n \ge 1$, `deltoidArrangement n` has cardinality $n$. -/
theorem deltoidArrangement_ncard {n : ℕ} (hn : 1 ≤ n) : (deltoidArrangement n).ncard = n := by
  change (Set.range (fun i : Fin n ↦
    (deltoidLine (deltoidAngle n i) : Set (EuclideanSpace ℝ (Fin 2))))).ncard = n
  rw [Set.ncard_range_of_injective (deltoidLine_deltoidAngle_injective hn),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For $n \ge 1$, `deltoidArrangement n` is an incidence line arrangement in $\mathbb{R}^2$. -/
theorem deltoidArrangement_isLineArrangement {n : ℕ} (hn : 1 ≤ n) :
    LineArrangement.IsLineArrangement (deltoidArrangement n) := by
  rw [LineArrangement.isLineArrangement_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  have hsne : Real.sin ((deltoidAngle n i - deltoidAngle n j) / 2) ≠ 0 :=
    sin_half_sub_ne_zero_of_mem_Ico (deltoidAngle_mem_Ico hn i) (deltoidAngle_mem_Ico hn j)
      (fun h ↦ hij (deltoidAngle_injective hn h))
  simpa [deltoidAngle] using deltoidLine_inter_unique hsne

private lemma deltoidAngle_concurrent_iff {n : ℕ} (hn : 1 ≤ n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (∃ p : EuclideanSpace ℝ (Fin 2),
        p ∈ deltoidLine (deltoidAngle n i) ∧
        p ∈ deltoidLine (deltoidAngle n j) ∧
        p ∈ deltoidLine (deltoidAngle n k)) ↔
      (i.val + j.val + k.val) % n = 0 := by
  rw [deltoidLine_concurrent_iff (deltoidAngle_mem_Ico hn i) (deltoidAngle_mem_Ico hn j)
    (deltoidAngle_mem_Ico hn k) (fun h ↦ hij (deltoidAngle_injective hn h))
    (fun h ↦ hjk (deltoidAngle_injective hn h)) (fun h ↦ hki (deltoidAngle_injective hn h))]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    dsimp [deltoidAngle] at hm
    rw [← add_div, ← add_div, ← mul_add, ← mul_add, div_eq_iff hn_ne,
      mul_assoc (2 * Real.pi)] at hm
    have hcast : (((i.val + j.val + k.val : ℕ) : ℤ) : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by
      push_cast
      exact mul_left_cancel₀ hpi_ne hm
    have hint : ((i.val + j.val + k.val : ℕ) : ℤ) = m * (n : ℤ) := Int.cast_injective hcast
    have hnonneg : (0 : ℤ) ≤ m * (n : ℤ) := by omega
    have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_left hnonneg (by positivity)
    have hnat : i.val + j.val + k.val = m.toNat * n := by
      have hcast_nat : ((i.val + j.val + k.val : ℕ) : ℤ) = ((m.toNat * n : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hm0]
        exact hint
      exact Int.ofNat.inj hcast_nat
    rw [hnat]
    exact Nat.mul_mod_left _ _
  · intro hmod
    refine ⟨((i.val + j.val + k.val) / n : ℕ), ?_⟩
    have hdvd : (n : ℤ) ∣ ((i : ℤ) + (j : ℤ) + (k : ℤ)) := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
    have hdiv_z : (i : ℤ) + (j : ℤ) + (k : ℤ) =
        (n : ℤ) * (((i : ℤ) + (j : ℤ) + (k : ℤ)) / (n : ℤ)) :=
      (Int.mul_ediv_cancel' hdvd).symm
    have hcast : (i : ℝ) + (j : ℝ) + (k : ℝ) =
        (n : ℝ) * ((((i : ℤ) + (j : ℤ) + (k : ℤ)) / (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv_z
    dsimp [deltoidAngle]
    rw [← add_div, ← add_div, ← mul_add, ← mul_add, div_eq_iff hn_ne, hcast]
    ring

/-- Every point of $\mathbb{R}^2$ lies on at most $3$ lines of `deltoidArrangement n`. -/
theorem deltoidArrangement_multiplicity_le_three {n : ℕ} (hn : 4 ≤ n)
    (p : EuclideanSpace ℝ (Fin 2)) :
    LineArrangement.multiplicity (deltoidArrangement n) p ≤ 3 := by
  let S : Set (Fin n) := {i : Fin n | p ∈ deltoidLine (deltoidAngle n i)}
  have himg : {L ∈ deltoidArrangement n | p ∈ L} =
      (fun i : Fin n ↦ (deltoidLine (deltoidAngle n i) : Set (EuclideanSpace ℝ (Fin 2)))) '' S := by
    ext L
    simp only [deltoidArrangement, deltoidAngle, Set.mem_range, Set.mem_image, S,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨i, hi⟩, hp⟩ ↦ ⟨i, ?_, hi⟩, fun ⟨i, hp, hi⟩ ↦ ⟨⟨i, hi⟩, ?_⟩⟩
    · rw [← hi] at hp; exact hp
    · rw [← hi]; exact hp
  rw [LineArrangement.multiplicity_def, himg,
    Set.ncard_image_of_injective _ (deltoidLine_deltoidAngle_injective (by omega))]
  by_contra hgt
  have h4 : 4 ≤ S.ncard := by omega
  have hSfin : S.Finite := Set.toFinite S
  rw [Set.ncard_eq_toFinset_card _ hSfin] at h4
  let T := hSfin.toFinset
  have hT4 : 4 ≤ T.card := h4
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T₁ := T.erase i₁
  have hT₁3 : 3 ≤ T₁.card := by rw [Finset.card_erase_of_mem hi₁]; omega
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
  let T₂ := T₁.erase i₂
  have hT₂2 : 2 ≤ T₂.card := by rw [Finset.card_erase_of_mem hi₂]; omega
  obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 0 < T₂.card)
  let T₃ := T₂.erase i₃
  have hT₃1 : 1 ≤ T₃.card := by rw [Finset.card_erase_of_mem hi₃]; omega
  obtain ⟨i₄, hi₄⟩ := Finset.card_pos.mp (by omega : 0 < T₃.card)
  have hne₁₂ : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
  have hne₂₃ : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃).1
  have hne₁₃ : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃).2).1
  have hne₃₄ : i₄ ≠ i₃ := (Finset.mem_erase.mp hi₄).1
  have hne₂₄ : i₄ ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₄).2).1
  have hne₁₄ : i₄ ≠ i₁ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi₄).2).2).1
  have hp₁ : p ∈ deltoidLine (deltoidAngle n i₁) := hSfin.mem_toFinset.mp hi₁
  have hp₂ : p ∈ deltoidLine (deltoidAngle n i₂) :=
    hSfin.mem_toFinset.mp (Finset.mem_of_mem_erase hi₂)
  have hp₃ : p ∈ deltoidLine (deltoidAngle n i₃) :=
    hSfin.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃))
  have hp₄ : p ∈ deltoidLine (deltoidAngle n i₄) :=
    hSfin.mem_toFinset.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₄)))
  have hm₁₂₃ : (i₁.val + i₂.val + i₃.val) % n = 0 :=
    (deltoidAngle_concurrent_iff (by omega) hne₁₂.symm hne₂₃.symm hne₁₃).mp
      ⟨p, hp₁, hp₂, hp₃⟩
  have hm₁₂₄ : (i₁.val + i₂.val + i₄.val) % n = 0 :=
    (deltoidAngle_concurrent_iff (by omega) hne₁₂.symm hne₂₄.symm hne₁₄).mp
      ⟨p, hp₁, hp₂, hp₄⟩
  have hi₁_lt := i₁.isLt
  have hi₂_lt := i₂.isLt
  have hi₃_lt := i₃.isLt
  have hi₄_lt := i₄.isLt
  rw [mod_eq_zero_lt_three_mul (by omega)] at hm₁₂₃ hm₁₂₄
  have heq34 : i₃.val = i₄.val := by omega
  exact hne₃₄ (Fin.ext heq34).symm

private def thirdPartner (n : ℕ) (hn : 1 ≤ n) (i j : Fin n) : Fin n :=
  ⟨(2 * n - (i.val + j.val)) % n, Nat.mod_lt _ (by omega)⟩

private lemma thirdPartner_val {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (thirdPartner n hn i j).val =
      if i.val + j.val = 0 then 0
      else if i.val + j.val ≤ n then n - (i.val + j.val)
      else 2 * n - (i.val + j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  dsimp [thirdPartner]
  split_ifs with h0 hle
  · simp [h0]
  · have hrew : 2 * n - (i.val + j.val) = (n - (i.val + j.val)) + n := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_eq_zero_iff_eq_thirdPartner {n : ℕ} (hn : 1 ≤ n) (i j k : Fin n) :
    (i.val + j.val + k.val) % n = 0 ↔ k = thirdPartner n hn i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  rw [mod_eq_zero_lt_three_mul (by omega)]
  have htp := thirdPartner_val hn i j
  constructor
  · intro h
    ext
    split_ifs at htp <;> omega
  · rintro rfl
    split_ifs at htp <;> omega

private lemma thirdPartner_eq_or_iff {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (thirdPartner n hn i j = i ∨ thirdPartner n hn i j = j) ↔
      (2 * i.val + j.val) % n = 0 ∨ (i.val + 2 * j.val) % n = 0 := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have htp := thirdPartner_val hn i j
  rw [mod_eq_zero_lt_three_mul (by omega), mod_eq_zero_lt_three_mul (by omega)]
  constructor
  · rintro (hki | hkj)
    · left
      have hki' : (thirdPartner n hn i j).val = i.val := congrArg Fin.val hki
      by_cases h0 : i.val + j.val = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)] at htp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] at htp
        by_cases hle : i.val + j.val ≤ n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)] at htp; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)] at htp; omega
    · right
      have hkj' : (thirdPartner n hn i j).val = j.val := congrArg Fin.val hkj
      by_cases h0 : i.val + j.val = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)] at htp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] at htp
        by_cases hle : i.val + j.val ≤ n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)] at htp; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)] at htp; omega
  · rintro (h1 | h2)
    · left
      ext
      by_cases h0 : i.val + j.val = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)] at htp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] at htp
        by_cases hle : i.val + j.val ≤ n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)] at htp; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)] at htp; omega
    · right
      ext
      by_cases h0 : i.val + j.val = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)] at htp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] at htp
        by_cases hle : i.val + j.val ≤ n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)] at htp; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)] at htp; omega

private lemma multiplicity_deltoidInterPoint_eq_two_iff {n : ℕ} (hn : 4 ≤ n) {i j : Fin n}
    (hij : i ≠ j) :
    LineArrangement.multiplicity (deltoidArrangement n)
        (deltoidInterPoint (deltoidAngle n i) (deltoidAngle n j)) = 2 ↔
      (2 * i.val + j.val) % n = 0 ∨ (i.val + 2 * j.val) % n = 0 := by
  rw [← thirdPartner_eq_or_iff (by omega) i j]
  let p := deltoidInterPoint (deltoidAngle n i) (deltoidAngle n j)
  let S : Set (Fin n) := {r : Fin n | p ∈ deltoidLine (deltoidAngle n r)}
  have himg : {L ∈ deltoidArrangement n | p ∈ L} =
      (fun r : Fin n ↦ (deltoidLine (deltoidAngle n r) : Set (EuclideanSpace ℝ (Fin 2)))) '' S := by
    ext L
    simp only [deltoidArrangement, deltoidAngle, Set.mem_range, Set.mem_image, S,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨r, hr⟩, hp⟩ ↦ ⟨r, ?_, hr⟩, fun ⟨r, hp, hr⟩ ↦ ⟨⟨r, hr⟩, ?_⟩⟩
    · rw [← hr] at hp; exact hp
    · rw [← hr]; exact hp
  have hmul : LineArrangement.multiplicity (deltoidArrangement n) p = S.ncard := by
    rw [LineArrangement.multiplicity_def, himg,
      Set.ncard_image_of_injective _ (deltoidLine_deltoidAngle_injective (by omega))]
  rw [hmul]
  have hiS : i ∈ S := deltoidInterPoint_mem_left _ _
  have hjS : j ∈ S := deltoidInterPoint_mem_right _ _
  let k := thirdPartner n (by omega) i j
  have hS_sub : S ⊆ {i, j, k} := by
    intro r hr
    by_cases hri : r = i
    · exact Or.inl hri
    · by_cases hrj : r = j
      · exact Or.inr (Or.inl hrj)
      · have hmod : (i.val + j.val + r.val) % n = 0 :=
          (deltoidAngle_concurrent_iff (by omega) hij (Ne.symm hrj) hri).mp ⟨p, hiS, hjS, hr⟩
        exact Or.inr (Or.inr ((mod_eq_zero_iff_eq_thirdPartner (by omega) i j r).mp hmod))
  have hk_mem : k ≠ i → k ≠ j → k ∈ S := by
    intro hki hkj
    obtain ⟨q, ⟨hqα, hqβ, hqγ⟩⟩ :=
      (deltoidAngle_concurrent_iff (by omega) hij hkj.symm hki).mpr
        ((mod_eq_zero_iff_eq_thirdPartner (by omega) i j k).mpr rfl)
    have hsne : Real.sin ((deltoidAngle n i - deltoidAngle n j) / 2) ≠ 0 :=
      sin_half_sub_ne_zero_of_mem_Ico (deltoidAngle_mem_Ico (by omega) i)
        (deltoidAngle_mem_Ico (by omega) j) (fun h ↦ hij (deltoidAngle_injective (by omega) h))
    obtain ⟨w, _, huniq⟩ := deltoidLine_inter_unique hsne
    have hpq : q = p :=
      (huniq q ⟨hqα, hqβ⟩).trans (huniq p ⟨hiS, hjS⟩).symm
    change p ∈ deltoidLine (deltoidAngle n k)
    rwa [← hpq]
  by_cases hkij : k = i ∨ k = j
  · have hSeq : S = {i, j} := by
      ext r
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · rcases hS_sub hr with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact hkij
      · rcases hr with rfl | rfl
        · exact hiS
        · exact hjS
    change S.ncard = 2 ↔ k = i ∨ k = j
    simp [hSeq, Set.ncard_pair hij, hkij]
  · have hkS : k ∈ S := hk_mem (fun h ↦ hkij (Or.inl h)) (fun h ↦ hkij (Or.inr h))
    have hSeq : S = {i, j, k} := by
      ext r
      refine ⟨fun hr ↦ hS_sub hr, fun hr ↦ ?_⟩
      rcases hr with rfl | rfl | rfl
      · exact hiS
      · exact hjS
      · exact hkS
    have hnik : i ∉ ({j, k} : Set (Fin n)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hij, fun h ↦ hkij (Or.inl h.symm)⟩
    have hnjk : j ≠ k := fun h ↦ hkij (Or.inr h.symm)
    have h3 : S.ncard = 3 := by
      rw [hSeq, Set.ncard_insert_of_notMem hnik, Set.ncard_pair hnjk]
    change S.ncard = 2 ↔ k = i ∨ k = j
    simp [h3, hkij]

private def doublePartners (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    j ≠ i ∧ ((2 * i.val + j.val) % n = 0 ∨ (i.val + 2 * j.val) % n = 0)

private def d1Count (m : ℕ) (i : Fin (2 * m)) : ℕ :=
  if (3 * i.val) % (2 * m) = 0 then 0 else 1

private def d2Count (m : ℕ) (i : Fin (2 * m)) : ℕ :=
  if i.val % 2 = 1 then 0 else if (3 * i.val) % (2 * m) = 0 then 1 else 2

private lemma card_doublePartners (m : ℕ) (hm : 2 ≤ m) (i : Fin (2 * m)) :
    (doublePartners (2 * m) i).card = d1Count m i + d2Count m i := by
  have hi_lt := i.isLt
  let A : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun j ↦ j ≠ i ∧ (2 * i.val + j.val) % (2 * m) = 0
  let B : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun j ↦ j ≠ i ∧ (i.val + 2 * j.val) % (2 * m) = 0
  have hunion : doublePartners (2 * m) i = A ∪ B := by
    ext j
    simp only [doublePartners, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    have hj_lt := j.isLt
    have hA := (mod_eq_zero_lt_three_mul (by omega)).mp hjA.2
    have hB := (mod_eq_zero_lt_three_mul (by omega)).mp hjB.2
    have heq : j.val = i.val := by omega
    exact hjA.1 (Fin.ext heq)
  have hAcard : A.card = d1Count m i := by
    let j₀ := thirdPartner (2 * m) (by omega) i i
    have hj₀_val : j₀.val =
        if i.val + i.val = 0 then 0
        else if i.val + i.val ≤ 2 * m then 2 * m - (i.val + i.val)
        else 2 * (2 * m) - (i.val + i.val) :=
      thirdPartner_val (by omega : 1 ≤ 2 * m) i i
    have hmem_iff : ∀ j : Fin (2 * m), (2 * i.val + j.val) % (2 * m) = 0 ↔ j = j₀ := by
      intro j
      have hrew : 2 * i.val + j.val = i.val + i.val + j.val := by ring
      rw [hrew]
      exact mod_eq_zero_iff_eq_thirdPartner (by omega) i i j
    have h3i_iff : (3 * i.val) % (2 * m) = 0 ↔ j₀ = i := by
      rw [mod_eq_zero_lt_three_mul (by omega)]
      constructor
      · intro h3
        ext
        split_ifs at hj₀_val <;> omega
      · intro hj0
        have hj0' : j₀.val = i.val := congrArg Fin.val hj0
        split_ifs at hj₀_val <;> omega
    by_cases h3i : (3 * i.val) % (2 * m) = 0
    · have hj0i : j₀ = i := h3i_iff.mp h3i
      have hAemp : A = ∅ := by
        ext j
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, Finset.notMem_empty,
          iff_false]
        rintro ⟨hne, rfl⟩
        exact hne hj0i
      simp [hAemp, d1Count, h3i]
    · have hj0i : j₀ ≠ i := mt h3i_iff.mpr h3i
      have hAsing : A = {j₀} := by
        ext j
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj0i, h⟩⟩
      simp [hAsing, d1Count, h3i]
  have hBcard : B.card = d2Count m i := by
    by_cases hodd : i.val % 2 = 1
    · have hBemp : B = ∅ := by
        ext j
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, hmod⟩
        have hj_lt := j.isLt
        rw [mod_eq_zero_lt_three_mul (by omega)] at hmod
        omega
      simp [hBemp, d2Count, hodd]
    · let r := if i.val = 0 then 0 else m - i.val / 2
      have hr_lt : r < m := by dsimp [r]; split_ifs <;> omega
      let j₁ : Fin (2 * m) := ⟨r, by omega⟩
      let j₂ : Fin (2 * m) := ⟨r + m, by omega⟩
      have hj12 : j₁ ≠ j₂ := by
        intro h
        have h' := congrArg Fin.val h
        dsimp [j₁, j₂] at h'
        omega
      have hBeq : B = ({j₁, j₂} : Finset (Fin (2 * m))).erase i := by
        ext j
        have hj_lt := j.isLt
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton]
        rw [mod_eq_zero_lt_three_mul (by omega)]
        refine ⟨fun ⟨hne, hmod⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hor⟩ ↦ ⟨hne, ?_⟩⟩
        · have hcase : j.val = j₁.val ∨ j.val = j₂.val := by
            dsimp [j₁, j₂, r]; split_ifs <;> omega
          rcases hcase with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
        · rcases hor with hj1 | hj2
          · have hj1' : j.val = r := congrArg Fin.val hj1
            dsimp [r] at hj1'; split_ifs at hj1' <;> omega
          · have hj2' : j.val = r + m := congrArg Fin.val hj2
            dsimp [r] at hj2'; split_ifs at hj2' <;> omega
      have hi_mem_iff : i ∈ ({j₁, j₂} : Finset (Fin (2 * m))) ↔ (3 * i.val) % (2 * m) = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [mod_eq_zero_lt_three_mul (by omega)]
        constructor
        · rintro (hi1 | hi2)
          · have hi1' : i.val = r := congrArg Fin.val hi1
            dsimp [r] at hi1'; split_ifs at hi1' <;> omega
          · have hi2' : i.val = r + m := congrArg Fin.val hi2
            dsimp [r] at hi2'; split_ifs at hi2' <;> omega
        · intro h3i
          have hcase : i.val = j₁.val ∨ i.val = j₂.val := by
            dsimp [j₁, j₂, r]; split_ifs <;> omega
          rcases hcase with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
      rw [hBeq]
      by_cases h3i : (3 * i.val) % (2 * m) = 0
      · rw [Finset.card_erase_of_mem (hi_mem_iff.mpr h3i), Finset.card_pair hj12]
        simp [d2Count, hodd, h3i]
      · rw [Finset.erase_eq_of_notMem (mt hi_mem_iff.mp h3i), Finset.card_pair hj12]
        simp [d2Count, hodd, h3i]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]

private lemma card_doublePartners_le_three (m : ℕ) (hm : 2 ≤ m) (i : Fin (2 * m)) :
    (doublePartners (2 * m) i).card ≤ 3 := by
  rw [card_doublePartners m hm i]
  dsimp [d1Count, d2Count]
  split_ifs <;> omega

private lemma sum_card_doublePartners (m : ℕ) (hm : 2 ≤ m) :
    ∑ i : Fin (2 * m), (doublePartners (2 * m) i).card =
      2 * (2 * m - 3 + if 3 ∣ (2 * m) then 0 else 2) := by
  have hterm : ∀ i : Fin (2 * m), (doublePartners (2 * m) i).card =
      (if i.val % 2 = 0 then 3 else 1) - (if (3 * i.val) % (2 * m) = 0 then 2 else 0) := by
    intro i
    have hi_lt := i.isLt
    have hpar : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rw [card_doublePartners m hm i]
    dsimp [d1Count, d2Count]
    split_ifs with h1 h2 h3 h4
    · rw [mod_eq_zero_lt_three_mul (by omega)] at h1; omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (2 * m))),
      (if (3 * i.val) % (2 * m) = 0 then 2 else 0) ≤ (if i.val % 2 = 0 then 3 else 1) := by
    intro i _
    have hi_lt := i.isLt
    by_cases hmod : (3 * i.val) % (2 * m) = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmod).elim)]
      rw [mod_eq_zero_lt_three_mul (show 3 * i.val < 3 * (2 * m) by omega)] at hmod
      split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmod h).elim)]
      omega
  simp_rw [hterm]
  rw [Finset.sum_tsub_distrib _ hle]
  have hsum1 : ∑ i : Fin (2 * m), (if i.val % 2 = 0 then 3 else 1) = 4 * m := by
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by have hk : k.val < m := k.2; omega⟩)
          (fun k ↦ ⟨2 * k.val + 1, by have hk : k.val < m := k.2; omega⟩)
        invFun := fun i ↦
          if h : i.val % 2 = 0 then
            Sum.inl ⟨i.val / 2, Nat.div_lt_of_lt_mul (by have hi := i.2; linarith)⟩
          else
            Sum.inr ⟨i.val / 2, Nat.div_lt_of_lt_mul (by have hi := i.2; linarith)⟩
        left_inv := by
          rintro (k | k) <;> dsimp <;> split_ifs with h
          · congr 1; ext; dsimp; omega
          · exfalso; omega
          · exfalso; omega
          · congr 1; ext; dsimp; omega
        right_inv := by
          intro i
          have hi : i.val < 2 * m := i.2
          dsimp
          split_ifs with h <;> ext <;> dsimp <;> omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum2 : ∑ i : Fin (2 * m), (if (3 * i.val) % (2 * m) = 0 then 2 else 0) =
      if 3 ∣ (2 * m) then 6 else 2 := by
    have hrewrite :
        ∑ i : Fin (2 * m), (if (3 * i.val) % (2 * m) = 0 then 2 else 0) =
          2 * (Finset.univ.filter (fun i : Fin (2 * m) ↦ (3 * i.val) % (2 * m) = 0)).card := by
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hrewrite]
    by_cases hdiv3 : 3 ∣ (2 * m)
    · have hm3 : m % 3 = 0 := by omega
      let q := m / 3
      have hmq : m = 3 * q := by omega
      let z₀ : Fin (2 * m) := ⟨0, by omega⟩
      let z₁ : Fin (2 * m) := ⟨2 * q, by omega⟩
      let z₂ : Fin (2 * m) := ⟨4 * q, by omega⟩
      have hz01 : z₀ ≠ z₁ := by
        intro h; have := congrArg Fin.val h; dsimp [z₀, z₁] at this; omega
      have hz02 : z₀ ≠ z₂ := by
        intro h; have := congrArg Fin.val h; dsimp [z₀, z₂] at this; omega
      have hz12 : z₁ ≠ z₂ := by
        intro h; have := congrArg Fin.val h; dsimp [z₁, z₂] at this; omega
      have hfilt : Finset.univ.filter (fun i : Fin (2 * m) ↦ (3 * i.val) % (2 * m) = 0) =
          {z₀, z₁, z₂} := by
        ext i
        have hi_lt := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [mod_eq_zero_lt_three_mul (by omega)]
        constructor
        · intro hmod
          have hcase : i.val = z₀.val ∨ i.val = z₁.val ∨ i.val = z₂.val := by
            dsimp [z₀, z₁, z₂]; omega
          rcases hcase with h0 | h1 | h2
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext h2))
        · rintro (h0 | h1 | h2)
          · have h0' : i.val = 0 := congrArg Fin.val h0; omega
          · have h1' : i.val = 2 * q := congrArg Fin.val h1; omega
          · have h2' : i.val = 4 * q := congrArg Fin.val h2; omega
      rw [hfilt, Finset.card_insert_of_notMem (by simp [hz01, hz02]), Finset.card_pair hz12]
      simp [hdiv3]
    · let z₀ : Fin (2 * m) := ⟨0, by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin (2 * m) ↦ (3 * i.val) % (2 * m) = 0) = {z₀} := by
        ext i
        have hi_lt := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [mod_eq_zero_lt_three_mul (by omega)]
        constructor
        · intro hmod
          ext
          dsimp [z₀]
          omega
        · intro h0
          have h0' : i.val = 0 := congrArg Fin.val h0
          omega
      rw [hfilt, Finset.card_singleton]
      simp [hdiv3]
  rw [hsum1, hsum2]
  split_ifs <;> omega

private lemma deltoidArrangement_ncard_vertices_inter_le {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : L ∈ deltoidArrangement n) :
    (LineArrangement.vertices (deltoidArrangement n) ∩ L).ncard ≤ n / 2 + 1 := by
  classical
  obtain ⟨m, hm_eq⟩ := heven
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  have hm : 2 ≤ m := by omega
  let 𝒜 := deltoidArrangement (2 * m)
  have h𝒜 : 𝒜.Finite := deltoidArrangement_finite (2 * m)
  have harr : LineArrangement.IsLineArrangement 𝒜 :=
    deltoidArrangement_isLineArrangement (by omega)
  have hncard : 𝒜.ncard = 2 * m := deltoidArrangement_ncard (by omega)
  have hV : (LineArrangement.vertices 𝒜).Finite := LineArrangement.finite_vertices h𝒜 harr
  obtain ⟨i, rfl⟩ := hL
  let L₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    (deltoidLine (2 * Real.pi * (i : ℝ) / ↑(2 * m)) : Set (EuclideanSpace ℝ (Fin 2)))
  have hL₀_mem : L₀ ∈ 𝒜 := ⟨i, rfl⟩
  have hT : (LineArrangement.vertices 𝒜 ∩ L₀).Finite := hV.inter_of_left L₀
  let V2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p ∈ LineArrangement.vertices 𝒜 ∩ L₀ | LineArrangement.multiplicity 𝒜 p = 2}
  have hV2fin : V2.Finite := hT.subset (Set.sep_subset _ _)
  have hV2_sub : V2 ⊆
      (fun j : Fin (2 * m) ↦ deltoidInterPoint (deltoidAngle (2 * m) i)
        (deltoidAngle (2 * m) j)) '' (doublePartners (2 * m) i : Set (Fin (2 * m))) := by
    intro p ⟨⟨hpV, hpL⟩, hmul2⟩
    obtain ⟨L₁, hL₁, L₂, hL₂, hne12, hpL₁, hpL₂⟩ := LineArrangement.mem_vertices_iff.mp hpV
    have hex_other : ∃ L' ∈ 𝒜, L' ≠ L₀ ∧ p ∈ L' := by
      by_cases h1 : L₁ = L₀
      · exact ⟨L₂, hL₂, fun h2 ↦ hne12 (h1.trans h2.symm), hpL₂⟩
      · exact ⟨L₁, hL₁, h1, hpL₁⟩
    obtain ⟨L', ⟨j, rfl⟩, hne', hpL'⟩ := hex_other
    have hij : i ≠ j := fun h ↦ hne' (by subst h; rfl)
    have hsne : Real.sin ((deltoidAngle (2 * m) i - deltoidAngle (2 * m) j) / 2) ≠ 0 :=
      sin_half_sub_ne_zero_of_mem_Ico (deltoidAngle_mem_Ico (by omega) i)
        (deltoidAngle_mem_Ico (by omega) j) (fun h ↦ hij (deltoidAngle_injective (by omega) h))
    obtain ⟨w, _, huniq⟩ := deltoidLine_inter_unique hsne
    have hp_eq : p = deltoidInterPoint (deltoidAngle (2 * m) i) (deltoidAngle (2 * m) j) :=
      (huniq p ⟨hpL, hpL'⟩).trans
        (huniq _ ⟨deltoidInterPoint_mem_left _ _, deltoidInterPoint_mem_right _ _⟩).symm
    refine ⟨j, Finset.mem_coe.mpr ?_, hp_eq.symm⟩
    simp only [doublePartners, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hij.symm, ?_⟩
    rw [← multiplicity_deltoidInterPoint_eq_two_iff (by omega) hij]
    exact hp_eq ▸ hmul2
  have hV2_le : V2.ncard ≤ 3 := by
    have hfin_img : ((fun j : Fin (2 * m) ↦ deltoidInterPoint (deltoidAngle (2 * m) i)
        (deltoidAngle (2 * m) j)) '' (doublePartners (2 * m) i : Set (Fin (2 * m)))).Finite :=
      (Finset.finite_toSet _).image _
    calc V2.ncard
        ≤ ((fun j : Fin (2 * m) ↦ deltoidInterPoint (deltoidAngle (2 * m) i)
            (deltoidAngle (2 * m) j)) '' (doublePartners (2 * m) i : Set (Fin (2 * m)))).ncard :=
          Set.ncard_le_ncard hV2_sub hfin_img
      _ ≤ (doublePartners (2 * m) i : Set (Fin (2 * m))).ncard :=
          Set.ncard_image_le (Finset.finite_toSet _)
      _ = (doublePartners (2 * m) i).card := Set.ncard_coe_finset _
      _ ≤ 3 := card_doublePartners_le_three m hm i
  have hsum_id := LineArrangement.ncard_add_ncard_vertices_inter_eq h𝒜 harr hL₀_mem
  rw [finsum_mem_eq_finite_toFinset_sum _ hT] at hsum_id
  have hmul3 : ∀ p ∈ hT.toFinset, LineArrangement.multiplicity 𝒜 p =
      if p ∈ V2 then 2 else 3 := by
    intro p hp
    have hpT := hT.mem_toFinset.mp hp
    by_cases hp2 : LineArrangement.multiplicity 𝒜 p = 2
    · have hpV2 : p ∈ V2 := ⟨hpT, hp2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hpV2).elim), hp2]
    · have hpV2 : p ∉ V2 := fun h ↦ hp2 h.2
      have hge2 := (LineArrangement.mem_vertices_iff_two_le_multiplicity h𝒜).mp hpT.1
      have hle3 : LineArrangement.multiplicity 𝒜 p ≤ 3 :=
        deltoidArrangement_multiplicity_le_three (by omega : 4 ≤ 2 * m) p
      rw [ite_eq_right_iff.mpr (fun h ↦ (hpV2 h).elim)]
      omega
  have hsum_eval : ∑ p ∈ hT.toFinset, LineArrangement.multiplicity 𝒜 p =
      3 * hT.toFinset.card - V2.ncard := by
    rw [Finset.sum_congr rfl hmul3]
    have hV2_sub_fin : hV2fin.toFinset ⊆ hT.toFinset := fun p hp ↦
      hT.mem_toFinset.mpr (hV2fin.mem_toFinset.mp hp).1
    have hitem : ∀ p ∈ hT.toFinset, (if p ∈ V2 then 2 else 3) =
        3 - (if p ∈ hV2fin.toFinset then 1 else 0) := by
      intro p _
      by_cases hp : p ∈ V2
      · have hpfin : p ∈ hV2fin.toFinset := hV2fin.mem_toFinset.mpr hp
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hp).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hpfin).elim)]
      · have hpfin : p ∉ hV2fin.toFinset := fun h ↦ hp (hV2fin.mem_toFinset.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hpfin h).elim)]
    have hle1 : ∀ p ∈ hT.toFinset, (if p ∈ hV2fin.toFinset then 1 else 0) ≤ 3 := by
      intro p _; split_ifs <;> omega
    have hcard_boole : ∑ p ∈ hT.toFinset, (if p ∈ hV2fin.toFinset then 1 else 0) =
        hV2fin.toFinset.card := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV2_sub_fin h, h⟩⟩
    rw [Finset.sum_congr rfl hitem, Finset.sum_tsub_distrib _ hle1, Finset.sum_const,
      smul_eq_mul, mul_comm, hcard_boole, Set.ncard_eq_toFinset_card _ hV2fin]
  have hTcard : (LineArrangement.vertices 𝒜 ∩ L₀).ncard = hT.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hT
  rw [hncard, hTcard, hsum_eval] at hsum_id
  change (LineArrangement.vertices 𝒜 ∩ L₀).ncard ≤ (2 * m) / 2 + 1
  rw [hTcard]
  omega

private lemma deltoidArrangement_pointCountOfMultiplicity_two {n : ℕ} (heven : Even n)
    (hn : 4 ≤ n) :
    LineArrangement.pointCountOfMultiplicity (deltoidArrangement n) 2 =
      n - 3 + (if 3 ∣ n then 0 else 2) := by
  obtain ⟨m, hm_eq⟩ := heven
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  have hm : 2 ≤ m := by omega
  let 𝒜 := deltoidArrangement (2 * m)
  have h𝒜 : 𝒜.Finite := deltoidArrangement_finite (2 * m)
  have harr : LineArrangement.IsLineArrangement 𝒜 :=
    deltoidArrangement_isLineArrangement (by omega)
  have hV : (LineArrangement.vertices 𝒜).Finite := LineArrangement.finite_vertices h𝒜 harr
  have hDfin : (LineArrangement.verticesOfMultiplicity 𝒜 2).Finite :=
    hV.subset (LineArrangement.verticesOfMultiplicity_subset_vertices 𝒜 2)
  let P : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun x ↦ x.2 ∈ doublePartners (2 * m) x.1
  let φ : Fin (2 * m) × Fin (2 * m) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ deltoidInterPoint (deltoidAngle (2 * m) x.1) (deltoidAngle (2 * m) x.2)
  have hmaps : ∀ x ∈ P, φ x ∈ hDfin.toFinset := by
    intro ⟨i, j⟩ hx
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
      doublePartners] at hx
    obtain ⟨hji, hmod⟩ := hx
    have hij : i ≠ j := hji.symm
    have hmul2 : LineArrangement.multiplicity 𝒜 (φ (i, j)) = 2 :=
      (multiplicity_deltoidInterPoint_eq_two_iff (by omega) hij).mpr hmod
    have hpV : φ (i, j) ∈ LineArrangement.vertices 𝒜 :=
      LineArrangement.mem_vertices_iff.mpr
        ⟨(deltoidLine (deltoidAngle (2 * m) i) : Set _), ⟨i, rfl⟩,
         (deltoidLine (deltoidAngle (2 * m) j) : Set _), ⟨j, rfl⟩,
         fun h ↦ hij (deltoidLine_deltoidAngle_injective (by omega) h),
         deltoidInterPoint_mem_left _ _, deltoidInterPoint_mem_right _ _⟩
    exact hDfin.mem_toFinset.mpr
      (LineArrangement.mem_verticesOfMultiplicity_iff.mpr ⟨hpV, hmul2⟩)
  have hfiber : ∀ p ∈ hDfin.toFinset, (P.filter (fun x ↦ φ x = p)).card = 2 := by
    intro p hp
    obtain ⟨hpV, hmul2⟩ :=
      LineArrangement.mem_verticesOfMultiplicity_iff.mp (hDfin.mem_toFinset.mp hp)
    let S : Set (Fin (2 * m)) := {r : Fin (2 * m) | p ∈ deltoidLine (deltoidAngle (2 * m) r)}
    have himg : {L ∈ 𝒜 | p ∈ L} =
        (fun r : Fin (2 * m) ↦
          (deltoidLine (deltoidAngle (2 * m) r) : Set (EuclideanSpace ℝ (Fin 2)))) '' S := by
      ext L
      simp only [𝒜, deltoidArrangement, deltoidAngle, Set.mem_range, Set.mem_image, S,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨r, hr⟩, hp⟩ ↦ ⟨r, ?_, hr⟩, fun ⟨r, hp, hr⟩ ↦ ⟨⟨r, hr⟩, ?_⟩⟩
      · rw [← hr] at hp; exact hp
      · rw [← hr]; exact hp
    have hScard : S.ncard = 2 := by
      rw [← Set.ncard_image_of_injective _ (deltoidLine_deltoidAngle_injective (by omega)),
        ← himg, ← LineArrangement.multiplicity_def]
      exact hmul2
    have hSfin : S.Finite := Set.toFinite S
    rw [Set.ncard_eq_toFinset_card _ hSfin] at hScard
    obtain ⟨i₁, i₂, hi12, hSeq⟩ := Finset.card_eq_two.mp hScard
    have hmemS : ∀ r : Fin (2 * m), r ∈ S ↔ r = i₁ ∨ r = i₂ := by
      intro r
      rw [← hSfin.mem_toFinset, hSeq, Finset.mem_insert, Finset.mem_singleton]
    have hp_eq12 : φ (i₁, i₂) = p := by
      have hsne : Real.sin ((deltoidAngle (2 * m) i₁ - deltoidAngle (2 * m) i₂) / 2) ≠ 0 :=
        sin_half_sub_ne_zero_of_mem_Ico (deltoidAngle_mem_Ico (by omega) i₁)
          (deltoidAngle_mem_Ico (by omega) i₂) (fun h ↦ hi12 (deltoidAngle_injective (by omega) h))
      obtain ⟨w, _, huniq⟩ := deltoidLine_inter_unique hsne
      exact (huniq _ ⟨deltoidInterPoint_mem_left _ _, deltoidInterPoint_mem_right _ _⟩).trans
        (huniq p ⟨(hmemS i₁).mpr (Or.inl rfl), (hmemS i₂).mpr (Or.inr rfl)⟩).symm
    have hp_eq21 : φ (i₂, i₁) = p := by
      have hsne : Real.sin ((deltoidAngle (2 * m) i₂ - deltoidAngle (2 * m) i₁) / 2) ≠ 0 :=
        sin_half_sub_ne_zero_of_mem_Ico (deltoidAngle_mem_Ico (by omega) i₂)
          (deltoidAngle_mem_Ico (by omega) i₁)
          (fun h ↦ hi12.symm (deltoidAngle_injective (by omega) h))
      obtain ⟨w, _, huniq⟩ := deltoidLine_inter_unique hsne
      exact (huniq _ ⟨deltoidInterPoint_mem_left _ _, deltoidInterPoint_mem_right _ _⟩).trans
        (huniq p ⟨(hmemS i₂).mpr (Or.inr rfl), (hmemS i₁).mpr (Or.inl rfl)⟩).symm
    have hfib_eq : P.filter (fun x ↦ φ x = p) = {(i₁, i₂), (i₂, i₁)} := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        doublePartners, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨hba, hmod⟩, hφ⟩ ↦ ?_, fun hor ↦ ?_⟩
      · have haS : a ∈ S := by
          change p ∈ deltoidLine (deltoidAngle (2 * m) a)
          rw [← hφ]
          exact deltoidInterPoint_mem_left _ _
        have hbS : b ∈ S := by
          change p ∈ deltoidLine (deltoidAngle (2 * m) b)
          rw [← hφ]
          exact deltoidInterPoint_mem_right _ _
        rcases (hmemS a).mp haS with rfl | rfl <;> rcases (hmemS b).mp hbS with rfl | rfl
        · exact (hba rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hba rfl).elim
      · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hmod :=
            (multiplicity_deltoidInterPoint_eq_two_iff (by omega) hi12).mp
              (by simpa [φ, hp_eq12] using hmul2)
          exact ⟨⟨hi12.symm, hmod⟩, hp_eq12⟩
        · have hmod :=
            (multiplicity_deltoidInterPoint_eq_two_iff (by omega) hi12.symm).mp
              (by simpa [φ, hp_eq21] using hmul2)
          exact ⟨⟨hi12, hmod⟩, hp_eq21⟩
    rw [hfib_eq, Finset.card_pair]
    intro h
    exact hi12 (Prod.mk.inj h).1
  have hPcard1 : P.card = 2 * LineArrangement.pointCountOfMultiplicity 𝒜 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm, LineArrangement.pointCountOfMultiplicity_def,
      Set.ncard_eq_toFinset_card _ hDfin]
  have hPcard2 : P.card = 2 * (2 * m - 3 + if 3 ∣ (2 * m) then 0 else 2) := by
    have hcard_prod : P.card = ∑ i : Fin (2 * m), (doublePartners (2 * m) i).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hcard_prod, sum_card_doublePartners m hm]
  change LineArrangement.pointCountOfMultiplicity 𝒜 2 = 2 * m - 3 + (if 3 ∣ (2 * m) then 0 else 2)
  omega

private lemma deltoidArrangement_pointCountOfMultiplicity_three {n : ℕ} (heven : Even n)
    (hn : 4 ≤ n) :
    LineArrangement.pointCountOfMultiplicity (deltoidArrangement n) 3 =
      1 + (n * (n - 3)) / 6 := by
  obtain ⟨m, hm_eq⟩ := heven
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  let 𝒜 := deltoidArrangement (2 * m)
  have h𝒜 : 𝒜.Finite := deltoidArrangement_finite (2 * m)
  have harr : LineArrangement.IsLineArrangement 𝒜 :=
    deltoidArrangement_isLineArrangement (by omega)
  have hncard : 𝒜.ncard = 2 * m := deltoidArrangement_ncard (by omega)
  have hquad := LineArrangement.choose_two_ncard_eq_sum_choose_two_mul_pointCount h𝒜 harr
  rw [hncard] at hquad
  have hzero : ∀ k ∈ Finset.Icc 4 (2 * m),
      k.choose 2 * LineArrangement.pointCountOfMultiplicity 𝒜 k = 0 := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hemp : LineArrangement.verticesOfMultiplicity 𝒜 k = ∅ := by
      ext p
      simp only [LineArrangement.mem_verticesOfMultiplicity_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _ hmul
      have hle : LineArrangement.multiplicity 𝒜 p ≤ 3 :=
        deltoidArrangement_multiplicity_le_three hn p
      omega
    simp [LineArrangement.pointCountOfMultiplicity_def, hemp]
  have hsplit : Finset.Icc 2 (2 * m) = {2, 3} ∪ Finset.Icc 4 (2 * m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Icc 4 (2 * m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    have := (Finset.mem_Icc.mp hk2).1
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide),
    Finset.sum_eq_zero hzero, add_zero] at hquad
  have ht2 : LineArrangement.pointCountOfMultiplicity 𝒜 2 =
      2 * m - 3 + (if 3 ∣ (2 * m) then 0 else 2) :=
    deltoidArrangement_pointCountOfMultiplicity_two ⟨m, by omega⟩ hn
  have hc2 : Nat.choose 2 2 = 1 := rfl
  have hc3 : Nat.choose 3 2 = 3 := rfl
  have hchoose : (2 * m) * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    rw [mul_assoc]
    exact Nat.mul_div_right _ (by decide)
  rw [hc2, hc3, one_mul, ht2, Nat.choose_two_right, hchoose] at hquad
  change LineArrangement.pointCountOfMultiplicity 𝒜 3 = 1 + (2 * m * (2 * m - 3)) / 6
  by_cases hdiv3 : 3 ∣ (2 * m)
  · have hite : (if 3 ∣ 2 * m then 0 else 2) = 0 := ite_eq_left_iff.mpr (fun h ↦ (h hdiv3).elim)
    rw [hite] at hquad
    obtain ⟨q, hq⟩ : ∃ q, m = 3 * q := ⟨m / 3, by omega⟩
    subst hq
    have h1 : 1 ≤ 2 * (3 * q) := by omega
    have h3 : 3 ≤ 2 * (3 * q) := by omega
    have h3' : 3 ≤ 6 * q := by omega
    have hnum : (2 * (3 * q)) * (2 * (3 * q) - 3) / 6 = q * (6 * q - 3) := by
      have hmul : (2 * (3 * q)) * (2 * (3 * q) - 3) = 6 * (q * (6 * q - 3)) := by
        zify [h3, h3']
        ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hnum]
    zify [h1, h3, h3'] at hquad ⊢
    linarith
  · have hite : (if 3 ∣ 2 * m then 0 else 2) = 2 := ite_eq_right_iff.mpr (fun h ↦ (hdiv3 h).elim)
    rw [hite] at hquad
    have hmod3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod3 with hm1 | hm2
    · obtain ⟨q, hq⟩ : ∃ q, m = 3 * q + 1 := ⟨m / 3, by omega⟩
      subst hq
      have hq1 : 1 ≤ q := by omega
      have h1 : 1 ≤ 2 * (3 * q + 1) := by omega
      have h3 : 3 ≤ 2 * (3 * q + 1) := by omega
      have hqpos : 1 ≤ q * (6 * q + 1) := Nat.mul_pos hq1 (by omega)
      have hnum : (2 * (3 * q + 1)) * (2 * (3 * q + 1) - 3) / 6 = q * (6 * q + 1) - 1 := by
        have hmul : (2 * (3 * q + 1)) * (2 * (3 * q + 1) - 3) =
            6 * (q * (6 * q + 1) - 1) + 4 := by
          zify [h3, hqpos]
          ring
        rw [hmul]
        omega
      rw [hnum]
      zify [h1, h3, hqpos] at hquad ⊢
      linarith
    · obtain ⟨q, hq⟩ : ∃ q, m = 3 * q + 2 := ⟨m / 3, by omega⟩
      subst hq
      have h1 : 1 ≤ 2 * (3 * q + 2) := by omega
      have h3 : 3 ≤ 2 * (3 * q + 2) := by omega
      have hnum : (2 * (3 * q + 2)) * (2 * (3 * q + 2) - 3) / 6 = q * (6 * q + 5) := by
        have hmul : (2 * (3 * q + 2)) * (2 * (3 * q + 2) - 3) =
            6 * (q * (6 * q + 5)) + 4 := by
          zify [h3]
          ring
        rw [hmul]
        omega
      rw [hnum]
      zify [h1, h3] at hquad ⊢
      linarith

/-- **Theorem 10 (Rigby 1980; Dumitrescu 2023)**: For every even integer
$n \ge 4$, the $n$-line deltoid arrangement $\mathcal{A}_n = \text{deltoidArrangement } n$ in
$\mathbb{R}^2$ satisfies:
1. $\mathcal{A}_n$ is finite with $|\mathcal{A}_n| = n$;
2. $\mathcal{A}_n$ is an incidence line arrangement (`LineArrangement.IsLineArrangement`);
3. every vertex of $\mathcal{A}_n$ has multiplicity at most $3$;
4. every line of $\mathcal{A}_n$ is incident to at most $n / 2 + 1$ vertices;
5. $\mathcal{A}_n$ has $t_3 = 1 + \lfloor n(n - 3) / 6 \rfloor$ triple points and
   $t_2 = n - 3 + \delta(n)$ double points ($\delta(n) = 0$ if $3 \mid n$, else $2$). -/
theorem deltoidArrangement_theorem {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (deltoidArrangement n).Finite ∧
      (deltoidArrangement n).ncard = n ∧
      LineArrangement.IsLineArrangement (deltoidArrangement n) ∧
      (∀ p ∈ LineArrangement.vertices (deltoidArrangement n),
        LineArrangement.multiplicity (deltoidArrangement n) p ≤ 3) ∧
      (∀ L ∈ deltoidArrangement n,
        (LineArrangement.vertices (deltoidArrangement n) ∩ L).ncard ≤ n / 2 + 1) ∧
      LineArrangement.pointCountOfMultiplicity (deltoidArrangement n) 3 =
        1 + (n * (n - 3)) / 6 ∧
      LineArrangement.pointCountOfMultiplicity (deltoidArrangement n) 2 =
        n - 3 + (if 3 ∣ n then 0 else 2) :=
  ⟨deltoidArrangement_finite n,
   deltoidArrangement_ncard (by omega),
   deltoidArrangement_isLineArrangement (by omega),
   fun p _ ↦ deltoidArrangement_multiplicity_le_three hn p,
   fun _ hL ↦ deltoidArrangement_ncard_vertices_inter_le heven hn hL,
   deltoidArrangement_pointCountOfMultiplicity_three heven hn,
   deltoidArrangement_pointCountOfMultiplicity_two heven hn⟩

/-- Sharpness witness for the triple-point count at $n = 4$: `deltoidArrangement 4` has
$1 + \lfloor 4(4 - 3) / 6 \rfloor = 1$ triple point, rather than
$1 + \lceil 4(4 - 3) / 6 \rceil = 2$. -/
theorem deltoidArrangement_four_triple_count_ne_ceil :
    LineArrangement.pointCountOfMultiplicity (deltoidArrangement 4) 3 = 1 ∧
      LineArrangement.pointCountOfMultiplicity (deltoidArrangement 4) 3 ≠
        1 + (4 * (4 - 3) + 5) / 6 := by
  have h3 := deltoidArrangement_pointCountOfMultiplicity_three (⟨2, rfl⟩ : Even 4) (le_refl 4)
  omega

end Papers.arxiv_2204_06101

end
