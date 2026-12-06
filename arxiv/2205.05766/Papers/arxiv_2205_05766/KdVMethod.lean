module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sirendaoreji, "Weierstrass type projective
   Riccati equation expansion method and solutions of KdV equation", arXiv:2205.05766 (v1),
   https://arxiv.org/abs/2205.05766. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05766.ProjectiveRiccati

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Riccati Expansion Method for the KdV Equation

Formalization of Section 3 (Equations (`eq3:1`)–(`eq3:12`)) of Sirendaoreji,
*Weierstrass type projective Riccati equation expansion method and solutions of KdV equation*
(`arXiv:2205.05766v1`).

## Main declarations

- `Papers.arxiv_2205_05766.IsKdVLocalSol`, `Papers.arxiv_2205_05766.IsKdVTravelingODE`, and
  `Papers.arxiv_2205_05766.isKdVLocalSol_of_travelingWave`: local KdV PDE (`eq3:1`),
  traveling-wave ODE (`eq3:2`), and wave-variable reduction (`eq2:18`).
- `Papers.arxiv_2205_05766.kdvAnsatz`, `Papers.arxiv_2205_05766.KdVSystem1`..
  `Papers.arxiv_2205_05766.KdVSystem4`, and
  `Papers.arxiv_2205_05766.kdvTravelingODE_of_system1`..
  `Papers.arxiv_2205_05766.kdvTravelingODE_of_system4`: truncated `n = 2` expansion (`eq3:3`) and
  polynomial coefficient reductions for Cases (1)–(4).
- `Papers.arxiv_2205_05766.kdvSystem1_sol`..`Papers.arxiv_2205_05766.kdvSystem4_sol` and
  `Papers.arxiv_2205_05766.kdvWeierstrassSol1`..`Papers.arxiv_2205_05766.kdvWeierstrassSol4`:
  explicit parameter solutions (`eq3:4`, `eq3:6`, `eq3:8`, `eq3:11`) and Weierstrass-type KdV
  solutions (`eq3:5`, `eq3:7`, `eq3:10`, and repaired `eq3:12`).

## Source correspondence

- `SD39.tex` (`arXiv:2205.05766v1`), Section 3, Equations (`eq3:1`)–(`eq3:12`).

## Formalization Notes

- In `SD39.tex` lines 335–343, four terms proportional to $b_1$ or $b_2$ in the algebraic
  determining system for Case (3) have minor typographical misprints
  (`65 b_2 p r^3 q + 260 b_2 p r^3` for `60 b_2 p r^3 q + 240 b_2 p r^3`,
  `-19 b_2 p r q + 6 b_1 p r^2` for `-15 b_2 p r q + 3 b_1 p r^2`,
  `-14 b_1 p r^3 q - 56 b_1 p r^3 + 39 b_2 p r^2` for
  `-12 b_1 p r^3 q - 48 b_1 p r^3 + 30 b_2 p r^2`, and `-2 b_1 p q r` for `-b_1 p q r`).
  `KdVSystem3` uses the exact polynomial coefficients of $-\omega u' + 6 u u' + u'''$ under
  (`eq2:9`), which agree verbatim with the printed system on the $b_1 = b_2 = 0$ branch (`eq3:8`).
- In `SD39.tex` Equation (`eq3:12`) (line 434), the constant term in the numerator is misprinted as
  $+ a$ instead of $+ b$; `kdvWeierstrassSol4` formalizes the exact formula with $+ b$.
-/

public noncomputable section

namespace Papers.arxiv_2205_05766

/-! ### KdV PDE, traveling-wave ODE, and wave reduction (`eq3:1`, `eq3:2`, `eq2:18`) -/

/-- Local classical solution predicate for the KdV equation (`eq3:1`):
$u_t + 6 u u_x + u_{xxx} = 0$ on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsKdVLocalSol (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ pt ∈ Ω,
    ∃ ut ux uxx uxxx : ℝ,
      HasDerivAt (fun t ↦ u pt.1 t) ut pt.2 ∧
      HasDerivAt (fun x ↦ u x pt.2) ux pt.1 ∧
      HasDerivAt (fun x ↦ deriv (fun y ↦ u y pt.2) x) uxx pt.1 ∧
      HasDerivAt (fun x ↦ deriv (fun z ↦ deriv (fun y ↦ u y pt.2) z) x) uxxx pt.1 ∧
      ut + 6 * u pt.1 pt.2 * ux + uxxx = 0

/-- Unfolding lemma for `IsKdVLocalSol`. -/
@[simp] theorem isKdVLocalSol_iff {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsKdVLocalSol u Ω ↔
      ∀ pt ∈ Ω,
        ∃ ut ux uxx uxxx : ℝ,
          HasDerivAt (fun t ↦ u pt.1 t) ut pt.2 ∧
          HasDerivAt (fun x ↦ u x pt.2) ux pt.1 ∧
          HasDerivAt (fun x ↦ deriv (fun y ↦ u y pt.2) x) uxx pt.1 ∧
          HasDerivAt (fun x ↦ deriv (fun z ↦ deriv (fun y ↦ u y pt.2) z) x) uxxx pt.1 ∧
          ut + 6 * u pt.1 pt.2 * ux + uxxx = 0 := by
  unfold IsKdVLocalSol; rfl

/-- Traveling-wave ODE predicate (`eq3:2`):
$-\omega u'(\xi) + 6 u(\xi) u'(\xi) + u'''(\xi) = 0$ on $S \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsKdVTravelingODE (ω : ℝ) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ξ ∈ S,
    ∃ u1 u2 u3 : ℝ,
      HasDerivAt u u1 ξ ∧
      HasDerivAt (deriv u) u2 ξ ∧
      HasDerivAt (fun z ↦ deriv (deriv u) z) u3 ξ ∧
      -ω * u1 + 6 * u ξ * u1 + u3 = 0

/-- Unfolding lemma for `IsKdVTravelingODE`. -/
@[simp] theorem isKdVTravelingODE_iff {ω : ℝ} {u : ℝ → ℝ} {S : Set ℝ} :
    IsKdVTravelingODE ω u S ↔
      ∀ ξ ∈ S,
        ∃ u1 u2 u3 : ℝ,
          HasDerivAt u u1 ξ ∧
          HasDerivAt (deriv u) u2 ξ ∧
          HasDerivAt (fun z ↦ deriv (deriv u) z) u3 ξ ∧
          -ω * u1 + 6 * u ξ * u1 + u3 = 0 := by
  unfold IsKdVTravelingODE; rfl

/-- Wave-variable reduction (`eq2:18`): if $u(\xi)$ satisfies the traveling-wave ODE (`eq3:2`) on
an open set $S \subseteq \mathbb{R}$, then $(x, t) \mapsto u(x - \omega t)$ solves the KdV PDE
(`eq3:1`) on $\{(x, t) \mid x - \omega t \in S\}$. -/
theorem isKdVLocalSol_of_travelingWave {ω : ℝ} {u : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hu : IsKdVTravelingODE ω u S) :
    IsKdVLocalSol (fun x t ↦ u (x - ω * t)) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S} := by
  intro pt hpt
  obtain ⟨u1, u2, u3, hd1, hd2, hd3, heq⟩ := hu (pt.1 - ω * pt.2) hpt
  have ht_lin : HasDerivAt (fun t : ℝ ↦ pt.1 - ω * t) (-ω) pt.2 :=
    (((hasDerivAt_id pt.2).const_mul ω).const_sub pt.1).congr_deriv (by ring)
  have hx_lin : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y - ω * pt.2) 1 x := fun x ↦ by
    simpa using (hasDerivAt_id x).sub_const (ω * pt.2)
  have hut : HasDerivAt (fun t : ℝ ↦ u (pt.1 - ω * t)) (-ω * u1) pt.2 :=
    (hd1.comp pt.2 ht_lin).congr_deriv (by ring)
  have hux : HasDerivAt (fun x : ℝ ↦ u (x - ω * pt.2)) u1 pt.1 :=
    (hd1.comp pt.1 (hx_lin pt.1)).congr_deriv (by ring)
  have hU_open : IsOpen {x : ℝ | x - ω * pt.2 ∈ S} :=
    hS.preimage (continuous_id.sub continuous_const)
  have hev1 : (fun y : ℝ ↦ deriv (fun x : ℝ ↦ u (x - ω * pt.2)) y) =ᶠ[nhds pt.1]
      (deriv u ∘ fun y : ℝ ↦ y - ω * pt.2) := by
    filter_upwards [hU_open.mem_nhds hpt] with y hy
    obtain ⟨u1', _, _, hd1', _, _, _⟩ := hu (y - ω * pt.2) hy
    have hcomp : HasDerivAt (fun x : ℝ ↦ u (x - ω * pt.2)) (u1' * 1) y :=
      hd1'.comp y (hx_lin y)
    change deriv (fun x : ℝ ↦ u (x - ω * pt.2)) y = deriv u (y - ω * pt.2)
    rw [hcomp.deriv, hd1'.deriv, mul_one]
  have huxx : HasDerivAt (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u (y - ω * pt.2)) x) u2 pt.1 :=
    ((hd2.comp pt.1 (hx_lin pt.1)).congr_deriv (by ring)).congr_of_eventuallyEq hev1
  have hev2 :
      (fun z : ℝ ↦ deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦ u (x - ω * pt.2)) y) z) =ᶠ[nhds pt.1]
        (deriv (deriv u) ∘ fun z : ℝ ↦ z - ω * pt.2) := by
    filter_upwards [hU_open.mem_nhds hpt] with z hz
    have hloc : (fun y : ℝ ↦ deriv (fun x : ℝ ↦ u (x - ω * pt.2)) y) =ᶠ[nhds z]
        (deriv u ∘ fun y : ℝ ↦ y - ω * pt.2) := by
      filter_upwards [hU_open.mem_nhds hz] with y hy
      obtain ⟨u1', _, _, hd1', _, _, _⟩ := hu (y - ω * pt.2) hy
      have hcomp : HasDerivAt (fun x : ℝ ↦ u (x - ω * pt.2)) (u1' * 1) y :=
        hd1'.comp y (hx_lin y)
      change deriv (fun x : ℝ ↦ u (x - ω * pt.2)) y = deriv u (y - ω * pt.2)
      rw [hcomp.deriv, hd1'.deriv, mul_one]
    change deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦ u (x - ω * pt.2)) y) z =
      deriv (deriv u) (z - ω * pt.2)
    rw [hloc.deriv_eq]
    obtain ⟨_, u2', _, _, hd2', _, _⟩ := hu (z - ω * pt.2) hz
    have hcomp2 : HasDerivAt (deriv u ∘ fun y : ℝ ↦ y - ω * pt.2) (u2' * 1) z :=
      hd2'.comp z (hx_lin z)
    rw [hcomp2.deriv, hd2'.deriv, mul_one]
  have huxxx : HasDerivAt
      (fun x : ℝ ↦ deriv (fun z : ℝ ↦ deriv (fun y : ℝ ↦ u (y - ω * pt.2)) z) x) u3 pt.1 :=
    ((hd3.comp pt.1 (hx_lin pt.1)).congr_deriv (by ring)).congr_of_eventuallyEq hev2
  refine ⟨-ω * u1, u1, u2, u3, hut, hux, huxx, huxxx, ?_⟩
  simpa using heq

/-- Congruence of `IsKdVTravelingODE` under equality on an open domain `S`. -/
private lemma isKdVTravelingODE_congr {ω : ℝ} {u v : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (heq : Set.EqOn u v S) (hu : IsKdVTravelingODE ω u S) :
    IsKdVTravelingODE ω v S := by
  intro ξ hξ
  obtain ⟨u1, u2, u3, hd1, hd2, hd3, hode⟩ := hu ξ hξ
  have hev : v =ᶠ[nhds ξ] u := (Filter.eventuallyEq_of_mem (hS.mem_nhds hξ) heq).symm
  refine ⟨u1, u2, u3, ?_, ?_, ?_, ?_⟩
  · exact hd1.congr_of_eventuallyEq hev
  · exact hd2.congr_of_eventuallyEq hev.deriv
  · exact hd3.congr_of_eventuallyEq hev.deriv.deriv
  · rw [← heq hξ]
    exact hode

/-! ### Truncated expansion ansatz and projective Riccati differentiation (`eq3:3`) -/

/-- Truncated $n = 2$ projective Riccati expansion ansatz (`eq3:3`):
$u(\xi) = a_0 + a_1 F(\xi) + b_1 G(\xi) + a_2 F(\xi)^2 + b_2 F(\xi) G(\xi)$. -/
@[nolint defsWithUnderscore]
def kdvAnsatz (a₀ a₁ b₁ a₂ b₂ : ℝ) (F G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * (F ξ) ^ 2 + b₂ * F ξ * G ξ

/-- Definitional equation for `kdvAnsatz`. -/
lemma kdvAnsatz_def (a₀ a₁ b₁ a₂ b₂ : ℝ) (F G : ℝ → ℝ) :
    kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G =
      fun ξ ↦ a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * (F ξ) ^ 2 + b₂ * F ξ * G ξ := by
  unfold kdvAnsatz; rfl

/-- Evaluation lemma for `kdvAnsatz`. -/
@[simp] lemma kdvAnsatz_apply (a₀ a₁ b₁ a₂ b₂ : ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G ξ =
      a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * (F ξ) ^ 2 + b₂ * F ξ * G ξ := by
  unfold kdvAnsatz; rfl

/-- Polynomial expressions for $u, u', u'', u'''$ in terms of $(F, G)$ along (`eq2:3`). -/
private def kdvPolyU (a₀ a₁ b₁ a₂ b₂ f g : ℝ) : ℝ :=
  a₀ + a₁ * f + b₁ * g + a₂ * f ^ 2 + b₂ * f * g

private def kdvPolyU1 (p q r a₁ b₁ a₂ b₂ f g : ℝ) : ℝ :=
  let df := p * f * g
  let dg := q + p * g ^ 2 - r * f
  a₁ * df + b₁ * dg + a₂ * (2 * f ^ 1 * df) + b₂ * (df * g + f * dg)

private def kdvPolyU2 (p q r a₁ b₁ a₂ b₂ f g : ℝ) : ℝ :=
  let df := p * f * g
  let dg := q + p * g ^ 2 - r * f
  let d2f := p * df * g + p * f * dg
  let d2g := p * (2 * g ^ 1 * dg) - r * df
  a₁ * d2f + b₁ * d2g + a₂ * (2 * ((1 * f ^ 0 * df) * df + f ^ 1 * d2f)) +
    b₂ * ((d2f * g + df * dg) + (df * dg + f * d2g))

private def kdvPolyU3 (p q r a₁ b₁ a₂ b₂ f g : ℝ) : ℝ :=
  let df := p * f * g
  let dg := q + p * g ^ 2 - r * f
  let d2f := p * df * g + p * f * dg
  let d2g := p * (2 * g ^ 1 * dg) - r * df
  let d3f := (p * d2f * g + p * df * dg) + (p * df * dg + p * f * d2g)
  let d3g := p * (2 * ((1 * g ^ 0 * dg) * dg + g ^ 1 * d2g)) - r * d2f
  a₁ * d3f + b₁ * d3g +
    a₂ * (2 * ((1 * (0 * df) * df + 1 * f ^ 0 * d2f) * df + (1 * f ^ 0 * df) * d2f +
      ((1 * f ^ 0 * df) * d2f + f ^ 1 * d3f))) +
    b₂ * (((d3f * g + d2f * dg) + (d2f * dg + df * d2g)) +
      ((d2f * dg + df * d2g) + (df * d2g + f * d3g)))

private def HasRiccatiDeriv (F G : ℝ → ℝ) (ξ : ℝ)
    (φ dφ : ℝ → ℝ → ℝ) : Prop :=
  HasDerivAt (fun x ↦ φ (F x) (G x)) (dφ (F ξ) (G ξ)) ξ

private lemma hrd_const {F G : ℝ → ℝ} {ξ : ℝ} (c : ℝ) :
    HasRiccatiDeriv F G ξ (fun _ _ ↦ c) (fun _ _ ↦ 0) :=
  hasDerivAt_const ξ c

private lemma hrd_varF {p : ℝ} {F G : ℝ → ℝ} {ξ : ℝ}
    (hF : HasDerivAt F (p * F ξ * G ξ) ξ) :
    HasRiccatiDeriv F G ξ (fun f _ ↦ f) (fun f g ↦ p * f * g) :=
  hF

private lemma hrd_varG {p q r : ℝ} {F G : ℝ → ℝ} {ξ : ℝ}
    (hG : HasDerivAt G (q + p * G ξ ^ 2 - r * F ξ) ξ) :
    HasRiccatiDeriv F G ξ (fun _ g ↦ g) (fun f g ↦ q + p * g ^ 2 - r * f) :=
  hG

private lemma hrd_add {F G : ℝ → ℝ} {ξ : ℝ} {φ₁ dφ₁ φ₂ dφ₂ : ℝ → ℝ → ℝ}
    (h1 : HasRiccatiDeriv F G ξ φ₁ dφ₁) (h2 : HasRiccatiDeriv F G ξ φ₂ dφ₂) :
    HasRiccatiDeriv F G ξ
      (fun f g ↦ φ₁ f g + φ₂ f g) (fun f g ↦ dφ₁ f g + dφ₂ f g) :=
  h1.add h2

private lemma hrd_sub {F G : ℝ → ℝ} {ξ : ℝ} {φ₁ dφ₁ φ₂ dφ₂ : ℝ → ℝ → ℝ}
    (h1 : HasRiccatiDeriv F G ξ φ₁ dφ₁) (h2 : HasRiccatiDeriv F G ξ φ₂ dφ₂) :
    HasRiccatiDeriv F G ξ
      (fun f g ↦ φ₁ f g - φ₂ f g) (fun f g ↦ dφ₁ f g - dφ₂ f g) :=
  h1.sub h2

private lemma hrd_const_mul {F G : ℝ → ℝ} {ξ : ℝ} (c : ℝ) {φ dφ : ℝ → ℝ → ℝ}
    (h : HasRiccatiDeriv F G ξ φ dφ) :
    HasRiccatiDeriv F G ξ (fun f g ↦ c * φ f g) (fun f g ↦ c * dφ f g) :=
  h.const_mul c

private lemma hrd_mul {F G : ℝ → ℝ} {ξ : ℝ} {φ₁ dφ₁ φ₂ dφ₂ : ℝ → ℝ → ℝ}
    (h1 : HasRiccatiDeriv F G ξ φ₁ dφ₁) (h2 : HasRiccatiDeriv F G ξ φ₂ dφ₂) :
    HasRiccatiDeriv F G ξ
      (fun f g ↦ φ₁ f g * φ₂ f g) (fun f g ↦ dφ₁ f g * φ₂ f g + φ₁ f g * dφ₂ f g) :=
  h1.mul h2

private lemma hrd_pow {F G : ℝ → ℝ} {ξ : ℝ} (n : ℕ) {φ dφ : ℝ → ℝ → ℝ}
    (h : HasRiccatiDeriv F G ξ φ dφ) :
    HasRiccatiDeriv F G ξ
      (fun f g ↦ (φ f g) ^ n) (fun f g ↦ (n : ℝ) * (φ f g) ^ (n - 1) * dφ f g) :=
  h.pow n

private lemma kdvPolyU_hasDerivAt {p q r a₀ a₁ b₁ a₂ b₂ : ℝ} {F G : ℝ → ℝ} {ξ : ℝ}
    (hF : HasDerivAt F (p * F ξ * G ξ) ξ)
    (hG : HasDerivAt G (q + p * G ξ ^ 2 - r * F ξ) ξ) :
    HasDerivAt (kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G) (kdvPolyU1 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ)) ξ := by
  have h0 :=
    hrd_add
      (hrd_add
        (hrd_add (hrd_add (hrd_const a₀) (hrd_const_mul a₁ (hrd_varF hF)))
          (hrd_const_mul b₁ (hrd_varG hG)))
        (hrd_const_mul a₂ (hrd_pow 2 (hrd_varF hF))))
      (hrd_const_mul b₂ (hrd_mul (hrd_varF hF) (hrd_varG hG)))
  rw [kdvAnsatz_def]
  have heqfn : (fun x ↦ (fun f g ↦ a₀ + a₁ * f + b₁ * g + a₂ * f ^ 2 + b₂ * (f * g)) (F x) (G x)) =
      (fun ξ ↦ a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * F ξ ^ 2 + b₂ * F ξ * G ξ) := by
    ext x; dsimp only; rw [mul_assoc]
  rw [← heqfn]
  exact h0.congr_deriv (by dsimp [kdvPolyU1]; ring)

private lemma kdvPolyU1_hasDerivAt {p q r a₁ b₁ a₂ b₂ : ℝ} {F G : ℝ → ℝ} {ξ : ℝ}
    (hF : HasDerivAt F (p * F ξ * G ξ) ξ)
    (hG : HasDerivAt G (q + p * G ξ ^ 2 - r * F ξ) ξ) :
    HasDerivAt (fun x ↦ kdvPolyU1 p q r a₁ b₁ a₂ b₂ (F x) (G x))
      (kdvPolyU2 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ)) ξ := by
  have hf := hrd_varF hF
  have hg := hrd_varG hG
  have hdf := hrd_mul (hrd_const_mul p hf) hg
  have hdg := hrd_sub (hrd_add (hrd_const q) (hrd_const_mul p (hrd_pow 2 hg))) (hrd_const_mul r hf)
  refine (hrd_add
    (hrd_add
      (hrd_add (hrd_const_mul a₁ hdf) (hrd_const_mul b₁ hdg))
      (hrd_const_mul a₂ (hrd_mul (hrd_const_mul 2 (hrd_pow 1 hf)) hdf)))
    (hrd_const_mul b₂ (hrd_add (hrd_mul hdf hg) (hrd_mul hf hdg)))).congr_deriv ?_
  dsimp [kdvPolyU2]; ring

private lemma kdvPolyU2_hasDerivAt {p q r a₁ b₁ a₂ b₂ : ℝ} {F G : ℝ → ℝ} {ξ : ℝ}
    (hF : HasDerivAt F (p * F ξ * G ξ) ξ)
    (hG : HasDerivAt G (q + p * G ξ ^ 2 - r * F ξ) ξ) :
    HasDerivAt (fun x ↦ kdvPolyU2 p q r a₁ b₁ a₂ b₂ (F x) (G x))
      (kdvPolyU3 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ)) ξ := by
  have hf := hrd_varF hF
  have hg := hrd_varG hG
  have hdf := hrd_mul (hrd_const_mul p hf) hg
  have hdg := hrd_sub (hrd_add (hrd_const q) (hrd_const_mul p (hrd_pow 2 hg))) (hrd_const_mul r hf)
  have hd2f := hrd_add (hrd_mul (hrd_const_mul p hdf) hg) (hrd_mul (hrd_const_mul p hf) hdg)
  have hd2g := hrd_sub (hrd_const_mul p (hrd_mul (hrd_const_mul 2 (hrd_pow 1 hg)) hdg))
    (hrd_const_mul r hdf)
  refine (hrd_add
    (hrd_add
      (hrd_add (hrd_const_mul a₁ hd2f) (hrd_const_mul b₁ hd2g))
      (hrd_const_mul a₂ (hrd_const_mul 2
        (hrd_add (hrd_mul (hrd_mul (hrd_const_mul 1 (hrd_pow 0 hf)) hdf) hdf)
          (hrd_mul (hrd_pow 1 hf) hd2f)))))
    (hrd_const_mul b₂
      (hrd_add (hrd_add (hrd_mul hd2f hg) (hrd_mul hdf hdg))
        (hrd_add (hrd_mul hdf hdg) (hrd_mul hf hd2g))))).congr_deriv ?_
  dsimp [kdvPolyU3]; ring

/-- Master ODE reduction lemma for `kdvAnsatz` under $G^2 = -q/p + (2r/p) F + c_2 F^2$ when
the reduced polynomial coefficients in $F^i G^j$ vanish. -/
private lemma kdvTravelingODE_of_standard_coeffs {p q r ω a₀ a₁ b₁ a₂ b₂ c₂ : ℝ} (hp : p ≠ 0)
    {F G : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hPR : IsProjectiveRiccatiSol p q r F G S)
    (hquad : ∀ ξ ∈ S, (G ξ) ^ 2 = -q / p + 2 * r / p * F ξ + c₂ * (F ξ) ^ 2)
    (he_f1g0 : -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
      6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0)
    (he_f1g1 : -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r -
      6 * b₁ * b₂ * q = 0)
    (he20 : 6 * a₀ * b₁ * c₂ * p + 12 * a₀ * b₂ * (2 * r / p) * p - 6 * a₀ * b₂ * r +
      12 * a₁ * b₁ * (2 * r / p) * p - 6 * a₁ * b₁ * r + 18 * a₁ * b₂ * (-q / p) * p +
      6 * a₁ * b₂ * q + 18 * a₂ * b₁ * (-q / p) * p + 6 * a₂ * b₁ * q +
      6 * b₁ * (-q / p) * c₂ * p ^ 3 + 2 * b₁ * (2 * r / p) ^ 2 * p ^ 3 -
      3 * b₁ * (2 * r / p) * p ^ 2 * r + 2 * b₁ * c₂ * p ^ 2 * q - b₁ * c₂ * p * ω +
      b₁ * p * r ^ 2 + 16 * b₂ * (-q / p) * (2 * r / p) * p ^ 3 -
      8 * b₂ * (-q / p) * p ^ 2 * r + 6 * b₂ * (2 * r / p) * p ^ 2 * q -
      2 * b₂ * (2 * r / p) * p * ω - 3 * b₂ * p * q * r + b₂ * r * ω = 0)
    (he21 : 12 * a₀ * a₂ * p + 6 * a₁ ^ 2 * p + 4 * a₁ * (2 * r / p) * p ^ 3 -
      2 * a₁ * p ^ 2 * r + 12 * a₂ * (-q / p) * p ^ 3 + 4 * a₂ * p ^ 2 * q -
      2 * a₂ * p * ω + 6 * b₁ ^ 2 * c₂ * p + 18 * b₁ * b₂ * (2 * r / p) * p -
      12 * b₁ * b₂ * r + 12 * b₂ ^ 2 * (-q / p) * p + 6 * b₂ ^ 2 * q = 0)
    (he30 : 12 * a₀ * b₂ * c₂ * p + 12 * a₁ * b₁ * c₂ * p + 18 * a₁ * b₂ * (2 * r / p) * p -
      6 * a₁ * b₂ * r + 18 * a₂ * b₁ * (2 * r / p) * p - 6 * a₂ * b₁ * r +
      24 * a₂ * b₂ * (-q / p) * p + 6 * a₂ * b₂ * q + 8 * b₁ * (2 * r / p) * c₂ * p ^ 3 -
      4 * b₁ * c₂ * p ^ 2 * r + 28 * b₂ * (-q / p) * c₂ * p ^ 3 +
      12 * b₂ * (2 * r / p) ^ 2 * p ^ 3 - 10 * b₂ * (2 * r / p) * p ^ 2 * r +
      8 * b₂ * c₂ * p ^ 2 * q - 2 * b₂ * c₂ * p * ω + 2 * b₂ * p * r ^ 2 = 0)
    (he31 : 18 * a₁ * a₂ * p + 6 * a₁ * c₂ * p ^ 3 + 18 * a₂ * (2 * r / p) * p ^ 3 -
      6 * a₂ * p ^ 2 * r + 18 * b₁ * b₂ * c₂ * p + 12 * b₂ ^ 2 * (2 * r / p) * p -
      6 * b₂ ^ 2 * r = 0)
    (he40 : 18 * a₁ * b₂ * c₂ * p + 18 * a₂ * b₁ * c₂ * p + 24 * a₂ * b₂ * (2 * r / p) * p -
      6 * a₂ * b₂ * r + 6 * b₁ * c₂ ^ 2 * p ^ 3 + 36 * b₂ * (2 * r / p) * c₂ * p ^ 3 -
      12 * b₂ * c₂ * p ^ 2 * r = 0)
    (he41 : 12 * a₂ ^ 2 * p + 24 * a₂ * c₂ * p ^ 3 + 12 * b₂ ^ 2 * c₂ * p = 0)
    (he50 : 24 * a₂ * b₂ * c₂ * p + 24 * b₂ * c₂ ^ 2 * p ^ 3 = 0) :
    IsKdVTravelingODE ω (kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G) S := by
  let c₀ := -q / p
  let c₁ := 2 * r / p
  have hc0 : c₀ * p + q = 0 := by dsimp [c₀]; field_simp; ring
  have he10 : 6 * a₀ * b₁ * c₁ * p - 6 * a₀ * b₁ * r + 12 * a₀ * b₂ * c₀ * p + 6 * a₀ * b₂ * q +
      12 * a₁ * b₁ * c₀ * p + 6 * a₁ * b₁ * q + 2 * b₁ * c₀ * c₁ * p ^ 3 -
      2 * b₁ * c₀ * p ^ 2 * r + b₁ * c₁ * p ^ 2 * q - b₁ * c₁ * p * ω - b₁ * p * q * r +
      b₁ * r * ω + 4 * b₂ * c₀ ^ 2 * p ^ 3 + 4 * b₂ * c₀ * p ^ 2 * q - 2 * b₂ * c₀ * p * ω +
      b₂ * p * q ^ 2 - b₂ * q * ω = 0 := by
    dsimp [c₀, c₁]
    calc _ = -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
          6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q := by field_simp; ring
      _ = 0 := he_f1g0
  have he11 : 6 * a₀ * a₁ * p + 2 * a₁ * c₀ * p ^ 3 + a₁ * p ^ 2 * q - a₁ * p * ω +
      6 * b₁ ^ 2 * c₁ * p - 6 * b₁ ^ 2 * r + 18 * b₁ * b₂ * c₀ * p + 12 * b₁ * b₂ * q = 0 := by
    dsimp [c₀, c₁]
    calc _ = -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p +
          6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q := by field_simp; ring
      _ = 0 := he_f1g1
  let u := kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G
  intro ξ hξ
  obtain ⟨hF, hG⟩ := isProjectiveRiccatiSol_iff.mp hPR ξ hξ
  have hd1 : HasDerivAt u (kdvPolyU1 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ)) ξ :=
    kdvPolyU_hasDerivAt hF hG
  have hev1 : deriv u =ᶠ[nhds ξ] (fun x ↦ kdvPolyU1 p q r a₁ b₁ a₂ b₂ (F x) (G x)) := by
    filter_upwards [hS.mem_nhds hξ] with x hx
    obtain ⟨hFx, hGx⟩ := isProjectiveRiccatiSol_iff.mp hPR x hx
    exact (kdvPolyU_hasDerivAt hFx hGx).deriv
  have hd2 : HasDerivAt (deriv u) (kdvPolyU2 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ)) ξ :=
    (kdvPolyU1_hasDerivAt hF hG).congr_of_eventuallyEq hev1
  have hev2 : (fun z ↦ deriv (deriv u) z) =ᶠ[nhds ξ]
      (fun x ↦ kdvPolyU2 p q r a₁ b₁ a₂ b₂ (F x) (G x)) := by
    filter_upwards [hS.mem_nhds hξ] with z hz
    have hloc : deriv u =ᶠ[nhds z] (fun x ↦ kdvPolyU1 p q r a₁ b₁ a₂ b₂ (F x) (G x)) := by
      filter_upwards [hS.mem_nhds hz] with x hx
      obtain ⟨hFx, hGx⟩ := isProjectiveRiccatiSol_iff.mp hPR x hx
      exact (kdvPolyU_hasDerivAt hFx hGx).deriv
    rw [hloc.deriv_eq]
    obtain ⟨hFz, hGz⟩ := isProjectiveRiccatiSol_iff.mp hPR z hz
    exact (kdvPolyU1_hasDerivAt hFz hGz).deriv
  have hd3 : HasDerivAt (fun z ↦ deriv (deriv u) z)
      (kdvPolyU3 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ)) ξ :=
    (kdvPolyU2_hasDerivAt hF hG).congr_of_eventuallyEq hev2
  refine ⟨kdvPolyU1 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ),
    kdvPolyU2 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ),
    kdvPolyU3 p q r a₁ b₁ a₂ b₂ (F ξ) (G ξ), hd1, hd2, hd3, ?_⟩
  have hg2 : (G ξ) ^ 2 = c₀ + c₁ * F ξ + c₂ * (F ξ) ^ 2 := hquad ξ hξ
  have hg3 : (G ξ) ^ 3 = (c₀ + c₁ * F ξ + c₂ * (F ξ) ^ 2) * G ξ := by
    calc (G ξ) ^ 3 = (G ξ) ^ 2 * G ξ := by ring
      _ = (c₀ + c₁ * F ξ + c₂ * (F ξ) ^ 2) * G ξ := by rw [hg2]
  have hg4 : (G ξ) ^ 4 = (c₀ + c₁ * F ξ + c₂ * (F ξ) ^ 2) ^ 2 := by
    calc (G ξ) ^ 4 = ((G ξ) ^ 2) ^ 2 := by ring
      _ = (c₀ + c₁ * F ξ + c₂ * (F ξ) ^ 2) ^ 2 := by rw [hg2]
  have hux : kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G ξ = kdvPolyU a₀ a₁ b₁ a₂ b₂ (F ξ) (G ξ) := by
    rw [kdvAnsatz_apply]; rfl
  rw [hux]
  dsimp only [kdvPolyU, kdvPolyU1, kdvPolyU2, kdvPolyU3]
  ring_nf
  rw [hg4, hg3, hg2]
  ring_nf
  dsimp only [c₀, c₁] at hc0 he10 he11 ⊢
  linear_combination (norm := (field_simp; ring))
    (-b₁ * (6 * a₀ - ω + 6 * b₁ * G ξ + 6 * (-q / p) * p ^ 2 + 2 * p * q)) * hc0 +
    (F ξ) * he10 + (F ξ * G ξ) * he11 +
    (F ξ) ^ 2 * he20 + ((F ξ) ^ 2 * G ξ) * he21 +
    (F ξ) ^ 3 * he30 + ((F ξ) ^ 3 * G ξ) * he31 +
    (F ξ) ^ 4 * he40 + ((F ξ) ^ 4 * G ξ) * he41 +
    (F ξ) ^ 5 * he50

/-! ### Algebraic determining systems (1)–(4) (`SD39.tex` lines 238–418) -/

/-- Algebraic determining system for Case (1) (`SD39.tex` lines 238–246). -/
@[nolint defsWithUnderscore]
def KdVSystem1 (p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  12 * a₂ ^ 2 * p = 0 ∧
  42 * a₂ * b₂ * r = 0 ∧
  30 * a₂ * p ^ 2 * r + 18 * a₁ * a₂ * p + 18 * b₂ ^ 2 * r = 0 ∧
  30 * b₂ * p * r ^ 2 + 30 * a₁ * b₂ * r + 30 * a₂ * b₁ * r - 18 * a₂ * b₂ * q = 0 ∧
  -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
  -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
    6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0 ∧
  3 * b₁ * p * r ^ 2 - 15 * b₂ * p * q * r + 18 * a₀ * b₂ * r + 18 * a₁ * b₁ * r -
    12 * a₁ * b₂ * q - 12 * a₂ * b₁ * q - 3 * ω * b₂ * r = 0 ∧
  6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q + 12 * a₀ * a₂ * p + 6 * a₁ ^ 2 * p -
    2 * ω * a₂ * p + 24 * b₁ * b₂ * r - 6 * b₂ ^ 2 * q = 0

/-- Unfolding lemma for `KdVSystem1`. -/
@[simp] theorem kdvSystem1_iff {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} :
    KdVSystem1 p q r ω a₀ a₁ b₁ a₂ b₂ ↔
      12 * a₂ ^ 2 * p = 0 ∧
      42 * a₂ * b₂ * r = 0 ∧
      30 * a₂ * p ^ 2 * r + 18 * a₁ * a₂ * p + 18 * b₂ ^ 2 * r = 0 ∧
      30 * b₂ * p * r ^ 2 + 30 * a₁ * b₂ * r + 30 * a₂ * b₁ * r - 18 * a₂ * b₂ * q = 0 ∧
      -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
      -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
        6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0 ∧
      3 * b₁ * p * r ^ 2 - 15 * b₂ * p * q * r + 18 * a₀ * b₂ * r + 18 * a₁ * b₁ * r -
        12 * a₁ * b₂ * q - 12 * a₂ * b₁ * q - 3 * ω * b₂ * r = 0 ∧
      6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q + 12 * a₀ * a₂ * p + 6 * a₁ ^ 2 * p -
        2 * ω * a₂ * p + 24 * b₁ * b₂ * r - 6 * b₂ ^ 2 * q = 0 := by
  unfold KdVSystem1; rfl

/-- Step 3 reduction for Case (1): under (`eq2:3`), (`eq2:5`), and `KdVSystem1`, the ansatz
(`eq3:3`) solves the traveling-wave KdV ODE (`eq3:2`). -/
theorem kdvTravelingODE_of_system1 {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} (hp : p ≠ 0)
    {F G : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hPR : IsProjectiveRiccatiSol p q r F G S)
    (hsq : ∀ ξ ∈ S, (G ξ) ^ 2 = -q / p + 2 * r / p * F ξ)
    (hsys : KdVSystem1 p q r ω a₀ a₁ b₁ a₂ b₂) :
    IsKdVTravelingODE ω (kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G) S := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hsys
  refine kdvTravelingODE_of_standard_coeffs (c₂ := 0) hp hS hPR
    (fun ξ hξ ↦ by rw [hsq ξ hξ]; ring) e6 e5 ?_ ?_ ?_ ?_ ?_ ?_ (by ring)
  · calc _ = 3 * b₁ * p * r ^ 2 - 15 * b₂ * p * q * r + 18 * a₀ * b₂ * r + 18 * a₁ * b₁ * r -
          12 * a₁ * b₂ * q - 12 * a₂ * b₁ * q - 3 * ω * b₂ * r := by field_simp; ring
      _ = 0 := e7
  · calc _ = 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q + 12 * a₀ * a₂ * p + 6 * a₁ ^ 2 * p -
          2 * ω * a₂ * p + 24 * b₁ * b₂ * r - 6 * b₂ ^ 2 * q := by field_simp; ring
      _ = 0 := e8
  · calc _ = 30 * b₂ * p * r ^ 2 + 30 * a₁ * b₂ * r + 30 * a₂ * b₁ * r -
          18 * a₂ * b₂ * q := by field_simp; ring
      _ = 0 := e4
  · calc _ = 30 * a₂ * p ^ 2 * r + 18 * a₁ * a₂ * p + 18 * b₂ ^ 2 * r := by field_simp; ring
      _ = 0 := e3
  · calc _ = 42 * a₂ * b₂ * r := by field_simp; ring
      _ = 0 := e2
  · calc _ = 12 * a₂ ^ 2 * p := by ring
      _ = 0 := e1

/-- Algebraic determining system for Case (2) (`SD39.tex` lines 274–291). -/
@[nolint defsWithUnderscore]
def KdVSystem2 (p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  -576 * a₂ * b₂ * r ^ 2 / (25 * q) + 13824 * b₂ * p * r ^ 4 / (625 * q ^ 2) = 0 ∧
  -288 * b₂ ^ 2 * r ^ 2 / (25 * q) - 576 * a₂ * p ^ 2 * r ^ 2 / (25 * q) + 12 * a₂ ^ 2 * p = 0 ∧
  18 * a₂ * a₁ * p - 144 * a₁ * p ^ 2 * r ^ 2 / (25 * q) - 432 * b₁ * b₂ * r ^ 2 / (25 * q) +
    18 * b₂ ^ 2 * r + 30 * a₂ * p ^ 2 * r = 0 ∧
  -432 * b₂ * a₁ * r ^ 2 / (25 * q) - 432 * b₁ * a₂ * r ^ 2 / (25 * q) +
    3456 * b₁ * p * r ^ 4 / (625 * q ^ 2) - 288 * b₂ * p * r ^ 3 / (5 * q) +
    42 * a₂ * b₂ * r = 0 ∧
  -2 * ω * a₂ * p + 12 * a₀ * a₂ * p + 24 * b₁ * b₂ * r - 144 * b₁ ^ 2 * r ^ 2 / (25 * q) +
    6 * a₁ ^ 2 * p - 6 * b₂ ^ 2 * q + 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q = 0 ∧
  48 * ω * b₂ * r ^ 2 / (25 * q) - 288 * b₁ * a₁ * r ^ 2 / (25 * q) -
    288 * a₀ * b₂ * r ^ 2 / (25 * q) - 288 * b₁ * p * r ^ 3 / (25 * q) +
    246 * b₂ * p * r ^ 2 / 5 - 18 * a₂ * b₂ * q + 30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r = 0 ∧
  24 * ω * b₁ * r ^ 2 / (25 * q) - 144 * a₀ * b₁ * r ^ 2 / (25 * q) +
    171 * b₁ * p * r ^ 2 / 25 - 15 * b₂ * r * p * q - 3 * ω * b₂ * r -
    12 * a₂ * b₁ * q - 12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r = 0 ∧
  -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
  -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
    6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0

/-- Unfolding lemma for `KdVSystem2`. -/
@[simp] theorem kdvSystem2_iff {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} :
    KdVSystem2 p q r ω a₀ a₁ b₁ a₂ b₂ ↔
      -576 * a₂ * b₂ * r ^ 2 / (25 * q) + 13824 * b₂ * p * r ^ 4 / (625 * q ^ 2) = 0 ∧
      -288 * b₂ ^ 2 * r ^ 2 / (25 * q) - 576 * a₂ * p ^ 2 * r ^ 2 / (25 * q) +
        12 * a₂ ^ 2 * p = 0 ∧
      18 * a₂ * a₁ * p - 144 * a₁ * p ^ 2 * r ^ 2 / (25 * q) -
        432 * b₁ * b₂ * r ^ 2 / (25 * q) + 18 * b₂ ^ 2 * r + 30 * a₂ * p ^ 2 * r = 0 ∧
      -432 * b₂ * a₁ * r ^ 2 / (25 * q) - 432 * b₁ * a₂ * r ^ 2 / (25 * q) +
        3456 * b₁ * p * r ^ 4 / (625 * q ^ 2) - 288 * b₂ * p * r ^ 3 / (5 * q) +
        42 * a₂ * b₂ * r = 0 ∧
      -2 * ω * a₂ * p + 12 * a₀ * a₂ * p + 24 * b₁ * b₂ * r - 144 * b₁ ^ 2 * r ^ 2 / (25 * q) +
        6 * a₁ ^ 2 * p - 6 * b₂ ^ 2 * q + 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q = 0 ∧
      48 * ω * b₂ * r ^ 2 / (25 * q) - 288 * b₁ * a₁ * r ^ 2 / (25 * q) -
        288 * a₀ * b₂ * r ^ 2 / (25 * q) - 288 * b₁ * p * r ^ 3 / (25 * q) +
        246 * b₂ * p * r ^ 2 / 5 - 18 * a₂ * b₂ * q + 30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r = 0 ∧
      24 * ω * b₁ * r ^ 2 / (25 * q) - 144 * a₀ * b₁ * r ^ 2 / (25 * q) +
        171 * b₁ * p * r ^ 2 / 25 - 15 * b₂ * r * p * q - 3 * ω * b₂ * r -
        12 * a₂ * b₁ * q - 12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r = 0 ∧
      -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
      -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
        6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0 := by
  unfold KdVSystem2; rfl

/-- Step 3 reduction for Case (2): under (`eq2:3`), (`eq2:7`), and `KdVSystem2`, the ansatz
(`eq3:3`) solves the traveling-wave KdV ODE (`eq3:2`). -/
theorem kdvTravelingODE_of_system2 {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {F G : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hPR : IsProjectiveRiccatiSol p q r F G S)
    (hsq : ∀ ξ ∈ S, (G ξ) ^ 2 = -q / p + 2 * r / p * F ξ - 24 * r ^ 2 / (25 * p * q) * (F ξ) ^ 2)
    (hsys : KdVSystem2 p q r ω a₀ a₁ b₁ a₂ b₂) :
    IsKdVTravelingODE ω (kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G) S := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hsys
  refine kdvTravelingODE_of_standard_coeffs
    (c₂ := -24 * r ^ 2 / (25 * p * q)) hp hS hPR
    (fun ξ hξ ↦ by rw [hsq ξ hξ]; ring) e9 e8 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · calc _ = 24 * ω * b₁ * r ^ 2 / (25 * q) - 144 * a₀ * b₁ * r ^ 2 / (25 * q) +
          171 * b₁ * p * r ^ 2 / 25 - 15 * b₂ * r * p * q - 3 * ω * b₂ * r -
          12 * a₂ * b₁ * q - 12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r +
          18 * a₀ * b₂ * r := by field_simp; ring
      _ = 0 := e7
  · calc _ = -2 * ω * a₂ * p + 12 * a₀ * a₂ * p + 24 * b₁ * b₂ * r -
          144 * b₁ ^ 2 * r ^ 2 / (25 * q) + 6 * a₁ ^ 2 * p - 6 * b₂ ^ 2 * q +
          6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q := by field_simp; ring
      _ = 0 := e5
  · calc _ = 48 * ω * b₂ * r ^ 2 / (25 * q) - 288 * b₁ * a₁ * r ^ 2 / (25 * q) -
          288 * a₀ * b₂ * r ^ 2 / (25 * q) - 288 * b₁ * p * r ^ 3 / (25 * q) +
          246 * b₂ * p * r ^ 2 / 5 - 18 * a₂ * b₂ * q + 30 * a₂ * b₁ * r +
          30 * a₁ * b₂ * r := by field_simp; ring
      _ = 0 := e6
  · calc _ = 18 * a₂ * a₁ * p - 144 * a₁ * p ^ 2 * r ^ 2 / (25 * q) -
          432 * b₁ * b₂ * r ^ 2 / (25 * q) + 18 * b₂ ^ 2 * r +
          30 * a₂ * p ^ 2 * r := by field_simp; ring
      _ = 0 := e3
  · calc _ = -432 * b₂ * a₁ * r ^ 2 / (25 * q) - 432 * b₁ * a₂ * r ^ 2 / (25 * q) +
          3456 * b₁ * p * r ^ 4 / (625 * q ^ 2) - 288 * b₂ * p * r ^ 3 / (5 * q) +
          42 * a₂ * b₂ * r := by field_simp; ring
      _ = 0 := e4
  · calc _ = -288 * b₂ ^ 2 * r ^ 2 / (25 * q) - 576 * a₂ * p ^ 2 * r ^ 2 / (25 * q) +
          12 * a₂ ^ 2 * p := by field_simp; ring
      _ = 0 := e2
  · calc _ = -576 * a₂ * b₂ * r ^ 2 / (25 * q) +
          13824 * b₂ * p * r ^ 4 / (625 * q ^ 2) := by field_simp; ring
      _ = 0 := e1

/-- Algebraic determining system for Case (3) (`SD39.tex` lines 327–344, with the four minor
$b_1, b_2$ coefficient misprints corrected to match $-\omega u' + 6 u u' + u''' = 0$). -/
@[nolint defsWithUnderscore]
def KdVSystem3 (p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  12 * a₂ ^ 2 * p -
    (48 * b₂ ^ 2 * r ^ 2 + 96 * a₂ * p ^ 2 * r ^ 2 + 12 * b₂ ^ 2 * r ^ 2 * q +
      24 * a₂ * p ^ 2 * r ^ 2 * q) / (q + 2) ^ 2 = 0 ∧
  (384 * b₂ * p * r ^ 4 + 24 * b₂ * p * r ^ 4 * q ^ 2 + 192 * b₂ * p * r ^ 4 * q) / (q + 2) ^ 4 -
    (96 * a₂ * b₂ * r ^ 2 + 24 * a₂ * b₂ * r ^ 2 * q) / (q + 2) ^ 2 = 0 ∧
  18 * a₂ * a₁ * p -
    (24 * a₁ * p ^ 2 * r ^ 2 + 72 * b₁ * b₂ * r ^ 2 + 6 * a₁ * p ^ 2 * r ^ 2 * q +
      18 * b₁ * b₂ * r ^ 2 * q) / (q + 2) ^ 2 + 18 * b₂ ^ 2 * r + 30 * a₂ * p ^ 2 * r = 0 ∧
  12 * a₀ * a₂ * p - 2 * ω * a₂ * p + 24 * b₁ * b₂ * r + 6 * a₁ ^ 2 * p - 6 * b₂ ^ 2 * q +
    6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q -
    (6 * b₁ ^ 2 * r ^ 2 * q + 24 * b₁ ^ 2 * r ^ 2) / (q + 2) ^ 2 = 0 ∧
  42 * a₂ * b₂ * r -
    (18 * b₂ * a₁ * r ^ 2 * q + 18 * b₁ * a₂ * r ^ 2 * q + 60 * b₂ * p * r ^ 3 * q +
      240 * b₂ * p * r ^ 3 + 72 * b₂ * a₁ * r ^ 2 + 72 * b₁ * a₂ * r ^ 2) / (q + 2) ^ 2 +
    (6 * b₁ * p * r ^ 4 * q ^ 2 + 48 * b₁ * p * r ^ 4 * q + 96 * b₁ * p * r ^ 4) /
      (q + 2) ^ 4 = 0 ∧
  (4 * b₁ * p * r ^ 2 * q ^ 2 + 16 * b₁ * p * r ^ 2 * q + 4 * ω * b₁ * r ^ 2 -
    24 * a₀ * b₁ * r ^ 2 + ω * b₁ * r ^ 2 * q - 6 * a₀ * b₁ * r ^ 2 * q) / (q + 2) ^ 2 -
    15 * b₂ * p * r * q + 3 * b₁ * p * r ^ 2 - 3 * ω * b₂ * r - 12 * a₂ * b₁ * q -
    12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r = 0 ∧
  (2 * ω * b₂ * r ^ 2 * q - 12 * b₁ * p * r ^ 3 * q - 12 * b₁ * a₁ * r ^ 2 * q -
    12 * a₀ * b₂ * r ^ 2 * q - 48 * b₁ * p * r ^ 3) / (q + 2) ^ 2 - 18 * a₂ * b₂ * q +
    30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r + 30 * b₂ * p * r ^ 2 +
    (20 * b₂ * p * r ^ 2 * q ^ 2 + 80 * b₂ * p * r ^ 2 * q + 8 * ω * b₂ * r ^ 2 -
      48 * b₁ * a₁ * r ^ 2 - 48 * a₀ * b₂ * r ^ 2) / (q + 2) ^ 2 = 0 ∧
  -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
  -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
    6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0

/-- Unfolding lemma for `KdVSystem3`. -/
@[simp] theorem kdvSystem3_iff {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} :
    KdVSystem3 p q r ω a₀ a₁ b₁ a₂ b₂ ↔
      12 * a₂ ^ 2 * p -
        (48 * b₂ ^ 2 * r ^ 2 + 96 * a₂ * p ^ 2 * r ^ 2 + 12 * b₂ ^ 2 * r ^ 2 * q +
          24 * a₂ * p ^ 2 * r ^ 2 * q) / (q + 2) ^ 2 = 0 ∧
      (384 * b₂ * p * r ^ 4 + 24 * b₂ * p * r ^ 4 * q ^ 2 + 192 * b₂ * p * r ^ 4 * q) /
        (q + 2) ^ 4 - (96 * a₂ * b₂ * r ^ 2 + 24 * a₂ * b₂ * r ^ 2 * q) / (q + 2) ^ 2 = 0 ∧
      18 * a₂ * a₁ * p -
        (24 * a₁ * p ^ 2 * r ^ 2 + 72 * b₁ * b₂ * r ^ 2 + 6 * a₁ * p ^ 2 * r ^ 2 * q +
          18 * b₁ * b₂ * r ^ 2 * q) / (q + 2) ^ 2 + 18 * b₂ ^ 2 * r + 30 * a₂ * p ^ 2 * r = 0 ∧
      12 * a₀ * a₂ * p - 2 * ω * a₂ * p + 24 * b₁ * b₂ * r + 6 * a₁ ^ 2 * p - 6 * b₂ ^ 2 * q +
        6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q -
        (6 * b₁ ^ 2 * r ^ 2 * q + 24 * b₁ ^ 2 * r ^ 2) / (q + 2) ^ 2 = 0 ∧
      42 * a₂ * b₂ * r -
        (18 * b₂ * a₁ * r ^ 2 * q + 18 * b₁ * a₂ * r ^ 2 * q + 60 * b₂ * p * r ^ 3 * q +
          240 * b₂ * p * r ^ 3 + 72 * b₂ * a₁ * r ^ 2 + 72 * b₁ * a₂ * r ^ 2) / (q + 2) ^ 2 +
        (6 * b₁ * p * r ^ 4 * q ^ 2 + 48 * b₁ * p * r ^ 4 * q + 96 * b₁ * p * r ^ 4) /
          (q + 2) ^ 4 = 0 ∧
      (4 * b₁ * p * r ^ 2 * q ^ 2 + 16 * b₁ * p * r ^ 2 * q + 4 * ω * b₁ * r ^ 2 -
        24 * a₀ * b₁ * r ^ 2 + ω * b₁ * r ^ 2 * q - 6 * a₀ * b₁ * r ^ 2 * q) / (q + 2) ^ 2 -
        15 * b₂ * p * r * q + 3 * b₁ * p * r ^ 2 - 3 * ω * b₂ * r - 12 * a₂ * b₁ * q -
        12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r = 0 ∧
      (2 * ω * b₂ * r ^ 2 * q - 12 * b₁ * p * r ^ 3 * q - 12 * b₁ * a₁ * r ^ 2 * q -
        12 * a₀ * b₂ * r ^ 2 * q - 48 * b₁ * p * r ^ 3) / (q + 2) ^ 2 - 18 * a₂ * b₂ * q +
        30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r + 30 * b₂ * p * r ^ 2 +
        (20 * b₂ * p * r ^ 2 * q ^ 2 + 80 * b₂ * p * r ^ 2 * q + 8 * ω * b₂ * r ^ 2 -
          48 * b₁ * a₁ * r ^ 2 - 48 * a₀ * b₂ * r ^ 2) / (q + 2) ^ 2 = 0 ∧
      -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
      -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
        6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0 := by
  unfold KdVSystem3; rfl

/-- Step 3 reduction for Case (3): under (`eq2:3`), (`eq2:9`), and `KdVSystem3`, the ansatz
(`eq3:3`) solves the traveling-wave KdV ODE (`eq3:2`). -/
theorem kdvTravelingODE_of_system3 {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} (hp : p ≠ 0) (hq2 : q + 2 ≠ 0)
    {F G : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hPR : IsProjectiveRiccatiSol p q r F G S)
    (hsq : ∀ ξ ∈ S, (G ξ) ^ 2 = -q / p + 2 * r / p * F ξ -
      r ^ 2 * (q + 4) / (p * (q + 2) ^ 2) * (F ξ) ^ 2)
    (hsys : KdVSystem3 p q r ω a₀ a₁ b₁ a₂ b₂) :
    IsKdVTravelingODE ω (kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G) S := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hsys
  refine kdvTravelingODE_of_standard_coeffs
    (c₂ := -r ^ 2 * (q + 4) / (p * (q + 2) ^ 2)) hp hS hPR
    (fun ξ hξ ↦ by rw [hsq ξ hξ]; ring) e9 e8 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · calc _ = (4 * b₁ * p * r ^ 2 * q ^ 2 + 16 * b₁ * p * r ^ 2 * q + 4 * ω * b₁ * r ^ 2 -
          24 * a₀ * b₁ * r ^ 2 + ω * b₁ * r ^ 2 * q - 6 * a₀ * b₁ * r ^ 2 * q) / (q + 2) ^ 2 -
          15 * b₂ * p * r * q + 3 * b₁ * p * r ^ 2 - 3 * ω * b₂ * r - 12 * a₂ * b₁ * q -
          12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r := by field_simp; ring
      _ = 0 := e6
  · calc _ = 12 * a₀ * a₂ * p - 2 * ω * a₂ * p + 24 * b₁ * b₂ * r + 6 * a₁ ^ 2 * p -
          6 * b₂ ^ 2 * q + 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q -
          (6 * b₁ ^ 2 * r ^ 2 * q + 24 * b₁ ^ 2 * r ^ 2) / (q + 2) ^ 2 := by field_simp; ring
      _ = 0 := e4
  · calc _ = (2 * ω * b₂ * r ^ 2 * q - 12 * b₁ * p * r ^ 3 * q - 12 * b₁ * a₁ * r ^ 2 * q -
          12 * a₀ * b₂ * r ^ 2 * q - 48 * b₁ * p * r ^ 3) / (q + 2) ^ 2 - 18 * a₂ * b₂ * q +
          30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r + 30 * b₂ * p * r ^ 2 +
          (20 * b₂ * p * r ^ 2 * q ^ 2 + 80 * b₂ * p * r ^ 2 * q + 8 * ω * b₂ * r ^ 2 -
            48 * b₁ * a₁ * r ^ 2 - 48 * a₀ * b₂ * r ^ 2) / (q + 2) ^ 2 := by field_simp; ring
      _ = 0 := e7
  · calc _ = 18 * a₂ * a₁ * p -
          (24 * a₁ * p ^ 2 * r ^ 2 + 72 * b₁ * b₂ * r ^ 2 + 6 * a₁ * p ^ 2 * r ^ 2 * q +
            18 * b₁ * b₂ * r ^ 2 * q) / (q + 2) ^ 2 +
          18 * b₂ ^ 2 * r + 30 * a₂ * p ^ 2 * r := by field_simp; ring
      _ = 0 := e3
  · calc _ = 42 * a₂ * b₂ * r -
          (18 * b₂ * a₁ * r ^ 2 * q + 18 * b₁ * a₂ * r ^ 2 * q + 60 * b₂ * p * r ^ 3 * q +
            240 * b₂ * p * r ^ 3 + 72 * b₂ * a₁ * r ^ 2 + 72 * b₁ * a₂ * r ^ 2) / (q + 2) ^ 2 +
          (6 * b₁ * p * r ^ 4 * q ^ 2 + 48 * b₁ * p * r ^ 4 * q + 96 * b₁ * p * r ^ 4) /
            (q + 2) ^ 4 := by field_simp; ring
      _ = 0 := e5
  · calc _ = 12 * a₂ ^ 2 * p -
          (48 * b₂ ^ 2 * r ^ 2 + 96 * a₂ * p ^ 2 * r ^ 2 + 12 * b₂ ^ 2 * r ^ 2 * q +
            24 * a₂ * p ^ 2 * r ^ 2 * q) / (q + 2) ^ 2 := by field_simp; ring
      _ = 0 := e1
  · calc _ = (384 * b₂ * p * r ^ 4 + 24 * b₂ * p * r ^ 4 * q ^ 2 +
          192 * b₂ * p * r ^ 4 * q) / (q + 2) ^ 4 -
          (96 * a₂ * b₂ * r ^ 2 + 24 * a₂ * b₂ * r ^ 2 * q) / (q + 2) ^ 2 := by field_simp; ring
      _ = 0 := e2

/-- Algebraic determining system for Case (4) (`SD39.tex` lines 395–418). -/
@[nolint defsWithUnderscore]
def KdVSystem4 (p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  -(24 * a₂ * p ^ 6 * r ^ 2 + 96 * a₂ * p ^ 4 * r ^ 2 + 12 * b₂ ^ 2 * p ^ 4 * r ^ 2 +
      48 * b₂ ^ 2 * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) + 12 * a₂ ^ 2 * p = 0 ∧
  -(24 * a₂ * b₂ * p ^ 4 * r ^ 2 + 96 * a₂ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) +
    (24 * b₂ * p ^ 9 * r ^ 4 + 192 * b₂ * p ^ 7 * r ^ 4 + 384 * b₂ * p ^ 5 * r ^ 4) /
      (q ^ 2 * (p ^ 2 + 2) ^ 4) = 0 ∧
  -(6 * a₁ * p ^ 6 * r ^ 2 + 24 * a₁ * p ^ 4 * r ^ 2 + 18 * b₁ * b₂ * p ^ 4 * r ^ 2 +
      72 * b₁ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) +
    30 * a₂ * p ^ 2 * r + 18 * b₂ ^ 2 * r + 18 * a₂ * a₁ * p = 0 ∧
  -(6 * b₁ ^ 2 * p ^ 4 * r ^ 2 + 24 * b₁ ^ 2 * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) -
    2 * ω * a₂ * p + 6 * a₁ ^ 2 * p + 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q +
    24 * b₂ * b₁ * r - 6 * b₂ ^ 2 * q + 12 * a₀ * a₂ * p = 0 ∧
  -(18 * b₂ * a₁ * p ^ 4 * r ^ 2 + 72 * b₂ * a₁ * p ^ 2 * r ^ 2 + 18 * b₁ * a₂ * p ^ 4 * r ^ 2 +
      72 * b₁ * a₂ * p ^ 2 * r ^ 2 + 60 * b₂ * p ^ 5 * r ^ 3 + 240 * b₂ * p ^ 3 * r ^ 3) /
      (q * (p ^ 2 + 2) ^ 2) + 42 * a₂ * b₂ * r +
    (6 * b₁ * p ^ 9 * r ^ 4 + 48 * b₁ * p ^ 7 * r ^ 4 + 96 * b₁ * p ^ 5 * r ^ 4) /
      (q ^ 2 * (p ^ 2 + 2) ^ 4) = 0 ∧
  (4 * b₁ * p ^ 5 * r ^ 2 + 16 * b₁ * p ^ 3 * r ^ 2) / (p ^ 2 + 2) ^ 2 -
    15 * b₂ * p * r * q + 3 * b₁ * r ^ 2 * p - 3 * ω * b₂ * r - 12 * a₂ * b₁ * q -
    12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r +
    (ω * b₁ * p ^ 4 * r ^ 2 + 4 * ω * b₁ * p ^ 2 * r ^ 2 - 6 * a₀ * b₁ * p ^ 4 * r ^ 2 -
      24 * a₀ * b₁ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) = 0 ∧
  (2 * ω * b₂ * p ^ 4 * r ^ 2 + 8 * ω * b₂ * p ^ 2 * r ^ 2 - 12 * b₁ * a₁ * p ^ 4 * r ^ 2 -
      48 * b₁ * a₁ * p ^ 2 * r ^ 2 - 12 * a₀ * b₂ * p ^ 4 * r ^ 2 -
      48 * a₀ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) -
    (12 * b₁ * p ^ 5 * r ^ 3 + 48 * b₁ * p ^ 3 * r ^ 3) / (q * (p ^ 2 + 2) ^ 2) +
    (20 * b₂ * p ^ 5 * r ^ 2 + 80 * b₂ * p ^ 3 * r ^ 2) / (p ^ 2 + 2) ^ 2 -
    18 * a₂ * b₂ * q + 30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r + 30 * b₂ * p * r ^ 2 = 0 ∧
  -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
  -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
    6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0

/-- Unfolding lemma for `KdVSystem4`. -/
@[simp] theorem kdvSystem4_iff {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} :
    KdVSystem4 p q r ω a₀ a₁ b₁ a₂ b₂ ↔
      -(24 * a₂ * p ^ 6 * r ^ 2 + 96 * a₂ * p ^ 4 * r ^ 2 + 12 * b₂ ^ 2 * p ^ 4 * r ^ 2 +
          48 * b₂ ^ 2 * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) + 12 * a₂ ^ 2 * p = 0 ∧
      -(24 * a₂ * b₂ * p ^ 4 * r ^ 2 + 96 * a₂ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) +
        (24 * b₂ * p ^ 9 * r ^ 4 + 192 * b₂ * p ^ 7 * r ^ 4 + 384 * b₂ * p ^ 5 * r ^ 4) /
          (q ^ 2 * (p ^ 2 + 2) ^ 4) = 0 ∧
      -(6 * a₁ * p ^ 6 * r ^ 2 + 24 * a₁ * p ^ 4 * r ^ 2 + 18 * b₁ * b₂ * p ^ 4 * r ^ 2 +
          72 * b₁ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) +
        30 * a₂ * p ^ 2 * r + 18 * b₂ ^ 2 * r + 18 * a₂ * a₁ * p = 0 ∧
      -(6 * b₁ ^ 2 * p ^ 4 * r ^ 2 + 24 * b₁ ^ 2 * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) -
        2 * ω * a₂ * p + 6 * a₁ ^ 2 * p + 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q +
        24 * b₂ * b₁ * r - 6 * b₂ ^ 2 * q + 12 * a₀ * a₂ * p = 0 ∧
      -(18 * b₂ * a₁ * p ^ 4 * r ^ 2 + 72 * b₂ * a₁ * p ^ 2 * r ^ 2 + 18 * b₁ * a₂ * p ^ 4 * r ^ 2 +
          72 * b₁ * a₂ * p ^ 2 * r ^ 2 + 60 * b₂ * p ^ 5 * r ^ 3 + 240 * b₂ * p ^ 3 * r ^ 3) /
          (q * (p ^ 2 + 2) ^ 2) + 42 * a₂ * b₂ * r +
        (6 * b₁ * p ^ 9 * r ^ 4 + 48 * b₁ * p ^ 7 * r ^ 4 + 96 * b₁ * p ^ 5 * r ^ 4) /
          (q ^ 2 * (p ^ 2 + 2) ^ 4) = 0 ∧
      (4 * b₁ * p ^ 5 * r ^ 2 + 16 * b₁ * p ^ 3 * r ^ 2) / (p ^ 2 + 2) ^ 2 -
        15 * b₂ * p * r * q + 3 * b₁ * r ^ 2 * p - 3 * ω * b₂ * r - 12 * a₂ * b₁ * q -
        12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r +
        (ω * b₁ * p ^ 4 * r ^ 2 + 4 * ω * b₁ * p ^ 2 * r ^ 2 - 6 * a₀ * b₁ * p ^ 4 * r ^ 2 -
          24 * a₀ * b₁ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) = 0 ∧
      (2 * ω * b₂ * p ^ 4 * r ^ 2 + 8 * ω * b₂ * p ^ 2 * r ^ 2 - 12 * b₁ * a₁ * p ^ 4 * r ^ 2 -
          48 * b₁ * a₁ * p ^ 2 * r ^ 2 - 12 * a₀ * b₂ * p ^ 4 * r ^ 2 -
          48 * a₀ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) -
        (12 * b₁ * p ^ 5 * r ^ 3 + 48 * b₁ * p ^ 3 * r ^ 3) / (q * (p ^ 2 + 2) ^ 2) +
        (20 * b₂ * p ^ 5 * r ^ 2 + 80 * b₂ * p ^ 3 * r ^ 2) / (p ^ 2 + 2) ^ 2 -
        18 * a₂ * b₂ * q + 30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r + 30 * b₂ * p * r ^ 2 = 0 ∧
      -a₁ * p ^ 2 * q + 6 * a₀ * a₁ * p - ω * a₁ * p + 6 * b₁ ^ 2 * r - 6 * b₁ * b₂ * q = 0 ∧
      -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
        6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0 := by
  unfold KdVSystem4; rfl

/-- Step 3 reduction for Case (4): under (`eq2:3`), repaired (`eq2:11`), and `KdVSystem4`, the
ansatz (`eq3:3`) solves the traveling-wave KdV ODE (`eq3:2`). -/
theorem kdvTravelingODE_of_system4 {p q r ω a₀ a₁ b₁ a₂ b₂ : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {F G : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hPR : IsProjectiveRiccatiSol p q r F G S)
    (hsq : ∀ ξ ∈ S, (G ξ) ^ 2 = -q / p + 2 * r / p * F ξ -
      p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2) * (F ξ) ^ 2)
    (hsys : KdVSystem4 p q r ω a₀ a₁ b₁ a₂ b₂) :
    IsKdVTravelingODE ω (kdvAnsatz a₀ a₁ b₁ a₂ b₂ F G) S := by
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hsys
  refine kdvTravelingODE_of_standard_coeffs
    (c₂ := -p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2)) hp hS hPR
    (fun ξ hξ ↦ by rw [hsq ξ hξ]; ring) e9 e8 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · calc _ = (4 * b₁ * p ^ 5 * r ^ 2 + 16 * b₁ * p ^ 3 * r ^ 2) / (p ^ 2 + 2) ^ 2 -
          15 * b₂ * p * r * q + 3 * b₁ * r ^ 2 * p - 3 * ω * b₂ * r - 12 * a₂ * b₁ * q -
          12 * a₁ * b₂ * q + 18 * a₁ * b₁ * r + 18 * a₀ * b₂ * r +
          (ω * b₁ * p ^ 4 * r ^ 2 + 4 * ω * b₁ * p ^ 2 * r ^ 2 - 6 * a₀ * b₁ * p ^ 4 * r ^ 2 -
            24 * a₀ * b₁ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) := by field_simp; ring
      _ = 0 := e6
  · calc _ = -(6 * b₁ ^ 2 * p ^ 4 * r ^ 2 + 24 * b₁ ^ 2 * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) -
          2 * ω * a₂ * p + 6 * a₁ ^ 2 * p + 6 * a₁ * p ^ 2 * r - 8 * a₂ * p ^ 2 * q +
          24 * b₂ * b₁ * r - 6 * b₂ ^ 2 * q + 12 * a₀ * a₂ * p := by field_simp; ring
      _ = 0 := e4
  · calc _ = (2 * ω * b₂ * p ^ 4 * r ^ 2 + 8 * ω * b₂ * p ^ 2 * r ^ 2 -
          12 * b₁ * a₁ * p ^ 4 * r ^ 2 - 48 * b₁ * a₁ * p ^ 2 * r ^ 2 -
          12 * a₀ * b₂ * p ^ 4 * r ^ 2 - 48 * a₀ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) -
          (12 * b₁ * p ^ 5 * r ^ 3 + 48 * b₁ * p ^ 3 * r ^ 3) / (q * (p ^ 2 + 2) ^ 2) +
          (20 * b₂ * p ^ 5 * r ^ 2 + 80 * b₂ * p ^ 3 * r ^ 2) / (p ^ 2 + 2) ^ 2 -
          18 * a₂ * b₂ * q + 30 * a₂ * b₁ * r + 30 * a₁ * b₂ * r + 30 * b₂ * p * r ^ 2 := by
          field_simp; ring
      _ = 0 := e7
  · calc _ = -(6 * a₁ * p ^ 6 * r ^ 2 + 24 * a₁ * p ^ 4 * r ^ 2 + 18 * b₁ * b₂ * p ^ 4 * r ^ 2 +
          72 * b₁ * b₂ * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) +
          30 * a₂ * p ^ 2 * r + 18 * b₂ ^ 2 * r + 18 * a₂ * a₁ * p := by field_simp; ring
      _ = 0 := e3
  · calc _ = -(18 * b₂ * a₁ * p ^ 4 * r ^ 2 + 72 * b₂ * a₁ * p ^ 2 * r ^ 2 +
          18 * b₁ * a₂ * p ^ 4 * r ^ 2 + 72 * b₁ * a₂ * p ^ 2 * r ^ 2 +
          60 * b₂ * p ^ 5 * r ^ 3 + 240 * b₂ * p ^ 3 * r ^ 3) / (q * (p ^ 2 + 2) ^ 2) +
          42 * a₂ * b₂ * r +
          (6 * b₁ * p ^ 9 * r ^ 4 + 48 * b₁ * p ^ 7 * r ^ 4 + 96 * b₁ * p ^ 5 * r ^ 4) /
            (q ^ 2 * (p ^ 2 + 2) ^ 4) := by field_simp; ring
      _ = 0 := e5
  · calc _ = -(24 * a₂ * p ^ 6 * r ^ 2 + 96 * a₂ * p ^ 4 * r ^ 2 + 12 * b₂ ^ 2 * p ^ 4 * r ^ 2 +
          48 * b₂ ^ 2 * p ^ 2 * r ^ 2) / (q * (p ^ 2 + 2) ^ 2) + 12 * a₂ ^ 2 * p := by
          field_simp; ring
      _ = 0 := e1
  · calc _ = -(24 * a₂ * b₂ * p ^ 4 * r ^ 2 + 96 * a₂ * b₂ * p ^ 2 * r ^ 2) /
          (q * (p ^ 2 + 2) ^ 2) +
          (24 * b₂ * p ^ 9 * r ^ 4 + 192 * b₂ * p ^ 7 * r ^ 4 + 384 * b₂ * p ^ 5 * r ^ 4) /
            (q ^ 2 * (p ^ 2 + 2) ^ 4) := by field_simp; ring
      _ = 0 := e2

/-! ### Algebraic parameter solutions (`eq3:4`, `eq3:6`, `eq3:8`, `eq3:11`) -/

/-- Closed-form parameter solution (`eq3:4`) for Case (1):
$a_0 = \frac{1}{6}(qp + \omega)$, $a_1 = -pr$, $a_2 = b_1 = b_2 = 0$. -/
theorem kdvSystem1_sol (p q r ω : ℝ) :
    KdVSystem1 p q r ω ((q * p + ω) / 6) (-p * r) 0 0 0 := by
  simp only [kdvSystem1_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Closed-form parameter solution (`eq3:6`) for Case (2) ($p q < 0$, $\varepsilon^2 = 1$). -/
theorem kdvSystem2_sol {p q r ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1) :
    KdVSystem2 p q r ω ((p * q + ω) / 6) (-p * r) 0
      (24 * p * r ^ 2 / (25 * q)) (2 * ε * p * r * Real.sqrt (-6 * p / (25 * q))) := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hsq : Real.sqrt (-6 * p / (25 * q)) ^ 2 = -6 * p / (25 * q) := by
    refine Real.sq_sqrt ?_
    have hnum : 0 ≤ -6 * p * q := by linarith
    have hden : 0 < 25 * q ^ 2 := by positivity
    have heq : -6 * p / (25 * q) = (-6 * p * q) / (25 * q ^ 2) := by field_simp
    rw [heq]
    exact div_nonneg hnum hden.le
  simp only [kdvSystem2_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · have hb2 : (2 * ε * p * r * Real.sqrt (-6 * p / (25 * q))) ^ 2 =
        4 * ε ^ 2 * p ^ 2 * r ^ 2 * Real.sqrt (-6 * p / (25 * q)) ^ 2 := by ring
    rw [hb2, hε, hsq]; field_simp; ring
  · have hb2 : (2 * ε * p * r * Real.sqrt (-6 * p / (25 * q))) ^ 2 =
        4 * ε ^ 2 * p ^ 2 * r ^ 2 * Real.sqrt (-6 * p / (25 * q)) ^ 2 := by ring
    rw [hb2, hε, hsq]; field_simp; ring
  · field_simp; ring
  · have hb2 : (2 * ε * p * r * Real.sqrt (-6 * p / (25 * q))) ^ 2 =
        4 * ε ^ 2 * p ^ 2 * r ^ 2 * Real.sqrt (-6 * p / (25 * q)) ^ 2 := by ring
    rw [hb2, hε, hsq]; field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- Closed-form parameter solution (`eq3:8`) for Case (3) ($q = -4$). -/
theorem kdvSystem3_sol (p r ω : ℝ) :
    KdVSystem3 p (-4) r ω (ω / 6 - 2 * p / 3) (-p * r) 0 0 0 := by
  simp only [kdvSystem3_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Closed-form parameter solution (`eq3:11`) for Case (4) ($p q < 0$, $\varepsilon^2 = 1$). -/
theorem kdvSystem4_sol {p q r ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1) :
    KdVSystem4 p q r ω ((q * p + ω) / 6) (-p * r) 0
      (p ^ 3 * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2))
      (ε * r * p ^ 2 / (p ^ 2 + 2) * Real.sqrt (-p * (p ^ 2 + 4) / q)) := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (-p * (p ^ 2 + 4) / q) ^ 2 = -p * (p ^ 2 + 4) / q := by
    refine Real.sq_sqrt ?_
    have h1 : 0 ≤ -p * q := by linarith
    have h2 : 0 ≤ p ^ 2 + 4 := by positivity
    have hden : 0 < q ^ 2 := by positivity
    have heq : -p * (p ^ 2 + 4) / q = (-p * q) * (p ^ 2 + 4) / q ^ 2 := by field_simp
    rw [heq]
    exact div_nonneg (mul_nonneg h1 h2) hden.le
  have hb2 : (ε * r * p ^ 2 / (p ^ 2 + 2) * Real.sqrt (-p * (p ^ 2 + 4) / q)) ^ 2 =
      ε ^ 2 * r ^ 2 * p ^ 4 / (p ^ 2 + 2) ^ 2 * Real.sqrt (-p * (p ^ 2 + 4) / q) ^ 2 := by
    rw [mul_pow, div_pow]
    ring
  simp only [kdvSystem4_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb2, hε, hsq]; field_simp; ring
  · field_simp; ring
  · rw [hb2, hε, hsq]; field_simp; ring
  · rw [hb2, hε, hsq]; field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-! ### Weierstrass-type traveling-wave KdV solutions (`eq3:5`, `eq3:7`, `eq3:10`, `eq3:12`) -/

private lemma isKdVTravelingODE_of_hasDerivAt {ω : ℝ} {u u1 u2 u3 : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hu1 : ∀ ξ ∈ S, HasDerivAt u (u1 ξ) ξ)
    (hu2 : ∀ ξ ∈ S, HasDerivAt u1 (u2 ξ) ξ)
    (hu3 : ∀ ξ ∈ S, HasDerivAt u2 (u3 ξ) ξ)
    (hode : ∀ ξ ∈ S, -ω * u1 ξ + 6 * u ξ * u1 ξ + u3 ξ = 0) :
    IsKdVTravelingODE ω u S := by
  intro ξ hξ
  have hd1 := hu1 ξ hξ
  have hev1 : deriv u =ᶠ[nhds ξ] u1 := by
    filter_upwards [hS.mem_nhds hξ] with x hx
    exact (hu1 x hx).deriv
  have hd2 := (hu2 ξ hξ).congr_of_eventuallyEq hev1
  have hev2 : (fun z ↦ deriv (deriv u) z) =ᶠ[nhds ξ] u2 := by
    filter_upwards [hS.mem_nhds hξ] with z hz
    have hloc : deriv u =ᶠ[nhds z] u1 := by
      filter_upwards [hS.mem_nhds hz] with x hx
      exact (hu1 x hx).deriv
    rw [hloc.deriv_eq]
    exact (hu2 z hz).deriv
  have hd3 := (hu3 ξ hξ).congr_of_eventuallyEq hev2
  exact ⟨_, _, _, hd1, hd2, hd3, hode ξ hξ⟩

/-- First Weierstrass-type KdV solution (`eq3:5`):
$u(x, t) = \frac{\omega}{6} - 2 w(x - \omega t)$. -/
@[nolint defsWithUnderscore]
def kdvWeierstrassSol1 (ω : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ω / 6 - 2 * w (x - ω * t)

/-- Definitional equation for `kdvWeierstrassSol1`. -/
lemma kdvWeierstrassSol1_def (ω : ℝ) (w : ℝ → ℝ) :
    kdvWeierstrassSol1 ω w = fun x t ↦ ω / 6 - 2 * w (x - ω * t) := by
  unfold kdvWeierstrassSol1; rfl

/-- Evaluation lemma for `kdvWeierstrassSol1`. -/
@[simp] lemma kdvWeierstrassSol1_apply (ω : ℝ) (w : ℝ → ℝ) (x t : ℝ) :
    kdvWeierstrassSol1 ω w x t = ω / 6 - 2 * w (x - ω * t) := by
  unfold kdvWeierstrassSol1; rfl

/-- Verification that `kdvWeierstrassSol1` (`eq3:5`) solves the KdV PDE (`eq3:1`). -/
theorem kdvWeierstrassSol1_isKdVLocalSol {g₂ g₃ ω : ℝ}
    {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : IsWeierstrassODE g₂ g₃ w S) :
    IsKdVLocalSol (kdvWeierstrassSol1 ω w) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S} := by
  let u : ℝ → ℝ := fun ξ ↦ ω / 6 - 2 * w ξ
  have hu1_at : ∀ ξ ∈ S, HasDerivAt u (-2 * deriv w ξ) ξ := by
    intro ξ hξ
    obtain ⟨hdiff, _, _⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    exact ((hdiff.hasDerivAt.const_mul 2).const_sub (ω / 6)).congr_deriv (by ring)
  have hu2_at : ∀ ξ ∈ S, HasDerivAt (fun x ↦ -2 * deriv w x)
      (-2 * (6 * (w ξ) ^ 2 - g₂ / 2)) ξ := by
    intro ξ hξ
    obtain ⟨_, hd2, _⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    exact hd2.const_mul (-2)
  have hu3_at : ∀ ξ ∈ S, HasDerivAt (fun x ↦ -2 * (6 * (w x) ^ 2 - g₂ / 2))
      (-24 * w ξ * deriv w ξ) ξ := by
    intro ξ hξ
    obtain ⟨hdiff, _, _⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    exact ((((hdiff.hasDerivAt.pow 2).const_mul 6).sub_const (g₂ / 2)).const_mul (-2)).congr_deriv
      (by ring)
  exact isKdVLocalSol_of_travelingWave hS (isKdVTravelingODE_of_hasDerivAt hS hu1_at hu2_at hu3_at
    (fun ξ _ ↦ by dsimp only [u]; ring))

private lemma isKdVTravelingODE_of_weierstrass_rat {g₂ g₃ ω a₂ a₁ a₀ c α β : ℝ}
    {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : IsWeierstrassODE g₂ g₃ w S)
    (hD : ∀ ξ ∈ S, α * w ξ + β ≠ 0)
    (hres : ∀ ξ ∈ S,
      let W := w ξ
      let Wp := deriv w ξ
      let D := α * W + β
      let P₀ := a₂ * W ^ 2 + a₁ * W + a₀ + c * Wp
      let dP₀ := (2 * a₂ * W + a₁) * Wp + c * (6 * W ^ 2 - g₂ / 2)
      let ddP₀ := 2 * a₂ * Wp ^ 2 + (2 * a₂ * W + a₁) * (6 * W ^ 2 - g₂ / 2) + 12 * c * W * Wp
      let dddP₀ := 6 * a₂ * Wp * (6 * W ^ 2 - g₂ / 2) + (2 * a₂ * W + a₁) * (12 * W * Wp) +
        12 * c * (Wp ^ 2 + W * (6 * W ^ 2 - g₂ / 2))
      let P₁ := dP₀ * D - 2 * α * Wp * P₀
      let dP₁ := ddP₀ * D - α * Wp * dP₀ - 2 * α * (6 * W ^ 2 - g₂ / 2) * P₀
      let ddP₁ := dddP₀ * D - 3 * α * (6 * W ^ 2 - g₂ / 2) * dP₀ - 24 * α * W * Wp * P₀
      let P₂ := dP₁ * D - 3 * α * Wp * P₁
      let dP₂ := ddP₁ * D - 2 * α * Wp * dP₁ - 3 * α * (6 * W ^ 2 - g₂ / 2) * P₁
      let P₃ := dP₂ * D - 4 * α * Wp * P₂
      (-ω * D ^ 2 + 6 * P₀) * P₁ + P₃ = 0) :
    IsKdVTravelingODE ω (fun ξ ↦
      (a₂ * (w ξ) ^ 2 + a₁ * w ξ + a₀ + c * deriv w ξ) / (α * w ξ + β) ^ 2) S := by
  let Dfn : ℝ → ℝ := fun x ↦ α * w x + β
  let P0fn : ℝ → ℝ := fun x ↦ a₂ * (w x) ^ 2 + a₁ * w x + a₀ + c * deriv w x
  let dP0fn : ℝ → ℝ := fun x ↦
    (2 * a₂ * w x + a₁) * deriv w x + c * (6 * (w x) ^ 2 - g₂ / 2)
  let ddP0fn : ℝ → ℝ := fun x ↦
    2 * a₂ * (deriv w x) ^ 2 + (2 * a₂ * w x + a₁) * (6 * (w x) ^ 2 - g₂ / 2) +
      12 * c * w x * deriv w x
  let dddP0fn : ℝ → ℝ := fun x ↦
    6 * a₂ * deriv w x * (6 * (w x) ^ 2 - g₂ / 2) + (2 * a₂ * w x + a₁) * (12 * w x * deriv w x) +
      12 * c * ((deriv w x) ^ 2 + w x * (6 * (w x) ^ 2 - g₂ / 2))
  let P1fn : ℝ → ℝ := fun x ↦ dP0fn x * Dfn x - 2 * α * deriv w x * P0fn x
  let dP1fn : ℝ → ℝ := fun x ↦
    ddP0fn x * Dfn x - α * deriv w x * dP0fn x - 2 * α * (6 * (w x) ^ 2 - g₂ / 2) * P0fn x
  let ddP1fn : ℝ → ℝ := fun x ↦
    dddP0fn x * Dfn x - 3 * α * (6 * (w x) ^ 2 - g₂ / 2) * dP0fn x -
      24 * α * w x * deriv w x * P0fn x
  let P2fn : ℝ → ℝ := fun x ↦ dP1fn x * Dfn x - 3 * α * deriv w x * P1fn x
  let dP2fn : ℝ → ℝ := fun x ↦
    ddP1fn x * Dfn x - 2 * α * deriv w x * dP1fn x - 3 * α * (6 * (w x) ^ 2 - g₂ / 2) * P1fn x
  let P3fn : ℝ → ℝ := fun x ↦ dP2fn x * Dfn x - 4 * α * deriv w x * P2fn x
  let u : ℝ → ℝ := fun x ↦ P0fn x / (Dfn x) ^ 2
  have hchain : ∀ ξ ∈ S,
      HasDerivAt P0fn (dP0fn ξ) ξ ∧ HasDerivAt P1fn (dP1fn ξ) ξ ∧ HasDerivAt P2fn (dP2fn ξ) ξ ∧
      HasDerivAt Dfn (α * deriv w ξ) ξ := by
    intro ξ hξ
    obtain ⟨hdiff, hd2, _⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
    have hD1 : HasDerivAt Dfn (α * deriv w ξ) ξ := (hd1.const_mul α).add_const β
    have hW2 : HasDerivAt (fun x ↦ 6 * (w x) ^ 2 - g₂ / 2) (12 * w ξ * deriv w ξ) ξ :=
      (((hd1.pow 2).const_mul 6).sub_const (g₂ / 2)).congr_deriv (by ring)
    have hP0 : HasDerivAt P0fn (dP0fn ξ) ξ :=
      (((((hd1.pow 2).const_mul a₂).add (hd1.const_mul a₁)).add_const a₀).add
        (hd2.const_mul c)).congr_deriv (by dsimp only [dP0fn]; ring)
    have hdP0 : HasDerivAt dP0fn (ddP0fn ξ) ξ :=
      ((((hd1.const_mul (2 * a₂)).add_const a₁).mul hd2).add (hW2.const_mul c)).congr_deriv
        (by dsimp only [ddP0fn]; ring)
    have hddP0 : HasDerivAt ddP0fn (dddP0fn ξ) ξ :=
      (((((hd2.pow 2).const_mul (2 * a₂)).add
        (((hd1.const_mul (2 * a₂)).add_const a₁).mul hW2)).add
        ((hd1.const_mul (12 * c)).mul hd2))).congr_deriv (by dsimp only [dddP0fn]; ring)
    have hP1 : HasDerivAt P1fn (dP1fn ξ) ξ :=
      ((hdP0.mul hD1).sub ((hd2.const_mul (2 * α)).mul hP0)).congr_deriv
        (by dsimp only [dP1fn]; ring)
    have hdP1 : HasDerivAt dP1fn (ddP1fn ξ) ξ :=
      (((hddP0.mul hD1).sub ((hd2.const_mul α).mul hdP0)).sub
        ((hW2.const_mul (2 * α)).mul hP0)).congr_deriv (by dsimp only [ddP1fn]; ring)
    have hP2 : HasDerivAt P2fn (dP2fn ξ) ξ :=
      ((hdP1.mul hD1).sub ((hd2.const_mul (3 * α)).mul hP1)).congr_deriv
        (by dsimp only [dP2fn]; ring)
    exact ⟨hP0, hP1, hP2, hD1⟩
  have hu1_at : ∀ ξ ∈ S, HasDerivAt u (P1fn ξ / (Dfn ξ) ^ 3) ξ := by
    intro ξ hξ
    obtain ⟨hP0, _, _, hD1⟩ := hchain ξ hξ
    have hDξ : Dfn ξ ≠ 0 := hD ξ hξ
    refine (hP0.div (hD1.pow 2) (pow_ne_zero 2 hDξ)).congr_deriv ?_
    dsimp only [Pi.pow_apply, P1fn]
    field_simp; ring
  have hu2_at : ∀ ξ ∈ S, HasDerivAt (fun x ↦ P1fn x / (Dfn x) ^ 3) (P2fn ξ / (Dfn ξ) ^ 4) ξ := by
    intro ξ hξ
    obtain ⟨_, hP1, _, hD1⟩ := hchain ξ hξ
    have hDξ : Dfn ξ ≠ 0 := hD ξ hξ
    refine (hP1.div (hD1.pow 3) (pow_ne_zero 3 hDξ)).congr_deriv ?_
    dsimp only [Pi.pow_apply, P2fn]
    field_simp; ring
  have hu3_at : ∀ ξ ∈ S, HasDerivAt (fun x ↦ P2fn x / (Dfn x) ^ 4) (P3fn ξ / (Dfn ξ) ^ 5) ξ := by
    intro ξ hξ
    obtain ⟨_, _, hP2, hD1⟩ := hchain ξ hξ
    have hDξ : Dfn ξ ≠ 0 := hD ξ hξ
    refine (hP2.div (hD1.pow 4) (pow_ne_zero 4 hDξ)).congr_deriv ?_
    dsimp only [Pi.pow_apply, P3fn]
    field_simp; ring
  refine isKdVTravelingODE_of_hasDerivAt hS hu1_at hu2_at hu3_at (fun ξ hξ ↦ ?_)
  have hDξ : Dfn ξ ≠ 0 := hD ξ hξ
  have hid : -ω * (P1fn ξ / (Dfn ξ) ^ 3) + 6 * u ξ * (P1fn ξ / (Dfn ξ) ^ 3) +
      P3fn ξ / (Dfn ξ) ^ 5 = ((-ω * (Dfn ξ) ^ 2 + 6 * P0fn ξ) * P1fn ξ + P3fn ξ) / (Dfn ξ) ^ 5 := by
    dsimp only [u]
    field_simp
  rw [hid, hres ξ hξ, zero_div]

/-- Second Weierstrass-type KdV solution (`eq3:7`):
$u(x, t) = \frac{9 (4 \omega w(\xi) + p^2 q^2) w(\xi) +
  p q (p^2 q^2 - 6 \varepsilon \sqrt{-6pq}\, w'(\xi))}{216 w(\xi)^2}$,
where $\xi = x - \omega t$. -/
@[nolint defsWithUnderscore]
def kdvWeierstrassSol2 (p q ω ε : ℝ) (w w' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  let ξ := x - ω * t
  (9 * (4 * ω * w ξ + p ^ 2 * q ^ 2) * w ξ +
    p * q * (p ^ 2 * q ^ 2 - 6 * ε * Real.sqrt (-6 * p * q) * w' ξ)) /
    (216 * (w ξ) ^ 2)

/-- Definitional equation for `kdvWeierstrassSol2`. -/
lemma kdvWeierstrassSol2_def (p q ω ε : ℝ) (w w' : ℝ → ℝ) :
    kdvWeierstrassSol2 p q ω ε w w' = fun x t ↦
      (9 * (4 * ω * w (x - ω * t) + p ^ 2 * q ^ 2) * w (x - ω * t) +
        p * q * (p ^ 2 * q ^ 2 - 6 * ε * Real.sqrt (-6 * p * q) * w' (x - ω * t))) /
        (216 * (w (x - ω * t)) ^ 2) := by
  unfold kdvWeierstrassSol2; rfl

/-- Evaluation lemma for `kdvWeierstrassSol2`. -/
@[simp] lemma kdvWeierstrassSol2_apply (p q ω ε : ℝ) (w w' : ℝ → ℝ) (x t : ℝ) :
    kdvWeierstrassSol2 p q ω ε w w' x t =
      (9 * (4 * ω * w (x - ω * t) + p ^ 2 * q ^ 2) * w (x - ω * t) +
        p * q * (p ^ 2 * q ^ 2 - 6 * ε * Real.sqrt (-6 * p * q) * w' (x - ω * t))) /
        (216 * (w (x - ω * t)) ^ 2) := by
  unfold kdvWeierstrassSol2; rfl

/-- Verification that `kdvWeierstrassSol2` (`eq3:7`) solves the KdV PDE (`eq3:1`). -/
theorem kdvWeierstrassSol2_isKdVLocalSol {p q ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1)
    {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q) w S)
    (hw0 : ∀ ξ ∈ S, w ξ ≠ 0) :
    IsKdVLocalSol (kdvWeierstrassSol2 p q ω ε w (deriv w)) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S} := by
  let c : ℝ := -p * q * ε * Real.sqrt (-6 * p * q) / 36
  have hc2 : c ^ 2 = -p ^ 3 * q ^ 3 / 216 := by
    have hnonneg : 0 ≤ -6 * p * q := by linarith
    dsimp only [c]
    rw [div_pow, mul_pow, mul_pow, mul_pow, hε, Real.sq_sqrt hnonneg]
    ring
  have hode := isKdVTravelingODE_of_weierstrass_rat
    (g₂ := weierstrassG2 p q) (g₃ := weierstrassG3 p q) (ω := ω)
    (a₂ := ω / 6) (a₁ := p ^ 2 * q ^ 2 / 24) (a₀ := p ^ 3 * q ^ 3 / 216) (c := c)
    (α := 1) (β := 0) hS hw (fun ξ hξ ↦ by simpa using hw0 ξ hξ) (fun ξ hξ ↦ by
      have hsq := (isWeierstrassODE_iff.mp hw ξ hξ).2.2
      simp only [weierstrassG2_apply, weierstrassG3_apply] at hsq ⊢
      generalize hW : w ξ = W at hsq ⊢
      generalize hWp : deriv w ξ = Wp at hsq ⊢
      linear_combination
        (-(-1296 * W ^ 3 * c + 9 * W * Wp * p ^ 2 * q ^ 2 + 9 * W * c * p ^ 2 * q ^ 2 +
          864 * Wp ^ 2 * c + 432 * Wp * c ^ 2 + 4 * Wp * p ^ 3 * q ^ 3) / 36) * hsq +
        (Wp * (12 * W + p * q) * (-36 * W ^ 2 + 3 * W * p * q + 2 * p ^ 2 * q ^ 2) / 36) * hc2)
  have heq : (fun ξ ↦ (ω / 6 * (w ξ) ^ 2 + p ^ 2 * q ^ 2 / 24 * w ξ +
      p ^ 3 * q ^ 3 / 216 + c * deriv w ξ) / (1 * w ξ + 0) ^ 2) =
      fun ξ ↦ (9 * (4 * ω * w ξ + p ^ 2 * q ^ 2) * w ξ +
        p * q * (p ^ 2 * q ^ 2 - 6 * ε * Real.sqrt (-6 * p * q) * deriv w ξ)) /
        (216 * (w ξ) ^ 2) := by
    ext ξ; dsimp only [c]; ring
  rw [heq] at hode
  exact isKdVLocalSol_of_travelingWave hS hode

/-- Third Weierstrass-type KdV solution (`eq3:10`, with $q = -4$):
$u(x, t) = \frac{\omega}{6} - \frac{2p}{3} -
  \frac{2p (p - 3 w(x - \omega t))}{2p + 3 w(x - \omega t)}$. -/
@[nolint defsWithUnderscore]
def kdvWeierstrassSol3 (p ω : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ω / 6 - 2 * p / 3 - 2 * p * (p - 3 * w (x - ω * t)) / (2 * p + 3 * w (x - ω * t))

/-- Definitional equation for `kdvWeierstrassSol3`. -/
lemma kdvWeierstrassSol3_def (p ω : ℝ) (w : ℝ → ℝ) :
    kdvWeierstrassSol3 p ω w = fun x t ↦
      ω / 6 - 2 * p / 3 - 2 * p * (p - 3 * w (x - ω * t)) / (2 * p + 3 * w (x - ω * t)) := by
  unfold kdvWeierstrassSol3; rfl

/-- Evaluation lemma for `kdvWeierstrassSol3`. -/
@[simp] lemma kdvWeierstrassSol3_apply (p ω : ℝ) (w : ℝ → ℝ) (x t : ℝ) :
    kdvWeierstrassSol3 p ω w x t =
      ω / 6 - 2 * p / 3 - 2 * p * (p - 3 * w (x - ω * t)) / (2 * p + 3 * w (x - ω * t)) := by
  unfold kdvWeierstrassSol3; rfl

/-- Verification that `kdvWeierstrassSol3` (`eq3:10`) solves the KdV PDE (`eq3:1`). -/
theorem kdvWeierstrassSol3_isKdVLocalSol {p ω : ℝ}
    {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : IsWeierstrassODE (weierstrassG2 p (-4)) (weierstrassG3 p (-4)) w S)
    (hden : ∀ ξ ∈ S, 2 * p + 3 * w ξ ≠ 0) :
    IsKdVLocalSol (kdvWeierstrassSol3 p ω w) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S} := by
  let u := fun ξ ↦ ω / 6 - 2 * p / 3 - 2 * p * (p - 3 * w ξ) / (2 * p + 3 * w ξ)
  have hu1_at : ∀ ξ ∈ S, HasDerivAt u
      (18 * p ^ 2 * deriv w ξ / (2 * p + 3 * w ξ) ^ 2) ξ := by
    intro ξ hξ
    obtain ⟨hdiff, _, _⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
    have hnum : HasDerivAt (fun x ↦ 2 * p * (p - 3 * w x))
        (2 * p * (-3 * deriv w ξ)) ξ :=
      (((hd1.const_mul 3).const_sub p).const_mul (2 * p)).congr_deriv (by ring)
    have hdenom : HasDerivAt (fun x ↦ 2 * p + 3 * w x) (3 * deriv w ξ) ξ :=
      (hd1.const_mul 3).const_add (2 * p)
    have hdiv := (hnum.div hdenom (hden ξ hξ)).const_sub (ω / 6 - 2 * p / 3)
    refine hdiv.congr_deriv ?_
    have hdξ := hden ξ hξ
    field_simp; ring
  have hu2_at : ∀ ξ ∈ S, HasDerivAt (fun x ↦ 18 * p ^ 2 * deriv w x / (2 * p + 3 * w x) ^ 2)
      (-4 * p ^ 2 * (p - 3 * w ξ) * (7 * p - 3 * w ξ) / (2 * p + 3 * w ξ) ^ 2) ξ := by
    intro ξ hξ
    obtain ⟨hdiff, hd2, hsq⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
    have hdξ := hden ξ hξ
    have hnum : HasDerivAt (fun x ↦ 18 * p ^ 2 * deriv w x)
        (18 * p ^ 2 * (6 * (w ξ) ^ 2 - weierstrassG2 p (-4) / 2)) ξ :=
      hd2.const_mul (18 * p ^ 2)
    have hdenom : HasDerivAt (fun x ↦ (2 * p + 3 * w x) ^ 2)
        (2 * (2 * p + 3 * w ξ) ^ 1 * (3 * deriv w ξ)) ξ :=
      ((hd1.const_mul 3).const_add (2 * p)).pow 2
    refine (hnum.div hdenom (pow_ne_zero 2 hdξ)).congr_deriv ?_
    simp only [weierstrassG2_apply, weierstrassG3_apply] at hsq ⊢
    rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hdξ))]
    have hrhs : -4 * p ^ 2 * (p - 3 * w ξ) * (7 * p - 3 * w ξ) /
        (2 * p + 3 * w ξ) ^ 2 * ((2 * p + 3 * w ξ) ^ 2) ^ 2 =
        -108 * p ^ 2 * (2 * p + 3 * w ξ) *
            (4 * (w ξ) ^ 3 - 4 / 3 * p ^ 2 * w ξ + 8 / 27 * p ^ 3) +
          p ^ 2 * (2 * p + 3 * w ξ) *
            (-24 * p ^ 3 - 36 * p ^ 2 * w ξ + 216 * p * (w ξ) ^ 2 + 324 * (w ξ) ^ 3) := by
      field_simp; ring
    rw [hrhs]
    linear_combination -108 * p ^ 2 * (2 * p + 3 * w ξ) * hsq
  have hu3_at : ∀ ξ ∈ S,
      HasDerivAt
        (fun x ↦ -4 * p ^ 2 * (p - 3 * w x) * (7 * p - 3 * w x) / (2 * p + 3 * w x) ^ 2)
        (72 * p ^ 3 * (5 * p - 6 * w ξ) * deriv w ξ / (2 * p + 3 * w ξ) ^ 3) ξ := by
    intro ξ hξ
    obtain ⟨hdiff, _, _⟩ := isWeierstrassODE_iff.mp hw ξ hξ
    have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
    have hdξ := hden ξ hξ
    have hnum : HasDerivAt (fun x ↦ -4 * p ^ 2 * (p - 3 * w x) * (7 * p - 3 * w x))
        ((-4 * p ^ 2 * (-3 * deriv w ξ)) * (7 * p - 3 * w ξ) +
          (-4 * p ^ 2 * (p - 3 * w ξ)) * (-3 * deriv w ξ)) ξ :=
      ((((hd1.const_mul 3).const_sub p).const_mul (-4 * p ^ 2)).mul
        ((hd1.const_mul 3).const_sub (7 * p))).congr_deriv (by ring)
    have hdenom : HasDerivAt (fun x ↦ (2 * p + 3 * w x) ^ 2)
        (2 * (2 * p + 3 * w ξ) ^ 1 * (3 * deriv w ξ)) ξ :=
      ((hd1.const_mul 3).const_add (2 * p)).pow 2
    refine (hnum.div hdenom (pow_ne_zero 2 hdξ)).congr_deriv ?_
    generalize hD_def : 2 * p + 3 * w ξ = D at hdξ ⊢
    field_simp
    subst hD_def
    ring
  exact isKdVLocalSol_of_travelingWave hS (isKdVTravelingODE_of_hasDerivAt hS hu1_at hu2_at hu3_at
    (fun ξ hξ ↦ by
      have hdξ := hden ξ hξ
      dsimp only [u]
      generalize hD_def : 2 * p + 3 * w ξ = D at hdξ ⊢
      field_simp
      subst hD_def
      ring))

/-- Fourth Weierstrass-type KdV solution (repaired `eq3:12`, replacing the misprinted constant
term `+ a` with `+ b` in `SD39.tex` line 434). -/
@[nolint defsWithUnderscore]
def kdvWeierstrassSol4 (p q ω ε : ℝ) (w w' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  let ξ := x - ω * t
  let a := 24 * q * (p ^ 4 * q + ω * p ^ 3 - 12 * p ^ 2 * q + 12 * ω * p - 72 * q)
  let b := q ^ 2 * (p ^ 5 * q + ω * p ^ 4 - 36 * p ^ 3 * q + 24 * ω * p ^ 2 + 144 * ω)
  (144 * p * (p ^ 2 * q + ω * p + 12 * q) * (w ξ) ^ 2 + a * w ξ +
    864 * q ^ 2 * ε * Real.sqrt (-(p ^ 3 + 4 * p) / q) * w' ξ + b) /
    (6 * (p ^ 2 * q + 12 * q + 12 * p * w ξ) ^ 2)

/-- Definitional equation for `kdvWeierstrassSol4`. -/
lemma kdvWeierstrassSol4_def (p q ω ε : ℝ) (w w' : ℝ → ℝ) :
    kdvWeierstrassSol4 p q ω ε w w' = fun x t ↦
      let ξ := x - ω * t
      let a := 24 * q * (p ^ 4 * q + ω * p ^ 3 - 12 * p ^ 2 * q + 12 * ω * p - 72 * q)
      let b := q ^ 2 * (p ^ 5 * q + ω * p ^ 4 - 36 * p ^ 3 * q + 24 * ω * p ^ 2 + 144 * ω)
      (144 * p * (p ^ 2 * q + ω * p + 12 * q) * (w ξ) ^ 2 + a * w ξ +
        864 * q ^ 2 * ε * Real.sqrt (-(p ^ 3 + 4 * p) / q) * w' ξ + b) /
        (6 * (p ^ 2 * q + 12 * q + 12 * p * w ξ) ^ 2) := by
  unfold kdvWeierstrassSol4; rfl

/-- Evaluation lemma for `kdvWeierstrassSol4`. -/
@[simp] lemma kdvWeierstrassSol4_apply (p q ω ε : ℝ) (w w' : ℝ → ℝ) (x t : ℝ) :
    kdvWeierstrassSol4 p q ω ε w w' x t =
      let ξ := x - ω * t
      let a := 24 * q * (p ^ 4 * q + ω * p ^ 3 - 12 * p ^ 2 * q + 12 * ω * p - 72 * q)
      let b := q ^ 2 * (p ^ 5 * q + ω * p ^ 4 - 36 * p ^ 3 * q + 24 * ω * p ^ 2 + 144 * ω)
      (144 * p * (p ^ 2 * q + ω * p + 12 * q) * (w ξ) ^ 2 + a * w ξ +
        864 * q ^ 2 * ε * Real.sqrt (-(p ^ 3 + 4 * p) / q) * w' ξ + b) /
        (6 * (p ^ 2 * q + 12 * q + 12 * p * w ξ) ^ 2) := by
  unfold kdvWeierstrassSol4; rfl

/-- Verification that repaired `kdvWeierstrassSol4` (`eq3:12`) solves the KdV PDE (`eq3:1`). -/
theorem kdvWeierstrassSol4_isKdVLocalSol {p q ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1)
    {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q) w S)
    (hdenC : ∀ ξ ∈ S, 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0) :
    IsKdVLocalSol (kdvWeierstrassSol4 p q ω ε w (deriv w)) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S} := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  let c : ℝ := 144 * q ^ 2 * ε * Real.sqrt (-(p ^ 3 + 4 * p) / q)
  have hc2 : c ^ 2 = -20736 * p * q ^ 3 * (p ^ 2 + 4) := by
    have hnonneg : 0 ≤ -(p ^ 3 + 4 * p) / q := by
      have h1 : 0 ≤ -p * q := by linarith
      have h2 : 0 ≤ p ^ 2 + 4 := by positivity
      have hden : 0 < q ^ 2 := by positivity
      have heq : -(p ^ 3 + 4 * p) / q = (-p * q) * (p ^ 2 + 4) / q ^ 2 := by field_simp
      rw [heq]
      exact div_nonneg (mul_nonneg h1 h2) hden.le
    dsimp only [c]
    rw [mul_pow, mul_pow, mul_pow, hε, Real.sq_sqrt hnonneg]
    field_simp; ring
  let a₁ : ℝ := 4 * q * (p ^ 4 * q + ω * p ^ 3 - 12 * p ^ 2 * q + 12 * ω * p - 72 * q)
  let a₀ : ℝ := q ^ 2 * (p ^ 5 * q + ω * p ^ 4 - 36 * p ^ 3 * q + 24 * ω * p ^ 2 + 144 * ω) / 6
  have hode := isKdVTravelingODE_of_weierstrass_rat
    (g₂ := weierstrassG2 p q) (g₃ := weierstrassG3 p q) (ω := ω)
    (a₂ := 24 * p * (p ^ 2 * q + ω * p + 12 * q)) (a₁ := a₁) (a₀ := a₀) (c := c)
    (α := 12 * p) (β := p ^ 2 * q + 12 * q) hS hw
    (fun ξ hξ ↦ by convert hdenC ξ hξ using 1; ring) (fun ξ hξ ↦ by
      have hsq := (isWeierstrassODE_iff.mp hw ξ hξ).2.2
      simp only [weierstrassG2_apply, weierstrassG3_apply] at hsq ⊢
      dsimp only [a₁, a₀]
      generalize hW : w ξ = W at hsq ⊢
      generalize hWp : deriv w ξ = Wp at hsq ⊢
      linear_combination
        (-36 * p * (-1728 * W ^ 3 * c * p ^ 2 - 144 * W ^ 2 * c * p ^ 3 * q -
          1728 * W ^ 2 * c * p * q - 41472 * W * Wp * p ^ 4 * q ^ 2 -
          248832 * W * Wp * p ^ 2 * q ^ 2 + 12 * W * c * p ^ 4 * q ^ 2 +
          1152 * Wp ^ 2 * c * p ^ 2 + 4 * Wp * c ^ 2 - 3456 * Wp * p ^ 5 * q ^ 3 +
          103680 * Wp * p ^ 3 * q ^ 3 + 414720 * Wp * p * q ^ 3 +
          c * p ^ 5 * q ^ 3 + 12 * c * p ^ 3 * q ^ 3)) * hsq +
        (Wp * (12 * W + p * q) *
          (-144 * W ^ 2 * p + 48 * W * p ^ 2 * q + 432 * W * q +
            5 * p ^ 3 * q ^ 2 - 36 * p * q ^ 2) / 12) * hc2)
  have heq : (fun ξ ↦ (24 * p * (p ^ 2 * q + ω * p + 12 * q) * (w ξ) ^ 2 + a₁ * w ξ + a₀ +
      c * deriv w ξ) / (12 * p * w ξ + (p ^ 2 * q + 12 * q)) ^ 2) =
      fun ξ ↦
        let a := 24 * q * (p ^ 4 * q + ω * p ^ 3 - 12 * p ^ 2 * q + 12 * ω * p - 72 * q)
        let b := q ^ 2 * (p ^ 5 * q + ω * p ^ 4 - 36 * p ^ 3 * q + 24 * ω * p ^ 2 + 144 * ω)
        (144 * p * (p ^ 2 * q + ω * p + 12 * q) * (w ξ) ^ 2 + a * w ξ +
          864 * q ^ 2 * ε * Real.sqrt (-(p ^ 3 + 4 * p) / q) * deriv w ξ + b) /
          (6 * (p ^ 2 * q + 12 * q + 12 * p * w ξ) ^ 2) := by
    ext ξ; dsimp only [a₁, a₀, c]
    by_cases hC : 12 * p * w ξ + (p ^ 2 * q + 12 * q) = 0
    · have hC' : p ^ 2 * q + 12 * q + 12 * p * w ξ = 0 := by linarith
      simp [hC, hC']
    · have hC' : 6 * (p ^ 2 * q + 12 * q + 12 * p * w ξ) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (by intro h; apply hC; linarith))
      rw [div_eq_div_iff (pow_ne_zero 2 hC) hC']
      ring
  rw [heq] at hode
  exact isKdVLocalSol_of_travelingWave hS hode

end Papers.arxiv_2205_05766
