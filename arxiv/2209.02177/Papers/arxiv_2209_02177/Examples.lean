module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Hung Tran, Ewa Bednarczuk, "Duality for
   Composite Optimization Problem within the Framework of Abstract Convexity", arXiv:2209.02177v1,
   https://arxiv.org/abs/2209.02177v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02177.ConjugateDuality
public import Papers.arxiv_2209_02177.LagrangeDuality
public import Papers.arxiv_2209_02177.Preliminaries
public import Papers.arxiv_2209_02177.StrongDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Intended-Domain Witnesses (`arXiv:2209.02177`, Sections 4--6)

Formalizes the concrete worked examples from Sections 4, 5, and 6 of The Hung Tran and Ewa
Bednarczuk, *Duality for Composite Optimization Problem within the Framework of Abstract Convexity*
(`arXiv:2209.02177`), verifying exact conjugate values, $(\varepsilon, \Phi)$-subdifferential
certificates, epigraph decompositions, and zero/strong duality gaps via the main theorems in
`ConjugateDuality`, `StrongDuality`, and `LagrangeDuality`.

## Main declarations

* `example_4_7_part1`: Example 4.7 (`\label{ex:zero duality gap 1}`), first bullet:
  $f(x) = (x+1)^2$, $g(x) = 4x^2$, $L = \mathrm{id}$, zero duality gap $4/5$ via Theorem 4.3.
* `example_4_7_part2`: Example 4.7, second bullet: reversed elementary classes, zero duality gap
  $4/5$ while $-\psi \circ L \notin \Phi$ for $a > 0$.
* `example_4_8`: Example 4.8: $f(x, y) = 3x^2 + 2y^2$, $g(z) = -(z - 1)^2$, $L(x, y) = x - y$;
  Theorem 4.3(i) fails, whereas Theorem 4.2(i) succeeds with zero duality gap $-6$.
* `example_5_4`: Example 5.4: $f(x, y) = x^2 + y^2$, $g(z) = 2z^2$, $L(x, y) = x + y$; full
  epigraph decomposition and strong duality via Theorem 5.2 with value $0$.
* `example_6_10`: Example 6.10: $f(x) = 3x^2 - 3x - 10$, $g(x) = -2x^2 + x - 8$, $L = \mathrm{id}$,
  Lagrange zero duality gap $-19$.
* `example_6_11`: Example 6.11: $f(x) = x^2 - 3x - 10$, $g(x) = 2x + 1$, $L = \mathrm{id}$,
  Lagrange zero duality gap $-37/4$.

## Source correspondence

Corresponds to `paper3_main.tex` (`arXiv:2209.02177`):
* `\label{ex:zero duality gap 1}` (L876--978): `example_4_7_part1`, `example_4_7_part2`.
* Example 4.8 (L980--1044): `example_4_8`.
* Example 5.4 (L1351--1384): `example_5_4`.
* Example 6.10 (L1922--1962): `example_6_10`.
* Example 6.11 (L1964--1989): `example_6_11`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2209_02177

/-! ### Private Quadratic-Supremum Helpers -/

private theorem phiConjugate_coe_eq_of_le_and_eq {X : Type*} {f : X → ℝ} {φ : X → ℝ} {M : ℝ}
    (hle : ∀ x, φ x - f x ≤ M) (x₀ : X) (heq : φ x₀ - f x₀ = M) :
    Convex.phiConjugate (fun x ↦ (f x : EReal)) φ = (M : EReal) := by
  refine le_antisymm ?_ ?_
  · refine Convex.phiConjugate_le_iff.2 fun x ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hle x
  · have h := Convex.sub_le_phiConjugate (fun x ↦ (f x : EReal)) φ x₀
    rw [← EReal.coe_sub, heq] at h
    exact h

private theorem iInf_coe_eq_of_ge_and_eq {X : Type*} {h : X → ℝ} {m : ℝ}
    (hge : ∀ x, m ≤ h x) (x₀ : X) (heq : h x₀ = m) :
    (⨅ x : X, (h x : EReal)) = (m : EReal) := by
  refine le_antisymm ?_ ?_
  · have h0 := iInf_le (fun x : X ↦ (h x : EReal)) x₀
    rwa [heq] at h0
  · exact le_iInf fun x ↦ EReal.coe_le_coe_iff.2 (hge x)

/-! ### Example 4.7 (`\label{ex:zero duality gap 1}`, L876--978) -/

/-- **Example 4.7, first bullet (`\label{ex:zero duality gap 1}`)**: for $f(x) = (x + 1)^2$,
$g(x) = 4x^2$, $L = \mathrm{id}$, $\Phi = \{-a x^2 + b x \mid a \ge 0\}$, and
$\Psi = \{c x \mid c \in \mathbb{R}\}$, exact conjugates hold, Theorem 4.3(i) is satisfied, and
`val(CP) = val(DCP) = 4 / 5`. -/
theorem example_4_7_part1 :
    let f : ℝ → EReal := fun x ↦ (((x + 1) ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((4 * x ^ 2 : ℝ) : EReal)
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ c : ℝ, ψ = fun x ↦ c * x}
    (∀ a b : ℝ, 0 ≤ a →
      Convex.phiConjugate f (fun x ↦ -a * x ^ 2 + b * x) =
        (((b - 2) ^ 2 / (4 * (a + 1)) - 1 : ℝ) : EReal)) ∧
    (∀ c : ℝ, Convex.phiConjugate g (fun x ↦ c * x) = ((c ^ 2 / 16 : ℝ) : EReal)) ∧
    (primalVal f g id = ((4 / 5 : ℝ) : EReal) ∧ dualVal f g id Ψ = ((4 / 5 : ℝ) : EReal)) := by
  intro f g Ψ
  let Φ : Set (ℝ → ℝ) := {φ | ∃ a b : ℝ, 0 ≤ a ∧ φ = fun x ↦ -a * x ^ 2 + b * x}
  have hf_conj : ∀ a b : ℝ, 0 ≤ a →
      Convex.phiConjugate f (fun x ↦ -a * x ^ 2 + b * x) =
        (((b - 2) ^ 2 / (4 * (a + 1)) - 1 : ℝ) : EReal) := by
    intro a b ha
    have ha1 : (0 : ℝ) < a + 1 := by linarith
    refine phiConjugate_coe_eq_of_le_and_eq (fun x ↦ ?_) ((b - 2) / (2 * (a + 1))) ?_
    · have hsq : 0 ≤ (a + 1) * (x - (b - 2) / (2 * (a + 1))) ^ 2 := by positivity
      have hid : ((b - 2) ^ 2 / (4 * (a + 1)) - 1) - (-a * x ^ 2 + b * x - (x + 1) ^ 2) =
          (a + 1) * (x - (b - 2) / (2 * (a + 1))) ^ 2 := by field_simp; ring
      linarith
    · field_simp; ring
  have hg_conj : ∀ c : ℝ, Convex.phiConjugate g (fun x ↦ c * x) = ((c ^ 2 / 16 : ℝ) : EReal) := by
    intro c
    refine phiConjugate_coe_eq_of_le_and_eq (fun x ↦ ?_) (c / 8) ?_
    · nlinarith [sq_nonneg (2 * x - c / 4)]
    · ring
  have hf_bot : ∀ x : ℝ, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y : ℝ, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hprimal : primalVal f g id = ((4 / 5 : ℝ) : EReal) := by
    rw [primalVal_def]
    have heq : (fun x : ℝ ↦ f x + g (id x)) =
        fun x : ℝ ↦ ((((x + 1) ^ 2 + 4 * x ^ 2 : ℝ) : EReal)) :=
      funext fun x ↦ (EReal.coe_add _ _).symm
    rw [heq]
    refine iInf_coe_eq_of_ge_and_eq (fun x ↦ ?_) (-1 / 5) (by norm_num)
    nlinarith [sq_nonneg (x + 1 / 5)]
  have hgap := zeroDualityGap_of_exists_epsSubdiff_pair hf_bot hg_bot id Φ Ψ (by
    intro ε hε
    refine ⟨-1 / 5, fun x ↦ (8 / 5 : ℝ) * x, ?_, fun x ↦ (-8 / 5 : ℝ) * x, ?_,
      fun z ↦ by dsimp only [id_eq]; linarith, by dsimp only [id_eq]; linarith⟩
    · rw [Convex.mem_phiEpsSubdiff_iff]
      refine ⟨⟨0, 8 / 5, le_refl 0, by ext x; ring⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
        fun y ↦ ?_⟩
      simp only [f, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (y + 1 / 5)]
    · rw [Convex.mem_phiEpsSubdiff_iff]
      refine ⟨⟨-8 / 5, rfl⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun y ↦ ?_⟩
      simp only [g, id_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (y + 1 / 5)])
  have hdual : dualVal f g id Ψ = ((4 / 5 : ℝ) : EReal) := by
    rw [dualVal_eq_neg_iInf hf_bot hg_bot id Ψ, ← hgap.1, ← primalVal_eq_neg_phiConjugate_zero]
    exact hprimal
  exact ⟨hf_conj, hg_conj, hprimal, hdual⟩

/-- **Example 4.7, second bullet (`\label{ex:zero duality gap 1}`)**: reversing the classes to
$\Phi = \{c x\}$ and $\Psi = \{-a x^2 + b x \mid a \ge 0\}$ still yields zero duality gap $4/5$
via Theorem 4.3, even though $-\psi \circ L \notin \Phi$ whenever $a > 0$. -/
theorem example_4_7_part2 :
    let f : ℝ → EReal := fun x ↦ (((x + 1) ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((4 * x ^ 2 : ℝ) : EReal)
    let Φ : Set (ℝ → ℝ) := {φ | ∃ c : ℝ, φ = fun x ↦ c * x}
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ a b : ℝ, 0 ≤ a ∧ ψ = fun x ↦ -a * x ^ 2 + b * x}
    (primalVal f g id = ((4 / 5 : ℝ) : EReal) ∧ dualVal f g id Ψ = ((4 / 5 : ℝ) : EReal)) ∧
    (∀ a b : ℝ, 0 < a → (fun x : ℝ ↦ -(-a * x ^ 2 + b * x)) ∉ Φ) := by
  intro f g Φ Ψ
  have hf_bot : ∀ x : ℝ, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y : ℝ, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hprimal : primalVal f g id = ((4 / 5 : ℝ) : EReal) := example_4_7_part1.2.2.1
  have hgap := zeroDualityGap_of_exists_epsSubdiff_pair hf_bot hg_bot id Φ Ψ (by
    intro ε hε
    refine ⟨-1 / 5, fun x ↦ (8 / 5 : ℝ) * x, ?_, fun x ↦ (-8 / 5 : ℝ) * x, ?_,
      fun z ↦ by dsimp only [id_eq]; linarith, by dsimp only [id_eq]; linarith⟩
    · rw [Convex.mem_phiEpsSubdiff_iff]
      refine ⟨⟨8 / 5, rfl⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun y ↦ ?_⟩
      simp only [f, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (y + 1 / 5)]
    · rw [Convex.mem_phiEpsSubdiff_iff]
      refine ⟨⟨0, -8 / 5, le_refl 0, by ext x; ring⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
        fun y ↦ ?_⟩
      simp only [g, id_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (y + 1 / 5)])
  have hdual : dualVal f g id Ψ = ((4 / 5 : ℝ) : EReal) := by
    rw [dualVal_eq_neg_iInf hf_bot hg_bot id Ψ, ← hgap.1, ← primalVal_eq_neg_phiConjugate_zero]
    exact hprimal
  refine ⟨⟨hprimal, hdual⟩, fun a b ha hmem ↦ ?_⟩
  rcases hmem with ⟨c, hc⟩
  have h1 := congrFun hc 1
  have h2 := congrFun hc (-1)
  have h3 := congrFun hc 2
  linarith

/-! ### Example 4.8 (L980--1044) -/

/-- **Example 4.8**: for $f(x, y) = 3x^2 + 2y^2$, $g(z) = -(z - 1)^2$, $L(x, y) = x - y$,
$\Phi = \{-a(x^2 + y^2) + b_1 x + b_2 y \mid a \ge 0\}$, $\Psi = \{-c z^2 + d z \mid c \ge 0\}$,
condition (i) of Theorem 4.3 fails (no $\phi, \psi$ satisfy the system), whereas condition (i) of
Theorem 4.2 holds with $\psi(z) = -z^2 + 2z$, giving zero duality gap with value $-6$. -/
theorem example_4_8 :
    let f : ℝ × ℝ → EReal := fun p ↦ ((3 * p.1 ^ 2 + 2 * p.2 ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun z ↦ ((-(z - 1) ^ 2 : ℝ) : EReal)
    let L : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
    let Φ : Set (ℝ × ℝ → ℝ) :=
      {φ | ∃ a b₁ b₂ : ℝ, 0 ≤ a ∧ φ = fun p ↦ -a * (p.1 ^ 2 + p.2 ^ 2) + b₁ * p.1 + b₂ * p.2}
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ c d : ℝ, 0 ≤ c ∧ ψ = fun z ↦ -c * z ^ 2 + d * z}
    (¬ ∀ ε > (0 : ℝ), ∃ p : ℝ × ℝ, ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε p,
      ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L p),
        (∀ q : ℝ × ℝ, -ε ≤ φ q + ψ (L q)) ∧ φ p + ψ (L p) ≤ ε) ∧
    (primalVal f g L = ((-6 : ℝ) : EReal) ∧ dualVal f g L Ψ = ((-6 : ℝ) : EReal)) := by
  intro f g L Φ Ψ
  have hf_bot : ∀ p : ℝ × ℝ, f p ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ z : ℝ, g z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hnot : ¬ ∀ ε > (0 : ℝ), ∃ p : ℝ × ℝ, ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε p,
      ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L p),
        (∀ q : ℝ × ℝ, -ε ≤ φ q + ψ (L q)) ∧ φ p + ψ (L p) ≤ ε := by
    intro hall
    obtain ⟨p, φ, hφ, ψ, hψ, hlow, _⟩ := hall 1 zero_lt_one
    rcases (Convex.mem_phiEpsSubdiff_iff.1 hφ).1 with ⟨a, b₁, b₂, ha, rfl⟩
    rcases (Convex.mem_phiEpsSubdiff_iff.1 hψ).1 with ⟨c, d, hc, rfl⟩
    have hc1 : 1 ≤ c := by
      by_contra hlt
      push Not at hlt
      have hsub := (Convex.mem_phiEpsSubdiff_iff.1 hψ).2.2
      have h1mc : 0 < 1 - c := by linarith
      let M : ℝ := (p.1 - p.2 - 1) ^ 2 - c * (p.1 - p.2) ^ 2 + d * (p.1 - p.2)
      have hquad : ∀ z : ℝ, (1 - c) * z ^ 2 + (d - 2) * z ≤ M := by
        intro z
        have hz := hsub z
        simp only [g, L, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
        dsimp only [M]
        nlinarith
      let z₀ : ℝ := (|d - 2| + |M| + 1) / (1 - c) + 1
      have hz₀_ge1 : 1 ≤ z₀ := by
        have : 0 ≤ (|d - 2| + |M| + 1) / (1 - c) := by positivity
        linarith
      have h1 : (1 - c) * z₀ = |d - 2| + |M| + 1 + (1 - c) := by
        dsimp only [z₀]
        rw [mul_add, mul_div_cancel₀ _ h1mc.ne', mul_one]
      have h2 : (1 - c) * z₀ ^ 2 ≥ (|d - 2| + |M| + 1) * z₀ := by
        nlinarith [hz₀_ge1]
      have h3 : -(d - 2) * z₀ ≤ |d - 2| * z₀ := by
        have hz0 : 0 ≤ z₀ := by linarith
        nlinarith [neg_le_abs (d - 2)]
      have h4 : (|M| + 1) * z₀ > M := by
        have : |M| + 1 > M := by linarith [le_abs_self M]
        have : 0 ≤ |M| + 1 := by positivity
        nlinarith [hz₀_ge1]
      linarith [hquad z₀]
    have hlow_t : ∀ t : ℝ, -(a + c) * t ^ 2 + (b₁ + d) * t ≥ -1 := by
      intro t
      have ht := hlow (t, 0)
      dsimp only [L] at ht
      linarith
    have hac : 1 ≤ a + c := by linarith
    let t₀ : ℝ := |b₁ + d| + 2
    have ht₀ : t₀ ≥ 2 := by linarith [abs_nonneg (b₁ + d)]
    have hprod : (b₁ + d) * t₀ ≤ |b₁ + d| * t₀ := by
      have : 0 ≤ t₀ := by linarith
      nlinarith [le_abs_self (b₁ + d)]
    have hneg : -(a + c) * t₀ ^ 2 + (b₁ + d) * t₀ ≤ -t₀ ^ 2 + |b₁ + d| * t₀ := by nlinarith
    have hcontra : -t₀ ^ 2 + |b₁ + d| * t₀ ≤ -4 := by
      have : t₀ = |b₁ + d| + 2 := rfl
      nlinarith [abs_nonneg (b₁ + d)]
    linarith [hlow_t t₀]
  have hprimal : primalVal f g L = ((-6 : ℝ) : EReal) := by
    rw [primalVal_def]
    have heq : (fun p : ℝ × ℝ ↦ f p + g (L p)) =
        fun p : ℝ × ℝ ↦ (((3 * p.1 ^ 2 + 2 * p.2 ^ 2 - (p.1 - p.2 - 1) ^ 2 : ℝ) : EReal)) := by
      ext p
      simp only [f, g, L, ← EReal.coe_add]
      congr 1
    rw [heq]
    refine iInf_coe_eq_of_ge_and_eq (fun p ↦ ?_) (-2, 3) (by norm_num)
    have hid : 3 * p.1 ^ 2 + 2 * p.2 ^ 2 - (p.1 - p.2 - 1) ^ 2 + 6 =
        (p.1 + p.2 - 1) ^ 2 + (p.1 + 2) ^ 2 := by ring
    nlinarith [sq_nonneg (p.1 + p.2 - 1), sq_nonneg (p.1 + 2)]
  have hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty :=
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ⟨(0, 0),
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, by simp [L]⟩⟩
  have hgap := (zeroDualityGap_iff_exists_epsSubdiff hf_bot hg_bot L Ψ hfeas).1 (by
    intro ε hε
    refine ⟨(-2, 3), fun z ↦ -z ^ 2 + 2 * z, ?_, ?_⟩
    · rw [Convex.mem_phiEpsSubdiff_iff]
      refine ⟨⟨1, 2, zero_le_one, by ext z; ring⟩,
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun y ↦ ?_⟩
      simp only [g, L, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    · refine Convex.phiConjugate_le_iff.2 fun q ↦ ?_
      simp only [f, L, Pi.zero_apply, EReal.coe_zero, zero_sub]
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hid : (3 * q.1 ^ 2 + 2 * q.2 ^ 2 + (-(q.1 - q.2) ^ 2 + 2 * (q.1 - q.2))) + 5 =
          (q.1 + q.2 - 1) ^ 2 + (q.1 + 2) ^ 2 := by ring
      nlinarith [sq_nonneg (q.1 + q.2 - 1), sq_nonneg (q.1 + 2)])
  have hdual : dualVal f g L Ψ = ((-6 : ℝ) : EReal) := by
    rw [dualVal_eq_neg_iInf hf_bot hg_bot L Ψ, ← hgap.1, ← primalVal_eq_neg_phiConjugate_zero]
    exact hprimal
  exact ⟨hnot, hprimal, hdual⟩

/-! ### Example 5.4 (L1351--1384) -/

/-- **Example 5.4**: for $f(x, y) = x^2 + y^2$, $g(z) = 2z^2$, $L(x, y) = x + y$,
$\Phi = \{-a(x^2 + y^2) + b_1 x + b_2 y \mid a \ge 0\}$, $\Psi = \{c z \mid c \in \mathbb{R}\}$,
the epigraph decomposition condition of Theorem 5.2 holds for every
$(\phi, c_1) \in \mathrm{epi}(f + g \circ L)^*_\Phi$, yielding strong duality with value $0$. -/
theorem example_5_4 :
    let f : ℝ × ℝ → EReal := fun p ↦ ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun z ↦ ((2 * z ^ 2 : ℝ) : EReal)
    let L : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    let Φ : Set (ℝ × ℝ → ℝ) :=
      {φ | ∃ a b₁ b₂ : ℝ, 0 ≤ a ∧ φ = fun p ↦ -a * (p.1 ^ 2 + p.2 ^ 2) + b₁ * p.1 + b₂ * p.2}
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ c : ℝ, ψ = fun z ↦ c * z}
    (∀ p ∈ phiConjugateEpi Φ (fun q ↦ f q + g (L q)),
      ∃ a ∈ phiConjugateEpi Φ f, ∃ b ∈ phiConjugateEpi Ψ g,
        p.1 = a.1 + b.1 ∘ L ∧ p.2 = a.2 + b.2) ∧
    (primalVal f g L = (0 : EReal) ∧ dualVal f g L Ψ = (0 : EReal)) ∧
    (∃ ψ₀ ∈ Ψ, -couplingConjugate f g L 0 ψ₀ = dualVal f g L Ψ) := by
  intro f g L Φ Ψ
  have hf_bot : ∀ p : ℝ × ℝ, f p ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ z : ℝ, g z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty :=
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ⟨(0, 0),
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, by simp [L]⟩⟩
  have h0Φ : (0 : ℝ × ℝ → ℝ) ∈ Φ := ⟨0, 0, 0, le_refl 0, by ext p; simp⟩
  have hΨ_ne : Ψ.Nonempty := ⟨0, ⟨0, by ext z; simp⟩⟩
  have hepi : ∀ p ∈ phiConjugateEpi Φ (fun q ↦ f q + g (L q)),
      ∃ a ∈ phiConjugateEpi Φ f, ∃ b ∈ phiConjugateEpi Ψ g,
        p.1 = a.1 + b.1 ∘ L ∧ p.2 = a.2 + b.2 := by
    rintro ⟨φ, r⟩ hmem
    rw [mem_phiConjugateEpi_iff] at hmem
    rcases hmem.1 with ⟨a, b₁, b₂, ha, rfl⟩
    have ha1 : (0 : ℝ) < a + 1 := by linarith
    have ha5 : (0 : ℝ) < a + 5 := by linarith
    let c : ℝ := 2 * (b₁ + b₂) / (a + 5)
    let b₁₁ : ℝ := b₁ - c
    let b₁₂ : ℝ := b₂ - c
    let c_g : ℝ := c ^ 2 / 8
    let c_f : ℝ := r - c_g
    have hf_val : Convex.phiConjugate f (fun p ↦ -a * (p.1 ^ 2 + p.2 ^ 2) + b₁₁ * p.1 + b₁₂ * p.2) ≤
        (((b₁₁ ^ 2 + b₁₂ ^ 2) / (4 * (a + 1)) : ℝ) : EReal) := by
      refine Convex.phiConjugate_le_iff.2 fun p ↦ ?_
      simp only [f, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (a + 1) * (p.1 - b₁₁ / (2 * (a + 1))) ^ 2 +
          (a + 1) * (p.2 - b₁₂ / (2 * (a + 1))) ^ 2 := by positivity
      have hid : (b₁₁ ^ 2 + b₁₂ ^ 2) / (4 * (a + 1)) -
          (-a * (p.1 ^ 2 + p.2 ^ 2) + b₁₁ * p.1 + b₁₂ * p.2 - (p.1 ^ 2 + p.2 ^ 2)) =
          (a + 1) * (p.1 - b₁₁ / (2 * (a + 1))) ^ 2 +
            (a + 1) * (p.2 - b₁₂ / (2 * (a + 1))) ^ 2 := by field_simp; ring
      linarith
    have hg_val : Convex.phiConjugate g (fun z ↦ c * z) ≤ (c_g : EReal) := by
      refine Convex.phiConjugate_le_iff.2 fun z ↦ ?_
      simp only [g, c_g, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (z - c / 4)]
    let x_star : ℝ := b₁₁ / (2 * (a + 1))
    let y_star : ℝ := b₁₂ / (2 * (a + 1))
    have hlow := Convex.sub_le_phiConjugate (fun q ↦ f q + g (L q))
      (fun p ↦ -a * (p.1 ^ 2 + p.2 ^ 2) + b₁ * p.1 + b₂ * p.2) (x_star, y_star)
    have hle_r := hlow.trans hmem.2
    simp only [f, g, L, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_r
    have hexact : (-a * (x_star ^ 2 + y_star ^ 2) + b₁ * x_star + b₂ * y_star) -
        (x_star ^ 2 + y_star ^ 2 + 2 * (x_star + y_star) ^ 2) =
        (b₁₁ ^ 2 + b₁₂ ^ 2) / (4 * (a + 1)) + c_g := by
      dsimp only [x_star, y_star, c_g, b₁₁, b₁₂, c]
      field_simp
      ring
    have hcf_ge : (b₁₁ ^ 2 + b₁₂ ^ 2) / (4 * (a + 1)) ≤ c_f := by
      dsimp only [c_f]; linarith
    refine ⟨(fun p ↦ -a * (p.1 ^ 2 + p.2 ^ 2) + b₁₁ * p.1 + b₁₂ * p.2, c_f), ?_,
      (fun z ↦ c * z, c_g), ?_, ?_, by dsimp only [c_f]; ring⟩
    · rw [mem_phiConjugateEpi_iff]
      exact ⟨⟨a, b₁₁, b₁₂, ha, rfl⟩, hf_val.trans (EReal.coe_le_coe_iff.2 hcf_ge)⟩
    · rw [mem_phiConjugateEpi_iff]
      exact ⟨⟨c, rfl⟩, hg_val⟩
    · ext p
      simp only [Pi.add_apply, Function.comp_apply, L, b₁₁, b₁₂]
      ring
  have hsd := strongDuality_at_zero_of_epi_decomp hf_bot hg_bot L hfeas h0Φ hΨ_ne hepi
  have hprimal : primalVal f g L = (0 : EReal) := by
    rw [primalVal_def]
    have heq : (fun p : ℝ × ℝ ↦ f p + g (L p)) =
        fun p : ℝ × ℝ ↦ (((p.1 ^ 2 + p.2 ^ 2 + 2 * (p.1 + p.2) ^ 2 : ℝ) : EReal)) := by
      ext p; simp only [f, g, L, ← EReal.coe_add]
    rw [heq]
    refine iInf_coe_eq_of_ge_and_eq (fun p ↦ by positivity) (0, 0) (by norm_num)
  refine ⟨hepi, ⟨hprimal, hsd.1.symm.trans hprimal⟩, ?_⟩
  rcases hsd.2 with ⟨ψ₀, hψ₀, hatt⟩
  exact ⟨ψ₀, hψ₀, hatt.trans hsd.1⟩

/-! ### Examples 6.10 & 6.11 (L1922--1989) -/

/-- **Example 6.10**: for $f(x) = 3x^2 - 3x - 10$, $g(x) = -2x^2 + x - 8$, $L = \mathrm{id}$,
and $\Psi = \{-a x^2 + b x + c \mid a \ge 0\}$, we have $g \in \mathrm{supp}_\Psi(g)$,
$g^*_\Psi(g) = 0$, and Lagrange zero duality gap with optimal value $-19$. -/
theorem example_6_10 :
    let f : ℝ → EReal := fun x ↦ ((3 * x ^ 2 - 3 * x - 10 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((-2 * x ^ 2 + x - 8 : ℝ) : EReal)
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ a b c : ℝ, 0 ≤ a ∧ ψ = fun x ↦ -a * x ^ 2 + b * x + c}
    primalVal f g id = ((-19 : ℝ) : EReal) ∧
      lagrangePrimalVal f g id Ψ = ((-19 : ℝ) : EReal) ∧
      lagrangeDualVal f g id Ψ = ((-19 : ℝ) : EReal) := by
  intro f g Ψ
  have hf_bot : ∀ x : ℝ, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y : ℝ, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hprimal : primalVal f g id = ((-19 : ℝ) : EReal) := by
    rw [primalVal_def]
    have heq : (fun x : ℝ ↦ f x + g (id x)) =
        fun x : ℝ ↦ (((x ^ 2 - 2 * x - 18 : ℝ) : EReal)) := by
      ext x; simp only [f, g, id_eq, ← EReal.coe_add]; congr 1; ring
    rw [heq]
    refine iInf_coe_eq_of_ge_and_eq (fun x ↦ ?_) 1 (by norm_num)
    nlinarith [sq_nonneg (x - 1)]
  have hg_mem : (fun x : ℝ ↦ -2 * x ^ 2 + x - 8) ∈ Ψ :=
    ⟨2, 1, -8, by norm_num, by ext x; ring⟩
  have hg_conj : Convex.phiConjugate g (fun x ↦ -2 * x ^ 2 + x - 8) = (0 : EReal) :=
    phiConjugate_coe_eq_of_le_and_eq (fun x ↦ by ring_nf; rfl) 0 (by ring)
  have hdual_ge : ((-19 : ℝ) : EReal) ≤ lagrangeDualVal f g id Ψ := by
    rw [lagrangeDualVal_def]
    refine le_trans ?_ (le_biSup (fun ψ : ℝ → ℝ ↦ ⨅ x : ℝ, lagrangian f g id x ψ) hg_mem)
    refine le_iInf fun x ↦ ?_
    rw [lagrangian_def, hg_conj, sub_zero]
    simp only [f, id_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - 1)]
  have hweak1 := lagrangeDualVal_le_lagrangePrimalVal f g id Ψ
  have hweak2 := lagrangePrimalVal_le_primalVal hf_bot hg_bot id Ψ
  have hlp : lagrangePrimalVal f g id Ψ = ((-19 : ℝ) : EReal) :=
    le_antisymm (hweak2.trans hprimal.le) (hdual_ge.trans hweak1)
  have hld : lagrangeDualVal f g id Ψ = ((-19 : ℝ) : EReal) :=
    le_antisymm ((hweak1.trans hweak2).trans hprimal.le) hdual_ge
  exact ⟨hprimal, hlp, hld⟩

/-- **Example 6.11**: for $f(x) = x^2 - 3x - 10$, $g(x) = 2x + 1$, $L = \mathrm{id}$, and
$\Psi = \{a x + b \mid a, b \in \mathbb{R}\}$, Lagrange zero duality gap holds with optimal value
$-37 / 4$. -/
theorem example_6_11 :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 - 3 * x - 10 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((2 * x + 1 : ℝ) : EReal)
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ a b : ℝ, ψ = fun x ↦ a * x + b}
    primalVal f g id = ((-37 / 4 : ℝ) : EReal) ∧
      lagrangePrimalVal f g id Ψ = ((-37 / 4 : ℝ) : EReal) ∧
      lagrangeDualVal f g id Ψ = ((-37 / 4 : ℝ) : EReal) := by
  intro f g Ψ
  have hf_bot : ∀ x : ℝ, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y : ℝ, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hprimal : primalVal f g id = ((-37 / 4 : ℝ) : EReal) := by
    rw [primalVal_def]
    have heq : (fun x : ℝ ↦ f x + g (id x)) =
        fun x : ℝ ↦ (((x ^ 2 - x - 9 : ℝ) : EReal)) := by
      ext x; simp only [f, g, id_eq, ← EReal.coe_add]; congr 1; ring
    rw [heq]
    refine iInf_coe_eq_of_ge_and_eq (fun x ↦ ?_) (1 / 2) (by norm_num)
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hg_mem : (fun x : ℝ ↦ 2 * x + 1) ∈ Ψ := ⟨2, 1, rfl⟩
  have hg_conj : Convex.phiConjugate g (fun x ↦ 2 * x + 1) = (0 : EReal) :=
    phiConjugate_coe_eq_of_le_and_eq (fun x ↦ by ring_nf; rfl) 0 (by ring)
  have hdual_ge : ((-37 / 4 : ℝ) : EReal) ≤ lagrangeDualVal f g id Ψ := by
    rw [lagrangeDualVal_def]
    refine le_trans ?_ (le_biSup (fun ψ : ℝ → ℝ ↦ ⨅ x : ℝ, lagrangian f g id x ψ) hg_mem)
    refine le_iInf fun x ↦ ?_
    rw [lagrangian_def, hg_conj, sub_zero]
    simp only [f, id_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hweak1 := lagrangeDualVal_le_lagrangePrimalVal f g id Ψ
  have hweak2 := lagrangePrimalVal_le_primalVal hf_bot hg_bot id Ψ
  have hlp : lagrangePrimalVal f g id Ψ = ((-37 / 4 : ℝ) : EReal) :=
    le_antisymm (hweak2.trans hprimal.le) (hdual_ge.trans hweak1)
  have hld : lagrangeDualVal f g id Ψ = ((-37 / 4 : ℝ) : EReal) :=
    le_antisymm ((hweak1.trans hweak2).trans hprimal.le) hdual_ge
  exact ⟨hprimal, hlp, hld⟩

end Papers.arxiv_2209_02177

end
