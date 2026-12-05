module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture",
arXiv:2203.06916, https://arxiv.org/abs/2203.06916 (DOI: 10.26117/2079-6641-2026-54-1-56-63).
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4, with formal counterexamples and positive refinements
for Conjectures 2.4-2.5; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

import PaperLib.Analysis.Complex.SendovConjecture
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Core Definitions for $C^*$-Algebraic Gauss--Lucas and Sendov's Conjecture

Foundational definitions and calculus, order, and convexity properties for the formalization of
K. Mahesh Krishna, *C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture
(`SENDOV.tex`, `arXiv:2203.06916`):

1. **$C^*$-algebraic differentiation**: `Papers.arxiv_2203_06916.HasCStarDerivAt`,
   `Papers.arxiv_2203_06916.CStarDifferentiableAt`, `Papers.arxiv_2203_06916.cstarDeriv`,
   uniqueness under density of invertible elements, basic calculus rules, and polynomial
   evaluation differentiation.
2. **$C^*$-algebraic closed discs**: `Papers.arxiv_2203_06916.cstarClosedDisc`, characterization of
   the unit disc via norm, specializations to $\mathbb{C}$ and $C(X, \mathbb{C})$, convexity, and
   positive/negative membership witnesses.
3. **Ordered noncommutative root products**: `Papers.arxiv_2203_06916.noncommRootProd`,
   `noncommRootProdDeriv`, degree-$2$ specialization, and identification with
   commutative polynomial products and derivatives.
4. **Positive $C^*$-convex combinations**: `Papers.arxiv_2203_06916.IsPosConvexComb` and the
   midpoint witness `Papers.arxiv_2203_06916.isPosConvexComb_two_midpoint`.

## Main declarations

* `Papers.arxiv_2203_06916.HasCStarDerivAt`, `Papers.arxiv_2203_06916.CStarDifferentiableAt`,
  `Papers.arxiv_2203_06916.cstarDeriv`, `Papers.arxiv_2203_06916.HasCStarDerivAt.unique`,
  `Papers.arxiv_2203_06916.HasCStarDerivAt.cstarDeriv_eq`,
  `Papers.arxiv_2203_06916.hasCStarDerivAt_const`, `Papers.arxiv_2203_06916.hasCStarDerivAt_id`,
  `Papers.arxiv_2203_06916.HasCStarDerivAt.add`, `Papers.arxiv_2203_06916.HasCStarDerivAt.sub`,
  `Papers.arxiv_2203_06916.HasCStarDerivAt.neg`,
  `Papers.arxiv_2203_06916.HasCStarDerivAt.smul_left`,
  `Papers.arxiv_2203_06916.HasCStarDerivAt.mul`,
  `Papers.arxiv_2203_06916.HasCStarDerivAt.polynomial_eval`,
  `Papers.arxiv_2203_06916.cstarDeriv_polynomial_eval`.
* `Papers.arxiv_2203_06916.cstarClosedDisc`, `Papers.arxiv_2203_06916.mem_cstarClosedDisc_one_iff`,
  `Papers.arxiv_2203_06916.mem_cstarClosedDisc_one_iff_norm_le_one`,
  `Papers.arxiv_2203_06916.mem_cstarClosedDisc_one_complex_iff`,
  `Papers.arxiv_2203_06916.mem_cstarClosedDisc_one_continuousMap_iff`,
  `Papers.arxiv_2203_06916.convex_cstarClosedDisc_one`,
  `Papers.arxiv_2203_06916.zero_mem_cstarClosedDisc_one`,
  `Papers.arxiv_2203_06916.self_mem_cstarClosedDisc_one`,
  `Papers.arxiv_2203_06916.not_two_mem_cstarClosedDisc_zero_one`.
* `Papers.arxiv_2203_06916.noncommRootProd`, `Papers.arxiv_2203_06916.noncommRootProdDeriv`,
  `Papers.arxiv_2203_06916.noncommRootProdDeriv_two`,
  `Papers.arxiv_2203_06916.noncommRootProd_eq_eval_prod`,
  `Papers.arxiv_2203_06916.noncommRootProdDeriv_eq_eval_derivative`,
  `Papers.arxiv_2203_06916.eval_derivative_prod_X_sub_C`.
* `Papers.arxiv_2203_06916.IsPosConvexComb`,
  `Papers.arxiv_2203_06916.isPosConvexComb_two_midpoint`.

## Source correspondence

* `SENDOV.tex`:
  - Definition 2.1: `Papers.arxiv_2203_06916.HasCStarDerivAt`,
    `Papers.arxiv_2203_06916.CStarDifferentiableAt`, `Papers.arxiv_2203_06916.cstarDeriv`,
    `Papers.arxiv_2203_06916.HasCStarDerivAt.unique`.
  - Theorem 2.2, Equation (1): `Papers.arxiv_2203_06916.IsPosConvexComb`.
  - Definition 2.3: `Papers.arxiv_2203_06916.cstarClosedDisc`.
  - Conjecture 2.5: `Papers.arxiv_2203_06916.noncommRootProd`,
    `Papers.arxiv_2203_06916.noncommRootProdDeriv`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06916

/-! ### 1. $C^*$-Algebraic Differentiation -/

section CStarDeriv

variable {A : Type*} [CommCStarAlgebra A]

/-- A map $f : A \to A$ on a unital commutative $C^*$-algebra has $C^*$-algebraic derivative
$L$ at $\omega$ if $(z - \omega)^{-1}(f(z) - f(\omega)) \to L$ as $z \to \omega$ over elements
with $z - \omega$ invertible. -/
def HasCStarDerivAt (f : A → A) (L ω : A) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : A, IsUnit (z - ω) → ‖z - ω‖ < δ →
    ‖Ring.inverse (z - ω) * (f z - f ω) - L‖ < ε

lemma hasCStarDerivAt_def (f : A → A) (L ω : A) :
    HasCStarDerivAt f L ω =
      (∀ ε > 0, ∃ δ > 0, ∀ z : A, IsUnit (z - ω) → ‖z - ω‖ < δ →
        ‖Ring.inverse (z - ω) * (f z - f ω) - L‖ < ε) :=
  rfl

@[simp, grind =]
lemma hasCStarDerivAt_iff {f : A → A} {L ω : A} :
    HasCStarDerivAt f L ω ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z : A, IsUnit (z - ω) → ‖z - ω‖ < δ →
        ‖Ring.inverse (z - ω) * (f z - f ω) - L‖ < ε :=
  Iff.rfl

/-- A map $f : A \to A$ on a unital commutative $C^*$-algebra is $C^*$-algebraic differentiable at
$\omega$ if it admits a $C^*$-algebraic derivative at $\omega$. -/
def CStarDifferentiableAt (f : A → A) (ω : A) : Prop :=
  ∃ L : A, HasCStarDerivAt f L ω

lemma cstarDifferentiableAt_def (f : A → A) (ω : A) :
    CStarDifferentiableAt f ω = ∃ L : A, HasCStarDerivAt f L ω :=
  rfl

@[simp, grind =]
lemma cstarDifferentiableAt_iff {f : A → A} {ω : A} :
    CStarDifferentiableAt f ω ↔ ∃ L : A, HasCStarDerivAt f L ω :=
  Iff.rfl

/-- A chosen $C^*$-algebraic derivative of $f : A \to A$ at $\omega$ (or $0$ if $f$ is not
$C^*$-algebraic differentiable at $\omega$). -/
noncomputable def cstarDeriv (f : A → A) (ω : A) : A := by
  classical
  exact if h : CStarDifferentiableAt f ω then Classical.choose h else 0

lemma cstarDeriv_def (f : A → A) (ω : A) :
    cstarDeriv f ω = by
      classical
      exact if h : CStarDifferentiableAt f ω then Classical.choose h else 0 :=
  rfl

/-- Uniqueness of the $C^*$-algebraic derivative when the unit group of $A$ is dense. -/
theorem HasCStarDerivAt.unique (hdense : Dense {u : A | IsUnit u}) {f : A → A} {L₁ L₂ ω : A}
    (h₁ : HasCStarDerivAt f L₁ ω) (h₂ : HasCStarDerivAt f L₂ ω) : L₁ = L₂ := by
  by_contra hne
  have hpos : 0 < ‖L₁ - L₂‖ := norm_sub_pos_iff.mpr hne
  have hε : 0 < ‖L₁ - L₂‖ / 2 := half_pos hpos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h₁ (‖L₁ - L₂‖ / 2) hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h₂ (‖L₁ - L₂‖ / 2) hε
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨u, hu_ball, hu_unit⟩ := Metric.dense_iff.mp hdense 0 (min δ₁ δ₂) hδ
  rw [Metric.mem_ball, dist_zero_right] at hu_ball
  rw [Set.mem_ofPred_eq] at hu_unit
  have hsub : (ω + u) - ω = u := add_sub_cancel_left ω u
  have h1 := hδ₁ (ω + u) (by rwa [hsub])
    (by rw [hsub]; exact lt_of_lt_of_le hu_ball (min_le_left _ _))
  have h2 := hδ₂ (ω + u) (by rwa [hsub])
    (by rw [hsub]; exact lt_of_lt_of_le hu_ball (min_le_right _ _))
  have htri : ‖L₁ - L₂‖ < ‖L₁ - L₂‖ := by
    calc ‖L₁ - L₂‖
        = ‖(Ring.inverse ((ω + u) - ω) * (f (ω + u) - f ω) - L₂) -
            (Ring.inverse ((ω + u) - ω) * (f (ω + u) - f ω) - L₁)‖ := by
          congr 1; abel
      _ ≤ ‖Ring.inverse ((ω + u) - ω) * (f (ω + u) - f ω) - L₂‖ +
            ‖Ring.inverse ((ω + u) - ω) * (f (ω + u) - f ω) - L₁‖ := norm_sub_le _ _
      _ < ‖L₁ - L₂‖ / 2 + ‖L₁ - L₂‖ / 2 := add_lt_add h2 h1
      _ = ‖L₁ - L₂‖ := add_halves _
  exact lt_irrefl _ htri

/-- If the unit group of $A$ is dense and $f$ has $C^*$-algebraic derivative $L$ at $\omega$, then
`cstarDeriv f ω = L`. -/
theorem HasCStarDerivAt.cstarDeriv_eq (hdense : Dense {u : A | IsUnit u}) {f : A → A} {L ω : A}
    (h : HasCStarDerivAt f L ω) : cstarDeriv f ω = L := by
  classical
  have hc : CStarDifferentiableAt f ω := ⟨L, h⟩
  have hch : cstarDeriv f ω = Classical.choose hc := by
    rw [cstarDeriv_def]
    exact dite_eq_left hc
  rw [hch]
  exact HasCStarDerivAt.unique hdense (Classical.choose_spec hc) h

/-- Every constant map has $C^*$-algebraic derivative $0$. -/
theorem hasCStarDerivAt_const (c ω : A) : HasCStarDerivAt (fun _ ↦ c) 0 ω := by
  intro ε hε
  refine ⟨1, one_pos, fun z _ _ ↦ ?_⟩
  simpa using hε

/-- The identity map has $C^*$-algebraic derivative $1$ everywhere. -/
theorem hasCStarDerivAt_id (ω : A) : HasCStarDerivAt (fun z ↦ z) 1 ω := by
  intro ε hε
  refine ⟨1, one_pos, fun z hz _ ↦ ?_⟩
  simpa [Ring.inverse_mul_cancel (z - ω) hz] using hε

/-- Sum rule for $C^*$-algebraic differentiation. -/
theorem HasCStarDerivAt.add {f g : A → A} {L₁ L₂ ω : A} (hf : HasCStarDerivAt f L₁ ω)
    (hg : HasCStarDerivAt g L₂ ω) : HasCStarDerivAt (fun z ↦ f z + g z) (L₁ + L₂) ω := by
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz hlt ↦ ?_⟩
  have h1 := hδ₁ z hz (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 := hδ₂ z hz (lt_of_lt_of_le hlt (min_le_right _ _))
  have hid : Ring.inverse (z - ω) * ((f z + g z) - (f ω + g ω)) - (L₁ + L₂) =
      (Ring.inverse (z - ω) * (f z - f ω) - L₁) +
        (Ring.inverse (z - ω) * (g z - g ω) - L₂) := by
    ring
  rw [hid]
  calc ‖(Ring.inverse (z - ω) * (f z - f ω) - L₁) +
          (Ring.inverse (z - ω) * (g z - g ω) - L₂)‖
      ≤ ‖Ring.inverse (z - ω) * (f z - f ω) - L₁‖ +
          ‖Ring.inverse (z - ω) * (g z - g ω) - L₂‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves _

/-- Negation rule for $C^*$-algebraic differentiation. -/
theorem HasCStarDerivAt.neg {f : A → A} {L ω : A} (hf : HasCStarDerivAt f L ω) :
    HasCStarDerivAt (fun z ↦ -f z) (-L) ω := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hf ε hε
  refine ⟨δ, hδ_pos, fun z hz hlt ↦ ?_⟩
  have hid : Ring.inverse (z - ω) * (-f z - -f ω) - -L =
      -(Ring.inverse (z - ω) * (f z - f ω) - L) := by
    ring
  rw [hid, norm_neg]
  exact hδ z hz hlt

/-- Difference rule for $C^*$-algebraic differentiation. -/
theorem HasCStarDerivAt.sub {f g : A → A} {L₁ L₂ ω : A} (hf : HasCStarDerivAt f L₁ ω)
    (hg : HasCStarDerivAt g L₂ ω) : HasCStarDerivAt (fun z ↦ f z - g z) (L₁ - L₂) ω := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Left multiplication by a constant element $c \in A$ for $C^*$-algebraic differentiation. -/
theorem HasCStarDerivAt.smul_left (c : A) {f : A → A} {L ω : A} (hf : HasCStarDerivAt f L ω) :
    HasCStarDerivAt (fun z ↦ c * f z) (c * L) ω := by
  intro ε hε
  have hc_pos : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hf (ε / (‖c‖ + 1)) (div_pos hε hc_pos)
  refine ⟨δ, hδ_pos, fun z hz hlt ↦ ?_⟩
  have hid : Ring.inverse (z - ω) * (c * f z - c * f ω) - c * L =
      c * (Ring.inverse (z - ω) * (f z - f ω) - L) := by
    ring
  rw [hid]
  calc ‖c * (Ring.inverse (z - ω) * (f z - f ω) - L)‖
      ≤ ‖c‖ * ‖Ring.inverse (z - ω) * (f z - f ω) - L‖ := norm_mul_le _ _
    _ ≤ (‖c‖ + 1) * ‖Ring.inverse (z - ω) * (f z - f ω) - L‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left (hδ z hz hlt) hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Product rule for $C^*$-algebraic differentiation under continuity of the right factor at
$\omega$. -/
theorem HasCStarDerivAt.mul {f g : A → A} {L₁ L₂ ω : A} (hf : HasCStarDerivAt f L₁ ω)
    (hg : HasCStarDerivAt g L₂ ω) (hg_cont : ContinuousAt g ω) :
    HasCStarDerivAt (fun z ↦ f z * g z) (L₁ * g ω + f ω * L₂) ω := by
  intro ε hε
  have hgω_pos : 0 < ‖g ω‖ + 1 := by positivity
  have hL₁_pos : 0 < ‖L₁‖ + 1 := by positivity
  have hfω_pos : 0 < ‖f ω‖ + 1 := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg_cont 1 one_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hg_cont (ε / (3 * (‖L₁‖ + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hf (ε / (3 * (‖g ω‖ + 1))) (by positivity)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hg (ε / (3 * (‖f ω‖ + 1))) (by positivity)
  refine ⟨min δ₀ (min δ₁ (min δ₂ δ₃)), lt_min hδ₀_pos (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)),
    fun z hz hlt ↦ ?_⟩
  have hlt0 : dist z ω < δ₀ := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt1 : dist z ω < δ₁ := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hlt2 : ‖z - ω‖ < δ₂ :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlt3 : ‖z - ω‖ < δ₃ :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hgz_le : ‖g z‖ ≤ ‖g ω‖ + 1 := by
    have hbd := hδ₀ hlt0
    rw [dist_eq_norm] at hbd
    calc ‖g z‖ = ‖(g z - g ω) + g ω‖ := by congr 1; abel
      _ ≤ ‖g z - g ω‖ + ‖g ω‖ := norm_add_le _ _
      _ ≤ 1 + ‖g ω‖ := by linarith
      _ = ‖g ω‖ + 1 := add_comm _ _
  have hterm1 : ‖(Ring.inverse (z - ω) * (f z - f ω) - L₁) * g z‖ < ε / 3 := by
    calc ‖(Ring.inverse (z - ω) * (f z - f ω) - L₁) * g z‖
        ≤ ‖Ring.inverse (z - ω) * (f z - f ω) - L₁‖ * ‖g z‖ := norm_mul_le _ _
      _ ≤ ‖Ring.inverse (z - ω) * (f z - f ω) - L₁‖ * (‖g ω‖ + 1) :=
          mul_le_mul_of_nonneg_left hgz_le (norm_nonneg _)
      _ < (ε / (3 * (‖g ω‖ + 1))) * (‖g ω‖ + 1) :=
          mul_lt_mul_of_pos_right (hδ₂ z hz hlt2) hgω_pos
      _ = ε / 3 := by field_simp
  have hterm2 : ‖L₁ * (g z - g ω)‖ < ε / 3 := by
    have hbd := hδ₁ hlt1
    rw [dist_eq_norm] at hbd
    calc ‖L₁ * (g z - g ω)‖
        ≤ ‖L₁‖ * ‖g z - g ω‖ := norm_mul_le _ _
      _ ≤ (‖L₁‖ + 1) * ‖g z - g ω‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖L₁‖ + 1) * (ε / (3 * (‖L₁‖ + 1))) := mul_lt_mul_of_pos_left hbd hL₁_pos
      _ = ε / 3 := by field_simp
  have hterm3 : ‖f ω * (Ring.inverse (z - ω) * (g z - g ω) - L₂)‖ < ε / 3 := by
    calc ‖f ω * (Ring.inverse (z - ω) * (g z - g ω) - L₂)‖
        ≤ ‖f ω‖ * ‖Ring.inverse (z - ω) * (g z - g ω) - L₂‖ := norm_mul_le _ _
      _ ≤ (‖f ω‖ + 1) * ‖Ring.inverse (z - ω) * (g z - g ω) - L₂‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖f ω‖ + 1) * (ε / (3 * (‖f ω‖ + 1))) :=
          mul_lt_mul_of_pos_left (hδ₃ z hz hlt3) hfω_pos
      _ = ε / 3 := by field_simp
  have hid : Ring.inverse (z - ω) * (f z * g z - f ω * g ω) - (L₁ * g ω + f ω * L₂) =
      (Ring.inverse (z - ω) * (f z - f ω) - L₁) * g z + L₁ * (g z - g ω) +
        f ω * (Ring.inverse (z - ω) * (g z - g ω) - L₂) := by
    ring
  rw [hid]
  calc ‖(Ring.inverse (z - ω) * (f z - f ω) - L₁) * g z + L₁ * (g z - g ω) +
          f ω * (Ring.inverse (z - ω) * (g z - g ω) - L₂)‖
      ≤ ‖(Ring.inverse (z - ω) * (f z - f ω) - L₁) * g z + L₁ * (g z - g ω)‖ +
          ‖f ω * (Ring.inverse (z - ω) * (g z - g ω) - L₂)‖ := norm_add_le _ _
    _ ≤ (‖(Ring.inverse (z - ω) * (f z - f ω) - L₁) * g z‖ + ‖L₁ * (g z - g ω)‖) +
          ‖f ω * (Ring.inverse (z - ω) * (g z - g ω) - L₂)‖ := by
        gcongr
        exact norm_add_le _ _
    _ < ε := by linarith

private lemma hasCStarDerivAt_pow (n : ℕ) (ω : A) :
    HasCStarDerivAt (fun z : A ↦ z ^ n) ((n : A) * ω ^ (n - 1)) ω := by
  induction n with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using hasCStarDerivAt_const (1 : A) ω
  | succ k ih =>
    have hmul := ih.mul (hasCStarDerivAt_id ω) continuousAt_id
    have heq : (fun z : A ↦ z ^ (k + 1)) = fun z : A ↦ z ^ k * z := by
      funext z
      exact pow_succ z k
    rw [heq]
    have hderiv : ((k : A) * ω ^ (k - 1)) * ω + ω ^ k * 1 =
        (((k + 1 : ℕ) : A) * ω ^ (k + 1 - 1)) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
        calc ((m : A) + 1) * ω ^ m * ω + ω ^ (m + 1)
            = ((m : A) + 1) * (ω ^ m * ω) + ω ^ (m + 1) := by ring
          _ = ((m : A) + 1) * ω ^ (m + 1) + ω ^ (m + 1) := by rw [← pow_succ]
          _ = ((m : A) + 1 + 1) * ω ^ (m + 1) := by ring
    exact hderiv ▸ hmul

/-- Every polynomial over $A$ is $C^*$-algebraic differentiable at every $\omega \in A$, with
$C^*$-algebraic derivative equal to the evaluation of its formal derivative at $\omega$. -/
theorem HasCStarDerivAt.polynomial_eval (p : Polynomial A) (ω : A) :
    HasCStarDerivAt (fun z ↦ p.eval z) (p.derivative.eval ω) ω := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Polynomial.derivative_add] using hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    simpa only [mul_assoc] using (hasCStarDerivAt_pow n ω).smul_left a

/-- When the unit group of $A$ is dense, `cstarDeriv` of polynomial evaluation coincides with
evaluation of the formal derivative. -/
theorem cstarDeriv_polynomial_eval (hdense : Dense {u : A | IsUnit u}) (p : Polynomial A)
    (ω : A) : cstarDeriv (fun z ↦ p.eval z) ω = p.derivative.eval ω :=
  (HasCStarDerivAt.polynomial_eval p ω).cstarDeriv_eq hdense

end CStarDeriv

/-! ### 2. $C^*$-Algebraic Closed Unit Disc -/

/-- The $C^*$-algebraic closed disc centered at $a \in A$ of radius $r \in \mathbb{R}$, consisting
of elements $z \in A$ with $(z - a)(z - a)^* \le \sqrt{r} \cdot 1$. -/
def cstarClosedDisc {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) (r : ℝ) : Set A :=
  {z : A | (z - a) * star (z - a) ≤ algebraMap ℝ A (Real.sqrt r)}

lemma cstarClosedDisc_def {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) (r : ℝ) :
    cstarClosedDisc a r = {z : A | (z - a) * star (z - a) ≤ algebraMap ℝ A (Real.sqrt r)} :=
  rfl

@[simp, grind =]
lemma mem_cstarClosedDisc_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] {a z : A} {r : ℝ} :
    z ∈ cstarClosedDisc a r ↔ (z - a) * star (z - a) ≤ algebraMap ℝ A (Real.sqrt r) :=
  Iff.rfl

/-- Characterization of membership in `cstarClosedDisc a 1` by $(z - a)(z - a)^* \le 1$. -/
lemma mem_cstarClosedDisc_one_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] {a z : A} :
    z ∈ cstarClosedDisc a 1 ↔ (z - a) * star (z - a) ≤ 1 := by
  simp only [mem_cstarClosedDisc_iff, Real.sqrt_one, map_one]

section CStarClosedDisc

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Characterization of membership in `cstarClosedDisc a 1` by the norm bound $\|z - a\| \le 1$. -/
theorem mem_cstarClosedDisc_one_iff_norm_le_one {a z : A} :
    z ∈ cstarClosedDisc a 1 ↔ ‖z - a‖ ≤ 1 := by
  rw [mem_cstarClosedDisc_one_iff,
    ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg (z - a)),
    CStarRing.norm_self_mul_star, ← sq, sq_le_one_iff₀ (norm_nonneg _)]

/-- Convexity of the $C^*$-algebraic closed unit disc `cstarClosedDisc a 1`. -/
theorem convex_cstarClosedDisc_one (a : A) : Convex ℝ (cstarClosedDisc a 1) := by
  have h : cstarClosedDisc a 1 = Metric.closedBall a 1 := by
    ext z
    rw [mem_cstarClosedDisc_one_iff_norm_le_one, Metric.mem_closedBall, dist_eq_norm]
  rw [h]
  exact convex_closedBall a 1

/-- The origin belongs to the unit disc `cstarClosedDisc 0 1`. -/
theorem zero_mem_cstarClosedDisc_one : (0 : A) ∈ cstarClosedDisc 0 1 := by
  rw [mem_cstarClosedDisc_one_iff_norm_le_one, sub_zero, norm_zero]
  exact zero_le_one

/-- Every center $a \in A$ belongs to its own unit disc `cstarClosedDisc a 1`. -/
theorem self_mem_cstarClosedDisc_one (a : A) : a ∈ cstarClosedDisc a 1 := by
  rw [mem_cstarClosedDisc_one_iff_norm_le_one, sub_self, norm_zero]
  exact zero_le_one

/-- In any nontrivial unital $C^*$-algebra, $2$ does not belong to `cstarClosedDisc 0 1`. -/
theorem not_two_mem_cstarClosedDisc_zero_one [Nontrivial A] :
    (2 : A) ∉ cstarClosedDisc 0 1 := by
  rw [mem_cstarClosedDisc_one_iff_norm_le_one, sub_zero]
  have h2 : (2 : A) = (2 : ℝ) • (1 : A) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [h2, norm_smul, Real.norm_ofNat, norm_one, mul_one]
  norm_num

end CStarClosedDisc

section ComplexAndContinuousMapDisc

section ComplexDisc

open scoped ComplexOrder

/-- Specialization of `cstarClosedDisc a 1` to $\mathbb{C}$ coincides with
`Metric.closedBall a 1`. -/
theorem mem_cstarClosedDisc_one_complex_iff {a z : ℂ} :
    z ∈ cstarClosedDisc a 1 ↔ z ∈ Metric.closedBall a 1 := by
  rw [mem_cstarClosedDisc_one_iff_norm_le_one, Metric.mem_closedBall, dist_eq_norm]

end ComplexDisc

/-- Specialization of `cstarClosedDisc a 1` to $C(X, \mathbb{C})$ for compact $X$ coincides with
pointwise unit norm bounds. -/
theorem mem_cstarClosedDisc_one_continuousMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PartialOrder C(X, ℂ)] [StarOrderedRing C(X, ℂ)] {a z : C(X, ℂ)} :
    z ∈ cstarClosedDisc a 1 ↔ ∀ x : X, ‖z x - a x‖ ≤ 1 := by
  rw [mem_cstarClosedDisc_one_iff_norm_le_one, ContinuousMap.norm_le _ zero_le_one]
  simp only [ContinuousMap.sub_apply]

end ComplexAndContinuousMapDisc

/-! ### 3. Ordered Noncommutative Product and Formal Derivative -/

section NoncommRootProd

/-- Evaluation formula for the formal derivative of a split monic product
$\prod_{i=0}^{n-1} (X - a_i)$ over any commutative ring $R$:
$\bigl(\prod_i (X - a_i)\bigr)'(z) = \sum_{j=0}^{n-1} \prod_{i \ne j} (z - a_i)$. -/
theorem eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (z : R) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).derivative.eval z =
      ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (z - a i) := by
  rw [Polynomial.derivative_prod_finset]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, mul_one, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Ordered noncommutative root product $\prod_{j=0}^{n-1} (z - a_j)$ in any ring $A$. -/
def noncommRootProd {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) : A :=
  ((List.finRange n).map fun j ↦ z - a j).prod

/-- Ordered noncommutative formal derivative
$\sum_{j=0}^{n-1} \prod_{i \ne j} (z - a_i)$ of `noncommRootProd a z` in any ring $A$. -/
def noncommRootProdDeriv {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, (((List.finRange n).eraseIdx j.1).map fun i ↦ z - a i).prod

lemma noncommRootProd_def {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) :
    noncommRootProd a z = ((List.finRange n).map fun j ↦ z - a j).prod :=
  rfl

lemma noncommRootProdDeriv_def {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) :
    noncommRootProdDeriv a z =
      ∑ j : Fin n, (((List.finRange n).eraseIdx j.1).map fun i ↦ z - a i).prod :=
  rfl

/-- Explicit formula for the ordered noncommutative derivative of a degree-$2$ monic product. -/
theorem noncommRootProdDeriv_two {A : Type*} [Ring A] (a : Fin 2 → A) (z : A) :
    noncommRootProdDeriv a z = 2 * z - (a 0 + a 1) := by
  rw [noncommRootProdDeriv_def, Fin.sum_univ_two]
  have h0 : ((List.finRange 2).eraseIdx (0 : Fin 2).1) = [1] := rfl
  have h1 : ((List.finRange 2).eraseIdx (1 : Fin 2).1) = [0] := rfl
  rw [h0, h1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [two_mul]
  abel

/-- In a commutative ring, `noncommRootProd a z` equals the evaluation of
$\prod_j (X - C(a_j))$. -/
theorem noncommRootProd_eq_eval_prod {A : Type*} [CommRing A] {n : ℕ} (a : Fin n → A) (z : A) :
    noncommRootProd a z = (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).eval z := by
  rw [noncommRootProd_def, ← Fin.prod_univ_def]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- In a commutative ring, `noncommRootProdDeriv a z` equals the evaluation of the formal
derivative of $\prod_j (X - C(a_j))$. -/
theorem noncommRootProdDeriv_eq_eval_derivative {A : Type*} [CommRing A] {n : ℕ} (a : Fin n → A)
    (z : A) :
    noncommRootProdDeriv a z =
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).derivative.eval z := by
  classical
  rw [noncommRootProdDeriv_def, eval_derivative_prod_X_sub_C]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hperm : ((List.finRange n).eraseIdx j.1 : Multiset (Fin n)) = (Finset.univ.erase j).val := by
    have herase : (List.finRange n).eraseIdx j.1 = (List.finRange n).erase j := by
      have hlen : j.1 < (List.finRange n).length := by simp
      have hj : (List.finRange n)[j.1]'hlen = j := List.getElem_finRange hlen
      conv_rhs => rw [← hj]
      exact (List.nodup_finRange n).erase_getElem j.1 hlen |>.symm
    rw [herase]
    rfl
  rw [Finset.prod_eq_multiset_prod, ← hperm]
  simp [Multiset.prod_coe]

end NoncommRootProd

/-! ### 4. Positive $C^*$-Convex Combination -/

section PosConvexComb

/-- An element $z \in A$ is a positive $C^*$-convex combination of $a : \mathrm{Fin}\,n \to A$ if
$z = \sum_j \omega_j a_j$ for some $\omega_j \ge 0$ with $\sum_j \omega_j = 1$. -/
def IsPosConvexComb {A : Type*} [Ring A] [PartialOrder A] {n : ℕ} (a : Fin n → A) (z : A) :
    Prop :=
  ∃ ω : Fin n → A, (∀ j, 0 ≤ ω j) ∧ z = ∑ j, ω j * a j ∧ ∑ j, ω j = 1

lemma isPosConvexComb_def {A : Type*} [Ring A] [PartialOrder A] {n : ℕ} (a : Fin n → A) (z : A) :
    IsPosConvexComb a z =
      (∃ ω : Fin n → A, (∀ j, 0 ≤ ω j) ∧ z = ∑ j, ω j * a j ∧ ∑ j, ω j = 1) :=
  rfl

@[simp, grind =]
lemma isPosConvexComb_iff {A : Type*} [Ring A] [PartialOrder A] {n : ℕ} {a : Fin n → A} {z : A} :
    IsPosConvexComb a z ↔ ∃ ω : Fin n → A, (∀ j, 0 ≤ ω j) ∧ z = ∑ j, ω j * a j ∧ ∑ j, ω j = 1 :=
  Iff.rfl

/-- The midpoint $\frac{1}{2}(a_0 + a_1)$ is a positive $C^*$-convex combination of
$a : \mathrm{Fin}\,2 \to A$ in any unital ordered $C^*$-algebra. -/
theorem isPosConvexComb_two_midpoint {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : Fin 2 → A) : IsPosConvexComb a ((2⁻¹ : ℂ) • (a 0 + a 1)) := by
  refine ⟨fun _ ↦ (2⁻¹ : ℝ) • (1 : A), fun _ ↦ ?_, ?_, ?_⟩
  · have hhalf : (2⁻¹ : ℝ) • (1 : A) =
        star ((Real.sqrt (2⁻¹) : ℝ) • (1 : A)) * ((Real.sqrt (2⁻¹) : ℝ) • (1 : A)) := by
      rw [star_smul, star_trivial, star_one, smul_mul_smul_comm, one_mul,
        Real.mul_self_sqrt (by positivity)]
    rw [hhalf]
    exact star_mul_self_nonneg _
  · dsimp only
    rw [Fin.sum_univ_two]
    have hsmul : ((2⁻¹ : ℝ) • (1 : A)) = ((2⁻¹ : ℂ) • (1 : A)) := by
      rw [← Complex.coe_smul]
      norm_num
    simp only [hsmul, smul_mul_assoc, one_mul, smul_add]
  · rw [Fin.sum_univ_two, ← add_smul]
    norm_num

end PosConvexComb

end Papers.arxiv_2203_06916
