module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v1),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2203_08747.BoundaryComparison

/-!
# Uniqueness and Continuity of the Constraint Root and Existence of an Interior Minimizer

This module establishes the direct variational compactness argument of Section 4 of Hu
(`arXiv:2203.08747v1`):
1. Monotonicity and ray concavity of the constraint fixed-point operator $\mathbf{f}(1, \mathbf{t})$
   on $[0, \infty)^n$ for $\mathbf{w} \in \mathscr{A}$, implying uniqueness of the positive root
   $\mathbf{t}(\mathbf{w}) \in (0, 1]^n$.
2. Continuity of $\mathbf{t}(\mathbf{w})$, the Lagrange multiplier map $\mathbf{c}(\mathbf{w})$,
   and the constrained functional $J(\mathbf{w})$ on the closed admissible set $\mathscr{A}$.
3. Existence of a global minimizer $\mathbf{w}_0 \in \mathscr{A}$ of $J$ for $\lambda > \lambda_*$
   via coercivity, Poincaré, and finite-dimensional compactness, and
   membership $\mathbf{w}_0 \in \mathscr{A}^\circ$ via the boundary strict comparison estimate.
-/

@[expose] public section

namespace Papers.arxiv_2203_08747

open Matrix Filter Topology Set
open scoped Matrix

section RootUniquenessAndContinuity

variable {V : Type*} [Fintype V] {n : ℕ}

private lemma scalar_concavity_sqrt_sub_sq {C u0 u θ : ℝ}
    (hC : 0 ≤ C) (hu0_pos : 0 < u0) (hC_le : C ≤ u0 ^ 2) (hu_ge : u0 ≤ u)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * Real.sqrt (u ^ 2 - C) + (1 - θ) * Real.sqrt (u0 ^ 2 - C) ≤
      Real.sqrt ((θ * u + (1 - θ) * u0) ^ 2 - C) := by
  let v : ℝ := θ * u + (1 - θ) * u0
  have hv_ge : u0 ≤ v := by dsimp [v]; nlinarith
  have hu_sq : 0 ≤ u ^ 2 - C := by nlinarith
  have hu0_sq : 0 ≤ u0 ^ 2 - C := by linarith
  have hv_sq : 0 ≤ v ^ 2 - C := by nlinarith
  refine Real.le_sqrt_of_sq_le ?_
  let s1 := Real.sqrt (u ^ 2 - C)
  let s0 := Real.sqrt (u0 ^ 2 - C)
  have hs1_nonneg : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs1_sq : s1 ^ 2 = u ^ 2 - C := Real.sq_sqrt hu_sq
  have hs0_sq : s0 ^ 2 = u0 ^ 2 - C := Real.sq_sqrt hu0_sq
  have hprod_nonneg : 0 ≤ s1 * s0 := mul_nonneg hs1_nonneg hs0_nonneg
  have huu0_nonneg : 0 ≤ u * u0 - C := by nlinarith
  have hprod_le : s1 * s0 ≤ u * u0 - C := by
    have hsq_diff : (s1 * s0) ^ 2 ≤ (u * u0 - C) ^ 2 := by
      have h1 : (s1 * s0) ^ 2 = (u ^ 2 - C) * (u0 ^ 2 - C) := by
        calc (s1 * s0) ^ 2 = s1 ^ 2 * s0 ^ 2 := by ring
          _ = (u ^ 2 - C) * (u0 ^ 2 - C) := by rw [hs1_sq, hs0_sq]
      have h2 : (u * u0 - C) ^ 2 - (u ^ 2 - C) * (u0 ^ 2 - C) = C * (u - u0) ^ 2 := by ring
      nlinarith [sq_nonneg (u - u0)]
    nlinarith
  have hdiff : v ^ 2 - C - (θ * s1 + (1 - θ) * s0) ^ 2 =
      2 * θ * (1 - θ) * (u * u0 - C - s1 * s0) := by
    calc v ^ 2 - C - (θ * s1 + (1 - θ) * s0) ^ 2
        = (θ * u + (1 - θ) * u0) ^ 2 - C - (θ ^ 2 * s1 ^ 2 + (1 - θ) ^ 2 * s0 ^ 2 +
            2 * θ * (1 - θ) * (s1 * s0)) := by dsimp [v]; ring
      _ = (θ * u + (1 - θ) * u0) ^ 2 - C - (θ ^ 2 * (u ^ 2 - C) + (1 - θ) ^ 2 * (u0 ^ 2 - C) +
            2 * θ * (1 - θ) * (s1 * s0)) := by rw [hs1_sq, hs0_sq]
      _ = 2 * θ * (1 - θ) * (u * u0 - C - s1 * s0) := by ring
  have h2θ : 0 ≤ 2 * θ * (1 - θ) := by nlinarith
  nlinarith

private lemma constraintLinearTerm_zero_pos [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} (w_ : Fin n → V → ℝ) (i : Fin n) :
    0 < constraintLinearTerm G μ w K S P N p w_ 0 i := by
  have hn : 0 < n := Fin.pos i
  rw [constraintLinearTerm_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact div_pos (mul_pos (rowSumInvKT_pos hn hK i) (momentA1_pos hμ G w N p i (w_ i)))
    (hK.P_pos i)

private lemma constraintDiscriminant_zero_nonneg [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (i : Fin n) :
    0 ≤ constraintDiscriminant G μ w K S P N p lam w_ 1 0 i := by
  have hn : 0 < n := Fin.pos i
  exact constraintDiscriminant_nonneg hn hμ hK hlam hw_ zero_le_one le_rfl (fun _ ↦ le_rfl) i

private lemma constraintLinearTerm_mono [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} (w_ : Fin n → V → ℝ)
    {t₁ t₂ : Fin n → ℝ} (ht12 : ∀ j : Fin n, t₁ j ≤ t₂ j) (i : Fin n) :
    constraintLinearTerm G μ w K S P N p w_ t₁ i ≤
      constraintLinearTerm G μ w K S P N p w_ t₂ i := by
  have hn : 0 < n := Fin.pos i
  rw [constraintLinearTerm_def, constraintLinearTerm_def]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  have hcoeff : 0 ≤ rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
      momentA2 G μ w N p i j (w_ i) (w_ j) :=
    mul_nonneg (mul_nonneg (mul_nonneg (rowSumInvKT_pos hn hK i).le
      (rowSumInvKT_pos hn hK j).le) (hK.sAlpha_nonneg i j))
      (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
  calc t₁ j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j)
      = t₁ j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j)) := by ring
    _ ≤ t₂ j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j)) :=
        mul_le_mul_of_nonneg_right (ht12 j) hcoeff
    _ = t₂ j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j) := by ring

private lemma constraintLinearTerm_ray {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ}
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} (w_ : Fin n → V → ℝ)
    (t : Fin n → ℝ) (θ : ℝ) (i : Fin n) :
    constraintLinearTerm G μ w K S P N p w_ (fun j ↦ θ * t j) i =
      θ * constraintLinearTerm G μ w K S P N p w_ t i +
        (1 - θ) * constraintLinearTerm G μ w K S P N p w_ 0 i := by
  rw [constraintLinearTerm_def, constraintLinearTerm_def, constraintLinearTerm_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      θ * t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j)) =
      ∑ j ∈ Finset.univ.erase i,
        θ * (t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- The constraint fixed-point map $\mathbf{f}(1, \cdot)$ is strictly positive at $\mathbf{0}$
for every $\mathbf{w}$. -/
theorem constraintMapF_one_zero_pos [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} (lam : ℝ)
    (w_ : Fin n → V → ℝ) (i : Fin n) :
    0 < constraintMapF G μ w K S P N p lam w_ 1 0 i := by
  have hn : 0 < n := Fin.pos i
  rw [constraintMapF_def]
  have hB_pos := constraintLinearTerm_zero_pos (G := G) (w := w) (N := N) (p := p) hμ hK w_ i
  have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i)))
      (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
  exact div_pos (add_pos_of_pos_of_nonneg hB_pos (Real.sqrt_nonneg _)) hden_pos

/-- Monotonicity of $\mathbf{f}(1, \cdot)$ on $[0, \infty)^n$. -/
theorem constraintMapF_one_mono [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} (lam : ℝ)
    (w_ : Fin n → V → ℝ)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : ∀ j : Fin n, 0 ≤ t₁ j) (ht12 : ∀ j : Fin n, t₁ j ≤ t₂ j)
    (i : Fin n) :
    constraintMapF G μ w K S P N p lam w_ 1 t₁ i ≤
      constraintMapF G μ w K S P N p lam w_ 1 t₂ i := by
  have hn : 0 < n := Fin.pos i
  rw [constraintMapF_def, constraintMapF_def]
  have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i)))
      (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hB12 := constraintLinearTerm_mono (G := G) (w := w) (N := N) (p := p) hμ hK w_ ht12 i
  have hB01 := constraintLinearTerm_mono (G := G) (w := w) (N := N) (p := p) hμ hK w_ ht₁ i
  change constraintLinearTerm G μ w K S P N p w_ 0 i ≤
    constraintLinearTerm G μ w K S P N p w_ t₁ i at hB01
  have hB0_pos := constraintLinearTerm_zero_pos (G := G) (w := w) (N := N) (p := p) hμ hK w_ i
  have hdisc12 : constraintDiscriminant G μ w K S P N p lam w_ 1 t₁ i ≤
      constraintDiscriminant G μ w K S P N p lam w_ 1 t₂ i := by
    rw [constraintDiscriminant_def, constraintDiscriminant_def]
    nlinarith
  exact add_le_add hB12 (Real.sqrt_le_sqrt (max_le_max_right 0 hdisc12))

/-- Concavity along rays from $\mathbf{0}$ of $\mathbf{f}(1, \cdot)$ on $[0, \infty)^n$ for
$\mathbf{w} \in \mathscr{A}$: for $\theta \in [0, 1]$ and $\mathbf{t} \ge \mathbf{0}$,
$$\theta \mathbf{f}(1, \mathbf{t}) + (1 - \theta) \mathbf{f}(1, \mathbf{0}) \le
\mathbf{f}(1, \theta \mathbf{t}).$$ -/
theorem constraintMapF_one_concave_ray [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht : ∀ j : Fin n, 0 ≤ t j)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : Fin n) :
    θ * constraintMapF G μ w K S P N p lam w_ 1 t i +
      (1 - θ) * constraintMapF G μ w K S P N p lam w_ 1 0 i ≤
      constraintMapF G μ w K S P N p lam w_ 1 (fun j ↦ θ * t j) i := by
  have hn : 0 < n := Fin.pos i
  let D : ℝ := 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
    momentA2 G μ w N p i i (w_ i) (w_ i)
  have hD_pos : 0 < D :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i)))
      (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
  let C : ℝ := 4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
    momentA2 G μ w N p i i (w_ i) (w_ i) / lam
  have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) zero_le_one) (sourceVecB_nonneg hK N i)) (sq_nonneg _))
    (hK.sAlpha_diag_pos i).le) (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).le) hlam.le
  let u0 : ℝ := constraintLinearTerm G μ w K S P N p w_ 0 i
  let u : ℝ := constraintLinearTerm G μ w K S P N p w_ t i
  have hu0_pos : 0 < u0 := constraintLinearTerm_zero_pos hμ hK w_ i
  have hu_ge : u0 ≤ u := constraintLinearTerm_mono hμ hK w_ ht i
  have hdisc0 : 0 ≤ u0 ^ 2 - C := constraintDiscriminant_zero_nonneg hμ hK hlam hw_ i
  have hdisc_t : 0 ≤ u ^ 2 - C :=
    constraintDiscriminant_nonneg hn hμ hK hlam hw_ zero_le_one le_rfl ht i
  have hdisc_ray : 0 ≤ (θ * u + (1 - θ) * u0) ^ 2 - C := by
    have h1 := constraintDiscriminant_nonneg hn hμ hK hlam hw_ zero_le_one le_rfl
      (fun j ↦ mul_nonneg hθ0 (ht j)) i
    rw [constraintDiscriminant_def, constraintLinearTerm_ray] at h1
    exact h1
  have hsqrt := scalar_concavity_sqrt_sub_sq hC_nonneg hu0_pos (sub_nonneg.mp hdisc0) hu_ge hθ0 hθ1
  rw [constraintMapF_def, constraintMapF_def, constraintMapF_def, constraintLinearTerm_ray]
  have hd_t : max (constraintDiscriminant G μ w K S P N p lam w_ 1 t i) 0 = u ^ 2 - C :=
    max_eq_left hdisc_t
  have hd_0 : max (constraintDiscriminant G μ w K S P N p lam w_ 1 0 i) 0 = u0 ^ 2 - C :=
    max_eq_left hdisc0
  have hd_ray : max (constraintDiscriminant G μ w K S P N p lam w_ 1 (fun j ↦ θ * t j) i) 0 =
      (θ * u + (1 - θ) * u0) ^ 2 - C := by
    rw [constraintDiscriminant_def, constraintLinearTerm_ray]
    exact max_eq_left hdisc_ray
  rw [hd_t, hd_0, hd_ray]
  change θ * ((u + Real.sqrt (u ^ 2 - C)) / D) +
      (1 - θ) * ((u0 + Real.sqrt (u0 ^ 2 - C)) / D) ≤
    (θ * u + (1 - θ) * u0 + Real.sqrt ((θ * u + (1 - θ) * u0) ^ 2 - C)) / D
  have hnum : θ * (u + Real.sqrt (u ^ 2 - C)) + (1 - θ) * (u0 + Real.sqrt (u0 ^ 2 - C)) ≤
      θ * u + (1 - θ) * u0 + Real.sqrt ((θ * u + (1 - θ) * u0) ^ 2 - C) := by
    linarith
  calc θ * ((u + Real.sqrt (u ^ 2 - C)) / D) + (1 - θ) * ((u0 + Real.sqrt (u0 ^ 2 - C)) / D)
      = (θ * (u + Real.sqrt (u ^ 2 - C)) + (1 - θ) * (u0 + Real.sqrt (u0 ^ 2 - C))) / D := by ring
    _ ≤ (θ * u + (1 - θ) * u0 + Real.sqrt ((θ * u + (1 - θ) * u0) ^ 2 - C)) / D :=
        div_le_div_of_nonneg_right hnum hD_pos.le

/-- **Uniqueness of the positive constraint root**: for every $\mathbf{w} \in \mathscr{A}$, there is
a unique $\mathbf{t} \in (0, \infty)^n$ solving $\mathbf{t} = \mathbf{f}(1, \mathbf{t})$. -/
theorem constraintRoot_unique {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t₁ t₂ : Fin n → ℝ}
    (ht₁_pos : ∀ i : Fin n, 0 < t₁ i)
    (ht₁_fix : ∀ i : Fin n, t₁ i = constraintMapF G μ w K S P N p lam w_ 1 t₁ i)
    (ht₂_pos : ∀ i : Fin n, 0 < t₂ i)
    (ht₂_fix : ∀ i : Fin n, t₂ i = constraintMapF G μ w K S P N p lam w_ 1 t₂ i) :
    t₁ = t₂ := by
  have hne : Nonempty V := hG.nonempty
  by_cases hn0 : n = 0
  · subst hn0; exact Subsingleton.elim t₁ t₂
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hle : ∀ (a b : Fin n → ℝ),
        (∀ i, 0 < a i) → (∀ i, a i = constraintMapF G μ w K S P N p lam w_ 1 a i) →
        (∀ i, 0 < b i) → (∀ i, b i = constraintMapF G μ w K S P N p lam w_ 1 b i) →
        ∀ i : Fin n, b i ≤ a i := by
      intro a b ha_pos ha_fix hb_pos hb_fix
      by_contra hnot
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      let θ : ℝ := Finset.univ.inf' huniv (fun i ↦ a i / b i)
      have hθ_pos : 0 < θ := by
        rw [Finset.lt_inf'_iff]
        exact fun i _ ↦ div_pos (ha_pos i) (hb_pos i)
      have hθ_lt1 : θ < 1 := by
        calc θ ≤ a i₀ / b i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
          _ < 1 := (div_lt_one (hb_pos i₀)).mpr hi₀
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' huniv (fun i ↦ a i / b i)
      have hak : a k = θ * b k := by
        have h1 : a k / b k = θ := hk.symm
        exact (div_eq_iff (hb_pos k).ne').mp h1
      have hθb_le_a : ∀ j : Fin n, θ * b j ≤ a j := fun j ↦ by
        have h1 : θ ≤ a j / b j := Finset.inf'_le _ (Finset.mem_univ j)
        exact (le_div_iff₀ (hb_pos j)).mp h1
      have hmono := constraintMapF_one_mono (G := G) (w := w) (N := N) (p := p) hμ hK lam w_
        (fun j ↦ mul_nonneg hθ_pos.le (hb_pos j).le) hθb_le_a k
      have hconc := constraintMapF_one_concave_ray hμ hK hlam hw_
        (fun j ↦ (hb_pos j).le) hθ_pos.le hθ_lt1.le k
      have hf0_pos := constraintMapF_one_zero_pos (G := G) (w := w) (N := N) (p := p) hμ hK lam w_ k
      rw [← ha_fix k, hak] at hmono
      rw [← hb_fix k] at hconc
      nlinarith
    ext i
    exact le_antisymm
      (hle t₂ t₁ ht₂_pos ht₂_fix ht₁_pos ht₁_fix i)
      (hle t₁ t₂ ht₁_pos ht₁_fix ht₂_pos ht₂_fix i)

/-- Every positive fixed point of $\mathbf{f}(1, \cdot)$ on $\mathscr{A}$ equals
`constraintRootT`. -/
theorem constraintRootT_eq_of_fix {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht_pos : ∀ i : Fin n, 0 < t i)
    (ht_fix : ∀ i : Fin n, t i = constraintMapF G μ w K S P N p lam w_ 1 t i) :
    t = constraintRootT G μ w K S P N p lam w_ := by
  obtain ⟨hr_pos, hr_fix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  exact constraintRoot_unique hG hμ hK hlam hw_ ht_pos ht_fix hr_pos hr_fix

private lemma continuous_constraintMapF_one [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ) :
    Continuous (fun q : (Fin n → V → ℝ) × (Fin n → ℝ) ↦
      constraintMapF G μ w K S P N p lam q.1 1 q.2) := by
  refine continuous_pi fun i ↦ ?_
  have hB_cont : Continuous (fun q : (Fin n → V → ℝ) × (Fin n → ℝ) ↦
      constraintLinearTerm G μ w K S P N p q.1 q.2 i) := by
    simp only [constraintLinearTerm_def, momentA1_def, momentA2_def, muIntegral_def]
    fun_prop
  have hdisc_cont : Continuous (fun q : (Fin n → V → ℝ) × (Fin n → ℝ) ↦
      constraintDiscriminant G μ w K S P N p lam q.1 1 q.2 i) := by
    simp only [constraintDiscriminant_def, momentA2_def, muIntegral_def]
    have hh := hB_cont
    fun_prop
  have hden_cont : Continuous (fun q : (Fin n → V → ℝ) × (Fin n → ℝ) ↦
      2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (q.1 i) (q.1 i)) := by
    simp only [momentA2_def, muIntegral_def]
    fun_prop
  have hden_ne : ∀ q : (Fin n → V → ℝ) × (Fin n → ℝ),
      2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (q.1 i) (q.1 i) ≠ 0 := by
    intro q
    have hn : 0 < n := Fin.pos i
    exact (mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i)))
      (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (q.1 i) (q.1 i))).ne'
  simp only [constraintMapF_def]
  exact (hB_cont.add ((hdisc_cont.max continuous_const).sqrt)).div hden_cont hden_ne

private lemma continuousOn_unique_fixed_point_in_box
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A : Set X} {K_box : Set Y} (hK_compact : IsCompact K_box)
    {F : X → Y → Y} (hcont_F : Continuous (Function.uncurry F))
    {r : X → Y} (hmaps : MapsTo r A K_box)
    (hfix : ∀ x ∈ A, r x = F x (r x))
    (huniq : ∀ x₀ ∈ A, ∀ y ∈ K_box, y = F x₀ y → y = r x₀) :
    ContinuousOn r A := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU_open hx₀_U
  by_contra hnot_ev
  have hfreq : ∃ᶠ x in 𝓝[A] x₀, r x ∉ U := Filter.not_eventually.mp hnot_ev
  have hfreq_diff : ∃ᶠ x in 𝓝[A] x₀, r x ∈ K_box \ U :=
    (hfreq.and_eventually
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hmaps hx)).mono
      fun _ h ↦ ⟨h.2, h.1⟩
  have hneBot : (Filter.map r (𝓝[A] x₀) ⊓ 𝓟 (K_box \ U)).NeBot :=
    Filter.frequently_iff_neBot.mp hfreq_diff
  obtain ⟨yStar, hyStar_mem_diff, hyStar_cl⟩ :=
    (hK_compact.diff hU_open) (f := Filter.map r (𝓝[A] x₀) ⊓ 𝓟 (K_box \ U)) inf_le_right
  have hyStar : ClusterPt yStar (Filter.map r (𝓝[A] x₀)) := hyStar_cl.mono inf_le_left
  have hyStar_fix : yStar = F x₀ yStar := by
    by_contra hne_fix
    obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hyStar_V₁, hF_V₂, hdisj⟩ := t2_separation hne_fix
    have hpre : {q : X × Y | F q.1 q.2 ∈ V₂} ∈ nhds (x₀, yStar) :=
      hcont_F.continuousAt (hV₂_open.mem_nhds hF_V₂)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨W, hW_nhds, V₁', hV₁'_nhds, hWV⟩ := hpre
    have hV₁_inter : V₁ ∩ V₁' ∈ nhds yStar :=
      Filter.inter_mem (hV₁_open.mem_nhds hyStar_V₁) hV₁'_nhds
    have hW_within : {x | x ∈ W} ∈ 𝓝[A] x₀ := nhdsWithin_le_nhds hW_nhds
    have hfreq_V : ∃ᶠ x in 𝓝[A] x₀, r x ∈ V₁ ∩ V₁' := by
      rw [Filter.Frequently]
      intro hev
      have hmem_compl : (V₁ ∩ V₁')ᶜ ∈ Filter.map r (𝓝[A] x₀) := hev
      have hbot : 𝓝 yStar ⊓ Filter.map r (𝓝[A] x₀) = ⊥ :=
        Filter.inf_eq_bot_iff.mpr ⟨V₁ ∩ V₁', hV₁_inter, (V₁ ∩ V₁')ᶜ, hmem_compl,
          Set.inter_compl_self _⟩
      exact hyStar.ne hbot
    have hfreq_all : ∃ᶠ x in 𝓝[A] x₀, x ∈ A ∧ x ∈ W ∧ r x ∈ V₁ ∩ V₁' :=
      (hfreq_V.and_eventually (Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, hW_within⟩)).mono
        fun _ h ↦ ⟨h.2.1, h.2.2, h.1⟩
    obtain ⟨x₁, hx₁_A, hx₁_W, hx₁_V₁, hx₁_V₁'⟩ := hfreq_all.exists
    have hF_mem_V₂ : F x₁ (r x₁) ∈ V₂ := hWV (Set.mk_mem_prod hx₁_W hx₁_V₁')
    rw [← hfix x₁ hx₁_A] at hF_mem_V₂
    have hmem_inter : r x₁ ∈ V₁ ∩ V₂ := ⟨hx₁_V₁, hF_mem_V₂⟩
    rw [hdisj.inter_eq] at hmem_inter
    exact Set.notMem_empty _ hmem_inter
  have hyStar_eq : yStar = r x₀ := huniq x₀ hx₀ yStar hyStar_mem_diff.1 hyStar_fix
  exact hyStar_mem_diff.2 (hyStar_eq ▸ hx₀_U)

/-- **Continuity of the constraint root $\mathbf{t}(\mathbf{w})$ on $\mathscr{A}$**. -/
theorem continuousOn_constraintRootT {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (constraintRootT G μ w K S P N p lam)
      (admissibleSetA G μ w S P N p lam) := by
  have hne : Nonempty V := hG.nonempty
  let K_box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  refine continuousOn_unique_fixed_point_in_box (K_box := K_box)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (continuous_constraintMapF_one (G := G) (w := w) hμ hK N p lam)
    (fun w_ hw_ i _ ↦ ?_)
    (fun w_ hw_ ↦ funext fun i ↦ (constraintRootT_spec hG hμ hK hlam hw_).2 i)
    (fun w₀ hw₀ tStar htStar_mem htStar_fix ↦ ?_)
  · obtain ⟨hpos, _, hle1⟩ := constraintRootT_bounds hG hμ hK hlam hw_
    exact ⟨(hpos i).le, hle1 i⟩
  · have htStar_fix_i : ∀ i : Fin n,
        tStar i = constraintMapF G μ w K S P N p lam w₀ 1 tStar i := fun i ↦
      congrFun htStar_fix i
    obtain ⟨htStar_pos, _, _⟩ := constraint_apriori_bounds hG hμ hK hlam hw₀ zero_le_one le_rfl
      (fun i ↦ (htStar_mem i (Set.mem_univ i)).1) htStar_fix_i
    exact constraintRootT_eq_of_fix hG hμ hK hlam hw₀ htStar_pos htStar_fix_i

/-- **Continuity of the Lagrange multiplier map $\mathbf{c}(\mathbf{w})$ on $\mathscr{A}$**. -/
theorem continuousOn_constraintConstC {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (constraintConstC G μ w K S P N p lam)
      (admissibleSetA G μ w S P N p lam) := by
  have hne : Nonempty V := hG.nonempty
  have hcontT := continuousOn_constraintRootT (w := w) hG hμ hK N p hlam
  refine continuousOn_pi.mpr fun i ↦ ?_
  intro w₀ hw₀
  have hlog : ContinuousAt Real.log (constraintRootT G μ w K S P N p lam w₀ i) :=
    Real.continuousAt_log ((constraintRootT_bounds hG hμ hK hlam hw₀).1 i).ne'
  have hi : ContinuousWithinAt (fun w_ ↦ constraintRootT G μ w K S P N p lam w_ i)
      (admissibleSetA G μ w S P N p lam) w₀ :=
    (continuous_apply i).continuousAt.comp_continuousWithinAt (hcontT w₀ hw₀)
  exact ContinuousAt.comp_continuousWithinAt (g := Real.log)
    (f := fun w_ ↦ constraintRootT G μ w K S P N p lam w_ i) hlog hi

/-- **Continuity of the constrained energy functional $J(\mathbf{w})$ on $\mathscr{A}$**. -/
theorem continuousOn_constrainedEnergyJ {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (constrainedEnergyJ G μ w K S P N p lam)
      (admissibleSetA G μ w S P N p lam) := by
  have hcontC := continuousOn_constraintConstC (w := w) hG hμ hK N p hlam
  have hcont_lift : ContinuousOn
      (fun w_ : Fin n → V → ℝ ↦
        (fun i x ↦ w_ i x + constraintConstC G μ w K S P N p lam w_ i))
      (admissibleSetA G μ w S P N p lam) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun x ↦ ?_
    have h1 : ContinuousOn (fun w_ : Fin n → V → ℝ ↦ w_ i x)
        (admissibleSetA G μ w S P N p lam) :=
      ((continuous_apply x).comp (continuous_apply i)).continuousOn
    have h2 : ContinuousOn (fun w_ : Fin n → V → ℝ ↦ constraintConstC G μ w K S P N p lam w_ i)
        (admissibleSetA G μ w S P N p lam) :=
      (continuous_apply i).continuousOn.comp hcontC (mapsTo_univ _ _)
    exact ContinuousOn.add (s := admissibleSetA G μ w S P N p lam) h1 h2
  have hcont_I : Continuous (vortexEnergyI G μ w K S P N p lam) := by
    classical
    have heq_I : vortexEnergyI G μ w K S P N p lam = fun v ↦
        (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
          matrixA P S k j * (∑ x : V, μ x * ((1 / (2 * μ x)) *
            ∑ y : V, (if G.Adj x y then w x y else 0) * (v k y - v k x) * (v j y - v j x)))) +
        (lam / 2) * (∑ x : V, μ x * ∑ j : Fin n, ∑ k : Fin n,
          (Real.exp (bgU0 G μ w N p j x + v j x) - 1) * matrixQ K S j k *
            (Real.exp (bgU0 G μ w N p k x + v k x) - 1)) +
        (∑ x : V, μ x * ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x) := by
      ext v; simp only [vortexEnergyI_def, muIntegral_def, carreDuChamp_def, reducedExpU_def]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    exact heq_I ▸ by fun_prop
  exact hcont_I.comp_continuousOn hcont_lift

end RootUniquenessAndContinuity

/-! ### Compactness and Interior Minimizer Existence -/

section InteriorMinimizer

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The admissible set $\mathscr{A}$ is closed in $(V \to \mathbb{R})^n$. -/
theorem isClosed_admissibleSetA [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ) :
    IsClosed (admissibleSetA G μ w S P N p lam) := by
  have h1 : IsClosed {w_ : Fin n → V → ℝ | ∀ i : Fin n, muIntegral μ (w_ i) = 0} := by
    have heq : {w_ : Fin n → V → ℝ | ∀ i : Fin n, muIntegral μ (w_ i) = 0} =
        ⋂ i : Fin n, {w_ : Fin n → V → ℝ | muIntegral μ (w_ i) = 0} := by ext; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    simp only [muIntegral_def]; fun_prop
  have h2 : IsClosed {w_ : Fin n → V → ℝ | ∀ i : Fin n,
      4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam ≤
        momentA1 G μ w N p i (w_ i) ^ 2 / momentA2 G μ w N p i i (w_ i) (w_ i)} := by
    have heq : {w_ : Fin n → V → ℝ | ∀ i : Fin n,
        4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam ≤
          momentA1 G μ w N p i (w_ i) ^ 2 / momentA2 G μ w N p i i (w_ i) (w_ i)} =
        ⋂ i : Fin n, {w_ : Fin n → V → ℝ |
          4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam ≤
            momentA1 G μ w N p i (w_ i) ^ 2 / momentA2 G μ w N p i i (w_ i) (w_ i)} := by ext; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    have ha1 : Continuous (fun w_ : Fin n → V → ℝ ↦ momentA1 G μ w N p i (w_ i)) := by
      simp only [momentA1_def, muIntegral_def]; fun_prop
    have ha2 : Continuous (fun w_ : Fin n → V → ℝ ↦ momentA2 G μ w N p i i (w_ i) (w_ i)) := by
      simp only [momentA2_def, muIntegral_def]; fun_prop
    exact (ha1.pow 2).div ha2 fun w_ ↦ (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).ne'
  exact h1.inter h2

/-- **Existence of an interior minimizer of $J$ for $\lambda > \lambda_*$**:
for `0 < n` and every $\lambda > \lambda_*$, there exists $\mathbf{w}_0 \in \mathscr{A}^\circ$
minimizing $J$ over all of $\mathscr{A}$. -/
theorem exists_isMinOn_admissibleInteriorA {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ lamStar : ℝ, criticalLambda0 μ K P N < lamStar ∧
      ∀ {lam : ℝ}, lamStar < lam →
        ∃ w₀ : Fin n → V → ℝ,
          w₀ ∈ admissibleInteriorA G μ w S P N p lam ∧
          IsMinOn (constrainedEnergyJ G μ w K S P N p lam)
            (admissibleSetA G μ w S P N p lam) w₀ := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨lamStar, hlamStar_gt, hcmp⟩ :=
    exists_interior_strict_below_boundary hG hμ hw hK hn N p
  obtain ⟨C₁, C₂, _, _, hcoerc⟩ :=
    coercivity_constrainedEnergyJ hG hμ hw hK hn N p
  obtain ⟨Cpoinc, hCpoinc_pos, hpoinc⟩ := exists_poincare_const_zeroMean G hG hw hμ
  obtain ⟨Csob, hCsob_pos, hsob⟩ := abs_apply_le_const_mul_graphW12Norm G w hμ
  refine ⟨lamStar, hlamStar_gt, fun {lam} hlam ↦ ?_⟩
  have hlam_pos : 0 < lam :=
    lt_of_le_of_lt (criticalLambda0_nonneg hn hμ hK N) (hlamStar_gt.trans hlam)
  obtain ⟨hint_mem, hstrict_bd⟩ := hcmp hlam
  let wStar := interiorRefW G μ w N p
  have hwStar_adm : wStar ∈ admissibleSetA G μ w S P N p lam :=
    admissibleInteriorA_subset hint_mem
  let S_sub : Set (Fin n → V → ℝ) :=
    {w_ ∈ admissibleSetA G μ w S P N p lam |
      constrainedEnergyJ G μ w K S P N p lam w_ ≤
        constrainedEnergyJ G μ w K S P N p lam wStar}
  have hS_ne : S_sub.Nonempty := ⟨wStar, hwStar_adm, le_rfl⟩
  have hA_closed := isClosed_admissibleSetA (G := G) (w := w) (S := S) (P := P) hμ N p lam
  have hJ_cont := continuousOn_constrainedEnergyJ (w := w) hG hμ hK N p hlam_pos
  have hS_closed : IsClosed S_sub := by
    rw [← closure_subset_iff_isClosed]
    intro w₀ hw₀
    have hw₀_A : w₀ ∈ admissibleSetA G μ w S P N p lam :=
      hA_closed.closure_subset
        (closure_mono (s := S_sub) (t := admissibleSetA G μ w S P N p lam) (fun _ h ↦ h.1) hw₀)
    refine ⟨hw₀_A, ?_⟩
    by_contra hgt
    push Not at hgt
    have hU : {y | constrainedEnergyJ G μ w K S P N p lam wStar <
        constrainedEnergyJ G μ w K S P N p lam y} ∈
        𝓝[admissibleSetA G μ w S P N p lam] w₀ :=
      hJ_cont w₀ hw₀_A (isOpen_Ioi.mem_nhds hgt)
    rw [mem_nhdsWithin] at hU
    obtain ⟨V_open, hV_open, hw₀_V, hVA_sub⟩ := hU
    obtain ⟨y, hy_V, hy_S⟩ := mem_closure_iff.mp hw₀ V_open hV_open hw₀_V
    have hy_gt : constrainedEnergyJ G μ w K S P N p lam wStar <
        constrainedEnergyJ G μ w K S P N p lam y :=
      hVA_sub ⟨hy_V, hy_S.1⟩
    linarith [hy_S.2]
  have hgam_pos : 0 < minEigenvalueA hn hK := minEigenvalueA_pos hn hK
  let E_bound : ℝ :=
    (constrainedEnergyJ G μ w K S P N p lam wStar + C₁ * |Real.log lam| + C₂) /
      (minEigenvalueA hn hK / 4)
  let R_bound : ℝ := Csob * Real.sqrt ((1 + Cpoinc) * max E_bound 0)
  have hR_nonneg : 0 ≤ R_bound := mul_nonneg hCsob_pos.le (Real.sqrt_nonneg _)
  have hS_bdd : Bornology.IsBounded S_sub := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → V → ℝ)) (r := R_bound)).subset
      (fun w_ hw_ ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro i
    rw [pi_norm_le_iff_of_nonneg hR_nonneg]
    intro x
    have hc := hcoerc hlam_pos hw_.1
    have hgrad_sum_le : (minEigenvalueA hn hK / 4) *
        (∑ j : Fin n, muIntegral μ (carreDuChamp G μ w (w_ j) (w_ j))) ≤
        constrainedEnergyJ G μ w K S P N p lam wStar + C₁ * |Real.log lam| + C₂ := by
      linarith [hw_.2]
    have hgrad_i : muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) ≤ E_bound := by
      have hsingle : muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) ≤
          ∑ j : Fin n, muIntegral μ (carreDuChamp G μ w (w_ j) (w_ j)) :=
        Finset.single_le_sum
          (fun j _ ↦ muIntegral_nonneg hμ (carreDuChamp_self_nonneg G hμ hw (w_ j)))
          (Finset.mem_univ i)
      have hdiv := (le_div_iff₀' (div_pos hgam_pos (by norm_num))).mpr hgrad_sum_le
      exact hsingle.trans hdiv
    have hgrad_sq : muIntegral μ (fun y ↦ gradLength G μ w (w_ i) y ^ 2) ≤ max E_bound 0 := by
      have heq : muIntegral μ (fun y ↦ gradLength G μ w (w_ i) y ^ 2) =
          muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) := by
        rw [funext (gradLength_sq G hμ hw (w_ i))]
      rw [heq]
      exact hgrad_i.trans (le_max_left _ _)
    have hl2_sq : muIntegral μ (fun y ↦ w_ i y ^ 2) ≤ Cpoinc * max E_bound 0 :=
      (hpoinc (w_ i) (hw_.1.1 i)).trans (mul_le_mul_of_nonneg_left hgrad_sq hCpoinc_pos.le)
    have hw12_sq : graphW12Norm G μ w (w_ i) ^ 2 ≤ (1 + Cpoinc) * max E_bound 0 := by
      rw [graphW12Norm_sq G hμ w (w_ i), muIntegral_fun_add]
      linarith
    have hw12_le : graphW12Norm G μ w (w_ i) ≤ Real.sqrt ((1 + Cpoinc) * max E_bound 0) :=
      Real.le_sqrt_of_sq_le hw12_sq
    simpa only [Real.norm_eq_abs] using
      (hsob (w_ i) x).trans (mul_le_mul_of_nonneg_left hw12_le hCsob_pos.le)
  have hS_compact : IsCompact S_sub :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨w₀, hw₀_sub, hw₀_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (hJ_cont.mono fun _ hw_ ↦ hw_.1)
  have hw₀_min_all : IsMinOn (constrainedEnergyJ G μ w K S P N p lam)
      (admissibleSetA G μ w S P N p lam) w₀ := by
    intro w' hw'
    by_cases hw'S : w' ∈ S_sub
    · exact hw₀_min hw'S
    · have hgt : constrainedEnergyJ G μ w K S P N p lam wStar <
          constrainedEnergyJ G μ w K S P N p lam w' := by
        by_contra hle
        push Not at hle
        exact hw'S ⟨hw', hle⟩
      exact hw₀_sub.2.trans hgt.le
  have hw₀_int : w₀ ∈ admissibleInteriorA G μ w S P N p lam := by
    by_contra hnot_int
    have hgt := hstrict_bd hw₀_sub.1 hnot_int
    linarith [hw₀_sub.2]
  exact ⟨w₀, hw₀_int, hw₀_min_all⟩

end InteriorMinimizer

end arxiv_2203_08747

end Papers
