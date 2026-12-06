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

public import Papers.arxiv_2203_08747.GraphSobolev

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Critical Coupling Threshold and Asymptotics for the Scalar Abelian Chern–Simons–Higgs Equation

This module formalizes the scalar relativistic Abelian Chern–Simons–Higgs equation on a finite
connected weighted graph $(G, \mu, w)$:
$$\Delta u = \lambda e^u (e^u - 1) + 4\pi \sum_{j=1}^M \delta_{p_j},$$
proving:
1. Strict negativity $u < 0$ on $V$ of every subsolution and solution for $M > 0, \lambda > 0$.
2. The mass balance identity $\lambda \int_V e^u(1 - e^u)\,d\mu = 4\pi M$ and the lower bound
   $\lambda \ge \frac{16\pi M}{|V|}$ (strict when the vortex set does not cover $V$).
3. Monotone sub-supersolution iteration via $(-\Delta + K)^{-1}$, yielding existence of a maximal
   solution $u_\lambda$ whenever a subsolution exists and existence of a subsolution for large
   $\lambda$ via the zero-mean Poisson solver.
4. Existence of the critical coupling threshold $\lambda_c \ge \frac{16\pi M}{|V|}$ (Theorem 2.5),
   maximality of $u_\lambda$ (Proposition 2.6), monotonicity in $\lambda$ (Proposition 2.7), and
   uniform convergence $u_\lambda \to 0$ on $V$ as $\lambda \to +\infty$ (Proposition 2.8).

## Main declarations

- `abelianSource`, `IsAbelianCSHSolution`, `IsAbelianCSHSubsolution`.
- `IsAbelianCSHSubsolution.lt_zero`, `IsAbelianCSHSolution.integral_identity`,
  `IsAbelianCSHSolution.sixteen_pi_mul_div_volume_le`.
- `helmholtzInv`, `helmholtzInv_spec`, `helmholtzInv_nonneg`.
- `exists_maximal_abelianCSHSolution_of_subsolution`, `exists_abelianCSHSubsolution_large`.
- `critLambdaAbelian`, `sixteen_pi_mul_div_volume_le_critLambdaAbelian`,
  `exists_abelianCSHSolution_of_gt_critLambdaAbelian`,
  `not_exists_abelianCSHSolution_of_lt_critLambdaAbelian`,
  `negative_lambda_abelianCSHSolution_counterexample`.
- `abelianMaximalSol`, `abelianMaximalSol_isSolution`, `le_abelianMaximalSol`,
  `abelianMaximalSol_mono`, `tendsto_abelianMaximalSol_zero`.

## Source correspondence

Formalizes Section 2 of `arXiv:2203.08747v1`:
- Eq. (2.6) and Theorem 2.5 (`main.tex:193-202`);
- Proposition 2.6 (maximality, `main.tex:205-221`; formalized for Eq. (2.6), matching the proof);
- Proposition 2.7 (monotonicity in $\lambda$, `main.tex:225-237`);
- Proposition 2.8 (uniform convergence $u_\lambda \to 0$ as $\lambda \to +\infty$,
  `main.tex:239-264`).

## Formalization Notes

- In Theorem 2.5 (`main.tex:193-202`), the nonexistence branch for $\lambda < \lambda_c$ requires
  the implicit physical hypothesis `0 < lam`
  (`not_exists_abelianCSHSolution_of_lt_critLambdaAbelian`): without `0 < lam`, Eq. (2.6) admits
  solutions at negative $\lambda < 0 < \lambda_c$, as witnessed by
  `negative_lambda_abelianCSHSolution_counterexample`.
- In Proposition 2.6 (`main.tex:205-211`), the statement refers to Eq. (1.1) instead of Eq. (2.6);
  matching its proof (`main.tex:213-221`), `le_abelianMaximalSol` is formalized for Eq. (2.6).
-/

public section

namespace Papers.arxiv_2203_08747

open SimpleGraph Filter

section ScalarAbelian

section SourceDefs

variable {V : Type*}

/-- Vortex source term $4\pi \sum_{j=1}^M \delta_{p_j}(x)$ on $V$. -/
@[expose] noncomputable def abelianSource (μ : V → ℝ) (M : ℕ) (p : Fin M → V) (x : V) : ℝ :=
  4 * Real.pi * ∑ j : Fin M, muDirac μ (p j) x

lemma abelianSource_def (μ : V → ℝ) (M : ℕ) (p : Fin M → V) (x : V) :
    abelianSource μ M p x = 4 * Real.pi * ∑ j : Fin M, muDirac μ (p j) x :=
  rfl

/-- Pointwise nonnegativity of `abelianSource μ M p` when `μ` is positive. -/
theorem abelianSource_nonneg {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (M : ℕ)
    (p : Fin M → V) (x : V) : 0 ≤ abelianSource μ M p x := by
  rw [abelianSource_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ muDirac_nonneg (hμ.nonneg _) x)

end SourceDefs

variable {V : Type*} [Fintype V]

/-- Total `μ`-integral $\int_V 4\pi \sum_{j=1}^M \delta_{p_j} \, d\mu = 4\pi M$. -/
theorem muIntegral_abelianSource {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (M : ℕ)
    (p : Fin M → V) :
    muIntegral μ (abelianSource μ M p) = 4 * Real.pi * (M : ℝ) := by
  have hfn : abelianSource μ M p =
      fun x ↦ 4 * Real.pi * ∑ j : Fin M, muDirac μ (p j) x :=
    funext (abelianSource_def μ M p)
  rw [hfn, muIntegral_const_mul, muIntegral_sum]
  have hsum : (∑ j : Fin M, muIntegral μ (muDirac μ (p j))) = (M : ℝ) := by
    calc (∑ j : Fin M, muIntegral μ (muDirac μ (p j)))
        = ∑ _j : Fin M, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ muIntegral_muDirac (hμ.pos _)
      _ = (M : ℝ) := by simp
  rw [hsum]

/-- Predicate asserting that `u : V → ℝ` solves the scalar relativistic Abelian
Chern–Simons–Higgs equation Eq. (2.6) at coupling `λ : ℝ`. -/
@[expose] def IsAbelianCSHSolution (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (M : ℕ) (p : Fin M → V) (lam : ℝ) (u : V → ℝ) : Prop :=
  ∀ x : V, muLaplacian G μ w u x =
    lam * Real.exp (u x) * (Real.exp (u x) - 1) + abelianSource μ M p x

/-- Predicate asserting that `u : V → ℝ` is a subsolution of Eq. (2.6) at coupling `λ : ℝ`:
$\Delta u \ge \lambda e^u (e^u - 1) + 4\pi \sum_{j=1}^M \delta_{p_j}$. -/
@[expose] def IsAbelianCSHSubsolution (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (M : ℕ) (p : Fin M → V) (lam : ℝ) (u : V → ℝ) : Prop :=
  ∀ x : V, lam * Real.exp (u x) * (Real.exp (u x) - 1) + abelianSource μ M p x ≤
    muLaplacian G μ w u x

theorem IsAbelianCSHSolution.isSubsolution {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}
    {M : ℕ} {p : Fin M → V} {lam : ℝ} {u : V → ℝ}
    (hu : IsAbelianCSHSolution G μ w M p lam u) :
    IsAbelianCSHSubsolution G μ w M p lam u :=
  fun x ↦ (hu x).ge

/-- **Strict negativity of subsolutions**: on a connected finite weighted graph with `M > 0`
vortices and `λ > 0`, every subsolution `u` of Eq. (2.6) satisfies `u x < 0` at every vertex
`x : V`. -/
theorem IsAbelianCSHSubsolution.lt_zero {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {M : ℕ} (hM : 0 < M) {p : Fin M → V} {lam : ℝ} (hlam : 0 < lam) {u : V → ℝ}
    (hu : IsAbelianCSHSubsolution G μ w M p lam u) (x : V) :
    u x < 0 := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hlap0 : muLaplacian G μ w u x₀ ≤ 0 :=
    muLaplacian_nonpos_of_forall_le G hμ hw fun y ↦ hx₀ y (Finset.mem_univ y)
  have hsub0 := hu x₀
  have hsrc0 : 0 ≤ abelianSource μ M p x₀ := abelianSource_nonneg hμ M p x₀
  have hnonpos : lam * Real.exp (u x₀) * (Real.exp (u x₀) - 1) ≤ 0 := by linarith
  have hexp_le : Real.exp (u x₀) ≤ 1 := by
    have hfac : 0 < lam * Real.exp (u x₀) := mul_pos hlam (Real.exp_pos _)
    have h1 : Real.exp (u x₀) - 1 ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hfac
    linarith
  have hu0_le : u x₀ ≤ 0 := Real.exp_le_one_iff.mp hexp_le
  have hu0_lt : u x₀ < 0 := by
    refine lt_of_le_of_ne hu0_le fun heq ↦ ?_
    have hconst : ∀ y : V, u y = u x₀ := by
      intro y
      clear hlap0 hsub0 hsrc0 hnonpos hexp_le hu0_le
      revert hx₀ heq
      obtain ⟨wk⟩ := hG x₀ y
      induction wk with
      | nil => intros; rfl
      | @cons a b _ hadj _ ih =>
        intro hx₀ heq
        have hlap_a : 0 ≤ muLaplacian G μ w u a := by
          have hsub_a := hu a
          rw [heq, Real.exp_zero, sub_self, mul_zero, zero_add] at hsub_a
          exact (abelianSource_nonneg hμ M p a).trans hsub_a
        have hab : u b = u a :=
          eq_of_adj_of_forall_le_of_muLaplacian_nonneg G hμ hw
            (fun z ↦ hx₀ z (Finset.mem_univ z)) hlap_a hadj
        exact (ih (Finset.mem_univ b) (fun z hz ↦ (hx₀ z hz).trans_eq hab.symm)
          (hab.trans heq)).trans hab
    let j₀ : Fin M := ⟨0, hM⟩
    have hlap_j₀ : muLaplacian G μ w u (p j₀) = 0 := by
      have heq_fn : u = fun _ ↦ u x₀ := funext hconst
      rw [heq_fn, muLaplacian_const]
    have hsub_j₀ := hu (p j₀)
    have hux_j₀ : Real.exp (u (p j₀)) = 1 := by rw [hconst (p j₀), heq, Real.exp_zero]
    rw [hlap_j₀, hux_j₀, sub_self, mul_zero, zero_add] at hsub_j₀
    have hpos_dirac : 0 < abelianSource μ M p (p j₀) := by
      rw [abelianSource_def]
      refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ ↦ muDirac_nonneg (hμ.nonneg _) _)
        ⟨j₀, Finset.mem_univ j₀, ?_⟩)
      rw [muDirac_self]
      exact inv_pos.mpr (hμ.pos _)
    linarith
  exact (hx₀ x (Finset.mem_univ x)).trans_lt hu0_lt

/-- Strict negativity `u x < 0` for any solution of Eq. (2.6) with `M > 0` and `λ > 0`. -/
theorem IsAbelianCSHSolution.lt_zero {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {M : ℕ} (hM : 0 < M) {p : Fin M → V} {lam : ℝ} (hlam : 0 < lam) {u : V → ℝ}
    (hu : IsAbelianCSHSolution G μ w M p lam u) (x : V) :
    u x < 0 :=
  hu.isSubsolution.lt_zero hG hμ hw hM hlam x

/-- **Mass balance identity**: integrating Eq. (2.6) over $V$ yields
$\lambda \int_V e^u (1 - e^u) \, d\mu = 4\pi M$. -/
theorem IsAbelianCSHSolution.integral_identity {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) {M : ℕ} {p : Fin M → V} {lam : ℝ}
    {u : V → ℝ} (hu : IsAbelianCSHSolution G μ w M p lam u) :
    lam * muIntegral μ (fun x ↦ Real.exp (u x) * (1 - Real.exp (u x))) =
      4 * Real.pi * (M : ℝ) := by
  have hzero : muIntegral μ (muLaplacian G μ w u) = 0 := muIntegral_muLaplacian_eq_zero G hμ hw u
  have hrhs : muIntegral μ (muLaplacian G μ w u) =
      muIntegral μ (fun x ↦ lam * Real.exp (u x) * (Real.exp (u x) - 1) +
        abelianSource μ M p x) := by
    congr 1; exact funext hu
  rw [hzero, muIntegral_fun_add, muIntegral_abelianSource hμ M p] at hrhs
  have hterm : muIntegral μ (fun x ↦ lam * Real.exp (u x) * (Real.exp (u x) - 1)) =
      -lam * muIntegral μ (fun x ↦ Real.exp (u x) * (1 - Real.exp (u x))) := by
    have hfn : (fun x ↦ lam * Real.exp (u x) * (Real.exp (u x) - 1)) =
        fun x ↦ (-lam) * (Real.exp (u x) * (1 - Real.exp (u x))) := funext fun _ ↦ by ring
    rw [hfn, muIntegral_const_mul]
  linarith

/-- **Necessary lower bound on the coupling constant**: any solution of Eq. (2.6) with `λ > 0`
satisfies $\frac{16\pi M}{|V|} \le \lambda$. -/
theorem IsAbelianCSHSolution.sixteen_pi_mul_div_volume_le [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {M : ℕ} {p : Fin M → V} {lam : ℝ} (hlam : 0 < lam) {u : V → ℝ}
    (hu : IsAbelianCSHSolution G μ w M p lam u) :
    16 * Real.pi * (M : ℝ) / graphVolume μ ≤ lam := by
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hquad : muIntegral μ (fun x ↦ Real.exp (u x) * (1 - Real.exp (u x))) ≤
      (1 / 4) * graphVolume μ := by
    have hpt : ∀ x : V, Real.exp (u x) * (1 - Real.exp (u x)) ≤ 1 / 4 := fun x ↦ by
      nlinarith [sq_nonneg (Real.exp (u x) - 1 / 2)]
    exact (muIntegral_mono hμ hpt).trans_eq (muIntegral_const μ (1 / 4))
  have hid := hu.integral_identity hμ hw
  have hmul : 4 * Real.pi * (M : ℝ) ≤ lam * ((1 / 4) * graphVolume μ) := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hquad hlam.le
  rw [div_le_iff₀ hvol]
  linarith

/-! ### Linear Monotone Resolvent `(-Δ + K)⁻¹` on Finite Weighted Graphs -/

section Resolvent

variable {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}

/-- Linear operator `u ↦ -Δ u + K u` on `V → ℝ`. -/
noncomputable def helmholtzOp (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (K : ℝ) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := -muLaplacian G μ w u x + K * u x
  map_add' u v := by
    ext x
    simp only [Pi.add_apply, muLaplacian_add]
    ring
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, muLaplacian_smul, RingHom.id_apply]
    ring

/-- Maximum-principle nonpositivity for `helmholtzOp`: if `(-Δ + K) u ≤ 0` with `K > 0`, then
`u ≤ 0` everywhere on `V`. -/
theorem nonpos_of_helmholtzOp_nonpos (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) {u : V → ℝ} (hu : ∀ x, helmholtzOp G μ w K u x ≤ 0) (x : V) :
    u x ≤ 0 := by
  have hne : Nonempty V := ⟨x⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hlap0 : muLaplacian G μ w u x₀ ≤ 0 :=
    muLaplacian_nonpos_of_forall_le G hμ hw fun y ↦ hx₀ y (Finset.mem_univ y)
  have hop0 : -muLaplacian G μ w u x₀ + K * u x₀ ≤ 0 := hu x₀
  have hku0 : K * u x₀ ≤ 0 := by linarith
  have hu0 : u x₀ ≤ 0 := nonpos_of_mul_nonpos_right hku0 hK
  exact (hx₀ x (Finset.mem_univ x)).trans hu0

/-- Minimum-principle nonnegativity for `helmholtzOp`: if `0 ≤ (-Δ + K) u` with `K > 0`, then
`0 ≤ u` everywhere on `V`. -/
theorem nonneg_of_helmholtzOp_nonneg (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) {u : V → ℝ} (hu : ∀ x, 0 ≤ helmholtzOp G μ w K u x) (x : V) :
    0 ≤ u x := by
  have hneg : ∀ y, helmholtzOp G μ w K (-u) y ≤ 0 := fun y ↦ by
    have hmap : helmholtzOp G μ w K (-u) y = -helmholtzOp G μ w K u y := by
      simp only [map_neg, Pi.neg_apply]
    linarith [hu y]
  have h := nonpos_of_helmholtzOp_nonpos hμ hw hK hneg x
  rw [Pi.neg_apply, neg_nonpos] at h
  exact h

/-- Injectivity of `helmholtzOp G μ w K` for `K > 0`. -/
theorem injective_helmholtzOp (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) :
    Function.Injective (helmholtzOp G μ w K) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  ext x
  exact le_antisymm
    (nonpos_of_helmholtzOp_nonpos hμ hw hK (fun y ↦ by rw [hu]; simp) x)
    (nonneg_of_helmholtzOp_nonneg hμ hw hK (fun y ↦ by rw [hu]; simp) x)

/-- Unique solvability of `(-Δ + K) u = f` on `V → ℝ` for `K > 0`. -/
theorem existsUnique_helmholtzOp (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) (f : V → ℝ) :
    ∃! u : V → ℝ, ∀ x, -muLaplacian G μ w u x + K * u x = f x := by
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp (injective_helmholtzOp hμ hw hK) f
  refine ⟨u, fun x ↦ congrFun hu x, fun v hv ↦ ?_⟩
  exact injective_helmholtzOp hμ hw hK ((funext hv).trans hu.symm)

/-- Inverse operator `(-Δ + K)⁻¹` on `V → ℝ` for `K > 0`. -/
noncomputable def helmholtzInv (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K : ℝ) (f : V → ℝ) : V → ℝ := by
  classical
  exact if h : ∃ u : V → ℝ, ∀ x, -muLaplacian G μ w u x + K * u x = f x
    then h.choose else 0

/-- Defining equation `-Δ(helmholtzInv f) + K * helmholtzInv f = f` for `K > 0`. -/
theorem helmholtzInv_spec (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) (f : V → ℝ) (x : V) :
    -muLaplacian G μ w (helmholtzInv G μ w K f) x + K * helmholtzInv G μ w K f x = f x := by
  classical
  have hex : ∃ u : V → ℝ, ∀ y, -muLaplacian G μ w u y + K * u y = f y :=
    (existsUnique_helmholtzOp hμ hw hK f).exists
  rw [helmholtzInv]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec x

/-- Positivity preservation of `helmholtzInv`: `0 ≤ f → 0 ≤ helmholtzInv f` for `K > 0`. -/
theorem helmholtzInv_nonneg (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ helmholtzInv G μ w K f x := by
  refine nonneg_of_helmholtzOp_nonneg hμ hw hK (fun y ↦ ?_) x
  change 0 ≤ -muLaplacian G μ w (helmholtzInv G μ w K f) y + K * helmholtzInv G μ w K f y
  rw [helmholtzInv_spec hμ hw hK f y]
  exact hf y

/-- Order preservation of `helmholtzInv`: `f₁ ≤ f₂ → helmholtzInv f₁ ≤ helmholtzInv f₂`. -/
theorem helmholtzInv_mono (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K : ℝ} (hK : 0 < K) {f₁ f₂ : V → ℝ} (hf : ∀ x, f₁ x ≤ f₂ x) (x : V) :
    helmholtzInv G μ w K f₁ x ≤ helmholtzInv G μ w K f₂ x := by
  have hdiff : ∀ y,
      0 ≤ helmholtzOp G μ w K (helmholtzInv G μ w K f₂ - helmholtzInv G μ w K f₁) y := by
    intro y
    have hmap : helmholtzOp G μ w K (helmholtzInv G μ w K f₂ - helmholtzInv G μ w K f₁) y =
        helmholtzOp G μ w K (helmholtzInv G μ w K f₂) y -
          helmholtzOp G μ w K (helmholtzInv G μ w K f₁) y :=
      congrFun (map_sub (helmholtzOp G μ w K) _ _) y
    rw [hmap]
    change (-muLaplacian G μ w (helmholtzInv G μ w K f₂) y + K * helmholtzInv G μ w K f₂ y) -
        (-muLaplacian G μ w (helmholtzInv G μ w K f₁) y + K * helmholtzInv G μ w K f₁ y) ≥ 0
    rw [helmholtzInv_spec hμ hw hK f₂ y, helmholtzInv_spec hμ hw hK f₁ y]
    linarith [hf y]
  have h := nonneg_of_helmholtzOp_nonneg hμ hw hK hdiff x
  simp only [Pi.sub_apply, sub_nonneg] at h
  exact h

end Resolvent

/-! ### Sub-Supersolution Monotone Iteration and Critical Coupling Threshold -/

section MonotoneIteration

variable {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}

private lemma exp_quad_monotone_shift {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 0) :
    (2 * lam + 1) * a - lam * Real.exp a * (Real.exp a - 1) ≤
      (2 * lam + 1) * b - lam * Real.exp b * (Real.exp b - 1) := by
  have hea_le : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr (hab.trans hb)
  have heb_le : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
  have hexp_diff : Real.exp b - Real.exp a ≤ b - a := by
    have h1 : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
    have h2 : Real.exp b * (a - b + 1) ≤ Real.exp b * Real.exp (a - b) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg b)
    rw [← Real.exp_add, add_sub_cancel] at h2
    have h3 : Real.exp b * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right heb_le (sub_nonneg.mpr hab)
    linarith
  have hexp_nonneg : 0 ≤ Real.exp b - Real.exp a :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have hfactor : Real.exp b + Real.exp a - 1 ≤ 1 := by linarith
  have hprod : (Real.exp b - Real.exp a) * (Real.exp b + Real.exp a - 1) ≤ b - a := by
    nlinarith
  have hiden : lam * Real.exp b * (Real.exp b - 1) - lam * Real.exp a * (Real.exp a - 1) =
      lam * ((Real.exp b - Real.exp a) * (Real.exp b + Real.exp a - 1)) := by ring
  nlinarith

/-- Monotone supersolution iteration sequence starting from `v 0 = 0` with shift
`K = 2 * lam + 1`. -/
noncomputable def abelianIter (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (M : ℕ) (p : Fin M → V) (lam : ℝ) : ℕ → V → ℝ
  | 0 => 0
  | n + 1 =>
    let K := 2 * lam + 1
    let vn := abelianIter G μ w M p lam n
    helmholtzInv G μ w K fun x ↦
      K * vn x - lam * Real.exp (vn x) * (Real.exp (vn x) - 1) - abelianSource μ M p x

/-- Inductive monotonicity and subsolution lower bound for `abelianIter`:
`u_ ≤ v (n + 1) ≤ v n ≤ 0` for every subsolution `u_`. -/
theorem abelianIter_bounds (hG : G.Connected) (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M) {p : Fin M → V} {lam : ℝ}
    (hlam : 0 < lam) {u_ : V → ℝ} (hu_ : IsAbelianCSHSubsolution G μ w M p lam u_) :
    ∀ n : ℕ, (∀ x, u_ x ≤ abelianIter G μ w M p lam (n + 1) x) ∧
      (∀ x, abelianIter G μ w M p lam (n + 1) x ≤ abelianIter G μ w M p lam n x) ∧
      (∀ x, abelianIter G μ w M p lam n x ≤ 0) := by
  have hu_neg : ∀ x, u_ x ≤ 0 := fun x ↦ (hu_.lt_zero hG hμ hw hM hlam x).le
  let K := 2 * lam + 1
  have hK : 0 < K := by positivity
  intro n
  induction n with
  | zero =>
    have hv1_nonpos : ∀ x, abelianIter G μ w M p lam 1 x ≤ 0 := fun x ↦ by
      have hf : ∀ y, ((2 * lam + 1) * (0 : V → ℝ) y -
          lam * Real.exp ((0 : V → ℝ) y) * (Real.exp ((0 : V → ℝ) y) - 1) -
          abelianSource μ M p y) ≤ 0 := fun y ↦ by
        simp only [Pi.zero_apply, mul_zero, Real.exp_zero, sub_self, zero_sub]
        linarith [abelianSource_nonneg hμ M p y]
      exact nonpos_of_helmholtzOp_nonpos hμ hw hK (fun y ↦ by
        change -muLaplacian G μ w (abelianIter G μ w M p lam 1) y +
          K * abelianIter G μ w M p lam 1 y ≤ 0
        rw [abelianIter, helmholtzInv_spec hμ hw hK]
        exact hf y) x
    refine ⟨fun x ↦ ?_, hv1_nonpos, fun _ ↦ le_rfl⟩
    have hdiff : ∀ y, 0 ≤ helmholtzOp G μ w K (abelianIter G μ w M p lam 1 - u_) y := fun y ↦ by
      have hmap : helmholtzOp G μ w K (abelianIter G μ w M p lam 1 - u_) y =
          helmholtzOp G μ w K (abelianIter G μ w M p lam 1) y - helmholtzOp G μ w K u_ y :=
        congrFun (map_sub (helmholtzOp G μ w K) _ _) y
      rw [hmap]
      have h1 : helmholtzOp G μ w K (abelianIter G μ w M p lam 1) y =
          K * (0 : V → ℝ) y - lam * Real.exp ((0 : V → ℝ) y) * (Real.exp ((0 : V → ℝ) y) - 1) -
            abelianSource μ M p y :=
        helmholtzInv_spec hμ hw hK _ y
      rw [h1]
      change K * (0 : V → ℝ) y - lam * Real.exp ((0 : V → ℝ) y) * (Real.exp ((0 : V → ℝ) y) - 1) -
        abelianSource μ M p y - (-muLaplacian G μ w u_ y + K * u_ y) ≥ 0
      have hmon : K * u_ y - lam * Real.exp (u_ y) * (Real.exp (u_ y) - 1) ≤
          K * (0 : V → ℝ) y - lam * Real.exp ((0 : V → ℝ) y) * (Real.exp ((0 : V → ℝ) y) - 1) :=
        exp_quad_monotone_shift hlam (hu_neg y) le_rfl
      linarith [hu_ y]
    have h := nonneg_of_helmholtzOp_nonneg hμ hw hK hdiff x
    simp only [Pi.sub_apply, sub_nonneg] at h
    exact h
  | succ n ih =>
    obtain ⟨ih_low, ih_mono, ih_nonpos⟩ := ih
    have hv_n1_nonpos : ∀ x, abelianIter G μ w M p lam (n + 1) x ≤ 0 := fun x ↦
      (ih_mono x).trans (ih_nonpos x)
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, hv_n1_nonpos⟩
    · have hdiff : ∀ y, 0 ≤ helmholtzOp G μ w K (abelianIter G μ w M p lam (n + 2) - u_) y := by
        intro y
        have hmap : helmholtzOp G μ w K (abelianIter G μ w M p lam (n + 2) - u_) y =
            helmholtzOp G μ w K (abelianIter G μ w M p lam (n + 2)) y - helmholtzOp G μ w K u_ y :=
          congrFun (map_sub (helmholtzOp G μ w K) _ _) y
        rw [hmap]
        have h2 : helmholtzOp G μ w K (abelianIter G μ w M p lam (n + 2)) y =
            K * abelianIter G μ w M p lam (n + 1) y -
              lam * Real.exp (abelianIter G μ w M p lam (n + 1) y) *
                (Real.exp (abelianIter G μ w M p lam (n + 1) y) - 1) -
              abelianSource μ M p y :=
          helmholtzInv_spec hμ hw hK _ y
        rw [h2]
        change K * abelianIter G μ w M p lam (n + 1) y -
          lam * Real.exp (abelianIter G μ w M p lam (n + 1) y) *
            (Real.exp (abelianIter G μ w M p lam (n + 1) y) - 1) -
          abelianSource μ M p y - (-muLaplacian G μ w u_ y + K * u_ y) ≥ 0
        have hmon : K * u_ y - lam * Real.exp (u_ y) * (Real.exp (u_ y) - 1) ≤
            K * abelianIter G μ w M p lam (n + 1) y -
              lam * Real.exp (abelianIter G μ w M p lam (n + 1) y) *
                (Real.exp (abelianIter G μ w M p lam (n + 1) y) - 1) :=
          exp_quad_monotone_shift hlam (ih_low y) (hv_n1_nonpos y)
        linarith [hu_ y]
      have h := nonneg_of_helmholtzOp_nonneg hμ hw hK hdiff x
      simp only [Pi.sub_apply, sub_nonneg] at h
      exact h
    · exact helmholtzInv_mono hμ hw hK (fun y ↦ by
        have hmon : K * abelianIter G μ w M p lam (n + 1) y -
            lam * Real.exp (abelianIter G μ w M p lam (n + 1) y) *
              (Real.exp (abelianIter G μ w M p lam (n + 1) y) - 1) ≤
            K * abelianIter G μ w M p lam n y -
              lam * Real.exp (abelianIter G μ w M p lam n y) *
                (Real.exp (abelianIter G μ w M p lam n y) - 1) :=
          exp_quad_monotone_shift hlam (ih_mono y) (ih_nonpos y)
        linarith) x

/-- **Existence of a maximal solution from any subsolution**: if Eq. (2.6) admits a
subsolution `u_` at coupling `λ > 0` (`M > 0`), then Eq. (2.6) admits a solution `u_max`
satisfying `u ≤ u_max` for every subsolution `u` (in particular, every solution). -/
theorem exists_maximal_abelianCSHSolution_of_subsolution (hG : G.Connected)
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M)
    {p : Fin M → V} {lam : ℝ} (hlam : 0 < lam) {u_ : V → ℝ}
    (hu_ : IsAbelianCSHSubsolution G μ w M p lam u_) :
    ∃ u_max : V → ℝ, IsAbelianCSHSolution G μ w M p lam u_max ∧
      ∀ u : V → ℝ, IsAbelianCSHSubsolution G μ w M p lam u → u ≤ u_max := by
  let v := abelianIter G μ w M p lam
  have hb := abelianIter_bounds hG hμ hw hM hlam hu_
  have hantitone : ∀ x : V, Antitone (fun n ↦ v n x) := fun x ↦
    antitone_nat_of_succ_le fun n ↦ (hb n).2.1 x
  have hbdd : ∀ x : V, BddBelow (Set.range (fun n ↦ v n x)) := fun x ↦ by
    refine ⟨u_ x, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact (hu_.lt_zero hG hμ hw hM hlam x).le
    | succ k => exact (hb k).1 x
  let u_max : V → ℝ := fun x ↦ ⨅ n : ℕ, v n x
  have htend : ∀ x : V, Tendsto (fun n ↦ v n x) atTop (nhds (u_max x)) := fun x ↦
    tendsto_atTop_ciInf (hantitone x) (hbdd x)
  let K := 2 * lam + 1
  have hK : 0 < K := by positivity
  have hsol : IsAbelianCSHSolution G μ w M p lam u_max := by
    intro x
    have hstep : ∀ n : ℕ, -muLaplacian G μ w (v (n + 1)) x + K * v (n + 1) x =
        K * v n x - lam * Real.exp (v n x) * (Real.exp (v n x) - 1) - abelianSource μ M p x :=
      fun n ↦ helmholtzInv_spec hμ hw hK _ x
    have hlimL : Tendsto (fun n ↦ -muLaplacian G μ w (v (n + 1)) x + K * v (n + 1) x) atTop
        (nhds (-muLaplacian G μ w u_max x + K * u_max x)) := by
      have hlap_lim : Tendsto (fun n ↦ muLaplacian G μ w (v (n + 1)) x) atTop
          (nhds (muLaplacian G μ w u_max x)) := by
        classical
        simp only [muLaplacian_def]
        refine tendsto_const_nhds.mul ?_
        have hterm : ∀ y : V, Tendsto
            (fun n ↦ if G.Adj y x then w y x * (v (n + 1) y - v (n + 1) x) else 0)
            atTop (nhds (if G.Adj y x then w y x * (u_max y - u_max x) else 0)) := by
          intro y
          split_ifs
          · exact tendsto_const_nhds.mul
              (((htend y).comp (tendsto_add_atTop_nat 1)).sub
                ((htend x).comp (tendsto_add_atTop_nat 1)))
          · exact tendsto_const_nhds
        induction (Finset.univ : Finset V) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hlap_lim.neg.add (tendsto_const_nhds.mul ((htend x).comp (tendsto_add_atTop_nat 1)))
    have hlimR : Tendsto (fun n ↦ K * v n x - lam * Real.exp (v n x) * (Real.exp (v n x) - 1) -
        abelianSource μ M p x) atTop
        (nhds (K * u_max x - lam * Real.exp (u_max x) * (Real.exp (u_max x) - 1) -
          abelianSource μ M p x)) :=
      ((tendsto_const_nhds.mul (htend x)).sub
        ((tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp (htend x))).mul
          ((Real.continuous_exp.tendsto _ |>.comp (htend x)).sub tendsto_const_nhds))).sub
        tendsto_const_nhds
    have heq := tendsto_nhds_unique (hlimL.congr fun n ↦ hstep n) hlimR
    linarith
  refine ⟨u_max, hsol, fun u hu x ↦ ?_⟩
  have hbu := abelianIter_bounds hG hμ hw hM hlam hu
  exact le_ciInf fun n ↦ by
    cases n with
    | zero => exact (hu.lt_zero hG hμ hw hM hlam x).le
    | succ k => exact (hbu k).1 x

/-- **Existence of a subsolution for sufficiently large `λ`**: on a connected finite weighted graph
with `M > 0` vortices, there exists `Λ₀ > 0` such that Eq. (2.6) admits a subsolution for
every `λ ≥ Λ₀`. -/
theorem exists_abelianCSHSubsolution_large (hG : G.Connected) (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M) (p : Fin M → V) :
    ∃ Λ₀ > 0, ∀ lam : ℝ, Λ₀ ≤ lam → ∃ u_ : V → ℝ, IsAbelianCSHSubsolution G μ w M p lam u_ := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  let m : ℝ := 4 * Real.pi * (M : ℝ) / graphVolume μ
  let f : V → ℝ := fun x ↦ abelianSource μ M p x - m
  have hf : muIntegral μ f = 0 := by
    rw [muIntegral_fun_sub, muIntegral_abelianSource hμ M p, muIntegral_const]
    dsimp only [m]
    rw [div_mul_cancel₀ _ hvol.ne', sub_self]
  let u₀ : V → ℝ := poissonZeroMean G μ w f
  let umax : ℝ := Finset.univ.sup' Finset.univ_nonempty u₀
  let u_ : V → ℝ := fun x ↦ u₀ x - (umax + Real.log 2 + 1)
  have hu_le : ∀ x : V, u_ x ≤ -Real.log 2 := fun x ↦ by
    have hx : u₀ x ≤ umax := Finset.le_sup' u₀ (Finset.mem_univ x)
    dsimp only [u_]
    linarith
  have hexp_half : ∀ x : V, Real.exp (u_ x) ≤ 1 / 2 := fun x ↦ by
    calc Real.exp (u_ x) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (hu_le x)
      _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg _
      _ = 1 / 2 := by rw [Real.exp_log (by norm_num)]; norm_num
  have hquad_pos : ∀ x : V, 0 < Real.exp (u_ x) * (1 - Real.exp (u_ x)) := fun x ↦
    mul_pos (Real.exp_pos _) (by linarith [hexp_half x])
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x ↦
    Real.exp (u_ x) * (1 - Real.exp (u_ x))
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hquad_pos x
  let Λ₀ : ℝ := m / δ₀ + 1
  have hm_pos : 0 < m := div_pos (by positivity) hvol
  have hΛ₀_pos : 0 < Λ₀ := add_pos (div_pos hm_pos hδ₀_pos) zero_lt_one
  refine ⟨Λ₀, hΛ₀_pos, fun lam hlam ↦ ⟨u_, fun x ↦ ?_⟩⟩
  have hlap : muLaplacian G μ w u_ x = abelianSource μ M p x - m := by
    have hrew : u_ = fun y ↦ u₀ y + (-(umax + Real.log 2 + 1)) := funext fun _ ↦ by ring
    rw [hrew, muLaplacian_add_const, muLaplacian_poissonZeroMean G hG hw hμ hf x]
  have hδ_le : δ₀ ≤ Real.exp (u_ x) * (1 - Real.exp (u_ x)) :=
    Finset.inf'_le _ (Finset.mem_univ x)
  have hlam_ge : m / δ₀ ≤ lam := by dsimp only [Λ₀] at hlam; linarith
  have hm_le : m ≤ lam * (Real.exp (u_ x) * (1 - Real.exp (u_ x))) := by
    calc m = (m / δ₀) * δ₀ := (div_mul_cancel₀ m hδ₀_pos.ne').symm
      _ ≤ lam * (Real.exp (u_ x) * (1 - Real.exp (u_ x))) :=
        mul_le_mul hlam_ge hδ_le hδ₀_pos.le (hΛ₀_pos.le.trans hlam)
  rw [hlap]
  nlinarith

/-! ### Critical Threshold `λ_c`, Maximality, Monotonicity, and `λ → +∞` Asymptotics -/

/-- Set of positive coupling constants `λ > 0` for which Eq. (2.6) admits a solution. -/
@[expose] def abelianSolvableSet (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (M : ℕ) (p : Fin M → V) : Set ℝ :=
  {lam : ℝ | 0 < lam ∧ ∃ u : V → ℝ, IsAbelianCSHSolution G μ w M p lam u}

/-- Critical threshold $\lambda_c = \inf \{\lambda > 0 \mid \text{Eq. (2.6) has a solution}\}$
from Theorem 2.5. -/
@[expose] noncomputable def critLambdaAbelian (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (M : ℕ) (p : Fin M → V) : ℝ :=
  sInf (abelianSolvableSet G μ w M p)

/-- Lower bound $\frac{16\pi M}{|V|} \le \lambda_c$ (Theorem 2.5). -/
theorem sixteen_pi_mul_div_volume_le_critLambdaAbelian (hG : G.Connected)
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M)
    (p : Fin M → V) :
    16 * Real.pi * (M : ℝ) / graphVolume μ ≤ critLambdaAbelian G μ w M p := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨Λ₀, hΛ₀_pos, hsub⟩ := exists_abelianCSHSubsolution_large hG hμ hw hM p
  obtain ⟨u_, hu_⟩ := hsub Λ₀ le_rfl
  obtain ⟨u_max, hsol, _⟩ :=
    exists_maximal_abelianCSHSolution_of_subsolution hG hμ hw hM hΛ₀_pos hu_
  have hnonempty : (abelianSolvableSet G μ w M p).Nonempty := ⟨Λ₀, hΛ₀_pos, u_max, hsol⟩
  refine le_csInf hnonempty ?_
  rintro lam ⟨hlam, u, hu⟩
  exact hu.sixteen_pi_mul_div_volume_le hμ hw hlam

/-- Existence of a maximal solution for every `λ > λ_c` (Theorem 2.5). -/
theorem exists_abelianCSHSolution_of_gt_critLambdaAbelian (hG : G.Connected)
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M)
    (p : Fin M → V) {lam : ℝ} (hlam : critLambdaAbelian G μ w M p < lam) :
    ∃ u_max : V → ℝ, IsAbelianCSHSolution G μ w M p lam u_max ∧
      ∀ u : V → ℝ, IsAbelianCSHSubsolution G μ w M p lam u → u ≤ u_max := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hcrit_pos : 0 < critLambdaAbelian G μ w M p :=
    lt_of_lt_of_le (by positivity) (sixteen_pi_mul_div_volume_le_critLambdaAbelian hG hμ hw hM p)
  have hlam_pos : 0 < lam := hcrit_pos.trans hlam
  obtain ⟨Λ₀, hΛ₀_pos, hsub⟩ := exists_abelianCSHSubsolution_large hG hμ hw hM p
  obtain ⟨u_, hu_⟩ := hsub Λ₀ le_rfl
  obtain ⟨u_max0, hsol0, _⟩ :=
    exists_maximal_abelianCSHSolution_of_subsolution hG hμ hw hM hΛ₀_pos hu_
  have hnonempty : (abelianSolvableSet G μ w M p).Nonempty := ⟨Λ₀, hΛ₀_pos, u_max0, hsol0⟩
  obtain ⟨lam₀, ⟨hlam₀_pos, u₀, hu₀⟩, hlt⟩ := exists_lt_of_csInf_lt hnonempty hlam
  have hsub_lam : IsAbelianCSHSubsolution G μ w M p lam u₀ := fun x ↦ by
    have hux0 : u₀ x < 0 := hu₀.lt_zero hG hμ hw hM hlam₀_pos x
    have hexp_lt : Real.exp (u₀ x) < 1 := Real.exp_lt_one_iff.mpr hux0
    have hneg_prod : Real.exp (u₀ x) * (Real.exp (u₀ x) - 1) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
    rw [hu₀ x]
    nlinarith
  exact exists_maximal_abelianCSHSolution_of_subsolution hG hμ hw hM hlam_pos hsub_lam

/-- Nonexistence of solutions for `0 < λ < λ_c` (Theorem 2.5). -/
theorem not_exists_abelianCSHSolution_of_lt_critLambdaAbelian {M : ℕ} (p : Fin M → V)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam < critLambdaAbelian G μ w M p) :
    ¬ ∃ u : V → ℝ, IsAbelianCSHSolution G μ w M p lam u := by
  rintro ⟨u, hu⟩
  have hmem : lam ∈ abelianSolvableSet G μ w M p := ⟨hlam_pos, u, hu⟩
  have hbdd : BddBelow (abelianSolvableSet G μ w M p) := ⟨0, fun _ h ↦ h.1.le⟩
  have hle : critLambdaAbelian G μ w M p ≤ lam := csInf_le hbdd hmem
  linarith

/-- **Negative-coupling witness showing `0 < lam` is required in Theorem 2.5**: on the connected
2-vertex graph $K_2$ (`V = Fin 2`, `G = ⊤`) with unit vertex measure `μ ≡ 1`, positive edge
weight $w_{01} = w_{10} = \frac{4\pi}{7 \ln 4}$, `M = 1` vortex at `0`, and
$\lambda = -\frac{16\pi}{7} < 0 < 8\pi \le \lambda_c$, the function $u(0) = \ln 2$,
$u(1) = -\ln 2$ solves Eq. (2.6) (`IsAbelianCSHSolution`), showing that the nonexistence branch
of Theorem 2.5 (`not_exists_abelianCSHSolution_of_lt_critLambdaAbelian`) fails for $\lambda < 0$
without `0 < lam`. -/
theorem negative_lambda_abelianCSHSolution_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let c : ℝ := 4 * Real.pi / (7 * Real.log 4)
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ c
    let M : ℕ := 1
    let p : Fin M → Fin 2 := fun _ ↦ 0
    let lam : ℝ := -(16 * Real.pi / 7)
    let u : Fin 2 → ℝ := fun x ↦ if x = 0 then Real.log 2 else -Real.log 2
    G.Connected ∧ IsPosVertexMeasure μ ∧ G.IsPosEdgeWeight w ∧
      lam < 0 ∧ lam < critLambdaAbelian G μ w M p ∧
      IsAbelianCSHSolution G μ w M p lam u := by
  dsimp only
  have hG : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun x y ↦ if h : x = y then h ▸ .refl _ else SimpleGraph.Adj.reachable h⟩
  have hμ : IsPosVertexMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) := fun _ ↦ one_pos
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc_pos : 0 < 4 * Real.pi / (7 * Real.log 4) :=
    div_pos (by positivity) (mul_pos (by norm_num) hlog4_pos)
  have hw : (⊤ : SimpleGraph (Fin 2)).IsPosEdgeWeight
      (fun _ _ : Fin 2 ↦ 4 * Real.pi / (7 * Real.log 4)) :=
    ⟨fun _ _ _ ↦ hc_pos, fun _ _ ↦ rfl⟩
  have hlam_neg : -(16 * Real.pi / 7) < 0 := by linarith [Real.pi_pos]
  have hcrit : 8 * Real.pi ≤
      critLambdaAbelian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
        (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) 1 (fun _ ↦ 0) := by
    have hvol : graphVolume (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
      simp [graphVolume_def]
    have hle := sixteen_pi_mul_div_volume_le_critLambdaAbelian hG hμ hw
      (by norm_num : 0 < 1) (fun _ : Fin 1 ↦ (0 : Fin 2))
    rw [hvol] at hle
    linarith [hle]
  refine ⟨hG, hμ, hw, hlam_neg, by linarith [Real.pi_pos], fun x ↦ ?_⟩
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hmul_c : (4 * Real.pi / (7 * Real.log 4)) * (2 * Real.log 2) = 4 * Real.pi / 7 := by
    rw [← hlog4]
    field_simp [hlog4_pos.ne']
  let u : Fin 2 → ℝ := fun y ↦ if y = 0 then Real.log 2 else -Real.log 2
  have hu0 : u 0 = Real.log 2 := by simp [u]
  have hu1 : u 1 = -Real.log 2 := by simp [u]
  have hlap0 : muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
      (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u 0 = -(4 * Real.pi / 7) := by
    rw [muLaplacian_def, Fin.sum_univ_two]
    have h00 : ¬ (⊤ : SimpleGraph (Fin 2)).Adj 0 0 := by decide
    have h10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
    simp only [h00, h10, ↓reduceIte, hu0, hu1]
    linarith [hmul_c]
  have hlap1 : muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
      (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u 1 = 4 * Real.pi / 7 := by
    rw [muLaplacian_def, Fin.sum_univ_two]
    have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have h11 : ¬ (⊤ : SimpleGraph (Fin 2)).Adj 1 1 := by decide
    simp only [h01, h11, ↓reduceIte, hu0, hu1]
    linarith [hmul_c]
  have hsrc0 : abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 0 = 4 * Real.pi := by
    simp [abelianSource_def, muDirac_self]
  have hsrc1 : abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 1 = 0 := by
    simp [abelianSource_def, muDirac_of_ne]
  fin_cases x
  · change muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
        (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u 0 =
      -(16 * Real.pi / 7) * Real.exp (u 0) * (Real.exp (u 0) - 1) +
        abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 0
    rw [hlap0, hsrc0, hu0, Real.exp_log (by norm_num)]
    ring
  · change muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
        (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u 1 =
      -(16 * Real.pi / 7) * Real.exp (u 1) * (Real.exp (u 1) - 1) +
        abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 1
    rw [hlap1, hsrc1, hu1, Real.exp_neg, Real.exp_log (by norm_num)]
    ring

/-- Canonical maximal solution $u_\lambda$ of Eq. (2.6) for $\lambda > \lambda_c$. -/
noncomputable def abelianMaximalSol (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (M : ℕ) (p : Fin M → V) (lam : ℝ) : V → ℝ := by
  classical
  exact if h : ∃ u_max : V → ℝ, IsAbelianCSHSolution G μ w M p lam u_max ∧
      ∀ u : V → ℝ, IsAbelianCSHSubsolution G μ w M p lam u → u ≤ u_max
    then h.choose else 0

/-- `abelianMaximalSol` solves Eq. (2.6) for all $\lambda > \lambda_c$. -/
theorem abelianMaximalSol_isSolution (hG : G.Connected) (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M) (p : Fin M → V) {lam : ℝ}
    (hlam : critLambdaAbelian G μ w M p < lam) :
    IsAbelianCSHSolution G μ w M p lam (abelianMaximalSol G μ w M p lam) := by
  classical
  have hex := exists_abelianCSHSolution_of_gt_critLambdaAbelian hG hμ hw hM p hlam
  rw [abelianMaximalSol]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.1

/-- **Maximality of `abelianMaximalSol` (Proposition 2.6)**: every solution `u` of Eq. (2.6)
for $\lambda > \lambda_c$ satisfies `u ≤ abelianMaximalSol ... lam`. -/
theorem le_abelianMaximalSol (hG : G.Connected) (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M) (p : Fin M → V) {lam : ℝ}
    (hlam : critLambdaAbelian G μ w M p < lam) {u : V → ℝ}
    (hu : IsAbelianCSHSolution G μ w M p lam u) :
    u ≤ abelianMaximalSol G μ w M p lam := by
  classical
  have hex := exists_abelianCSHSolution_of_gt_critLambdaAbelian hG hμ hw hM p hlam
  rw [abelianMaximalSol]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2 u hu.isSubsolution

/-- **Monotonicity in `λ` (Proposition 2.7)**: if $\lambda_1 > \lambda_2 > \lambda_c$, then
$u_{\lambda_2} \le u_{\lambda_1}$ pointwise on $V$. -/
theorem abelianMaximalSol_mono (hG : G.Connected) (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M) (p : Fin M → V) {lam₁ lam₂ : ℝ}
    (hlam₂ : critLambdaAbelian G μ w M p < lam₂) (h12 : lam₂ < lam₁) :
    abelianMaximalSol G μ w M p lam₂ ≤ abelianMaximalSol G μ w M p lam₁ := by
  classical
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hlam₂_pos : 0 < lam₂ :=
    lt_of_lt_of_le (by positivity)
      ((sixteen_pi_mul_div_volume_le_critLambdaAbelian hG hμ hw hM p).trans hlam₂.le)
  let u₂ := abelianMaximalSol G μ w M p lam₂
  have hsol₂ : IsAbelianCSHSolution G μ w M p lam₂ u₂ :=
    abelianMaximalSol_isSolution hG hμ hw hM p hlam₂
  have hsub₁ : IsAbelianCSHSubsolution G μ w M p lam₁ u₂ := fun x ↦ by
    have hux : u₂ x < 0 := hsol₂.lt_zero hG hμ hw hM hlam₂_pos x
    have hexp_lt : Real.exp (u₂ x) < 1 := Real.exp_lt_one_iff.mpr hux
    have hneg_prod : Real.exp (u₂ x) * (Real.exp (u₂ x) - 1) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
    rw [hsol₂ x]
    nlinarith
  have hex₁ := exists_abelianCSHSolution_of_gt_critLambdaAbelian hG hμ hw hM p (hlam₂.trans h12)
  change u₂ ≤ abelianMaximalSol G μ w M p lam₁
  rw [abelianMaximalSol]
  simp only [hex₁, ↓reduceDIte]
  exact hex₁.choose_spec.2 u₂ hsub₁

/-- **Uniform convergence `u_λ → 0` as `λ → +∞` (Proposition 2.8)**: as
$\lambda \to +\infty$, the maximal solution $u_\lambda$ converges to $0$ in `V → ℝ`. -/
theorem tendsto_abelianMaximalSol_zero (hG : G.Connected) (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) {M : ℕ} (hM : 0 < M) (p : Fin M → V) :
    Tendsto (abelianMaximalSol G μ w M p) atTop (nhds 0) := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  let lam₀ : ℝ := critLambdaAbelian G μ w M p + 1
  have hlam₀_gt : critLambdaAbelian G μ w M p < lam₀ := by dsimp only [lam₀]; linarith
  have hlam₀_pos : 0 < lam₀ :=
    lt_of_lt_of_le (by positivity)
      ((sixteen_pi_mul_div_volume_le_critLambdaAbelian hG hμ hw hM p).trans hlam₀_gt.le)
  let u₀ := abelianMaximalSol G μ w M p lam₀
  rw [tendsto_pi_nhds]
  intro x
  have hsub_tend :
      Tendsto (fun lam : ℝ ↦ -(4 * Real.pi * (M : ℝ) / (lam * μ x * Real.exp (u₀ x) ^ 2)))
        atTop (nhds ((0 : V → ℝ) x)) := by
    have hlin : Tendsto (fun lam : ℝ ↦ lam * (μ x * Real.exp (u₀ x) ^ 2)) atTop atTop :=
      Tendsto.atTop_mul_const (mul_pos (hμ.pos x) (sq_pos_of_pos (Real.exp_pos _))) tendsto_id
    have hinv := (tendsto_const_nhds (x := 4 * Real.pi * (M : ℝ)).div_atTop hlin).neg
    rw [neg_zero] at hinv
    refine hinv.congr fun lam ↦ ?_
    ring
  have hbound : ∀ᶠ lam in atTop,
      u₀ x ≤ abelianMaximalSol G μ w M p lam x ∧ abelianMaximalSol G μ w M p lam x ≤ 0 := by
    filter_upwards [eventually_gt_atTop lam₀] with lam hlam
    have hlam_gt : critLambdaAbelian G μ w M p < lam := hlam₀_gt.trans hlam
    have hlam_pos : 0 < lam := hlam₀_pos.trans hlam
    have hsol := abelianMaximalSol_isSolution hG hμ hw hM p hlam_gt
    exact ⟨abelianMaximalSol_mono hG hμ hw hM p hlam₀_gt hlam x,
      (hsol.lt_zero hG hμ hw hM hlam_pos x).le⟩
  have hsandwich : ∀ᶠ lam in atTop,
      -(4 * Real.pi * (M : ℝ) / (lam * μ x * Real.exp (u₀ x) ^ 2)) ≤
        abelianMaximalSol G μ w M p lam x ∧
      abelianMaximalSol G μ w M p lam x ≤ (0 : V → ℝ) x := by
    filter_upwards [eventually_gt_atTop lam₀, hbound] with lam hlam ⟨hlo, hhi⟩
    refine ⟨?_, by simpa using hhi⟩
    have hlam_gt : critLambdaAbelian G μ w M p < lam := hlam₀_gt.trans hlam
    have hlam_pos : 0 < lam := hlam₀_pos.trans hlam
    have hsol := abelianMaximalSol_isSolution hG hμ hw hM p hlam_gt
    have hid := hsol.integral_identity hμ hw
    have hsingle : μ x * (Real.exp (abelianMaximalSol G μ w M p lam x) *
        (1 - Real.exp (abelianMaximalSol G μ w M p lam x))) ≤
        muIntegral μ (fun y ↦ Real.exp (abelianMaximalSol G μ w M p lam y) *
          (1 - Real.exp (abelianMaximalSol G μ w M p lam y))) :=
      Finset.single_le_sum (fun y _ ↦ mul_nonneg (hμ.nonneg y)
        (mul_nonneg (Real.exp_nonneg _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            ((hsol.lt_zero hG hμ hw hM hlam_pos y).le)))))
        (Finset.mem_univ x)
    have hexp_ge : Real.exp (u₀ x) ≤ Real.exp (abelianMaximalSol G μ w M p lam x) :=
      Real.exp_le_exp.mpr hlo
    have h1_sub_nonneg : 0 ≤ 1 - Real.exp (abelianMaximalSol G μ w M p lam x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr hhi)
    have hstep : Real.exp (u₀ x) * (1 - Real.exp (abelianMaximalSol G μ w M p lam x)) ≤
        Real.exp (abelianMaximalSol G μ w M p lam x) *
          (1 - Real.exp (abelianMaximalSol G μ w M p lam x)) :=
      mul_le_mul_of_nonneg_right hexp_ge h1_sub_nonneg
    have hmul_step := mul_le_mul_of_nonneg_left hstep (mul_nonneg hlam_pos.le (hμ.nonneg x))
    have hmul_int := mul_le_mul_of_nonneg_left hsingle hlam_pos.le
    have hprod_le : lam * μ x * Real.exp (u₀ x) *
        (1 - Real.exp (abelianMaximalSol G μ w M p lam x)) ≤ 4 * Real.pi * (M : ℝ) := by
      linarith
    have hden_pos : 0 < lam * μ x * Real.exp (u₀ x) :=
      mul_pos (mul_pos hlam_pos (hμ.pos x)) (Real.exp_pos _)
    have hdiv : 1 - Real.exp (abelianMaximalSol G μ w M p lam x) ≤
        4 * Real.pi * (M : ℝ) / (lam * μ x * Real.exp (u₀ x)) :=
      (le_div_iff₀' hden_pos).mpr hprod_le
    have h1 := Real.add_one_le_exp (-abelianMaximalSol G μ w M p lam x)
    have h2 := mul_le_mul_of_nonneg_left h1
      (Real.exp_nonneg (abelianMaximalSol G μ w M p lam x))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h3 : Real.exp (u₀ x) * (-abelianMaximalSol G μ w M p lam x) ≤
        Real.exp (abelianMaximalSol G μ w M p lam x) *
          (-abelianMaximalSol G μ w M p lam x) :=
      mul_le_mul_of_nonneg_right hexp_ge (by linarith)
    have h4 : Real.exp (u₀ x) * (-abelianMaximalSol G μ w M p lam x) ≤
        4 * Real.pi * (M : ℝ) / (lam * μ x * Real.exp (u₀ x)) := by linarith
    have h5 : -abelianMaximalSol G μ w M p lam x ≤
        4 * Real.pi * (M : ℝ) / (lam * μ x * Real.exp (u₀ x) ^ 2) := by
      have hdiv2 := (le_div_iff₀' (Real.exp_pos (u₀ x))).mpr h4
      rw [div_div] at hdiv2
      convert hdiv2 using 2
      ring
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_tend tendsto_const_nhds
    (hsandwich.mono fun _ h ↦ h.1) (hsandwich.mono fun _ h ↦ h.2)

end MonotoneIteration

end ScalarAbelian

end arxiv_2203_08747

end Papers
