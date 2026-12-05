module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.MonotonicityConvergenceIBV
public import Papers.arxiv_2208_06637.MonotonicityConvergenceCauchy
public import Papers.arxiv_2208_06637.ExampleGraph
public import Papers.arxiv_2208_06637.StrongMaximumPrinciples
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Source Discrepancies (`arxiv-2208.06637`)

Constructive counterexamples on finite, simple, undirected, connected weighted graphs and induced
connected subgraph domains with nonempty vertex boundary demonstrating the necessity of the
additional hypotheses documented in `README.md#formalization-notes`. All results are proved
under standard Lean axioms.

## Main declarations

- **Concrete weighted $K_2$ carrier**: `k2Graph`, `k2Weight`, `k2Measure`, `k2Omega`,
  `vertexBoundary_k2Omega`, `subgraphClosure_k2Omega`, `isWeightedGraph_k2`,
  `isSubgraphDomain_k2Omega`, `dirichletEigenvalue_k2_zero`.
- **Erratum 1 (Theorem `\label{44}`)**:
  `erratum_thm44_unordered_forces_affine`, `erratum_thm44_logistic_fails_unordered`,
  `erratum_thm44_discontinuous_picard_fails`.
- **Erratum 2 (Theorems `\label{45}`, L1585–1597, and `\label{45c}`)**:
  `erratum_thm45_unbounded_ibv_neumann`, `erratum_thm45_unbounded_ibv_dirichlet`,
  `erratum_thm45c_unbounded_cauchy`, `erratum_thm45_45c_discontinuous_non_equilibrium`,
  `erratum_thm45c_drift_mismatch`.
- **Erratum 3 (Theorem `\label{51}`)**:
  `erratum_thm51_no_pos_equilibrium_k2`, `erratum_thm51_no_pos_equilibrium_example`.
- **Erratum 4 (Theorem `\label{51b}`)**:
  `erratum_thm51b_kpp_above_one`.
- **Erratum 5 (Theorem `\label{2c,zcz}`)**:
  `erratum_thm2c_extinction_criterion_fails`, `erratum_thm2c_propagation_above_one`.

## Source correspondence

Counterexamples to literal statements in `sx1f.tex`:
Theorem `\label{44}` (L1197–1211), Theorems `\label{45}` (L1526–1531), L1585–1597, and
`\label{45c}` (L1601–1606), Theorem `\label{51}` (L1669–1679), Theorem `\label{51b}` (L1813–1822),
and the bistable Cauchy theorem containing `\eqref{2c}` and `\eqref{zcz}` (L1907–1918).
-/

public section

namespace Papers.arxiv_2208_06637

open SimpleGraph MeasureTheory
open scoped Topology

/-! ### Shared Concrete Carrier: Weighted Complete Graph `K₂` -/

section K2Carrier

/-- The two-vertex complete simple graph $K_2$ on `Fin 2`. -/
def k2Graph : SimpleGraph (Fin 2) where
  Adj x y := x ≠ y
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Adjacency characterization for `k2Graph`. -/
@[simp] lemma k2Graph_adj_iff (x y : Fin 2) : k2Graph.Adj x y ↔ x ≠ y := by rfl

/-- Decidability of adjacency in `k2Graph`. -/
instance instDecidableRelK2GraphAdj : DecidableRel k2Graph.Adj :=
  fun x y ↦ by rw [k2Graph_adj_iff]; infer_instance

/-- Unit edge weight on $K_2$: $\omega(x, y) = 1$ for $x \neq y$ and $0$ on the diagonal. -/
def k2Weight (x y : Fin 2) : ℝ := if x ≠ y then 1 else 0

/-- Definitional unfolding of `k2Weight`. -/
lemma k2Weight_def : k2Weight = fun x y ↦ if x ≠ y then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `k2Weight`. -/
@[simp, grind =] lemma k2Weight_apply (x y : Fin 2) :
    k2Weight x y = if x ≠ y then 1 else 0 := by rfl

/-- Constant vertex measure $\mu(x) = c$ on `Fin 2`. -/
def k2Measure (c : ℝ) : Fin 2 → ℝ := fun _ ↦ c

/-- Definitional unfolding of `k2Measure`. -/
lemma k2Measure_def (c : ℝ) : k2Measure c = fun _ ↦ c := by rfl

/-- Pointwise evaluation of `k2Measure`. -/
@[simp, grind =] lemma k2Measure_apply (c : ℝ) (x : Fin 2) : k2Measure c x = c := by rfl

/-- Singleton interior subdomain $\Omega = \{0\}$ in $K_2$. -/
def k2Omega : Finset (Fin 2) := {0}

/-- Definitional unfolding of `k2Omega`. -/
lemma k2Omega_def : k2Omega = {0} := by rfl

/-- The interior subdomain `k2Omega` has cardinality `1`. -/
@[simp] lemma k2Omega_card : k2Omega.card = 1 := by rw [k2Omega_def]; rfl

/-- Membership characterization for `k2Omega`. -/
@[simp] lemma mem_k2Omega_iff (x : Fin 2) : x ∈ k2Omega ↔ x = 0 := by
  rw [k2Omega_def, Finset.mem_singleton]

/-- The vertex boundary of `k2Omega` in `k2Graph` is `{1}`. -/
theorem vertexBoundary_k2Omega : vertexBoundary k2Graph k2Omega = {1} := by
  ext z; rw [mem_vertexBoundary_iff]; fin_cases z <;> simp [k2Omega_def]

/-- The subgraph closure of `k2Omega` in `k2Graph` is all of `Fin 2`. -/
theorem subgraphClosure_k2Omega : subgraphClosure k2Graph k2Omega = Finset.univ := by
  ext x; rw [mem_subgraphClosure_iff, vertexBoundary_k2Omega]; fin_cases x <;> simp [k2Omega_def]

/-- `k2Graph` equipped with unit edge weights and any positive constant vertex measure is a
connected weighted graph. -/
theorem isWeightedGraph_k2 {c : ℝ} (hc : 0 < c) :
    IsWeightedGraph k2Graph k2Weight (k2Measure c) := by
  refine ⟨⟨fun u v ↦ ?_⟩, ?_, ?_, ?_, fun _ ↦ hc⟩
  · by_cases h : u = v
    · exact h ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ((k2Graph_adj_iff u v).mpr h)
  · intro x y; rw [k2Weight_apply]; split_ifs <;> norm_num
  · intro x y; simp only [k2Weight_apply, ne_comm]
  · intro x y; rw [k2Weight_apply, k2Graph_adj_iff]; split_ifs with h <;> simp [h]

/-- `k2Omega` is a connected induced subgraph domain of `k2Graph` with nonempty boundary. -/
theorem isSubgraphDomain_k2Omega : IsSubgraphDomain k2Graph k2Omega := by
  rw [isSubgraphDomain_iff, vertexBoundary_k2Omega]
  refine ⟨⟨1, by simp⟩, ?_⟩
  have _ : Nonempty {x : Fin 2 // x ∈ (k2Omega : Set (Fin 2))} := ⟨⟨0, by simp [k2Omega_def]⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hu : u.1 = 0 := by simpa [k2Omega_def] using u.2
  have hv : v.1 = 0 := by simpa [k2Omega_def] using v.2
  exact Subtype.ext (hu.trans hv.symm) ▸ SimpleGraph.Reachable.refl u

private lemma laplacianOmega_k2_zero (c : ℝ) (u : Fin 2 → ℝ) :
    laplacianOmega k2Graph k2Omega k2Weight (k2Measure c) u 0 = (u 1 - u 0) / c := by
  rw [laplacianOmega_def, subgraphClosure_k2Omega, Fin.sum_univ_two]
  simp [div_eq_mul_inv]

private lemma gradDot_zero_left_apply {V : Type*} [Fintype V] (ω : V → V → ℝ) (μ u : V → ℝ)
    (x : V) : gradDot ω μ 0 u x = 0 := by
  simp [gradDot_def]

/-- The unique (principal) Dirichlet eigenvalue of $-\Delta_\Omega$ on `(k2Graph, k2Omega)` with
unit weights and unit measure is `1`. -/
theorem dirichletEigenvalue_k2_zero :
    dirichletEigenvalue k2Graph k2Omega k2Weight (k2Measure 1)
      ⟨0, by rw [k2Omega_card]; norm_num⟩ = 1 := by
  let i0 : Fin k2Omega.card := ⟨0, by rw [k2Omega_card]; norm_num⟩
  let φ := dirichletEigenvec k2Graph k2Omega k2Weight (k2Measure 1) i0
  have hnorm : graphIntegral (k2Measure 1) k2Omega (fun x ↦ φ x * φ x) = 1 := by
    simpa [φ] using dirichletEigenvec_orthonormal (isWeightedGraph_k2 zero_lt_one) i0 i0
  have hφ0_ne : φ 0 ≠ 0 := by
    rw [graphIntegral_def, k2Omega_def, Finset.sum_singleton, k2Measure_apply, one_mul] at hnorm
    intro h0; rw [h0, mul_zero] at hnorm; norm_num at hnorm
  have hφ1 : φ 1 = 0 :=
    dirichletEigenvec_boundary_zero k2Graph k2Omega k2Weight (k2Measure 1) i0
      (by rw [vertexBoundary_k2Omega]; simp)
  have heig := laplacianOmega_dirichletEigenvec (isWeightedGraph_k2 zero_lt_one) i0
    (by simp : (0 : Fin 2) ∈ k2Omega)
  change -laplacianOmega k2Graph k2Omega k2Weight (k2Measure 1) φ 0 =
    dirichletEigenvalue k2Graph k2Omega k2Weight (k2Measure 1) i0 * φ 0 at heig
  rw [laplacianOmega_k2_zero, hφ1] at heig
  have hmul :
      (dirichletEigenvalue k2Graph k2Omega k2Weight (k2Measure 1) i0 - 1) * φ 0 = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hφ0_ne)

end K2Carrier

/-! ### Erratum 1: Unordered `\eqref{L3}` and Discontinuous Picard Limit (Theorem `\label{44}`) -/

section Erratum1

/-- The literal unordered inequality $f(u) - f(v) \ge -M (u - v)$ for all $u, v \in [c_1, c_2]$
forces $f(u) - f(v) = -M (u - v)$ identically, collapsing the admissible nonlinearities to affine
functions of slope $-M$. -/
theorem erratum_thm44_unordered_forces_affine {f : ℝ → ℝ} {M c_low c_up : ℝ}
    (hL3 : ∀ u ∈ Set.Icc c_low c_up, ∀ v ∈ Set.Icc c_low c_up, -M * (u - v) ≤ f u - f v)
    {u v : ℝ} (hu : u ∈ Set.Icc c_low c_up) (hv : v ∈ Set.Icc c_low c_up) :
    f u - f v = -M * (u - v) :=
  le_antisymm (by linarith [hL3 v hv u hu]) (hL3 u hu v hv)

/-- The logistic reaction $f(r) = r (a - b r)$ ($a, b > 0$) fails the literal unordered inequality
$f(u) - f(v) \ge -M (u - v)$ on $[0, a / b]$ for every $M > 0$. -/
theorem erratum_thm44_logistic_fails_unordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Set.Icc (0 : ℝ) (a / b), ∀ v ∈ Set.Icc (0 : ℝ) (a / b),
      -M * (u - v) ≤ u * (a - b * u) - v * (a - b * v) := by
  rintro ⟨M, hM, hL3⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (a / b) := ⟨le_rfl, (div_pos ha hb).le⟩
  have hab : a / b ∈ Set.Icc (0 : ℝ) (a / b) := ⟨(div_pos ha hb).le, le_rfl⟩
  have heq := erratum_thm44_unordered_forces_affine hL3 hab h0
  have hzero : (a / b) * (a - b * (a / b)) = 0 := by rw [mul_div_cancel₀ _ hb.ne']; ring
  have hpos : 0 < M * (a / b) := mul_pos hM (div_pos ha hb)
  linarith

/-- On `k2Graph` with Dirichlet boundary on `k2Omega = {0}` ($\phi = 0$), the discontinuous
nondecreasing reaction $f(r) = 1$ for $r < 1$ and $f(r) = 2$ for $r \ge 1$ satisfies the ordered
one-sided Lipschitz condition with $M = 1$ between $\underline{u} \equiv 0$ and $\bar{u}(0) = 3,
\bar{u}(1) = 0$, yet the monotone Picard iterates $T^m(\underline{u})$ defined by
$(-\Delta_\Omega + 1) u_{m+1} = f(u_m) + u_m$ converge to $1 - 2^{-m} \uparrow 1$, which is not a
solution of $-\Delta_\Omega u = f(u)$ since $1 \ne 2 = f(1)$. -/
theorem erratum_thm44_discontinuous_picard_fails :
    let f : Fin 2 → ℝ → ℝ := fun _ r ↦ if r < 1 then 1 else 2
    let u_low : Fin 2 → ℝ := 0
    let u_up : Fin 2 → ℝ := fun x ↦ if x = 0 then 3 else 0
    let seq : ℕ → Fin 2 → ℝ := fun m x ↦ if x = 0 then 1 - (1 / 2 : ℝ) ^ m else 0
    let u_lim : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
    IsWeightedGraph k2Graph k2Weight (k2Measure 1) ∧
    IsSubgraphDomain k2Graph k2Omega ∧
    IsEllipticBVPLowerSol k2Graph k2Omega k2Weight (k2Measure 1) .dirichlet f 0 u_low ∧
    IsEllipticBVPUpperSol k2Graph k2Omega k2Weight (k2Measure 1) .dirichlet f 0 u_up ∧
    (∀ x ∈ subgraphClosure k2Graph k2Omega, u_low x ≤ u_up x) ∧
    (∀ x ∈ k2Omega, ∀ u v : ℝ, v ≤ u → -(1 : ℝ) * (u - v) ≤ f x u - f x v) ∧
    (∀ x, seq 0 x = u_low x) ∧
    (∀ m, (∀ x ∈ k2Omega,
        -laplacianOmega k2Graph k2Omega k2Weight (k2Measure 1) (seq (m + 1)) x +
          1 * seq (m + 1) x = f x (seq m x) + 1 * seq m x) ∧
      ∀ z ∈ vertexBoundary k2Graph k2Omega,
        boundaryOp .dirichlet k2Omega k2Weight (k2Measure 1) (seq (m + 1)) z = 0) ∧
    (∀ x ∈ subgraphClosure k2Graph k2Omega, Monotone (fun m ↦ seq m x)) ∧
    (∀ x ∈ subgraphClosure k2Graph k2Omega,
      Filter.Tendsto (fun m ↦ seq m x) Filter.atTop (nhds (u_lim x))) ∧
    ¬ IsEllipticBVPSol k2Graph k2Omega k2Weight (k2Measure 1) .dirichlet f 0 u_lim := by
  intro f u_low u_up seq u_lim
  have hpow_pos : ∀ m : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ m := fun m ↦ by positivity
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨isWeightedGraph_k2 zero_lt_one, isSubgraphDomain_k2Omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx; subst hx0
      rw [laplacianOmega_k2_zero]; simp [u_low, f]
    · rw [vertexBoundary_k2Omega, Finset.mem_singleton] at hz; subst hz; simp [u_low]
  · refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx; subst hx0
      rw [laplacianOmega_k2_zero]; simp [u_up, f]; norm_num
    · rw [vertexBoundary_k2Omega, Finset.mem_singleton] at hz; subst hz; simp [u_up]
  · intro x _; fin_cases x <;> simp [u_low, u_up]
  · intro _ _ u v hvu
    dsimp only [f]; split_ifs <;> linarith
  · intro x; fin_cases x <;> simp [seq, u_low]
  · intro m
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx; subst hx0
      rw [laplacianOmega_k2_zero]
      have hlt : 1 - (1 / 2 : ℝ) ^ m < 1 := by linarith [hpow_pos m]
      simp only [seq, f, ↓reduceIte, h10, hlt, pow_succ]
      ring
    · rw [vertexBoundary_k2Omega, Finset.mem_singleton] at hz; subst hz; simp [seq]
  · intro x _ a b hab
    fin_cases x
    · simp only [seq, Fin.zero_eta, ↓reduceIte]
      have hdec : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
      linarith
    · simp [seq]
  · intro x _
    fin_cases x
    · simp only [seq, u_lim, Fin.zero_eta, ↓reduceIte]
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    · simp only [seq, u_lim, Fin.mk_one, h10, ↓reduceIte]
      exact tendsto_const_nhds
  · intro hsol
    have h0 := hsol.1 0 (by simp)
    rw [laplacianOmega_k2_zero] at h0
    simp only [u_lim, f, ↓reduceIte, h10, lt_self_iff_false] at h0
    norm_num at h0

end Erratum1

/-! ### Erratum 2: Unbounded Solutions, Discontinuous Nonlinearities, and Drift Mismatch -/

section Erratum2

private lemma not_tendsto_id_atTop_nhds (L : ℝ) :
    ¬ Filter.Tendsto (fun t : ℝ ↦ t) Filter.atTop (nhds L) := by
  intro h
  have hev : ∀ᶠ t : ℝ in Filter.atTop, t < L + 1 :=
    h.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  linarith [hM (max M (L + 1)) (le_max_left _ _), le_max_right M (L + 1)]

private lemma not_tendsto_const_ne {a b : ℝ} (hab : a ≠ b) :
    ¬ Filter.Tendsto (fun _ : ℝ ↦ a) Filter.atTop (nhds b) := fun h ↦
  hab (tendsto_nhds_unique tendsto_const_nhds h)

/-- Unbounded monotone nondecreasing global solution of the homogeneous Neumann parabolic
initial-boundary value problem $u_t - \Delta_\Omega u = 1$ on $K_2$ with $\Omega = \{0\}$,
demonstrating that boundedness is required for long-time convergence to an equilibrium. -/
theorem erratum_thm45_unbounded_ibv_neumann :
    let u : Fin 2 → ℝ → ℝ := fun _ t ↦ t
    let u' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    IsGlobalParabolicIBVSol k2Graph k2Omega k2Weight (k2Measure 1) .neumann
      (fun _ _ _ ↦ 1) 0 0 u u' ∧
    (∀ x ∈ subgraphClosure k2Graph k2Omega, MonotoneOn (u x) (Set.Ici 0)) ∧
    ¬ ∃ S : Fin 2 → ℝ, ∀ x ∈ subgraphClosure k2Graph k2Omega,
      Filter.Tendsto (u x) Filter.atTop (nhds (S x)) := by
  refine ⟨?_, fun _ _ _ _ _ _ h ↦ h, ?_⟩
  · rw [isGlobalParabolicIBVSol_iff]
    refine ⟨?_, fun _ _ ↦ continuousOn_id, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
      fun _ _ ↦ rfl⟩
    rw [isParabolicC1_iff]
    exact ⟨fun _ _ t _ ↦ (hasDerivAt_id t).hasDerivWithinAt, fun _ _ ↦ continuousOn_const⟩
  · rintro ⟨S, hS⟩
    exact not_tendsto_id_atTop_nhds (S 0) (hS 0 (by rw [subgraphClosure_k2Omega]; simp))

/-- Unbounded monotone nondecreasing global solution of the homogeneous Dirichlet parabolic
initial-boundary value problem $u_t - \Delta_\Omega u = u + 1$ on $K_2$ with $\Omega = \{0\}$,
demonstrating that boundedness is also required under Dirichlet boundary conditions. -/
theorem erratum_thm45_unbounded_ibv_dirichlet :
    let u : Fin 2 → ℝ → ℝ := fun x t ↦ if x = 0 then t else 0
    let u' : Fin 2 → ℝ → ℝ := fun x _ ↦ if x = 0 then 1 else 0
    IsGlobalParabolicIBVSol k2Graph k2Omega k2Weight (k2Measure 1) .dirichlet
      (fun _ _ r ↦ r + 1) 0 0 u u' ∧
    (∀ x ∈ subgraphClosure k2Graph k2Omega, MonotoneOn (u x) (Set.Ici 0)) ∧
    ¬ ∃ S : Fin 2 → ℝ, ∀ x ∈ subgraphClosure k2Graph k2Omega,
      Filter.Tendsto (u x) Filter.atTop (nhds (S x)) := by
  refine ⟨?_, fun x _ s _ t _ hst ↦ by by_cases hx : x = 0 <;> simp [hx, hst], ?_⟩
  · rw [isGlobalParabolicIBVSol_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isParabolicC1_iff]
      refine ⟨fun x hx t _ ↦ ?_, fun x hx ↦ ?_⟩
      · have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx
        subst hx0; simp only [↓reduceIte]; exact (hasDerivAt_id t).hasDerivWithinAt
      · have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx
        subst hx0; exact continuousOn_const
    · intro x _
      change ContinuousOn (fun t : ℝ ↦ if x = 0 then t else 0) (Set.Ici 0)
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]; exact continuousOn_id
      · simp only [hx, ↓reduceIte]; exact continuousOn_const
    · intro x hx t _
      have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx
      subst hx0; rw [laplacianOmega_k2_zero]; simp; ring
    · intro z hz t _
      rw [vertexBoundary_k2Omega, Finset.mem_singleton] at hz; subst hz; simp
    · intro x hx
      have hx0 : x = 0 := (mem_k2Omega_iff x).mp hx; subst hx0; simp
  · rintro ⟨S, hS⟩
    have h0 := hS 0 (by rw [subgraphClosure_k2Omega]; simp)
    exact not_tendsto_id_atTop_nhds (S 0) (by simpa using h0)

/-- Unbounded monotone nondecreasing global solution of the parabolic Cauchy problem
$u_t - \Delta_V u = 1$ on $K_2$, demonstrating that boundedness is required for convergence. -/
theorem erratum_thm45c_unbounded_cauchy :
    let u : Fin 2 → ℝ → ℝ := fun _ t ↦ t
    let u' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    IsGlobalParabolicCauchySol k2Weight (k2Measure 1) (fun _ _ _ ↦ 1) 0 u u' ∧
    (∀ x, MonotoneOn (u x) (Set.Ici 0)) ∧
    ¬ ∃ e : Fin 2 → ℝ, ∀ x, Filter.Tendsto (u x) Filter.atTop (nhds (e x)) := by
  refine ⟨?_, fun _ _ _ _ _ h ↦ h, ?_⟩
  · rw [isGlobalParabolicCauchySol_iff]
    refine ⟨?_, fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩
    rw [isParabolicC1_iff]
    exact ⟨fun _ _ t _ ↦ (hasDerivAt_id t).hasDerivWithinAt, fun _ _ ↦ continuousOn_const⟩
  · rintro ⟨e, he⟩
    exact not_tendsto_id_atTop_nhds (e 0) (he 0)

/-- Bounded, strictly increasing global solution $u(x, t) = 1 - e^{-t}$ converging uniformly to
$e \equiv 1$ for a discontinuous reaction term $f(x, r) = 1 - r$ for $r < 1$ and $f(x, r) = 1$
for $r \ge 1$. Although $u$ solves both the parabolic Cauchy problem and the homogeneous Neumann
initial-boundary value problem on $K_2$, its limit $e \equiv 1$ solves neither corresponding
elliptic equilibrium equation, showing that continuity of $f(x, \cdot)$ is required. -/
theorem erratum_thm45_45c_discontinuous_non_equilibrium :
    let f : Fin 2 → ℝ → ℝ := fun _ r ↦ if r < 1 then 1 - r else 1
    let u : Fin 2 → ℝ → ℝ := fun _ t ↦ 1 - Real.exp (-t)
    let u' : Fin 2 → ℝ → ℝ := fun _ t ↦ Real.exp (-t)
    IsGlobalParabolicCauchySol k2Weight (k2Measure 1) (fun x _ r ↦ f x r) 0 u u' ∧
    IsGlobalParabolicIBVSol k2Graph k2Omega k2Weight (k2Measure 1) .neumann
      (fun x _ r ↦ f x r) 0 0 u u' ∧
    (∀ x, ∀ t ∈ Set.Ici (0 : ℝ), u x t ∈ Set.Icc 0 1) ∧
    (∀ x, StrictMonoOn (u x) (Set.Ici 0)) ∧
    (∀ x, MonotoneOn (u x) (Set.Ici 0)) ∧
    (∀ x, Filter.Tendsto (u x) Filter.atTop (nhds 1)) ∧
    ¬ IsEllipticCauchySol k2Weight (k2Measure 1) 0 0 f (fun _ ↦ 1) ∧
    ¬ IsEllipticBVPSol k2Graph k2Omega k2Weight (k2Measure 1) .neumann f 0 (fun _ ↦ 1) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
        (hasDerivAt_id t).neg.exp
      exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
  have hc1_all : ∀ S : Finset (Fin 2), IsParabolicC1 S (Set.Ici 0)
      (fun _ t ↦ 1 - Real.exp (-t)) (fun _ t ↦ Real.exp (-t)) := fun S ↦ by
    rw [isParabolicC1_iff]
    exact ⟨fun _ _ t _ ↦ (hderiv t).hasDerivWithinAt,
      fun _ _ ↦ (Real.continuous_exp.comp continuous_neg).continuousOn⟩
  have hf_eq : ∀ t : ℝ, (if 1 - Real.exp (-t) < 1 then 1 - (1 - Real.exp (-t)) else 1) =
      Real.exp (-t) := fun t ↦ by
    split_ifs with hlt
    · ring
    · linarith [Real.exp_pos (-t)]
  have hstrict : StrictMonoOn (fun t : ℝ ↦ 1 - Real.exp (-t)) (Set.Ici 0) :=
    fun s _ t _ hst ↦ by linarith [Real.exp_lt_exp.mpr (show -t < -s by linarith)]
  have htend : Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) Filter.atTop (nhds 1) := by
    have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    simpa using tendsto_const_nhds.sub hexp0
  refine ⟨?_, ?_, ?_, fun _ ↦ hstrict, fun _ ↦ hstrict.monotoneOn, fun _ ↦ htend, ?_, ?_⟩
  · rw [isGlobalParabolicCauchySol_iff]
    refine ⟨hc1_all Finset.univ, fun _ t _ ↦ ?_, fun _ ↦ by simp⟩
    dsimp only; rw [laplacianV_const, sub_zero, hf_eq t]
  · rw [isGlobalParabolicIBVSol_iff]
    refine ⟨hc1_all k2Omega, (hc1_all (subgraphClosure k2Graph k2Omega)).isParabolicC0,
      fun _ _ t _ ↦ ?_, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    dsimp only; rw [laplacianOmega_const, sub_zero, hf_eq t]
  · intro _ t ht
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp ht])
    exact ⟨by linarith, by linarith [Real.exp_pos (-t)]⟩
  · intro hsol
    have h0 := (isEllipticCauchySol_iff ..).mp hsol 0
    rw [laplacianV_const, gradDot_zero_left_apply] at h0; norm_num at h0
  · intro hsol
    have h0 := ((isEllipticBVPSol_iff ..).mp hsol).1 0 (by simp)
    rw [laplacianOmega_const] at h0; norm_num at h0

/-- Bounded constant global solution $u \equiv 1$ of the pure-Laplacian Cauchy problem
$u_t - \Delta_V u = 0$ on $K_2$ converging to $e \equiv 1$, which does not solve the elliptic
equation $-\Delta_V e - \vec{b} \cdot \nabla e + c(x) e = 0$ when $c \equiv 1 \neq 0$. -/
theorem erratum_thm45c_drift_mismatch :
    let b : Fin 2 → ℝ := 0
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let f : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let u : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let u' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    IsGlobalParabolicCauchySol k2Weight (k2Measure 1) (fun x _ r ↦ f x r) (fun _ ↦ 1) u u' ∧
    (∀ x, ∀ t ∈ Set.Ici (0 : ℝ), u x t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, MonotoneOn (u x) (Set.Ici 0)) ∧
    (∀ x, Filter.Tendsto (u x) Filter.atTop (nhds 1)) ∧
    ¬ IsEllipticCauchySol k2Weight (k2Measure 1) b c f (fun _ ↦ 1) := by
  refine ⟨?_, fun _ _ _ ↦ ⟨by norm_num, le_rfl⟩, fun _ _ _ _ _ _ ↦ le_rfl,
    fun _ ↦ tendsto_const_nhds, ?_⟩
  · rw [isGlobalParabolicCauchySol_iff]
    exact ⟨isParabolicC1_const (fun _ ↦ 1), fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩
  · intro hsol
    have h0 := (isEllipticCauchySol_iff ..).mp hsol 0
    rw [laplacianV_const, gradDot_zero_left_apply] at h0; norm_num at h0

end Erratum2

/-! ### Erratum 3: Nonexistence of Positive Dirichlet Logistic Equilibrium When `a ≤ λ₁` -/

section Erratum3

private lemma no_pos_dirichlet_logistic_equilibrium_of_le_eig1
    {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (hb : 0 < b)
    (ha : a ≤ dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩) :
    ¬ ∃ v : V → ℝ,
      IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v ∧
      ∀ x ∈ Ω, 0 < v x := by
  rintro ⟨v, hsol, hpos⟩
  obtain ⟨hpde, hbdry⟩ := (isEllipticBVPSol_iff ..).mp hsol
  have hbdry' : ∀ z ∈ vertexBoundary G Ω, v z = 0 := fun z hz ↦ by simpa using hbdry z hz
  have hray := dirichlet_rayleigh_quotient_ge hG hΩ.nonempty.card_pos hbdry'
  let lam1 := dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩
  have hlt : graphIntegral μ Ω (fun x ↦ v x * (-laplacianOmega G Ω ω μ v x)) <
      lam1 * graphIntegral μ Ω (fun x ↦ v x ^ 2) := by
    rw [graphIntegral_def, graphIntegral_def, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hΩ.nonempty fun x hx ↦ ?_
    rw [hpde x hx]
    have hvx : 0 < v x := hpos x hx
    have hstep : v x * (v x * (a - b * v x)) < lam1 * v x ^ 2 := by
      have h1 : a * v x ^ 2 ≤ lam1 * v x ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      have h2 : 0 < b * v x ^ 3 := mul_pos hb (pow_pos hvx 3)
      nlinarith [show v x * (v x * (a - b * v x)) = a * v x ^ 2 - b * v x ^ 3 by ring]
    have hmul := mul_lt_mul_of_pos_left hstep (hG.mu_pos x)
    linarith [show lam1 * (μ x * v x ^ 2) = μ x * (lam1 * v x ^ 2) by ring]
  linarith

/-- On $K_2$ with $\Omega = \{0\}$ (where $\lambda_1 = 1$), the Dirichlet logistic equilibrium
problem $-\Delta_\Omega v = v(a - b v)$ with $a = 1 / 2 \le \lambda_1$ and $b = 1$ admits no
strictly positive solution on $\Omega$. -/
theorem erratum_thm51_no_pos_equilibrium_k2 :
    (1 / 2 : ℝ) ≤
      dirichletEigenvalue k2Graph k2Omega k2Weight (k2Measure 1)
        ⟨0, by rw [k2Omega_card]; norm_num⟩ ∧
    ¬ ∃ v : Fin 2 → ℝ,
      IsEllipticBVPSol k2Graph k2Omega k2Weight (k2Measure 1) .dirichlet
        (fun _ r ↦ r * ((1 / 2 : ℝ) - 1 * r)) 0 v ∧
      ∀ x ∈ k2Omega, 0 < v x := by
  have hle : (1 / 2 : ℝ) ≤ dirichletEigenvalue k2Graph k2Omega k2Weight (k2Measure 1)
      ⟨0, by rw [k2Omega_card]; norm_num⟩ := by rw [dirichletEigenvalue_k2_zero]; norm_num
  exact ⟨hle, no_pos_dirichlet_logistic_equilibrium_of_le_eig1
    (isWeightedGraph_k2 zero_lt_one) isSubgraphDomain_k2Omega zero_lt_one hle⟩

/-- On the five-vertex example graph with interior $\Omega = \{0, 1, 2\}$ (where
$\lambda_1 = (5 - \sqrt{13}) / 6 > 1 / 10$), the Dirichlet logistic equilibrium problem
$-\Delta_\Omega v = v(a - b v)$ with $a = 1 / 10 < \lambda_1$ and $b = 1$ admits no strictly
positive solution on $\Omega$. -/
theorem erratum_thm51_no_pos_equilibrium_example :
    (1 / 10 : ℝ) <
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨0, by rw [exampleOmega_card]; norm_num⟩ ∧
    ¬ ∃ v : Fin 5 → ℝ,
      IsEllipticBVPSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
        (fun _ r ↦ r * ((1 / 10 : ℝ) - 1 * r)) 0 v ∧
      ∀ x ∈ exampleOmega, 0 < v x := by
  have hlt : (1 / 10 : ℝ) <
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨0, by rw [exampleOmega_card]; norm_num⟩ := by
    rw [dirichletEigenvalue_example_zero]; exact example_a_small_lt_eig1
  exact ⟨hlt, no_pos_dirichlet_logistic_equilibrium_of_le_eig1
    isWeightedGraph_exampleGraph isSubgraphDomain_exampleOmega zero_lt_one hlt.le⟩

end Erratum3

/-! ### Shared Calculus Helpers for Polynomial Counterexamples -/

section PolyHelpers

private lemma hasDerivAt_const_sub_id (c r : ℝ) : HasDerivAt (fun x : ℝ ↦ c - x) (-1) r :=
  ((hasDerivAt_const r c).sub (hasDerivAt_id r)).congr_deriv (by norm_num)

private lemma hasDerivAt_id_sub_const (c r : ℝ) : HasDerivAt (fun x : ℝ ↦ x - c) 1 r :=
  ((hasDerivAt_id r).sub (hasDerivAt_const r c)).congr_deriv (by norm_num)

private lemma hasDerivAt_id_add_const (c r : ℝ) : HasDerivAt (fun x : ℝ ↦ x + c) 1 r :=
  ((hasDerivAt_id r).add (hasDerivAt_const r c)).congr_deriv (by norm_num)

private lemma hasDerivAt_mul_pow (a : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a * x ^ n) (a * ((n : ℝ) * r ^ (n - 1))) r :=
  (hasDerivAt_pow n r).const_mul a

end PolyHelpers

/-! ### Erratum 4: Unconstrained KPP Nonlinearity Above `1` -/

section Erratum4

/-- For $f(r) = r(1 - r)(2 - r)$ on $K_2$ with initial datum $u_0 \equiv 2$, all KPP hypotheses
on $[0, 1]$ (including $f \in C^1$, $f(0) = f(1) = 0$, $f'(0) > 0$, $f > 0$ on $(0, 1)$,
$f(r) / r$ nonincreasing on $(0, 1]$, and $f'(1) \le 0$) hold, yet $v \equiv 2$ is a second
strictly positive equilibrium and the constant global nonnegative solution $u \equiv 2$ does not
converge to $1$. -/
theorem erratum_thm51b_kpp_above_one :
    let f : ℝ → ℝ := fun r ↦ r * (1 - r) * (2 - r)
    let u₀ : Fin 2 → ℝ := fun _ ↦ 2
    let v : Fin 2 → ℝ := fun _ ↦ 2
    let u : Fin 2 → ℝ → ℝ := fun _ _ ↦ 2
    IsWeightedGraph k2Graph k2Weight (k2Measure 1) ∧
    (∀ x, 0 ≤ u₀ x) ∧ (∃ x, 0 < u₀ x) ∧
    ContDiff ℝ 1 f ∧ f 0 = 0 ∧ f 1 = 0 ∧
    HasDerivAt f 2 0 ∧ 0 < deriv f 0 ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < f r) ∧
    AntitoneOn (fun r ↦ f r / r) (Set.Ioc (0 : ℝ) 1) ∧
    HasDerivAt f (-1) 1 ∧ deriv f 1 ≤ 0 ∧
    (IsEllipticCauchySol k2Weight (k2Measure 1) 0 0 (fun _ r ↦ f r) v ∧
      (∀ x, 0 < v x) ∧ v ≠ fun _ ↦ 1) ∧
    (IsGlobalParabolicCauchySol k2Weight (k2Measure 1) (fun _ _ r ↦ f r) u₀
      u (fun _ _ ↦ 0) ∧
      (∀ x t, 0 ≤ u x t) ∧
      ¬ Filter.Tendsto (u 0) Filter.atTop (nhds 1)) := by
  let f : ℝ → ℝ := fun r ↦ r * (1 - r) * (2 - r)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (2 - 6 * r + 3 * r ^ 2) r := fun r ↦
    (((hasDerivAt_id r).mul (hasDerivAt_const_sub_id 1 r)).mul
      (hasDerivAt_const_sub_id 2 r)).congr_deriv (by dsimp only [Pi.mul_apply, id]; ring)
  have hf_deriv0 : HasDerivAt f 2 0 := (hf_deriv 0).congr_deriv (by norm_num)
  have hf_deriv1 : HasDerivAt f (-1) 1 := (hf_deriv 1).congr_deriv (by norm_num)
  have hanti : AntitoneOn (fun r ↦ f r / r) (Set.Ioc (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hle
    change f r₂ / r₂ ≤ f r₁ / r₁
    have h1 : f r₁ / r₁ = (1 - r₁) * (2 - r₁) := by dsimp only [f]; field_simp [hr₁.1.ne']
    have h2 : f r₂ / r₂ = (1 - r₂) * (2 - r₂) := by dsimp only [f]; field_simp [hr₂.1.ne']
    rw [h1, h2]; nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  refine ⟨isWeightedGraph_k2 zero_lt_one, fun _ ↦ by norm_num, ⟨0, by norm_num⟩, ?_,
    by norm_num, by norm_num, hf_deriv0, by rw [hf_deriv0.deriv]; norm_num, ?_, hanti,
    hf_deriv1, by rw [hf_deriv1.deriv]; norm_num, ?_, ?_⟩
  · exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_const.sub contDiff_id)
  · intro r hr; exact mul_pos (mul_pos hr.1 (by linarith [hr.2])) (by linarith [hr.2])
  · refine ⟨?_, fun _ ↦ by norm_num, fun h ↦ by have := congrFun h 0; norm_num at this⟩
    rw [isEllipticCauchySol_iff]; intro x
    rw [laplacianV_const, gradDot_zero_left_apply]; norm_num
  · refine ⟨?_, fun _ _ ↦ by norm_num, not_tendsto_const_ne (by norm_num)⟩
    rw [isGlobalParabolicCauchySol_iff]
    exact ⟨isParabolicC1_const (fun _ ↦ 2), fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩

end Erratum4

/-! ### Erratum 5: Bistable Cauchy Extinction Criterion and Propagation Above `1` -/

section Erratum5

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma cubic_bistable_lipschitz (σ A : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |r₁ * (1 - r₁) * (r₁ - 1 / 3) - r₂ * (1 - r₂) * (r₂ - 1 / 3)| ≤ M * |r₁ - r₂| := by
  let R : ℝ := max |σ| |A| + 1
  have hR : 1 ≤ R := by linarith [le_max_left |σ| |A|, abs_nonneg σ]
  have hRpos : 0 < R := by linarith
  refine ⟨3 * R ^ 2 + 3 * R + 1, by positivity, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have habs_of : ∀ r ∈ Set.Icc σ A, |r| ≤ R := fun r hr ↦ by
    rw [abs_le]
    exact ⟨by linarith [hr.1, neg_abs_le σ, le_max_left |σ| |A|],
      by linarith [hr.2, le_abs_self A, le_max_right |σ| |A|]⟩
  have habs1 : |r₁| ≤ R := habs_of r₁ hr₁
  have habs2 : |r₂| ≤ R := habs_of r₂ hr₂
  have hfac : r₁ * (1 - r₁) * (r₁ - 1 / 3) - r₂ * (1 - r₂) * (r₂ - 1 / 3) =
      (-(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + (4 / 3) * (r₁ + r₂) - 1 / 3) * (r₁ - r₂) := by ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2| ≤ 3 * R ^ 2 := by
    calc |r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2|
        ≤ |r₁ ^ 2 + r₁ * r₂| + |r₂ ^ 2| := abs_add_le _ _
      _ ≤ |r₁ ^ 2| + |r₁ * r₂| + |r₂ ^ 2| := by linarith [abs_add_le (r₁ ^ 2) (r₁ * r₂)]
      _ = |r₁| ^ 2 + |r₁| * |r₂| + |r₂| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
      _ ≤ 3 * R ^ 2 := by nlinarith [abs_nonneg r₁, abs_nonneg r₂]
  have h2 : |(4 / 3 : ℝ) * (r₁ + r₂)| ≤ 3 * R := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have hsum : |r₁ + r₂| ≤ 2 * R := (abs_add_le r₁ r₂).trans (by linarith)
    nlinarith
  have htri1 := abs_sub_le (-(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + (4 / 3) * (r₁ + r₂)) 0 (1 / 3 : ℝ)
  rw [sub_zero, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at htri1
  have htri2 := abs_add_le (-(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) ((4 / 3) * (r₁ + r₂))
  rw [abs_neg] at htri2
  linarith

/-- Counterexample to the pointwise measure-weighted extinction inequality for bistable reaction
terms: on $K_2$ with constant vertex measure $\mu \equiv 1 / 100$, bistable cubic
$f(r) = r(1 - r)(r - 1 / 3)$ (with $\alpha = 1 / 3$, $\int_0^1 f = 1 / 36 > 0$, and $f < 0$ on
$(1, \infty)$), and initial datum $u_0 \equiv 2 / 3 \in (0, 1)$, the inequality
$e^{1 / 2} [u_0(x) - \rho]^+ \mu(x) < \alpha - \rho$ holds at $\rho = 0$ for all $x \in V$, yet
the unique global solution $u$ satisfies $2 / 3 \le u(x, t) \le 1$ for all $t \ge 0$ and does not
converge to $0$. -/
theorem erratum_thm2c_extinction_criterion_fails :
    let f : ℝ → ℝ := fun r ↦ r * (1 - r) * (r - 1 / 3)
    let α : ℝ := 1 / 3
    let ρ : ℝ := 0
    let u₀ : Fin 2 → ℝ := fun _ ↦ 2 / 3
    IsWeightedGraph k2Graph k2Weight (k2Measure (1 / 100)) ∧
    ContDiff ℝ 1 f ∧ f 0 = 0 ∧ f 1 = 0 ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0) ∧
    (∀ r ∈ Set.Ioo α 1, 0 < f r) ∧
    HasDerivAt f (-1 / 3) 0 ∧ deriv f 0 < 0 ∧
    (∫ r in (0 : ℝ)..1, f r) = 1 / 36 ∧ 0 < ∫ r in (0 : ℝ)..1, f r ∧
    (∀ r : ℝ, 1 < r → f r < 0) ∧
    (∀ x : Fin 2, u₀ x ∈ Set.Ioo (0 : ℝ) 1) ∧
    ρ ∈ Set.Ico (0 : ℝ) α ∧
    (∀ x : Fin 2, Real.exp (1 / 2) * max (u₀ x - ρ) 0 * k2Measure (1 / 100) x < α - ρ) ∧
    ∃ u u' : Fin 2 → ℝ → ℝ,
      IsGlobalParabolicCauchySol k2Weight (k2Measure (1 / 100)) (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x, ∀ t, 0 ≤ t → 2 / 3 ≤ u x t ∧ u x t ≤ 1) ∧
      (∀ v v' : Fin 2 → ℝ → ℝ,
        IsGlobalParabolicCauchySol k2Weight (k2Measure (1 / 100)) (fun _ _ r ↦ f r) u₀ v v' →
        ∀ x, ∀ t, 0 ≤ t → v x t = u x t) ∧
      ¬ Filter.Tendsto (u 0) Filter.atTop (nhds 0) := by
  let f : ℝ → ℝ := fun r ↦ r * (1 - r) * (r - 1 / 3)
  let u₀ : Fin 2 → ℝ := fun _ ↦ 2 / 3
  have hG : IsWeightedGraph k2Graph k2Weight (k2Measure (1 / 100)) :=
    isWeightedGraph_k2 (by norm_num)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_deriv0 : HasDerivAt f (-1 / 3) 0 :=
    (((hasDerivAt_id 0).mul (hasDerivAt_const_sub_id 1 0)).mul
      (hasDerivAt_id_sub_const (1 / 3) 0)).congr_deriv
      (by dsimp only [Pi.mul_apply, id]; norm_num)
  have hint : (∫ r in (0 : ℝ)..1, f r) = 1 / 36 := by
    let F : ℝ → ℝ := fun r ↦ -(1 / 4) * r ^ 4 + (4 / 9) * r ^ 3 - (1 / 6) * r ^ 2
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f r) r := fun r _ ↦
      (((hasDerivAt_mul_pow (-(1 / 4)) 4 r).add (hasDerivAt_mul_pow (4 / 9) 3 r)).sub
        (hasDerivAt_mul_pow (1 / 6) 2 r)).congr_deriv (by dsimp only [f]; norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf_cont.intervalIntegrable 0 1)]
    dsimp only [F]; norm_num
  have hup : IsGlobalParabolicCauchyUpperSol k2Weight (k2Measure (1 / 100))
      (fun _ _ r ↦ f r) u₀ (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
    rw [isGlobalParabolicCauchyUpperSol_iff]
    exact ⟨isParabolicC1_const (fun _ ↦ 1), fun _ _ _ ↦ by simp [f], fun _ ↦ by norm_num [u₀]⟩
  have hlow : IsGlobalParabolicCauchyLowerSol k2Weight (k2Measure (1 / 100))
      (fun _ _ r ↦ f r) u₀ (fun _ _ ↦ 2 / 3) (fun _ _ ↦ 0) := by
    rw [isGlobalParabolicCauchyLowerSol_iff]
    refine ⟨isParabolicC1_const (fun _ ↦ 2 / 3), fun _ _ _ ↦ ?_, fun _ ↦ by norm_num [u₀]⟩
    simp only [laplacianV_const, sub_zero, f]; norm_num
  obtain ⟨u, u', hu_sol, hu_bnds, _⟩ := parabolic_cauchy_global_exists_unique_of_bounds hG
    hup hlow (η_low := 2 / 3) (η_up := 1)
    (fun _ _ _ ↦ ⟨by norm_num, le_rfl⟩) (fun _ _ _ ↦ ⟨le_rfl, by norm_num⟩)
    (fun _ ↦ (hf_cont.comp continuous_snd).continuousOn)
    (fun _ _ ↦ by
      obtain ⟨M, hM, hlip⟩ := cubic_bistable_lipschitz (2 / 3) 1
      exact ⟨M, hM, fun _ _ _ r₁ hr₁ r₂ hr₂ ↦ hlip r₁ hr₁ r₂ hr₂⟩)
  have hu_uniq : ∀ v v' : Fin 2 → ℝ → ℝ,
      IsGlobalParabolicCauchySol k2Weight (k2Measure (1 / 100)) (fun _ _ r ↦ f r) u₀ v v' →
      ∀ x, ∀ t, 0 ≤ t → v x t = u x t := by
    intro v v' hv_sol x t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by linarith
    have htIcc : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
    have huT := hu_sol.toFinite T
    have hvT := hv_sol.toFinite T
    obtain ⟨σ, A, hσA_u, hσA_v⟩ :=
      exists_parabolic_cauchy_bounds huT.1.isParabolicC0 hvT.1.isParabolicC0
    obtain ⟨M, hM, hlip⟩ := cubic_bistable_lipschitz σ A
    have hlip' : ∃ M : ℝ, 0 < M ∧ ∀ x : Fin 2, ∀ s ∈ Set.Ioc 0 T,
        ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A, |f r₁ - f r₂| ≤ M * |r₁ - r₂| :=
      ⟨M, hM, fun _ _ _ r₁ hr₁ r₂ hr₂ ↦ hlip r₁ hr₁ r₂ hr₂⟩
    exact le_antisymm
      ((parabolic_cauchy_ordering hG hT huT.isUpperSol hvT.isLowerSol hσA_u hσA_v hlip').1 x t
        htIcc)
      ((parabolic_cauchy_ordering hG hT hvT.isUpperSol huT.isLowerSol hσA_v hσA_u hlip').1 x t
        htIcc)
  have hnot_zero : ¬ Filter.Tendsto (u 0) Filter.atTop (nhds 0) := by
    intro htend
    have hge : (2 / 3 : ℝ) ≤ 0 := ge_of_tendsto htend
      (by filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht; exact (hu_bnds 0 t ht).1)
    norm_num at hge
  refine ⟨hG, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, hf_deriv0,
    by rw [hf_deriv0.deriv]; norm_num, hint, by linarith, ?_, fun _ ↦ by norm_num [u₀],
    by norm_num, ?_, u, u', hu_sol, hu_bnds, hu_uniq, hnot_zero⟩
  · exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_id.sub contDiff_const)
  · intro r hr
    exact mul_neg_of_pos_of_neg (mul_pos hr.1 (by linarith [hr.2])) (by linarith [hr.2])
  · intro r hr
    exact mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.2])) (by linarith [hr.1])
  · intro r hr
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  · intro x
    simp only [k2Measure_apply, sub_zero]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    linarith [exp_half_lt_two]

/-- For $f(r) = r(1 - r)(r - 1 / 4)(2 - r)$ on $K_2$ with $\alpha = 1 / 4$ and $u_0 \equiv 2 >
\alpha$, all bistable hypotheses on $[0, 1]$ hold (with $f'(0) = -1 / 2 < 0$ and
$\int_0^1 f = 13 / 240 > 0$), yet the constant global nonnegative solution $u \equiv 2$ does not
converge to $1$. -/
theorem erratum_thm2c_propagation_above_one :
    let f : ℝ → ℝ := fun r ↦ r * (1 - r) * (r - 1 / 4) * (2 - r)
    let α : ℝ := 1 / 4
    let u₀ : Fin 2 → ℝ := fun _ ↦ 2
    let u : Fin 2 → ℝ → ℝ := fun _ _ ↦ 2
    IsWeightedGraph k2Graph k2Weight (k2Measure 1) ∧
    ContDiff ℝ 1 f ∧ f 0 = 0 ∧ f 1 = 0 ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0) ∧
    (∀ r ∈ Set.Ioo α 1, 0 < f r) ∧
    HasDerivAt f (-1 / 2) 0 ∧ deriv f 0 < 0 ∧
    (∫ r in (0 : ℝ)..1, f r) = 13 / 240 ∧ 0 < ∫ r in (0 : ℝ)..1, f r ∧
    (∀ x : Fin 2, α < u₀ x) ∧
    IsGlobalParabolicCauchySol k2Weight (k2Measure 1) (fun _ _ r ↦ f r) u₀
      u (fun _ _ ↦ 0) ∧
    (∀ x t, 0 ≤ u x t) ∧
    ¬ Filter.Tendsto (u 0) Filter.atTop (nhds 1) := by
  let f : ℝ → ℝ := fun r ↦ r * (1 - r) * (r - 1 / 4) * (2 - r)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_deriv0 : HasDerivAt f (-1 / 2) 0 :=
    ((((hasDerivAt_id 0).mul (hasDerivAt_const_sub_id 1 0)).mul
      (hasDerivAt_id_sub_const (1 / 4) 0)).mul
      (hasDerivAt_const_sub_id 2 0)).congr_deriv (by dsimp only [Pi.mul_apply, id]; norm_num)
  have hint : (∫ r in (0 : ℝ)..1, f r) = 13 / 240 := by
    let F : ℝ → ℝ := fun r ↦
      (1 / 5) * r ^ 5 - (13 / 16) * r ^ 4 + (11 / 12) * r ^ 3 - (1 / 4) * r ^ 2
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f r) r := fun r _ ↦
      ((((hasDerivAt_mul_pow (1 / 5) 5 r).sub (hasDerivAt_mul_pow (13 / 16) 4 r)).add
        (hasDerivAt_mul_pow (11 / 12) 3 r)).sub
        (hasDerivAt_mul_pow (1 / 4) 2 r)).congr_deriv (by dsimp only [f]; norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf_cont.intervalIntegrable 0 1)]
    dsimp only [F]; norm_num
  refine ⟨isWeightedGraph_k2 zero_lt_one, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_,
    hf_deriv0, by rw [hf_deriv0.deriv]; norm_num, hint, by linarith, fun _ ↦ by norm_num, ?_,
    fun _ _ ↦ by norm_num, not_tendsto_const_ne (by norm_num)⟩
  · exact ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id)
  · intro r hr
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hr.1 (by linarith [hr.2])) (by linarith [hr.2]))
      (by linarith [hr.2])
  · intro r hr
    exact mul_pos
      (mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.2])) (by linarith [hr.1]))
      (by linarith [hr.2])
  · rw [isGlobalParabolicCauchySol_iff]
    exact ⟨isParabolicC1_const (fun _ ↦ 2), fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩

end Erratum5

end Papers.arxiv_2208_06637
