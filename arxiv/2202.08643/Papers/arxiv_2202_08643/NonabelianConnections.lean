module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Non-Abelian Berry Connections, Curvature, and Pure-Gauge Flatness

Formalization of the non-abelian frame connection, finite-step parallel transport, loop-limit
curvature, pure-gauge flatness, and Appendix A discrepancies of S. A. R. Horsley, *Tutorial:
Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `nonabelianFrameConnection`, `nonabelianFrameConnectionApp`, `nonabelianFrameConnection_rank_one`,
  `covariantDeriv_frame_expansion`, `parallelTransport_iff_frameConnection`.
* `parallelTransport_pde_obstruction`, `ptStep`, `ptStepApp`, `ptTwoStep`, `ptTwoStepApp`,
  `ptTwoStep_eq`, `ptTwoStepApp_eq`, `parallelTransport_loop_limit`,
  `parallelTransportApp_loop_limit`, `pauliConnectionWitness`,
  `parallelTransport_loop_limit_nonvacuous`,
  `generalParallelTransport_commutator_typo_counterexample`.
* `pureGaugeConnection`, `pureGaugeConnectionApp`, `curvatureFormAppLiteral`,
  `nonabelianFrameConnectionApp_unitary_eq_pureGauge`,
  `nonabelianFrameConnectionApp_rowIndex_eq_transpose`, `nonabelianCurvature_pureGauge_eq_zero`,
  `pureGaugeConnectionApp_flat_identity`.
* `su2PureGaugeExample`, `su2PureGaugeExample_unitary_and_det`,
  `curvatureFormAppLiteral_su2PureGaugeExample_ne_zero`,
  `nonabelianCurvature_su2PureGaugeExample_app_ne_zero`,
  `nonabelianFrameConnectionApp_rowIndex_su2_ne_pureGauge`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`):
* , , ,
  , ,
  , .

## Formalization Notes

1. In , the curvature is derived by taking the
   $\delta x \to 0$ limit of finite two-step parallel transport around opposite half-loops
   (`ptTwoStep`, `ptTwoStepApp`, `parallelTransport_loop_limit`,
   `parallelTransportApp_loop_limit`), whereas imposing both neighborhood PDEs
   $\partial_i V = -i A_i V$ and $\partial_j V = -i A_j V$ simultaneously on a $C^2$ field forces
   $\Omega_{ij} V = 0$ by Clairaut symmetry (`parallelTransport_pde_obstruction`). In the same
   equation, the printed second commutator term writes $A_l^{(np)} A_p^{(pm)}$ instead of
   $A_l^{(np)} A_q^{(pm)}$ (`generalParallelTransport_commutator_typo_counterexample`).
2. In Appendix A,  writes identical spatial subscripts on the two
   partial derivatives, $\frac{1}{2}(\partial_{x_j} A_i - \partial_{x_j} A_i + i [A_i, A_j])$, and
   pairs $+i [A_i, A_j]$ with the $+i$ connection convention $A_j = i U^\dagger \partial_j U$ of
    (whereas  and
   use $A_j = -i U^\dagger \partial_j U$). On `su2PureGaugeExample`, both
   `curvatureFormAppLiteral` and `nonabelianCurvature` evaluated on
   $A_j = +i U^\dagger \partial_j U$ are nonzero
   (`curvatureFormAppLiteral_su2PureGaugeExample_ne_zero`,
   `nonabelianCurvature_su2PureGaugeExample_app_ne_zero`), whereas `nonabelianCurvature` vanishes
   identically for the $-i$ pure-gauge connection (`nonabelianCurvature_pureGauge_eq_zero`), and the
   $+i$ connection satisfies the $-i [A_i, A_j]$ flatness identity
   (`pureGaugeConnectionApp_flat_identity`).
3. In , the text introduces
   $|n\rangle = \sum_m U_{nm} |\bar{m}\rangle$ (row-index sum), which yields
   $i U^\star (\partial_j U)^T$ (`nonabelianFrameConnectionApp_rowIndex_eq_transpose`) and gives
   the opposite sign to $A_j = i U^\dagger \partial_j U$ on `su2PureGaugeExample`
   (`nonabelianFrameConnectionApp_rowIndex_su2_ne_pureGauge`), whereas the column-index sum
   $|n\rangle = \sum_m U_{mn} |\bar{m}\rangle$ yields $i U^\dagger \partial_j U$
   (`nonabelianFrameConnectionApp_unitary_eq_pureGauge`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix Electromagnetism Filter
open scoped ContDiff Matrix Topology

/-- Non-abelian frame Berry connection matrix $A_j^{(nm)}(x) = -i \langle n(x) \mid \partial_j
m(x) \rangle$ in the main-text $-i$ convention, reducing to `abelianBerryConnection` when
$N = 1$. -/
noncomputable def nonabelianFrameConnection {d N M : ℕ}
    (basis : Fin N → (Fin d → ℝ) → Fin M → ℂ) (j : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦ -Complex.I * hermitianInner (basis n x) (coordDeriv j (basis m) x)

/-- Unapplied expansion of `nonabelianFrameConnection`. -/
lemma nonabelianFrameConnection_def {d N M : ℕ}
    (basis : Fin N → (Fin d → ℝ) → Fin M → ℂ) (j : Fin d) :
    nonabelianFrameConnection basis j = fun x ↦
      Matrix.of fun n m ↦ -Complex.I * hermitianInner (basis n x) (coordDeriv j (basis m) x) := by
  rfl

/-- Matrix entry evaluation for `nonabelianFrameConnection`. -/
@[simp, grind =]
lemma nonabelianFrameConnection_apply {d N M : ℕ}
    (basis : Fin N → (Fin d → ℝ) → Fin M → ℂ) (j : Fin d) (x : Fin d → ℝ) (n m : Fin N) :
    nonabelianFrameConnection basis j x n m =
      -Complex.I * hermitianInner (basis n x) (coordDeriv j (basis m) x) := by rfl

/-- Non-abelian frame connection matrix $A_j^{(nm)}(x) = i \langle n(x) \mid \partial_j m(x)
\rangle$ in the $+i$ sign convention of Appendix A. -/
noncomputable def nonabelianFrameConnectionApp {d N M : ℕ}
    (basis : Fin N → (Fin d → ℝ) → Fin M → ℂ) (j : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦ Complex.I * hermitianInner (basis n x) (coordDeriv j (basis m) x)

/-- Unapplied expansion of `nonabelianFrameConnectionApp`. -/
lemma nonabelianFrameConnectionApp_def {d N M : ℕ}
    (basis : Fin N → (Fin d → ℝ) → Fin M → ℂ) (j : Fin d) :
    nonabelianFrameConnectionApp basis j = fun x ↦
      Matrix.of fun n m ↦ Complex.I * hermitianInner (basis n x) (coordDeriv j (basis m) x) := by
  rfl

/-- Matrix entry evaluation for `nonabelianFrameConnectionApp`. -/
@[simp, grind =]
lemma nonabelianFrameConnectionApp_apply {d N M : ℕ}
    (basis : Fin N → (Fin d → ℝ) → Fin M → ℂ) (j : Fin d) (x : Fin d → ℝ) (n m : Fin N) :
    nonabelianFrameConnectionApp basis j x n m =
      Complex.I * hermitianInner (basis n x) (coordDeriv j (basis m) x) := by rfl

/-- On $\mathbb{R}^2$ with a single state ($N = 1$), `nonabelianFrameConnection` coincides with
`abelianBerryConnection`. -/
theorem nonabelianFrameConnection_rank_one {M : ℕ} (ψ : Vec2R → Fin M → ℂ) (j : Fin 2)
    (x : Vec2R) :
    nonabelianFrameConnection (fun _ : Fin 1 ↦ ψ) j x 0 0 = abelianBerryConnection ψ j x := by
  simp [nonabelianFrameConnection_apply, abelianBerryConnection_apply]

/-- Rank-$N$ covariant derivative expansion of a complex vector field
$V(x) = \sum_{n} V_n(x) |n(x)\rangle$ in a differentiable orthonormal frame on $\mathbb{C}^N$. -/
theorem covariantDeriv_frame_expansion {d N : ℕ}
    {basis : Fin N → (Fin d → ℝ) → Fin N → ℂ} {V : (Fin d → ℝ) → Fin N → ℂ}
    {x : Fin d → ℝ} (j : Fin d)
    (hbasis : ∀ n, DifferentiableAt ℝ (basis n) x) (hV : DifferentiableAt ℝ V x)
    (horth : ∀ n m, hermitianInner (basis n x) (basis m x) = if n = m then 1 else 0) :
    coordDeriv j (fun y ↦ ∑ n : Fin N, V y n • basis n y) x =
      ∑ n : Fin N, (coordDeriv j (fun y ↦ V y n) x +
        ∑ m : Fin N, hermitianInner (basis n x) (coordDeriv j (basis m) x) * V x m) •
          basis n x := by
  ext k
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ n : Fin N, V y n • basis n y) x :=
    DifferentiableAt.fun_sum fun n _ ↦ differentiableAt_pi.mpr fun l ↦
      DifferentiableAt.fun_mul ((differentiableAt_pi.mp hV) n)
        ((differentiableAt_pi.mp (hbasis n)) l)
  rw [← coordDeriv_pi_apply j hsum_diff k]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [coordDeriv_finset_sum Finset.univ j fun m _ ↦
    DifferentiableAt.fun_mul ((differentiableAt_pi.mp hV) m)
      ((differentiableAt_pi.mp (hbasis m)) k)]
  have hexp : ∀ m : Fin N, coordDeriv j (fun y ↦ V y m * basis m y k) x =
      coordDeriv j (fun y ↦ V y m) x * basis m x k + V x m * coordDeriv j (basis m) x k :=
    fun m ↦ by
      rw [coordDeriv_mul_complex j ((differentiableAt_pi.mp hV) m)
          ((differentiableAt_pi.mp (hbasis m)) k), coordDeriv_pi_apply j (hbasis m) k]
  have hdec : ∀ m : Fin N, coordDeriv j (basis m) x k =
      ∑ n : Fin N, hermitianInner (basis n x) (coordDeriv j (basis m) x) * basis n x k :=
    fun m ↦ by
      simpa [Finset.sum_apply] using
        (congr_fun (orthonormal_basis_complete horth (coordDeriv j (basis m) x)) k).symm
  simp_rw [hexp, Finset.sum_add_distrib, hdec, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [add_mul, Finset.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Parallel transport characterization: the coordinate derivative of
$\sum_n V_n(x) |n(x)\rangle$ vanishes at $x$ if and only if
$\partial_j V_n(x) = i \sum_m A_j^{(nm)}(x) V_m(x)$ in terms of `nonabelianFrameConnectionApp`. -/
theorem parallelTransport_iff_frameConnection {d N : ℕ}
    {basis : Fin N → (Fin d → ℝ) → Fin N → ℂ} {V : (Fin d → ℝ) → Fin N → ℂ}
    {x : Fin d → ℝ} (j : Fin d)
    (hbasis : ∀ n, DifferentiableAt ℝ (basis n) x) (hV : DifferentiableAt ℝ V x)
    (horth : ∀ n m, hermitianInner (basis n x) (basis m x) = if n = m then 1 else 0) :
    coordDeriv j (fun y ↦ ∑ n : Fin N, V y n • basis n y) x = 0 ↔
      ∀ n : Fin N, coordDeriv j (fun y ↦ V y n) x =
        Complex.I * ∑ m : Fin N, nonabelianFrameConnectionApp basis j x n m * V x m := by
  have hI : ∀ n : Fin N,
      Complex.I * ∑ m : Fin N, nonabelianFrameConnectionApp basis j x n m * V x m =
        -∑ m : Fin N, hermitianInner (basis n x) (coordDeriv j (basis m) x) * V x m := by
    intro n; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [nonabelianFrameConnectionApp_apply]
    linear_combination hermitianInner (basis n x) (coordDeriv j (basis m) x) * V x m * Complex.I_sq
  rw [covariantDeriv_frame_expansion j hbasis hV horth]
  constructor
  · intro h0 n
    have hproj := congr_arg (hermitianInner (basis n x)) h0
    have hzero : hermitianInner (basis n x) 0 = 0 := by simp [hermitianInner_apply]
    rw [hzero, hermitianInner_sum_right] at hproj
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hproj
    rw [hI n]; exact eq_neg_of_add_eq_zero_left hproj
  · intro hpt
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [hpt n, hI n, neg_add_cancel, zero_smul]

/-- Compatibility obstruction for simultaneous parallel transport: if a $C^2$ component field
$V$ satisfies both $\partial_i V = -i A_i V$ and $\partial_j V = -i A_j V$ near $x$ in the
main-text $-i$ convention, then Clairaut symmetry (`coordDeriv_comm`) forces
$\Omega_{ij}(x) V(x) = 0$. -/
theorem parallelTransport_pde_obstruction {d N : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {V : (Fin d → ℝ) → Fin N → ℂ} {x : Fin d → ℝ} (i j : Fin d)
    (hA : ∀ l a b, DifferentiableAt ℝ (fun y ↦ A l y a b) x) (hV : ContDiffAt ℝ 2 V x)
    (hpt_i : coordDeriv i V =ᶠ[𝓝 x] fun y ↦ -Complex.I • (A i y *ᵥ V y))
    (hpt_j : coordDeriv j V =ᶠ[𝓝 x] fun y ↦ -Complex.I • (A j y *ᵥ V y)) :
    nonabelianCurvature A i j x *ᵥ V x = 0 := by
  have hV1 : DifferentiableAt ℝ V x := hV.differentiableAt two_ne_zero
  have hmv : ∀ p q : Fin d, coordDeriv p (fun y ↦ -Complex.I • (A q y *ᵥ V y)) x =
      -Complex.I • (matCoordDeriv p (A q) x *ᵥ V x + A q x *ᵥ coordDeriv p V x) := by
    intro p q
    have hvd : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ -Complex.I • (A q y *ᵥ V y)) x := by
      refine differentiableAt_pi.mpr fun r ↦ ?_
      change DifferentiableAt ℝ (fun y ↦ -Complex.I * ∑ m : Fin N, A q y r m * V y m) x
      exact (DifferentiableAt.fun_sum fun m _ ↦
        DifferentiableAt.fun_mul (hA q r m) ((differentiableAt_pi.mp hV1) m)).const_mul _
    ext n; rw [← coordDeriv_pi_apply p hvd n]
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      matCoordDeriv_apply]
    rw [coordDeriv_const_mul p (-Complex.I) (DifferentiableAt.fun_sum fun m _ ↦
        DifferentiableAt.fun_mul (hA q n m) ((differentiableAt_pi.mp hV1) m)),
      coordDeriv_finset_sum Finset.univ p fun m _ ↦
        DifferentiableAt.fun_mul (hA q n m) ((differentiableAt_pi.mp hV1) m),
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coordDeriv_mul_complex p (hA q n m) ((differentiableAt_pi.mp hV1) m),
      coordDeriv_pi_apply p hV1]
  have hcomm : coordDeriv i (coordDeriv j V) x - coordDeriv j (coordDeriv i V) x = 0 := by
    rw [coordDeriv_comm i j hV, sub_self]
  have hcurv : (-2 * Complex.I : ℂ) • (nonabelianCurvature A i j x *ᵥ V x) = 0 := by
    rw [← hcomm, coordDeriv_congr_nhds i hpt_j, coordDeriv_congr_nhds j hpt_i,
      hmv i j, hmv j i, hpt_i.self_of_nhds, hpt_j.self_of_nhds, nonabelianCurvature_apply]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.sub_mulVec, smul_add, smul_sub, smul_smul]
    ext n; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hne : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (smul_eq_zero.mp hcurv).resolve_left hne

/-- One-step discrete parallel transport $V \mapsto V - i s A_i(x) V$ in the main-text $-i$
convention. -/
def ptStep {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) : Fin N → ℂ :=
  V - (s : ℂ) • (Complex.I • (A i x *ᵥ V))

lemma ptStep_def {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptStep A i x s V = V - (s : ℂ) • (Complex.I • (A i x *ᵥ V)) := by rfl

@[simp, grind =]
lemma ptStep_apply {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptStep A i x s V = V - (s : ℂ) • (Complex.I • (A i x *ᵥ V)) := by rfl

/-- One-step discrete parallel transport $V \mapsto V + i s A_i(x) V$ in Appendix A's $+i$
convention. -/
def ptStepApp {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) : Fin N → ℂ :=
  V + (s : ℂ) • (Complex.I • (A i x *ᵥ V))

lemma ptStepApp_def {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptStepApp A i x s V = V + (s : ℂ) • (Complex.I • (A i x *ᵥ V)) := by rfl

@[simp, grind =]
lemma ptStepApp_apply {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptStepApp A i x s V = V + (s : ℂ) • (Complex.I • (A i x *ᵥ V)) := by rfl

/-- Two-step half-loop parallel transport along $x \to x + s e_i \to x + s e_i + s e_j$ in the
main-text $-i$ convention. -/
def ptTwoStep {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) : Fin N → ℂ :=
  ptStep A j (x + s • stdBasis i) s (ptStep A i x s V)

lemma ptTwoStep_def {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptTwoStep A i j x s V = ptStep A j (x + s • stdBasis i) s (ptStep A i x s V) := by rfl

@[simp, grind =]
lemma ptTwoStep_apply {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptTwoStep A i j x s V = ptStep A j (x + s • stdBasis i) s (ptStep A i x s V) := by rfl

/-- Two-step half-loop parallel transport along $x \to x + s e_i \to x + s e_i + s e_j$ in
Appendix A's $+i$ convention. -/
def ptTwoStepApp {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) : Fin N → ℂ :=
  ptStepApp A j (x + s • stdBasis i) s (ptStepApp A i x s V)

lemma ptTwoStepApp_def {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptTwoStepApp A i j x s V = ptStepApp A j (x + s • stdBasis i) s (ptStepApp A i x s V) := by
  rfl

@[simp, grind =]
lemma ptTwoStepApp_apply {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptTwoStepApp A i j x s V = ptStepApp A j (x + s • stdBasis i) s (ptStepApp A i x s V) := by
  rfl

/-- Exact algebraic expansion of two-step half-loop transport `ptTwoStep`. -/
theorem ptTwoStep_eq {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptTwoStep A i j x s V =
      V - (s : ℂ) • (Complex.I • (A i x *ᵥ V)) -
        (s : ℂ) • (Complex.I • (A j (x + s • stdBasis i) *ᵥ V)) -
        ((s : ℂ) ^ 2) • ((A j (x + s • stdBasis i) * A i x) *ᵥ V) := by
  ext n
  simp only [ptTwoStep_apply, ptStep_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec]
  ring_nf; rw [Complex.I_sq]; ring

/-- Exact algebraic expansion of two-step half-loop transport `ptTwoStepApp`. -/
theorem ptTwoStepApp_eq {d N : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin d) (x : Fin d → ℝ) (s : ℝ) (V : Fin N → ℂ) :
    ptTwoStepApp A i j x s V =
      V + (s : ℂ) • (Complex.I • (A i x *ᵥ V)) +
        (s : ℂ) • (Complex.I • (A j (x + s • stdBasis i) *ᵥ V)) -
        ((s : ℂ) ^ 2) • ((A j (x + s • stdBasis i) * A i x) *ᵥ V) := by
  ext n
  simp only [ptTwoStepApp_apply, ptStepApp_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec]
  ring_nf; rw [Complex.I_sq]; ring

private lemma tendsto_finset_sum_c {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {b : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_entry_along_stdBasis {d N : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hA : ∀ l a b, DifferentiableAt ℝ (fun y ↦ A l y a b) x) (l k : Fin d) (a b : Fin N) :
    Tendsto (fun s : ℝ ↦ A l (x + s • stdBasis k) a b) (𝓝[≠] (0 : ℝ)) (𝓝 (A l x a b)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • stdBasis k) (stdBasis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis k)).const_add x
  have hf' : HasFDerivAt (fun y ↦ A l y a b) (fderiv ℝ (fun y ↦ A l y a b) x)
      (x + (0 : ℝ) • stdBasis k) := by
    simpa using (hA l a b).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ A l (x + s • stdBasis k) a b)
      (matCoordDeriv k (A l) x a b) 0 := by
    change HasDerivAt ((fun y ↦ A l y a b) ∘ fun s : ℝ ↦ x + s • stdBasis k)
      (matCoordDeriv k (A l) x a b) 0
    simpa [matCoordDeriv_apply, coordDeriv_apply] using hf'.comp_hasDerivAt 0 hline
  exact (hd.differentiableAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)

private lemma tendsto_slope_entry_along_stdBasis {d N : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hA : ∀ l a b, DifferentiableAt ℝ (fun y ↦ A l y a b) x) (l k : Fin d) (a b : Fin N) :
    Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ * (A l (x + s • stdBasis k) a b - A l x a b))
      (𝓝[≠] (0 : ℝ)) (𝓝 (matCoordDeriv k (A l) x a b)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • stdBasis k) (stdBasis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis k)).const_add x
  have hf' : HasFDerivAt (fun y ↦ A l y a b) (fderiv ℝ (fun y ↦ A l y a b) x)
      (x + (0 : ℝ) • stdBasis k) := by
    simpa using (hA l a b).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ A l (x + s • stdBasis k) a b)
      (matCoordDeriv k (A l) x a b) 0 := by
    change HasDerivAt ((fun y ↦ A l y a b) ∘ fun s : ℝ ↦ x + s • stdBasis k)
      (matCoordDeriv k (A l) x a b) 0
    simpa [matCoordDeriv_apply, coordDeriv_apply] using hf'.comp_hasDerivAt 0 hline
  exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s ↦ by
    simp [slope, vsub_eq_sub, Complex.real_smul]

/-- Curvature limit of opposite two-step half-loop parallel transports in the main-text $-i$
convention: as $s \to 0$ ($s \neq 0$),
$s^{-2}(\mathrm{ptTwoStep}_{ij}(s) V - \mathrm{ptTwoStep}_{ji}(s) V) \to
-2 i \Omega_{ij}(x) V$. -/
theorem parallelTransport_loop_limit {d N : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (i j : Fin d) (V : Fin N → ℂ)
    (hA : ∀ l a b, DifferentiableAt ℝ (fun y ↦ A l y a b) x) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) ^ 2)⁻¹ • (ptTwoStep A i j x s V - ptTwoStep A j i x s V))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-2 * Complex.I : ℂ) • (nonabelianCurvature A i j x *ᵥ V))) := by
  refine tendsto_pi_nhds.mpr fun n ↦ ?_
  have hterm : Tendsto (fun s : ℝ ↦
      -Complex.I * ∑ m : Fin N,
        ((s : ℂ)⁻¹ * (A j (x + s • stdBasis i) n m - A j x n m)) * V m +
      Complex.I * ∑ m : Fin N,
        ((s : ℂ)⁻¹ * (A i (x + s • stdBasis j) n m - A i x n m)) * V m -
      ∑ m : Fin N, (∑ p : Fin N, A j (x + s • stdBasis i) n p * A i x p m) * V m +
      ∑ m : Fin N, (∑ p : Fin N, A i (x + s • stdBasis j) n p * A j x p m) * V m)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (-Complex.I * ∑ m : Fin N, matCoordDeriv i (A j) x n m * V m +
        Complex.I * ∑ m : Fin N, matCoordDeriv j (A i) x n m * V m -
        ∑ m : Fin N, (∑ p : Fin N, A j x n p * A i x p m) * V m +
        ∑ m : Fin N, (∑ p : Fin N, A i x n p * A j x p m) * V m)) := by
    refine (((((tendsto_finset_sum_c Finset.univ fun m _ ↦
      (tendsto_slope_entry_along_stdBasis hA j i n m).mul_const (V m)).const_mul (-Complex.I)).add
      ((tendsto_finset_sum_c Finset.univ fun m _ ↦
        (tendsto_slope_entry_along_stdBasis hA i j n m).mul_const (V m)).const_mul Complex.I)).sub
      (tendsto_finset_sum_c Finset.univ fun m _ ↦
        (tendsto_finset_sum_c Finset.univ fun p _ ↦
          (tendsto_entry_along_stdBasis hA j i n p).mul_const (A i x p m)).mul_const (V m))).add
      (tendsto_finset_sum_c Finset.univ fun m _ ↦
        (tendsto_finset_sum_c Finset.univ fun p _ ↦
          (tendsto_entry_along_stdBasis hA i j n p).mul_const (A j x p m)).mul_const (V m)))
  have hlim_eq :
      (-Complex.I * ∑ m : Fin N, matCoordDeriv i (A j) x n m * V m +
        Complex.I * ∑ m : Fin N, matCoordDeriv j (A i) x n m * V m -
        ∑ m : Fin N, (∑ p : Fin N, A j x n p * A i x p m) * V m +
        ∑ m : Fin N, (∑ p : Fin N, A i x n p * A j x p m) * V m) =
      ((-2 * Complex.I : ℂ) • (nonabelianCurvature A i j x *ᵥ V)) n := by
    simp only [nonabelianCurvature_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Matrix.mul_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring_nf; rw [Complex.I_sq]; ring
  rw [hlim_eq] at hterm
  refine hterm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ptTwoStep_eq, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]
  have hcancel : ∀ a b c d e f : ℂ,
      ((V n - a - b - c) - (V n - d - e - f)) = (d - b) + (e - a) + (f - c) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hcancel]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp [hsC]; ring

/-- Curvature limit of opposite two-step half-loop parallel transports in Appendix A's $+i$
convention: as $s \to 0$ ($s \neq 0$),
$s^{-2}(\mathrm{ptTwoStepApp}_{ij}(s) V - \mathrm{ptTwoStepApp}_{ji}(s) V) \to
i (\partial_i A_j - \partial_j A_i - i [A_i, A_j]) V$. -/
theorem parallelTransportApp_loop_limit {d N : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (i j : Fin d) (V : Fin N → ℂ)
    (hA : ∀ l a b, DifferentiableAt ℝ (fun y ↦ A l y a b) x) :
    Tendsto
      (fun s : ℝ ↦ ((s : ℂ) ^ 2)⁻¹ • (ptTwoStepApp A i j x s V - ptTwoStepApp A j i x s V))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.I • ((matCoordDeriv i (A j) x - matCoordDeriv j (A i) x -
        Complex.I • (A i x * A j x - A j x * A i x)) *ᵥ V))) := by
  refine tendsto_pi_nhds.mpr fun n ↦ ?_
  have hterm : Tendsto (fun s : ℝ ↦
      Complex.I * ∑ m : Fin N,
        ((s : ℂ)⁻¹ * (A j (x + s • stdBasis i) n m - A j x n m)) * V m -
      Complex.I * ∑ m : Fin N,
        ((s : ℂ)⁻¹ * (A i (x + s • stdBasis j) n m - A i x n m)) * V m -
      ∑ m : Fin N, (∑ p : Fin N, A j (x + s • stdBasis i) n p * A i x p m) * V m +
      ∑ m : Fin N, (∑ p : Fin N, A i (x + s • stdBasis j) n p * A j x p m) * V m)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.I * ∑ m : Fin N, matCoordDeriv i (A j) x n m * V m -
        Complex.I * ∑ m : Fin N, matCoordDeriv j (A i) x n m * V m -
        ∑ m : Fin N, (∑ p : Fin N, A j x n p * A i x p m) * V m +
        ∑ m : Fin N, (∑ p : Fin N, A i x n p * A j x p m) * V m)) := by
    refine (((((tendsto_finset_sum_c Finset.univ fun m _ ↦
      (tendsto_slope_entry_along_stdBasis hA j i n m).mul_const (V m)).const_mul Complex.I).sub
      ((tendsto_finset_sum_c Finset.univ fun m _ ↦
        (tendsto_slope_entry_along_stdBasis hA i j n m).mul_const (V m)).const_mul Complex.I)).sub
      (tendsto_finset_sum_c Finset.univ fun m _ ↦
        (tendsto_finset_sum_c Finset.univ fun p _ ↦
          (tendsto_entry_along_stdBasis hA j i n p).mul_const (A i x p m)).mul_const (V m))).add
      (tendsto_finset_sum_c Finset.univ fun m _ ↦
        (tendsto_finset_sum_c Finset.univ fun p _ ↦
          (tendsto_entry_along_stdBasis hA i j n p).mul_const (A j x p m)).mul_const (V m)))
  have hlim_eq :
      (Complex.I * ∑ m : Fin N, matCoordDeriv i (A j) x n m * V m -
        Complex.I * ∑ m : Fin N, matCoordDeriv j (A i) x n m * V m -
        ∑ m : Fin N, (∑ p : Fin N, A j x n p * A i x p m) * V m +
        ∑ m : Fin N, (∑ p : Fin N, A i x n p * A j x p m) * V m) =
      (Complex.I • ((matCoordDeriv i (A j) x - matCoordDeriv j (A i) x -
        Complex.I • (A i x * A j x - A j x * A i x)) *ᵥ V)) n := by
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, ← Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring_nf; rw [Complex.I_sq]; ring
  rw [hlim_eq] at hterm
  refine hterm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, ptTwoStepApp_eq,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hcancel : ∀ a b c d e f : ℂ,
      ((V n + a + b - c) - (V n + d + e - f)) = (b - d) + (a - e) + (f - c) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hcancel]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp [hsC]; ring

/-- Constant $\mathrm{SU}(2)$ Pauli connection on $\mathbb{R}^2$ with $A_0 \equiv \sigma_1$ and
$A_1 \equiv \sigma_2$. -/
def pauliConnectionWitness : Fin 2 → Vec2R → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j _ ↦ if j = 0 then TauCeti.pauli ![1, 0, 0] else TauCeti.pauli ![0, 1, 0]

lemma pauliConnectionWitness_def :
    pauliConnectionWitness = fun j _ ↦
      if j = 0 then TauCeti.pauli ![1, 0, 0] else TauCeti.pauli ![0, 1, 0] := by rfl

@[simp, grind =]
lemma pauliConnectionWitness_apply (j : Fin 2) (x : Vec2R) :
    pauliConnectionWitness j x =
      if j = 0 then TauCeti.pauli ![1, 0, 0] else TauCeti.pauli ![0, 1, 0] := by rfl

/-- Non-vacuity witness for `parallelTransport_loop_limit`: `pauliConnectionWitness` satisfies
all hypotheses at $x = 0$ and has nonvanishing curvature action on $(1, 0)$. -/
theorem parallelTransport_loop_limit_nonvacuous :
    (∀ l a b, DifferentiableAt ℝ (fun y ↦ pauliConnectionWitness l y a b) 0) ∧
      Tendsto
        (fun s : ℝ ↦ ((s : ℂ) ^ 2)⁻¹ •
          (ptTwoStep pauliConnectionWitness 0 1 0 s ![1, 0] -
            ptTwoStep pauliConnectionWitness 1 0 0 s ![1, 0]))
        (𝓝[≠] (0 : ℝ))
        (𝓝 ((-2 * Complex.I : ℂ) •
          (nonabelianCurvature pauliConnectionWitness 0 1 0 *ᵥ ![1, 0]))) ∧
      nonabelianCurvature pauliConnectionWitness 0 1 0 *ᵥ ![1, 0] ≠ 0 := by
  have hA : ∀ l a b, DifferentiableAt ℝ (fun y ↦ pauliConnectionWitness l y a b) 0 :=
    fun _ _ _ ↦ differentiableAt_const _
  refine ⟨hA, parallelTransport_loop_limit 0 1 ![1, 0] hA, ?_⟩
  intro hzero
  have h0 := congr_fun hzero 0
  have hd0 : matCoordDeriv 0 (pauliConnectionWitness 1) 0 = 0 := by
    simp [pauliConnectionWitness_def, matCoordDeriv_const]
  have hd1 : matCoordDeriv 1 (pauliConnectionWitness 0) 0 = 0 := by
    simp [pauliConnectionWitness_def, matCoordDeriv_const]
  simp only [nonabelianCurvature_apply, hd0, hd1, sub_self, zero_add,
    pauliConnectionWitness_apply, Fin.isValue, ↓reduceIte, one_ne_zero, TauCeti.pauli_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Pi.zero_apply] at h0
  norm_num [Complex.ext_iff] at h0

/-- Counterexample to the commutator index typo in literal
(line 1288), where the second term writes $A_l^{(np)} A_p^{(pm)}$ instead of
$A_l^{(np)} A_q^{(pm)}$: on `pauliConnectionWitness` ($q = 0, l = 1$), the printed sum differs
from $(A_1 A_0)_{00}$. -/
theorem generalParallelTransport_commutator_typo_counterexample :
    (∑ p : Fin 2, pauliConnectionWitness 1 0 0 p * pauliConnectionWitness p 0 p 0) ≠
      (pauliConnectionWitness 1 0 * pauliConnectionWitness 0 0) 0 0 := by
  simp only [pauliConnectionWitness_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    one_ne_zero, Matrix.mul_apply, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num [Complex.ext_iff]

/-- Pure-gauge non-abelian connection $A_j(x) = -i U(x)^\dagger \partial_j U(x)$ in the main-text
$-i$ convention. -/
noncomputable def pureGaugeConnection {d N : ℕ}
    (U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (j : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  -Complex.I • ((U x)ᴴ * matCoordDeriv j U x)

/-- Unapplied expansion of `pureGaugeConnection`. -/
lemma pureGaugeConnection_def {d N : ℕ} (U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (j : Fin d) :
    pureGaugeConnection U j = fun x ↦ -Complex.I • ((U x)ᴴ * matCoordDeriv j U x) := by rfl

/-- Evaluation of `pureGaugeConnection`. -/
@[simp, grind =]
lemma pureGaugeConnection_apply {d N : ℕ} (U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (j : Fin d) (x : Fin d → ℝ) :
    pureGaugeConnection U j x = -Complex.I • ((U x)ᴴ * matCoordDeriv j U x) := by rfl

/-- Pure-gauge non-abelian connection $A_j(x) = i U(x)^\dagger \partial_j U(x)$ in the $+i$
sign convention of Appendix A. -/
noncomputable def pureGaugeConnectionApp {d N : ℕ}
    (U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (j : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • ((U x)ᴴ * matCoordDeriv j U x)

/-- Unapplied expansion of `pureGaugeConnectionApp`. -/
lemma pureGaugeConnectionApp_def {d N : ℕ} (U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (j : Fin d) :
    pureGaugeConnectionApp U j = fun x ↦ Complex.I • ((U x)ᴴ * matCoordDeriv j U x) := by rfl

/-- Evaluation of `pureGaugeConnectionApp`. -/
@[simp, grind =]
lemma pureGaugeConnectionApp_apply {d N : ℕ} (U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (j : Fin d) (x : Fin d → ℝ) :
    pureGaugeConnectionApp U j x = Complex.I • ((U x)ᴴ * matCoordDeriv j U x) := by rfl

/-- Literal curvature expression from Appendix A, carrying identical derivative subscripts
$\frac{1}{2}(\partial_j A_i - \partial_j A_i + i [A_i, A_j])$. -/
noncomputable def curvatureFormAppLiteral {d N : ℕ}
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (i j : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (2 : ℂ)⁻¹ • (matCoordDeriv j (A i) x - matCoordDeriv j (A i) x +
    Complex.I • (A i x * A j x - A j x * A i x))

/-- Evaluation of `curvatureFormAppLiteral`. -/
@[simp, grind =]
lemma curvatureFormAppLiteral_apply {d N : ℕ}
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (i j : Fin d) (x : Fin d → ℝ) :
    curvatureFormAppLiteral A i j x =
      (2 : ℂ)⁻¹ • (matCoordDeriv j (A i) x - matCoordDeriv j (A i) x +
        Complex.I • (A i x * A j x - A j x * A i x)) := by rfl

/-- Rotating a constant orthonormal reference basis $|\bar{m}\rangle$ by a differentiable matrix
family $|n(x)\rangle = \sum_m U_{mn}(x) |\bar{m}\rangle$ yields `pureGaugeConnectionApp` under the
$+i$ convention. -/
theorem nonabelianFrameConnectionApp_unitary_eq_pureGauge {d N M : ℕ}
    {e : Fin N → Fin M → ℂ} {U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (j : Fin d)
    (hU : ∀ m n, DifferentiableAt ℝ (fun y ↦ U y m n) x)
    (he : ∀ m p, hermitianInner (e m) (e p) = if m = p then 1 else 0) :
    nonabelianFrameConnectionApp (fun n y ↦ ∑ m : Fin N, U y m n • e m) j x =
      pureGaugeConnectionApp U j x := by
  ext n p
  simp only [nonabelianFrameConnectionApp_apply, pureGaugeConnectionApp_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, matCoordDeriv_apply, smul_eq_mul, star_def]
  have hp_d : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ ∑ m : Fin N, U y m p • e m) x := by
    refine differentiableAt_pi.mpr fun k ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.mul_const (hU m p) (e m k)
  have hd : coordDeriv j (fun y : Fin d → ℝ ↦ ∑ m : Fin N, U y m p • e m) x =
      ∑ m : Fin N, coordDeriv j (fun y ↦ U y m p) x • e m := by
    ext k; rw [← coordDeriv_pi_apply j hp_d k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [coordDeriv_finset_sum Finset.univ j fun m _ ↦ DifferentiableAt.mul_const (hU m p) (e m k)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (fun y ↦ U y m p * e m k) = fun y ↦ e m k * U y m p by ext y; ring,
      coordDeriv_const_mul j (e m k) (hU m p)]; ring
  rw [hd, hermitianInner_sum_left]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hermitianInner_sum_right]; simp_rw [he]; simp

/-- Rotating a constant orthonormal reference basis $|\bar{m}\rangle$ by the row-index sum
$|n(x)\rangle = \sum_m U_{nm}(x) |\bar{m}\rangle$ (literal , line
1296) yields $i U^\star (\partial_j U)^T$ rather than $i U^\dagger \partial_j U$. -/
theorem nonabelianFrameConnectionApp_rowIndex_eq_transpose {d N M : ℕ}
    {e : Fin N → Fin M → ℂ} {U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (j : Fin d)
    (hU : ∀ n m, DifferentiableAt ℝ (fun y ↦ U y n m) x)
    (he : ∀ m p, hermitianInner (e m) (e p) = if m = p then 1 else 0) :
    nonabelianFrameConnectionApp (fun n y ↦ ∑ m : Fin N, U y n m • e m) j x =
      Complex.I • ((U x).map (starRingEnd ℂ) * (matCoordDeriv j U x)ᵀ) := by
  ext n p
  simp only [nonabelianFrameConnectionApp_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.map_apply, Matrix.transpose_apply, matCoordDeriv_apply, smul_eq_mul]
  have hp_d : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ ∑ m : Fin N, U y p m • e m) x := by
    refine differentiableAt_pi.mpr fun k ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.mul_const (hU p m) (e m k)
  have hd : coordDeriv j (fun y : Fin d → ℝ ↦ ∑ m : Fin N, U y p m • e m) x =
      ∑ m : Fin N, coordDeriv j (fun y ↦ U y p m) x • e m := by
    ext k; rw [← coordDeriv_pi_apply j hp_d k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [coordDeriv_finset_sum Finset.univ j fun m _ ↦ DifferentiableAt.mul_const (hU p m) (e m k)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (fun y ↦ U y p m * e m k) = fun y ↦ e m k * U y p m by ext y; ring,
      coordDeriv_const_mul j (e m k) (hU p m)]; ring
  rw [hd, hermitianInner_sum_left]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hermitianInner_sum_right]; simp_rw [he]; simp

/-- Pure-gauge flatness in the main-text $-i$ convention: for any entrywise $C^2$ family $U$ that
is unitary near $x$, `nonabelianCurvature (pureGaugeConnection U) i j x = 0`. -/
theorem nonabelianCurvature_pureGauge_eq_zero {d N : ℕ}
    {U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ} (i j : Fin d)
    (hU : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ U y a b) x)
    (hunit : (fun y ↦ (U y)ᴴ * U y) =ᶠ[𝓝 x] fun _ ↦ 1) :
    nonabelianCurvature (pureGaugeConnection U) i j x = 0 := by
  have hU1 : ∀ a b, DifferentiableAt ℝ (fun y ↦ U y a b) x :=
    fun a b ↦ (hU a b).differentiableAt (by norm_num)
  have hU1H : ∀ a b, DifferentiableAt ℝ (fun y ↦ (U y)ᴴ a b) x := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply, star_def] using DifferentiableAt.star (hU1 b a)
  have hUUx : U x * (U x)ᴴ = 1 := mul_eq_one_comm.mp hunit.self_of_nhds
  have hd_H : ∀ l : Fin d, (matCoordDeriv l U x)ᴴ = -(U x)ᴴ * matCoordDeriv l U x * (U x)ᴴ := by
    intro l
    have hd : matCoordDeriv l (fun y ↦ (U y)ᴴ * U y) x = 0 := by
      rw [matCoordDeriv_congr_nhds l hunit, matCoordDeriv_const]
    rw [matCoordDeriv_mul l hU1H hU1, matCoordDeriv_conjTranspose] at hd
    have h1 : (matCoordDeriv l U x)ᴴ * U x = -(U x)ᴴ * matCoordDeriv l U x := by
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hd
    rw [← mul_one (matCoordDeriv l U x)ᴴ, ← hUUx, ← Matrix.mul_assoc, h1]
  have hpd : ∀ l : Fin d, ∀ a b,
      DifferentiableAt ℝ (fun y ↦ ((U y)ᴴ * matCoordDeriv l U y) a b) x := fun l a b ↦ by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_mul (hU1H a k) (differentiableAt_matCoordDeriv_entry l hU k b)
  have hd_A : ∀ p q : Fin d, matCoordDeriv p (pureGaugeConnection U q) x =
      -Complex.I • (-(((U x)ᴴ * matCoordDeriv p U x) * ((U x)ᴴ * matCoordDeriv q U x)) +
        (U x)ᴴ * matCoordDeriv p (matCoordDeriv q U) x) := fun p q ↦ by
    rw [pureGaugeConnection_def, matCoordDeriv_smul p (-Complex.I) (hpd q),
      matCoordDeriv_mul p hU1H (differentiableAt_matCoordDeriv_entry q hU),
      matCoordDeriv_conjTranspose, hd_H p]; simp [Matrix.mul_assoc]
  rw [nonabelianCurvature_apply, hd_A i j, hd_A j i, matCoordDeriv_comm j i hU,
    pureGaugeConnection_apply, pureGaugeConnection_apply]
  have hI : -Complex.I * -Complex.I = (-1 : ℂ) := by linear_combination Complex.I_sq
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, neg_one_smul]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.zero_apply, smul_eq_mul]; ring

/-- Repaired flatness identity for Appendix A's $+i$ pure-gauge connection
$A_j = i U^\dagger \partial_j U$: the flat-connection relation carries $-i [A_i, A_j]$ rather than
$+i [A_i, A_j]$. -/
theorem pureGaugeConnectionApp_flat_identity {d N : ℕ}
    {U : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ} (i j : Fin d)
    (hU : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ U y a b) x)
    (hunit : (fun y ↦ (U y)ᴴ * U y) =ᶠ[𝓝 x] fun _ ↦ 1) :
    matCoordDeriv i (pureGaugeConnectionApp U j) x -
        matCoordDeriv j (pureGaugeConnectionApp U i) x -
        Complex.I • (pureGaugeConnectionApp U i x * pureGaugeConnectionApp U j x -
          pureGaugeConnectionApp U j x * pureGaugeConnectionApp U i x) = 0 := by
  have hflat := nonabelianCurvature_pureGauge_eq_zero i j hU hunit
  have hneg : ∀ l : Fin d,
      pureGaugeConnectionApp U l = fun y ↦ (-1 : ℂ) • pureGaugeConnection U l y :=
    fun l ↦ by ext y a b; simp [pureGaugeConnectionApp_apply, pureGaugeConnection_apply]
  have hdl : ∀ l : Fin d, ∀ a b, DifferentiableAt ℝ (fun y ↦ pureGaugeConnection U l y a b) x :=
    fun l a b ↦ by
      simp only [pureGaugeConnection_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, star_def]
      exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ ↦
        DifferentiableAt.fun_mul (DifferentiableAt.star ((hU k a).differentiableAt (by norm_num)))
          (differentiableAt_matCoordDeriv_entry l hU k b)) (-Complex.I)
  rw [hneg j, matCoordDeriv_smul i (-1) (hdl j), hneg i, matCoordDeriv_smul j (-1) (hdl i)]
  rw [nonabelianCurvature_apply] at hflat
  ext a b
  have hab := congr_fun (congr_fun hflat a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_mul] at hab ⊢
  linear_combination -2 * hab

/-- Smooth $\mathrm{SU}(2)$ family on $\mathbb{R}^2$ demonstrating the sign and subscript
discrepancy in Appendix A's curvature formula. -/
noncomputable def su2PureGaugeExample (x : Vec2R) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(Real.cos (x 0) : ℂ), Complex.I * (Real.sin (x 0) : ℂ)],
      ![Complex.I * (Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)]] *
    Matrix.of ![![(Real.cos (x 1) : ℂ), -(Real.sin (x 1) : ℂ)],
      ![(Real.sin (x 1) : ℂ), (Real.cos (x 1) : ℂ)]]

/-- Unapplied expansion of `su2PureGaugeExample`. -/
lemma su2PureGaugeExample_def :
    su2PureGaugeExample = fun x : Vec2R ↦
      Matrix.of ![![(Real.cos (x 0) : ℂ), Complex.I * (Real.sin (x 0) : ℂ)],
          ![Complex.I * (Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)]] *
        Matrix.of ![![(Real.cos (x 1) : ℂ), -(Real.sin (x 1) : ℂ)],
          ![(Real.sin (x 1) : ℂ), (Real.cos (x 1) : ℂ)]] := by rfl

private lemma su2_factor_smooth :
    (∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec2R ↦ (Real.cos (y k) : ℂ))) ∧
    (∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec2R ↦ (Real.sin (y k) : ℂ))) := by
  have hp : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec2R ↦ y k) :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).contDiff
  exact ⟨fun k ↦ Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hp k)),
    fun k ↦ Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (hp k))⟩

/-- The family `su2PureGaugeExample` is smooth ($C^\infty$ entrywise) and takes values in
$\mathrm{SU}(2)$ at every point $x \in \mathbb{R}^2$. -/
theorem su2PureGaugeExample_unitary_and_det (x : Vec2R) :
    (∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ su2PureGaugeExample y a b)) ∧
      (su2PureGaugeExample x)ᴴ * su2PureGaugeExample x = 1 ∧
      su2PureGaugeExample x * (su2PureGaugeExample x)ᴴ = 1 ∧
      (su2PureGaugeExample x).det = 1 := by
  obtain ⟨hcS, hsS⟩ := su2_factor_smooth
  have hsmooth : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ su2PureGaugeExample y a b) := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp only [su2PureGaugeExample_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    · exact ((hcS 0).mul (hcS 1)).add ((contDiff_const.mul (hsS 0)).mul (hsS 1))
    · exact ((hcS 0).mul (hsS 1).neg).add ((contDiff_const.mul (hsS 0)).mul (hcS 1))
    · exact ((contDiff_const.mul (hsS 0)).mul (hcS 1)).add ((hcS 0).mul (hsS 1))
    · exact ((contDiff_const.mul (hsS 0)).mul (hsS 1).neg).add ((hcS 0).mul (hcS 1))
  have hc0 : (Real.cos (x 0) : ℂ) ^ 2 + (Real.sin (x 0) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (x 0)
  have hc1 : (Real.cos (x 1) : ℂ) ^ 2 + (Real.sin (x 1) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (x 1)
  have hU1 : (Matrix.of ![![(Real.cos (x 0) : ℂ), Complex.I * (Real.sin (x 0) : ℂ)],
      ![Complex.I * (Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)]])ᴴ *
      Matrix.of ![![(Real.cos (x 0) : ℂ), Complex.I * (Real.sin (x 0) : ℂ)],
        ![Complex.I * (Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)]] = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Matrix.one_apply,
        star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, ↓reduceIte, zero_ne_one,
        one_ne_zero]
    · linear_combination hc0 - (Real.sin (x 0) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hc0 - (Real.sin (x 0) : ℂ) ^ 2 * Complex.I_sq
  have hU2 : (Matrix.of ![![(Real.cos (x 1) : ℂ), -(Real.sin (x 1) : ℂ)],
      ![(Real.sin (x 1) : ℂ), (Real.cos (x 1) : ℂ)]])ᴴ *
      Matrix.of ![![(Real.cos (x 1) : ℂ), -(Real.sin (x 1) : ℂ)],
        ![(Real.sin (x 1) : ℂ), (Real.cos (x 1) : ℂ)]] = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Matrix.one_apply,
        star_def, map_neg, Complex.conj_ofReal, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination hc1
    · ring
    · ring
    · linear_combination hc1
  have hU : (su2PureGaugeExample x)ᴴ * su2PureGaugeExample x = 1 := by
    rw [su2PureGaugeExample_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (Matrix.of _), hU1, one_mul, hU2]
  have hdet : (su2PureGaugeExample x).det = 1 := by
    rw [su2PureGaugeExample_def, Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (Real.cos (x 0) : ℂ) * (Real.cos (x 0) : ℂ) -
        Complex.I * (Real.sin (x 0) : ℂ) * (Complex.I * (Real.sin (x 0) : ℂ)) = 1 := by
      linear_combination hc0 - (Real.sin (x 0) : ℂ) ^ 2 * Complex.I_sq
    have h2 : (Real.cos (x 1) : ℂ) * (Real.cos (x 1) : ℂ) -
        -(Real.sin (x 1) : ℂ) * (Real.sin (x 1) : ℂ) = 1 := by linear_combination hc1
    rw [h1, h2, one_mul]
  exact ⟨hsmooth, hU, mul_eq_one_comm.mp hU, hdet⟩

private lemma matCoordDeriv_su2PureGaugeExample_zero :
    matCoordDeriv 0 su2PureGaugeExample 0 = Matrix.of ![![0, Complex.I], ![Complex.I, 0]] ∧
    matCoordDeriv 1 su2PureGaugeExample 0 = Matrix.of ![![0, -1], ![1, 0]] := by
  obtain ⟨hcS, hsS⟩ := su2_factor_smooth
  have hcD : ∀ k : Fin 2, DifferentiableAt ℝ (fun y : Vec2R ↦ (Real.cos (y k) : ℂ)) 0 :=
    fun k ↦ ((hcS k).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
  have hsD : ∀ k : Fin 2, DifferentiableAt ℝ (fun y : Vec2R ↦ (Real.sin (y k) : ℂ)) 0 :=
    fun k ↦ ((hsS k).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
  have hd_cos : ∀ j k : Fin 2, coordDeriv j (fun y : Vec2R ↦ (Real.cos (y k) : ℂ)) 0 = 0 := by
    intro j k
    have hdc : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (0 : ℂ) 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0)
    rw [coordDeriv_comp_proj j k 0 hdc]; simp
  have hd_sin : ∀ j k : Fin 2,
      coordDeriv j (fun y : Vec2R ↦ (Real.sin (y k) : ℂ)) 0 = if k = j then 1 else 0 := by
    intro j k
    have hds : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (1 : ℂ) 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sin 0)
    rw [coordDeriv_comp_proj j k 0 hds]
  let M1 : Vec2R → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦
    Matrix.of ![![(Real.cos (y 0) : ℂ), Complex.I * (Real.sin (y 0) : ℂ)],
      ![Complex.I * (Real.sin (y 0) : ℂ), (Real.cos (y 0) : ℂ)]]
  let M2 : Vec2R → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦
    Matrix.of ![![(Real.cos (y 1) : ℂ), -(Real.sin (y 1) : ℂ)],
      ![(Real.sin (y 1) : ℂ), (Real.cos (y 1) : ℂ)]]
  have h1d : ∀ a b, DifferentiableAt ℝ (fun y ↦ M1 y a b) 0 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      first | exact hcD 0 | exact (hsD 0).const_mul Complex.I
  have h2d : ∀ a b, DifferentiableAt ℝ (fun y ↦ M2 y a b) 0 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      first | exact hcD 1 | exact (hsD 1).neg | exact hsD 1
  have hM10 : M1 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [M1]
  have hM20 : M2 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [M2]
  have hd1 : ∀ j : Fin 2, matCoordDeriv j M1 0 =
      if (0 : Fin 2) = j then Matrix.of ![![0, Complex.I], ![Complex.I, 0]] else 0 := by
    intro j; ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp only [M1, matCoordDeriv_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    all_goals try rw [coordDeriv_const_mul _ Complex.I (hsD 0)]
    all_goals try rw [hd_cos]
    all_goals try rw [hd_sin]
    all_goals simp
  have hd2 : ∀ j : Fin 2, matCoordDeriv j M2 0 =
      if (1 : Fin 2) = j then Matrix.of ![![0, -1], ![1, 0]] else 0 := by
    intro j; ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp only [M2, matCoordDeriv_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    all_goals try rw [coordDeriv_neg]
    all_goals try rw [hd_cos]
    all_goals try rw [hd_sin]
    all_goals simp
  constructor <;>
    (rw [su2PureGaugeExample_def, matCoordDeriv_mul _ h1d h2d, hd1, hd2, hM10, hM20]; simp)

/-- Counterexample to the literal expression in Appendix A: on the smooth $\mathrm{SU}(2)$ pure
gauge `su2PureGaugeExample`, `curvatureFormAppLiteral` is nonzero at the origin. -/
theorem curvatureFormAppLiteral_su2PureGaugeExample_ne_zero :
    curvatureFormAppLiteral (pureGaugeConnectionApp su2PureGaugeExample) 0 1 0 ≠ 0 := by
  intro hzero
  have h00 := congr_fun (congr_fun hzero 0) 0
  have hd := matCoordDeriv_su2PureGaugeExample_zero
  have hU0 : su2PureGaugeExample 0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [su2PureGaugeExample_def]
  simp only [curvatureFormAppLiteral_apply, sub_self, zero_add, pureGaugeConnectionApp_apply,
    hU0, conjTranspose_one, one_mul, hd.1, hd.2, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.zero_apply, smul_eq_mul] at h00
  norm_num [Complex.ext_iff] at h00

/-- Counterexample to pairing `nonabelianCurvature` ($+i [A_i, A_j]$) with Appendix A's $+i$
pure-gauge connection: on the smooth $\mathrm{SU}(2)$ pure gauge `su2PureGaugeExample`,
`nonabelianCurvature (pureGaugeConnectionApp su2PureGaugeExample) 0 1 0 ≠ 0`. -/
theorem nonabelianCurvature_su2PureGaugeExample_app_ne_zero :
    nonabelianCurvature (pureGaugeConnectionApp su2PureGaugeExample) 0 1 0 ≠ 0 := by
  intro hzero
  have hflat := pureGaugeConnectionApp_flat_identity (U := su2PureGaugeExample) (x := (0 : Vec2R))
    0 1 (fun a b ↦ ((su2PureGaugeExample_unitary_and_det 0).1 a b).contDiffAt.of_le (by simp))
    (Filter.Eventually.of_forall fun y ↦ (su2PureGaugeExample_unitary_and_det y).2.1)
  have hcomm : pureGaugeConnectionApp su2PureGaugeExample 0 0 *
      pureGaugeConnectionApp su2PureGaugeExample 1 0 -
      pureGaugeConnectionApp su2PureGaugeExample 1 0 *
        pureGaugeConnectionApp su2PureGaugeExample 0 0 = 0 := by
    have h0 : nonabelianCurvature (pureGaugeConnectionApp su2PureGaugeExample) 0 1 0 = 0 := hzero
    rw [nonabelianCurvature_apply] at h0
    ext a b
    have ha := congr_fun (congr_fun hflat a) b
    have hb := congr_fun (congr_fun h0 a) b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul] at ha hb ⊢
    have hcomm_ab : (pureGaugeConnectionApp su2PureGaugeExample 0 0 *
        pureGaugeConnectionApp su2PureGaugeExample 1 0) a b -
      (pureGaugeConnectionApp su2PureGaugeExample 1 0 *
        pureGaugeConnectionApp su2PureGaugeExample 0 0) a b = 0 := by
      have hId : (2 : ℂ) * Complex.I *
          ((pureGaugeConnectionApp su2PureGaugeExample 0 0 *
              pureGaugeConnectionApp su2PureGaugeExample 1 0) a b -
            (pureGaugeConnectionApp su2PureGaugeExample 1 0 *
              pureGaugeConnectionApp su2PureGaugeExample 0 0) a b) = 0 := by
        linear_combination 2 * hb - ha
      exact (mul_eq_zero.mp hId).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    exact hcomm_ab
  exact curvatureFormAppLiteral_su2PureGaugeExample_ne_zero (by
    rw [curvatureFormAppLiteral_apply, sub_self, zero_add, hcomm, smul_zero, smul_zero])

/-- Counterexample showing the row-index sum $|n\rangle = \sum_m U_{nm}|\bar{m}\rangle$
(, line 1296) differs from $i U^\dagger \partial_j U$: on
`su2PureGaugeExample` at $x = 0, j = 1$, the antisymmetric generator reverses the sign. -/
theorem nonabelianFrameConnectionApp_rowIndex_su2_ne_pureGauge :
    nonabelianFrameConnectionApp
        (fun n y ↦ ∑ m : Fin 2, su2PureGaugeExample y n m • (Pi.single m (1 : ℂ) : Fin 2 → ℂ))
        1 0 ≠
      pureGaugeConnectionApp su2PureGaugeExample 1 0 := by
  have hU : ∀ n m, DifferentiableAt ℝ (fun y ↦ su2PureGaugeExample y n m) 0 :=
    fun n m ↦ ((su2PureGaugeExample_unitary_and_det 0).1 n m).contDiffAt.differentiableAt (by simp)
  have he : ∀ m p : Fin 2,
      hermitianInner (Pi.single m (1 : ℂ) : Fin 2 → ℂ) (Pi.single p (1 : ℂ)) =
        if m = p then 1 else 0 := by
    intro m p; fin_cases m <;> fin_cases p <;> simp [hermitianInner_apply]
  rw [nonabelianFrameConnectionApp_rowIndex_eq_transpose 1 hU he]
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  have hU0 : su2PureGaugeExample 0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [su2PureGaugeExample_def]
  have hd1 := matCoordDeriv_su2PureGaugeExample_zero.2
  simp only [pureGaugeConnectionApp_apply, hU0, conjTranspose_one, one_mul, hd1,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h01
  norm_num [Complex.ext_iff] at h01

end Papers.arxiv_2202_08643
