module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2204_00406.ModelsAndCounterexamples
public import Papers.arxiv_2204_00406.StronglyConvexConvergence
public import Papers.arxiv_2204_00406.StronglyConvexObjectiveConvergence
public import Papers.arxiv_2204_00406.WeaklyConvexConvergence

import PaperLib.Optimization.FirstOrder.SemismoothCalculus
import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Strong

/-!
# Concrete Stochastic Processes, Non-Degenerate Joint Witnesses, and Subproblem Counterexamples

Formalizes the concrete filtered probability space constructor for `alg:snspp`, unconditional
non-degenerate joint witnesses inhabiting all standing and theorem hypotheses across Sections 4–5,
and an in-problem `CompositeProblem` counterexample illustrating the necessity of the Galerkin
orthogonality test in `alg:semismooth_newton` for `arXiv:2204.00406` (`v1`) under standard Lean
axioms:

* **Canonical Filtered Probability Space & Process Constructor**:
  `snsppFiltration`, `isProbabilityMeasure_infinitePi_uniformWithReplacement`, and
  `mkExactSNSPPProcess` on `Ω = ℕ → (Fin b → Fin N)` equipped with the infinite product of
  `uniformWithReplacementSampling b N` and exact dual subproblem solves via
  `existsUnique_minimizer_subprobUEreal`.
* **Strongly Convex Composite Model & Joint Witnesses**:
  `quadL1Problem` (`N = 2`, `n = 2`, `A_0 = !![1, 0]`, `A_1 = !![0, 1]`, quadratic losses,
  `ℓ₁ + (1/2)‖·‖²` regularizer with `μ_φ = 1`, `μ = 1`), `quadL1_assumptions`,
  `exists_nondegenerate_weaklyConvex_witness`, `exists_nondegenerate_stronglyConvex_witness`, and
  `exists_nondegenerate_ssn_subprob_witness`.
* **In-Problem Subproblem Counterexample (`alg:semismooth_newton`)**:
  `subprobArmijo_fails_of_inner_pos` and `exists_compositeProblem_ssn_residual_ascent`,
  constructing an explicit `CompositeProblem 2 1 (fun _ ↦ 1)` satisfying `MainAssumptions` and
  `OrderConjugateAssumptions` (`ν = 1`) where the regularized semismooth Newton residual criterion
  holds while `0 < ⟪𝒱(ξ), d⟫` causes Armijo backtracking to fail for every step `ℓ : ℕ`.

## Main declarations

* `Papers.arxiv_2204_00406.snsppFiltration`,
  `Papers.arxiv_2204_00406.isProbabilityMeasure_infinitePi_uniformWithReplacement`,
  `Papers.arxiv_2204_00406.mkExactSNSPPProcess`
* `Papers.arxiv_2204_00406.quadL1Phi`, `Papers.arxiv_2204_00406.quadL1Problem`,
  `Papers.arxiv_2204_00406.quadL1_assumptions`,
  `Papers.arxiv_2204_00406.exists_nondegenerate_weaklyConvex_witness`,
  `Papers.arxiv_2204_00406.exists_nondegenerate_stronglyConvex_witness`,
  `Papers.arxiv_2204_00406.exists_nondegenerate_ssn_subprob_witness`
* `Papers.arxiv_2204_00406.subprobArmijo_fails_of_inner_pos`,
  `Papers.arxiv_2204_00406.exists_compositeProblem_ssn_residual_ascent`

## Formalization Notes

* In `alg:semismooth_newton` (`spp_article.tex:449`), `exists_compositeProblem_ssn_residual_ascent`
  exhibits an explicit `CompositeProblem 2 1 (fun _ ↦ 1)` instance where the regularized linear
  residual bound `‖(W + η_j I) d + 𝒱(ξ)‖ ≤ min η ‖𝒱(ξ)‖^{1 + τ}` is satisfied with
  `0 < ⟪𝒱(ξ), d⟫`, confirming why the CG Galerkin orthogonality condition
  `⟪(W + η_j I) d + 𝒱(ξ), d⟫ ≤ 0` (`thm:ssn_convergence`, `spp_article.tex:465`) is essential
  for Armijo line-search descent.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Part A: Canonical Filtered Probability Space and `SNSPPProcess` Constructor -/

section CanonicalProcess

/-- Canonical coordinate filtration `ℱ_t = Filtration.piFinset (Finset.range t)` on the
infinite mini-batch sample space `ℕ → (Fin b → Fin N)`. -/
def snsppFiltration (b N : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → (Fin b → Fin N))) where
  seq t := MeasureTheory.Filtration.piFinset (X := fun _ : ℕ ↦ Fin b → Fin N) (Finset.range t)
  mono' _ _ h := MeasureTheory.Filtration.piFinset.mono (Finset.range_mono h)
  le' t := MeasureTheory.Filtration.piFinset.le (Finset.range t)

/-- Unfolded definition of `snsppFiltration`. -/
theorem snsppFiltration_def (b N : ℕ) :
    snsppFiltration b N =
      { seq := fun t ↦
          MeasureTheory.Filtration.piFinset (X := fun _ : ℕ ↦ Fin b → Fin N) (Finset.range t)
        mono' := fun _ _ h ↦ MeasureTheory.Filtration.piFinset.mono (Finset.range_mono h)
        le' := fun t ↦ MeasureTheory.Filtration.piFinset.le (Finset.range t) } := by rfl

/-- Coordinate filtration value at step `t`. -/
@[simp, grind =]
theorem snsppFiltration_apply (b N t : ℕ) :
    snsppFiltration b N t =
      MeasureTheory.Filtration.piFinset (X := fun _ : ℕ ↦ Fin b → Fin N) (Finset.range t) := by
  rfl

/-- The infinite product of `uniformWithReplacementSampling b N` is a probability measure whenever
`0 < N`. -/
theorem isProbabilityMeasure_infinitePi_uniformWithReplacement {b N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (uniformWithReplacementSampling b N) :=
    fun _ ↦ isProbabilityMeasure_uniformWithReplacementSampling hN
  infer_instance

private lemma measurable_of_finite_domain {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace E] (f : α → E) :
    Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton (f ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦ MeasurableSet.singleton x

private def restrictPrefix {b N t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (p : ↥(Finset.range t₂ : Set ℕ) → (Fin b → Fin N)) :
    ↥(Finset.range t₁ : Set ℕ) → (Fin b → Fin N) :=
  fun j ↦ p ⟨j.1, Finset.mem_coe.mpr (Finset.range_mono h (Finset.mem_coe.mp j.2))⟩

private def innerStepPre {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (innerLen : ℕ) (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k)
    (b : ℕ) (hb_pos : 0 < b) (s : ℕ)
    (xTildeS : (↥(Finset.range (s * innerLen) : Set ℕ) → (Fin b → Fin N)) →
      EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, k ≤ innerLen →
      (↥(Finset.range (s * innerLen + k) : Set ℕ) → (Fin b → Fin N)) →
      EuclideanSpace ℝ (Fin n)
  | 0, _, p => xTildeS (restrictPrefix (Nat.le_refl _) p)
  | k + 1, hk, p =>
    let hk_le : k ≤ innerLen := Nat.le_of_succ_le hk
    let pPrev := restrictPrefix (Nat.le_succ (s * innerLen + k)) p
    let pTilde := restrictPrefix (Nat.le_add_right (s * innerLen) (k + 1)) p
    let κ : Fin b → Fin N :=
      p ⟨s * innerLen + k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩
    exactSNSPPUpdate P MA CA (α_pos s k) (hb := hb_pos) κ
      (innerStepPre P MA CA innerLen α α_pos b hb_pos s xTildeS k hk_le pPrev)
      (xTildeS pTilde)

private def outerStepPre {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (innerLen : ℕ) (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k)
    (b : ℕ) (hb_pos : 0 < b) (option : SNSPPOption)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∀ s : ℕ, (↥(Finset.range (s * innerLen) : Set ℕ) → (Fin b → Fin N)) →
      EuclideanSpace ℝ (Fin n)
  | 0, _ => x0
  | s + 1, p =>
    let xTildeS := outerStepPre P MA CA innerLen α α_pos b hb_pos option x0 s
    let xInnerS : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      if hk : k ≤ innerLen then
        have hle : s * innerLen + k ≤ (s + 1) * innerLen := by
          rw [Nat.succ_mul]
          exact Nat.add_le_add_left hk _
        innerStepPre P MA CA innerLen α α_pos b hb_pos s xTildeS k hk (restrictPrefix hle p)
      else 0
    match option with
    | .optionI => snsppOuterOptionI innerLen xInnerS
    | .optionII => snsppOuterOptionII innerLen xInnerS

/-- Constructs an exact `SNSPPProcess` on the canonical infinite-product sample space
`ℕ → (Fin b → Fin N)` with `uniformWithReplacementSampling b N`, coordinate filtration
`snsppFiltration b N`, deterministic initial point `x0`, deterministic tolerances `tol`, and
exact dual subproblem solves via `existsUnique_minimizer_subprobUEreal`. -/
def mkExactSNSPPProcess {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (innerLen : ℕ) (innerLen_pos : 0 < innerLen)
    (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N) (option : SNSPPOption)
    (x0 : EuclideanSpace ℝ (Fin n)) (hx0 : P.phi x0 ≠ ⊤)
    (tol : ℕ → ℕ → ℝ) (htol_nn : ∀ s k, 0 ≤ tol s k)
    [IsProbabilityMeasure
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N))] :
    SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N))
      (snsppFiltration b N) := by
  let Ω := ℕ → (Fin b → Fin N)
  let PMeas : Measure Ω :=
    MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N)
  let ℱ := snsppFiltration b N
  let S : ℕ → ℕ → Ω → (Fin b → Fin N) := fun s k ω ↦ ω (s * innerLen + k)
  let xTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun s ω ↦
    outerStepPre P MA CA innerLen α α_pos b hb_pos option x0 s
      ((Finset.range (s * innerLen) : Set ℕ).domRestrict ω)
  let xInner : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun s k ω ↦
    if hk : k ≤ innerLen then
      innerStepPre P MA CA innerLen α α_pos b hb_pos s
        (outerStepPre P MA CA innerLen α α_pos b hb_pos option x0 s) k hk
        ((Finset.range (s * innerLen + k) : Set ℕ).domRestrict ω)
    else 0
  let xi : ∀ (s k : ℕ) (ω : Ω),
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (S s k ω j)))) :=
    fun s k ω ↦ exactSNSPPDual P MA CA (α_pos s k) (hb := hb_pos)
      (S s k ω) (xInner s k ω) (xTilde s ω)
  refine
    { x0 := x0
      x0_dom := hx0
      S := S
      S_meas := fun s k ↦ ?_
      S_indep := fun s k ↦ ?_
      S_law := fun s k ↦ ?_
      tol := fun s k _ ↦ tol s k
      tol_nonneg := fun s k _ ↦ htol_nn s k
      tol_meas := fun _ _ ↦ measurable_const
      xInner := xInner
      xTilde := xTilde
      xi := xi
      xInner_zero := fun s ω ↦ ?_
      xTilde_zero := fun _ ↦ rfl
      xTilde_succ := fun s ω ↦ ?_
      step_spec := fun s k ω hk ↦ ?_
      xInner_meas := fun s k hk ↦ ?_ }
  · let i : ℕ := s * innerLen + k
    have hi : i ∈ (Finset.range (i + 1) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.self_mem_range_succ i)
    have hm : ℱ (i + 1) = MeasurableSpace.comap
        ((Finset.range (i + 1) : Set ℕ).domRestrict (π := fun _ : ℕ ↦ Fin b → Fin N))
        MeasurableSpace.pi := by
      rw [snsppFiltration_apply, MeasureTheory.Filtration.piFinset_eq_comap_restrict]
    rw [hm]
    exact (measurable_pi_apply
      (X := fun _ : ↥(Finset.range (i + 1) : Set ℕ) ↦ Fin b → Fin N) ⟨i, hi⟩).comp
      (comap_measurable _)
  · let i : ℕ := s * innerLen + k
    let mCoord : ℕ → MeasurableSpace Ω := fun j ↦
      MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
    have hm_le : ∀ j, mCoord j ≤ MeasurableSpace.pi :=
      fun j ↦ (measurable_pi_apply j).comap_le
    have hprob : IsProbabilityMeasure (uniformWithReplacementSampling b N) :=
      isProbabilityMeasure_uniformWithReplacementSampling P.N_pos
    have hind : ProbabilityTheory.iIndepFun (fun (j : ℕ) (ω : Ω) ↦ ω j) PMeas :=
      ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ ↦ uniformWithReplacementSampling b N)
        (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({i} : Set ℕ) (Finset.range i : Set ℕ) :=
      Set.disjoint_singleton_left.mpr (Finset.notMem_range_self (n := i))
    have hind_sup := ProbabilityTheory.indep_iSup_of_disjoint hm_le hind hdisj
    have hleft : (⨆ j ∈ ({i} : Set ℕ), mCoord j) =
        (inferInstance : MeasurableSpace (Fin b → Fin N)).comap (S s k) := by
      rw [_root_.iSup_singleton]
    have hright : (⨆ j ∈ (Finset.range i : Set ℕ), mCoord j) = ℱ i := by
      rw [snsppFiltration_apply,
        MeasureTheory.Filtration.piFinset_eq_comap_restrict (X := fun _ : ℕ ↦ Fin b → Fin N)]
      have hpi : (MeasurableSpace.pi :
          MeasurableSpace (↥(Finset.range i : Set ℕ) → (Fin b → Fin N))) =
          ⨆ j : ↥(Finset.range i : Set ℕ),
            MeasurableSpace.comap (Function.eval j) inferInstance := rfl
      rw [hpi, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]
      exact iSup_subtype' (p := fun j : ℕ ↦ j ∈ (Finset.range i : Set ℕ))
        (f := fun j _ ↦ mCoord j)
    rwa [hleft, hright] at hind_sup
  · exact @MeasureTheory.Measure.infinitePi_map_eval ℕ (fun _ : ℕ ↦ Fin b → Fin N) _ _
      (fun _ ↦ isProbabilityMeasure_uniformWithReplacementSampling P.N_pos) (s * innerLen + k)
  · dsimp only [xInner, xTilde]
    rw [dite_eq_left (Nat.zero_le innerLen)]
    rfl
  · cases option <;> rfl
  · have hk_le : k ≤ innerLen := hk.le
    have hk1_le : k + 1 ≤ innerLen := Nat.succ_le_of_lt hk
    have hx_eq : xInner s (k + 1) ω =
        exactSNSPPUpdate P MA CA (α_pos s k) (hb := hb_pos)
          (S s k ω) (xInner s k ω) (xTilde s ω) := by
      dsimp only [xInner, xTilde, S]
      rw [dite_eq_left hk1_le, dite_eq_left hk_le]
      rfl
    rw [hx_eq, exactSNSPPUpdate_apply]
    have hspec := (existsUnique_minimizer_subprobUEreal MA CA (α_pos s k) hb_pos (S s k ω)
      (xInner s k ω) (-hatVShift P MA.gamma (α s k) (S s k ω) (xInner s k ω)
        (xTilde s ω))).choose_spec.1
    have hxi_eq : xi s k ω = (existsUnique_minimizer_subprobUEreal MA CA (α_pos s k) hb_pos
        (S s k ω) (xInner s k ω) (-hatVShift P MA.gamma (α s k) (S s k ω) (xInner s k ω)
          (xTilde s ω))).choose :=
      exactSNSPPDual_def P MA CA (α_pos s k) (hb := hb_pos)
        (S s k ω) (xInner s k ω) (xTilde s ω)
    have hdom : xi s k ω ∈ domainD P MA.gamma (S s k ω) := by
      rw [hxi_eq]
      exact hspec.1
    refine isInexactSNSSPStep_of_norm_subprobV_le MA CA (α_pos s k) hb_pos (S s k ω)
      (xInner s k ω) (xTilde s ω) hdom ?_
    have hV0 : subprobV P MA.gamma (α s k) (S s k ω) (xInner s k ω)
        (-hatVShift P MA.gamma (α s k) (S s k ω) (xInner s k ω) (xTilde s ω))
        (xi s k ω) = 0 := by
      rw [hxi_eq]
      exact hspec.2.2.1
    rw [hV0, norm_zero]
    exact htol_nn s k
  · have heq : xInner s k = fun ω ↦
        innerStepPre P MA CA innerLen α α_pos b hb_pos s
          (outerStepPre P MA CA innerLen α α_pos b hb_pos option x0 s) k hk
          ((Finset.range (s * innerLen + k) : Set ℕ).domRestrict ω) := by
      funext ω
      exact dite_eq_left hk
    have hm : ℱ (s * innerLen + k) = MeasurableSpace.comap
        ((Finset.range (s * innerLen + k) : Set ℕ).domRestrict (π := fun _ : ℕ ↦ Fin b → Fin N))
        MeasurableSpace.pi := by
      rw [snsppFiltration_apply, MeasureTheory.Filtration.piFinset_eq_comap_restrict]
    rw [heq, hm]
    exact (measurable_of_finite_domain _).comp (comap_measurable _)

/-- Initial point of `mkExactSNSPPProcess`. -/
@[simp, grind =]
theorem mkExactSNSPPProcess_x0 {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (innerLen : ℕ) (innerLen_pos : 0 < innerLen)
    (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N) (option : SNSPPOption)
    (x0 : EuclideanSpace ℝ (Fin n)) (hx0 : P.phi x0 ≠ ⊤)
    (tol : ℕ → ℕ → ℝ) (htol_nn : ∀ s k, 0 ≤ tol s k)
    [IsProbabilityMeasure
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N))] :
    (mkExactSNSPPProcess P MA CA innerLen innerLen_pos α α_pos b hb_pos hb_le option
      x0 hx0 tol htol_nn).x0 = x0 := by rfl

/-- Deterministic tolerance value of `mkExactSNSPPProcess`. -/
@[simp, grind =]
theorem mkExactSNSPPProcess_tol {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (innerLen : ℕ) (innerLen_pos : 0 < innerLen)
    (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N) (option : SNSPPOption)
    (x0 : EuclideanSpace ℝ (Fin n)) (hx0 : P.phi x0 ≠ ⊤)
    (tol : ℕ → ℕ → ℝ) (htol_nn : ∀ s k, 0 ≤ tol s k)
    [IsProbabilityMeasure
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N))]
    (s k : ℕ) (ω : ℕ → (Fin b → Fin N)) :
    (mkExactSNSPPProcess P MA CA innerLen innerLen_pos α α_pos b hb_pos hb_le option
      x0 hx0 tol htol_nn).tol s k ω = tol s k := by rfl

/-- Mini-batch coordinate projection of `mkExactSNSPPProcess`. -/
@[simp, grind =]
theorem mkExactSNSPPProcess_S {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (innerLen : ℕ) (innerLen_pos : 0 < innerLen)
    (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N) (option : SNSPPOption)
    (x0 : EuclideanSpace ℝ (Fin n)) (hx0 : P.phi x0 ≠ ⊤)
    (tol : ℕ → ℕ → ℝ) (htol_nn : ∀ s k, 0 ≤ tol s k)
    [IsProbabilityMeasure
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling b N))]
    (s k : ℕ) (ω : ℕ → (Fin b → Fin N)) :
    (mkExactSNSPPProcess P MA CA innerLen innerLen_pos α α_pos b hb_pos hb_le option
      x0 hx0 tol htol_nn).S s k ω = ω (s * innerLen + k) := by rfl

end CanonicalProcess

/-! ### Part B: Strongly Convex Composite Model and Non-Degenerate Joint Witnesses -/

section JointWitnesses

private lemma isStronglySemismoothWrtAt_of_contDiffAt_witness {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → F} {x : E} (hG : ContDiffAt ℝ 2 G x) :
    Optimization.IsStronglySemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x := by
  obtain ⟨K₀, U₀, hU₀, hLip₀⟩ := (hG.of_le (by norm_num)).exists_lipschitzOnWith
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ G) x := hG.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  obtain ⟨K, U, hU, hLip⟩ := hfd.exists_lipschitzOnWith
  have hev_c2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G y := hG.eventually (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hev_c2)
  rw [Optimization.isStronglySemismoothWrtAt_iff]
  refine ⟨⟨K₀, U₀, hU₀, hLip₀⟩, Optimization.isCompactUSCAt_clarkeJacobian hU₀ hLip₀,
    ⟨fderiv ℝ G x, (hG.differentiableAt (by norm_num)).hasFDerivAt.hasRightDirDerivAt⟩,
    (K : ℝ), K.coe_nonneg, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h (hh : dist h 0 < r) M hM
  rw [dist_zero_right] at hh
  have hxh_mem : x + h ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
  have hc1_xh : ContDiffAt ℝ 1 G (x + h) :=
    (hball hxh_mem).2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [hc1_xh.clarkeJacobian_eq_singleton, Set.mem_singleton_iff] at hM
  subst hM
  let φ : E → F := fun y ↦ G y - fderiv ℝ G (x + h) y
  have hseg_sub : segment ℝ x (x + h) ⊆ Metric.ball x r :=
    (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hxh_mem
  have hderiv_φ : ∀ y ∈ segment ℝ x (x + h),
      HasFDerivWithinAt φ (fderiv ℝ G y - fderiv ℝ G (x + h)) (segment ℝ x (x + h)) y :=
    fun y hy ↦ (((hball (hseg_sub hy)).2.differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt.sub
      (fderiv ℝ G (x + h)).hasFDerivAt).hasFDerivWithinAt
  have hbound_φ : ∀ y ∈ segment ℝ x (x + h),
      ‖fderiv ℝ G y - fderiv ℝ G (x + h)‖ ≤ (K : ℝ) * ‖h‖ := fun y hy ↦ by
    have hy_mem := hy
    rw [segment_eq_image] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    have hlip_y := (lipschitzOnWith_iff_dist_le_mul.1 hLip) _
      (hball (hseg_sub hy_mem)).1 _ (hball hxh_mem).1
    rw [dist_eq_norm, dist_eq_norm] at hlip_y
    have hdiff : ((1 - θ) • x + θ • (x + h)) - (x + h) = (-(1 - θ)) • h := by
      module
    rw [hdiff, norm_smul, Real.norm_of_nonpos (neg_nonpos.2 (sub_nonneg.2 hθ.2)), neg_neg]
      at hlip_y
    exact hlip_y.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg h) (by linarith [hθ.1] : (1 - θ : ℝ) ≤ 1))
      K.coe_nonneg)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv_φ hbound_φ
    (convex_segment x (x + h)) (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  have hφ_eq : φ (x + h) - φ x = G (x + h) - G x - fderiv ℝ G (x + h) h := by
    simp only [φ, map_add]; abel
  have hnorm_sub : ‖(x + h) - x‖ = ‖h‖ := by rw [add_sub_cancel_left]
  rw [hφ_eq, hnorm_sub] at hmv
  exact hmv.trans_eq (by ring)

private def projFin1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun := fun u ↦ u 0
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma half_norm_sq_fin1_props (a : ℝ) (ha : 0 < a) :
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (a / 2) * (w 0) ^ 2
    let gq : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun w ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a * w 0
    TauCeti.HasLipschitzGrad a q gq ∧
      ConvexOn ℝ Set.univ q ∧
      ∀ y : EuclideanSpace ℝ (Fin 1),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w ↦ (q w : EReal)) y = (((2 * a)⁻¹ * (y 0) ^ 2 : ℝ) : EReal) := by
  intro q gq
  have hlip : TauCeti.HasLipschitzGrad a q gq := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨ha.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasDerivAt (fun t : ℝ ↦ (a / 2) * t ^ 2) (a * x 0) (x 0) := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          (hasDerivAt_pow 2 (x 0)).const_mul (a / 2)
      refine (hd.comp_hasFDerivAt x projFin1.hasFDerivAt).congr_fderiv ?_
      ext u
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, gq]
      change a * x 0 * u 0 = u 0 * (a * x 0)
      ring
    · rw [← Real.sqrt_sq (norm_nonneg (gq x - gq y)), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, gq, Real.norm_eq_abs, sq_abs]
      have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa using (PiLp.norm_apply_le (x - y) 0 : ‖(x - y) 0‖ ≤ ‖x - y‖)
      have h0_sq : |x 0 - y 0| ^ 2 ≤ ‖x - y‖ ^ 2 :=
        sq_le_sq.2 (by simpa [abs_of_nonneg (norm_nonneg _)] using h0)
      rw [show (a * x 0 - a * y 0) ^ 2 = a ^ 2 * |x 0 - y 0| ^ 2 by rw [sq_abs]; ring, mul_pow]
      exact mul_le_mul_of_nonneg_left h0_sq (sq_nonneg a)
  have hconv : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, fun x _ y _ c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
    simp only [q, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have hsq : (c₁ * x 0 + c₂ * y 0) ^ 2 ≤ c₁ * (x 0) ^ 2 + c₂ * (y 0) ^ 2 := by
      have h1 : c₁ * (x 0) ^ 2 + c₂ * (y 0) ^ 2 - (c₁ * x 0 + c₂ * y 0) ^ 2 =
          c₁ * c₂ * (x 0 - y 0) ^ 2 := by
        calc c₁ * (x 0) ^ 2 + c₂ * (y 0) ^ 2 - (c₁ * x 0 + c₂ * y 0) ^ 2
            = (c₁ + c₂) * (c₁ * (x 0) ^ 2 + c₂ * (y 0) ^ 2) - (c₁ * x 0 + c₂ * y 0) ^ 2 := by
                rw [hc12, one_mul]
          _ = c₁ * c₂ * (x 0 - y 0) ^ 2 := by ring
      nlinarith [mul_nonneg hc₁ hc₂, sq_nonneg (x 0 - y 0)]
    nlinarith
  refine ⟨hlip, hconv, fun y ↦ ?_⟩
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ a⁻¹ * y 0
  have hgrad : gq w₀ = y := by
    ext i; fin_cases i
    simp [gq, w₀, mul_inv_cancel_left₀ ha.ne']
  have hconj := TauCeti.fenchelConjugate_coe_grad_eq hconv (hlip.hasFDerivAt w₀)
  rw [hgrad] at hconj
  rw [hconj, EReal.coe_eq_coe_iff]
  have hin : ⟪w₀, y⟫_ℝ = a⁻¹ * (y 0) ^ 2 := by
    simp [PiLp.inner_apply, w₀]; ring
  have hq0 : q w₀ = (2 * a)⁻¹ * (y 0) ^ 2 := by
    simp only [q, w₀]
    field_simp [ha.ne']
  rw [hin, hq0]
  field_simp [ha.ne']
  ring

private lemma quad_conj_all_props (a : ℝ) (ha : 0 < a) :
    let hStar : EuclideanSpace ℝ (Fin 1) → EReal :=
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ (((a / 2) * (w 0) ^ 2 : ℝ) : EReal))
    let hStarR : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (hStar y).toReal
    (∀ y, hStar y ≠ ⊤) ∧
      VariationalAnalysis.IsRockafellarEssentiallySmooth hStar ∧
      LocallyLipschitzOn Set.univ (gradient hStarR) ∧
      ∀ z : EuclideanSpace ℝ (Fin 1),
        Optimization.IsOrderSemismoothWrtAt 1 (gradient hStarR)
          (VariationalAnalysis.clarkeJacobian (gradient hStarR)) z := by
  intro hStar hStarR
  obtain ⟨_, _, hconj⟩ := half_norm_sq_fin1_props a ha
  have hfin : ∀ y, hStar y ≠ ⊤ := fun y ↦ by
    dsimp only [hStar]; rw [hconj y]; exact EReal.coe_ne_top _
  have heqR : hStarR = fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 * a)⁻¹ * (y 0) ^ 2 := by
    ext y; dsimp only [hStarR, hStar]; rw [hconj y]; rfl
  have hc3 : ContDiff ℝ 3 hStarR := by
    rw [heqR]
    exact contDiff_const.mul (projFin1.contDiff.pow 2)
  have hdom0 : {y : EuclideanSpace ℝ (Fin 1) | hStar y ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall hfin
  have hdom : interior {y : EuclideanSpace ℝ (Fin 1) | hStar y ≠ ⊤} = Set.univ := by
    rw [hdom0, interior_univ]
  have hess : VariationalAnalysis.IsRockafellarEssentiallySmooth hStar := by
    rw [VariationalAnalysis.isRockafellarEssentiallySmooth_iff, hdom, frontier_univ]
    exact ⟨Set.univ_nonempty, fun y _ ↦ (hc3.differentiable (by norm_num) y),
      fun _ hmem ↦ False.elim hmem⟩
  have hgrad_c2 : ContDiff ℝ 2 (gradient hStarR) := by
    have hfd : ContDiff ℝ 2 (fderiv ℝ hStarR) :=
      hc3.fderiv_right (m := (2 : ℕ∞)) (by norm_num : ((2 : WithTop ℕ∞) + 1) ≤ 3)
    have heq : gradient hStarR =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearEquiv ∘
          fderiv ℝ hStarR :=
      funext fun w ↦ (InnerProductSpace.toDual ℝ _).eq_symm_apply.2 toDual_gradient
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp hfd
  refine ⟨hfin, hess, fun y _ ↦ ?_, fun z ↦
    Optimization.isOrderSemismoothWrtAt_one_iff.2
      (isStronglySemismoothWrtAt_of_contDiffAt_witness hgrad_c2.contDiffAt)⟩
  obtain ⟨K, t, ht, hLip⟩ := (hgrad_c2.contDiffAt.of_le (by norm_num)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩

/-- Elastic-net regularizer `φ(x) = ∑_j |x_j| + (1 / 2) ‖x‖^2` (`μ_φ = 1`). -/
@[expose] def quadL1Phi {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ j : Fin n, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Unfolded definition of `quadL1Phi`. -/
theorem quadL1Phi_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadL1Phi x = ((∑ j : Fin n, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem quadL1Phi_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadL1Phi x = ((∑ j : Fin n, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

private lemma quadL1Phi_proper_convex_lsc {n : ℕ} :
    TauCeti.IsProper (quadL1Phi (n := n)) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadL1Phi p.1 ≤ p.2} ∧
      LowerSemicontinuous (quadL1Phi (n := n)) ∧
      TauCeti.IsStrongConvexEReal 1 (quadL1Phi (n := n)) := by
  obtain ⟨_, hconv_l1, _⟩ := l1NormEReal_proper_convex_lsc (n := n) zero_le_one
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j|) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).add ih
  have hlsc : LowerSemicontinuous (quadL1Phi (n := n)) :=
    (EReal.continuous_coe_iff.mpr
      (hsum_cont.add (continuous_const.mul (continuous_norm.pow 2)))).lowerSemicontinuous
  have hconv_l1_real : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hx_mem : (x, ∑ j : Fin n, |x j|) ∈
        {p : EuclideanSpace ℝ (Fin n) × ℝ | l1NormEReal 1 p.1 ≤ p.2} := by
      simp
    have hy_mem : (y, ∑ j : Fin n, |y j|) ∈
        {p : EuclideanSpace ℝ (Fin n) × ℝ | l1NormEReal 1 p.1 ≤ p.2} := by
      simp
    have h1 := hconv_l1 hx_mem hy_mem ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      l1NormEReal_apply, one_mul, EReal.coe_le_coe_iff, smul_eq_mul] at h1
    simpa [smul_eq_mul] using h1
  have hsc_real : StrongConvexOn Set.univ 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (∑ j : Fin n, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2) - (1 / (2 : ℝ)) * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j| := by
      ext x; ring
    rw [heq]
    exact hconv_l1_real
  have hconv_real : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    hsc_real.convexOn (fun _ ↦ by positivity)
  have hsc : TauCeti.IsStrongConvexEReal 1 (quadL1Phi (n := n)) :=
    TauCeti.isStrongConvexEReal_coe hsc_real
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadL1Phi p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul, quadL1Phi_apply, EReal.coe_le_coe_iff] at hp hq ⊢
    have hxy := hconv_real.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hxy
    nlinarith
  exact ⟨TauCeti.isProper_coe _, hepi, hlsc, hsc⟩

private lemma softThreshold_pos_homog {n : ℕ} {t μ : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.softThreshold (t * μ) (t • x) = t • EuclideanSpace.softThreshold μ x := by
  ext j
  simp only [EuclideanSpace.softThreshold_apply, PiLp.smul_apply, smul_eq_mul,
    Real.softThreshold_def]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have h1 : max (t * x j - t * μ) 0 = t * max (x j - μ) 0 := by
      calc max (t * x j - t * μ) 0
          = max ((x j - μ) * t) (0 * t) := by ring_nf
        _ = max (x j - μ) 0 * t := (max_mul_of_nonneg _ _ ht_pos.le).symm
        _ = t * max (x j - μ) 0 := mul_comm _ _
    have h2 : max (-(t * x j) - t * μ) 0 = t * max (-x j - μ) 0 := by
      calc max (-(t * x j) - t * μ) 0
          = max ((-x j - μ) * t) (0 * t) := by ring_nf
        _ = max (-x j - μ) 0 * t := (max_mul_of_nonneg _ _ ht_pos.le).symm
        _ = t * max (-x j - μ) 0 := mul_comm _ _
    rw [h1, h2]
    ring

private lemma proximalMap_quadL1Phi {n : ℕ} {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap quadL1Phi α x =
      (1 + (α : ℝ))⁻¹ • EuclideanSpace.softThreshold (α : ℝ) x := by
  obtain ⟨hprop, hconv, hlsc, _⟩ := quadL1Phi_proper_convex_lsc (n := n)
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have h1α_pos : 0 < 1 + (α : ℝ) := by linarith
  let lam : ℝ := (α : ℝ) / (1 + (α : ℝ))
  have hlam_pos : 0 < lam := by positivity
  let lamNN : ℝ≥0 := ⟨lam, hlam_pos.le⟩
  have hlamNN_pos : (0 : ℝ≥0) < lamNN := Subtype.mk_lt_mk.2 hlam_pos
  let y : EuclideanSpace ℝ (Fin n) := (1 + (α : ℝ))⁻¹ • x
  let p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.softThreshold lam y
  have hp_homog : p = (1 + (α : ℝ))⁻¹ • EuclideanSpace.softThreshold (α : ℝ) x := by
    dsimp only [p, y, lam]
    rw [div_eq_inv_mul]
    exact softThreshold_pos_homog (inv_nonneg.mpr h1α_pos.le) x
  rw [← hp_homog]
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hα,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hα]
  have hp_prox : p = TauCeti.proximalMap (l1NormEReal 1) lamNN y := by
    rw [proximalMap_l1NormEReal zero_le_one hlamNN_pos]
    simp only [mul_one]
    rfl
  obtain ⟨hprop1, hconv1, hlsc1⟩ := l1NormEReal_proper_convex_lsc (n := n) zero_le_one
  have hp_mem : ((lamNN : ℝ)⁻¹ • (y - p)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1NormEReal 1) p := by
    rw [← TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop1 hconv1 hlamNN_pos,
      ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop1 hconv1 hlsc1 hlamNN_pos]
    exact hp_prox
  have hr1 : l1NormEReal 1 p = ((∑ j : Fin n, |p j| : ℝ) : EReal) := by simp
  have hsub1 := (TauCeti.mem_subdifferential_iff_forall_sub_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) hr1).1 hp_mem
  have hrq : quadL1Phi p = ((∑ j : Fin n, |p j| + (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal) := rfl
  rw [TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ (EuclideanSpace ℝ (Fin n))) hrq]
  intro w
  have hw1 := hsub1 w
  rw [innerₗ_apply_apply, l1NormEReal_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
    innerₗ_apply_apply] at hw1
  rw [innerₗ_apply_apply, quadL1Phi_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
    innerₗ_apply_apply]
  have hlam_inv : lam⁻¹ = (1 + (α : ℝ)) * (α : ℝ)⁻¹ := by
    dsimp only [lam]; field_simp [hα_pos.ne', h1α_pos.ne']
  have hvec_eq : lam⁻¹ • (y - p) + p = (α : ℝ)⁻¹ • (x - p) := by
    rw [hlam_inv]
    have hy_eq : (1 + (α : ℝ)) • y = x := by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ h1α_pos.ne', one_smul]
    calc ((1 + (α : ℝ)) * (α : ℝ)⁻¹) • (y - p) + p
        = (α : ℝ)⁻¹ • ((1 + (α : ℝ)) • y - (1 + (α : ℝ)) • p) + p := by
            rw [mul_comm, mul_smul, smul_sub]
      _ = (α : ℝ)⁻¹ • (x - p - (α : ℝ) • p) + p := by
            rw [hy_eq, add_smul, one_smul]; congr 1; abel_nf
      _ = (α : ℝ)⁻¹ • (x - p) - (α : ℝ)⁻¹ • ((α : ℝ) • p) + p := by
            rw [smul_sub]
      _ = (α : ℝ)⁻¹ • (x - p) := by
            rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul, sub_add_cancel]
  have hinner_eq : ⟪(α : ℝ)⁻¹ • (x - p), p - w⟫_ℝ =
      ⟪lam⁻¹ • (y - p), p - w⟫_ℝ + ⟪p, p - w⟫_ℝ := by
    rw [← hvec_eq, inner_add_left]
  have hsq_p : (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪p, p - w⟫_ℝ := by
    have hid : ⟪p, p - w⟫_ℝ - ((1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖w‖ ^ 2) =
        (1 / 2 : ℝ) * ‖p - w‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    linarith [sq_nonneg ‖p - w‖]
  rw [real_inner_comm _ w, real_inner_comm _ p] at hw1
  change ⟪lam⁻¹ • (y - p), w⟫_ℝ - 1 * ∑ j : Fin n, |w j| ≤
    ⟪lam⁻¹ • (y - p), p⟫_ℝ - ∑ j : Fin n, |p j| at hw1
  rw [inner_sub_right, inner_sub_right, inner_sub_right] at hinner_eq
  rw [inner_sub_right] at hsq_p
  rw [real_inner_comm _ w, real_inner_comm _ p]
  linarith

private lemma isOrderSemismoothWrtAt_quadL1Phi {n : ℕ} {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.IsOrderSemismoothWrtAt 1 (TauCeti.proximalMap quadL1Phi α)
      (VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap quadL1Phi α)) x := by
  have heq : TauCeti.proximalMap (quadL1Phi (n := n)) α =
      fun y ↦ (1 + (α : ℝ))⁻¹ • EuclideanSpace.softThreshold (J := Fin n) (α : ℝ) y :=
    funext (proximalMap_quadL1Phi hα)
  have hcj : VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap (quadL1Phi (n := n)) α) =
      fun y ↦ ((1 + (α : ℝ))⁻¹ • ·) ''
        VariationalAnalysis.clarkeJacobian
          (EuclideanSpace.softThreshold (J := Fin n) (α : ℝ)) y := by
    funext y
    rw [VariationalAnalysis.clarkeJacobian_congr (.of_forall (proximalMap_quadL1Phi hα))]
    exact VariationalAnalysis.clarkeJacobian_smul
      ((EuclideanSpace.lipschitzWith_softThreshold α.coe_nonneg).locallyLipschitzAt y)
      ((1 + (α : ℝ))⁻¹)
  rw [hcj, heq]
  exact (Optimization.isOrderSemismoothWrtAt_one_iff.2
    (softThreshold_isStronglySemismoothWrtAt α.coe_nonneg x)).smul ((1 + (α : ℝ))⁻¹)

/-- Strongly convex composite finite-sum model `quadL1Problem` (`N = 2, n = 2`) with
`A₀ = !![1, 0]`, `A₁ = !![0, 1]`, quadratic losses `(1 / 2) z₀²`, and regularizer
`φ(x) = ‖x‖₁ + (1 / 2) ‖x‖²` (`μ_φ = 1`, `μ = 1`). -/
def quadL1Problem : CompositeProblem 2 2 (fun _ ↦ 1) where
  N_pos := by norm_num
  A := ![!![(1 : ℝ), 0], !![(0 : ℝ), 1]]
  f _ z := (1 / 2 : ℝ) * (z 0) ^ 2
  gradF _ z := WithLp.toLp 2 fun _ : Fin 1 ↦ z 0
  f_hasFDerivAt _ z := by
    simpa using (half_norm_sq_fin1_props 1 zero_lt_one).1.hasFDerivAt z
  gradF_continuous _ := by
    simpa using (half_norm_sq_fin1_props 1 zero_lt_one).1.continuous_grad
  phi := quadL1Phi
  phi_proper := (quadL1Phi_proper_convex_lsc (n := 2)).1
  phi_convex := (quadL1Phi_proper_convex_lsc (n := 2)).2.1
  phi_lsc := (quadL1Phi_proper_convex_lsc (n := 2)).2.2.1

@[simp]
theorem quadL1Problem_A :
    quadL1Problem.A = ![!![(1 : ℝ), 0], !![(0 : ℝ), 1]] := by rfl

@[simp]
theorem quadL1Problem_f (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) :
    quadL1Problem.f i z = (1 / 2 : ℝ) * (z 0) ^ 2 := by rfl

@[simp]
theorem quadL1Problem_phi : quadL1Problem.phi = quadL1Phi := by rfl

private lemma norm_quadL1_A (i : Fin 2) : ‖quadL1Problem.A i‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_one]
  fin_cases i <;> dsimp only
  · have h0 : (quadL1Problem.A 0).toEuclideanLin x 0 = x 0 := by
      simp [quadL1Problem_A, Matrix.mulVec, dotProduct]
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0, Fin.sum_univ_two]
    linarith [sq_nonneg ‖x 1‖]
  · have h1 : (quadL1Problem.A 1).toEuclideanLin x 0 = x 1 := by
      simp [quadL1Problem_A, Matrix.mulVec, dotProduct]
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h1, Fin.sum_univ_two]
    linarith [sq_nonneg ‖x 0‖]

/-- Complete standing and strong-convexity assumptions for `quadL1Problem`. -/
theorem quadL1_assumptions :
    ∃ (MA : MainAssumptions quadL1Problem) (OCA : OrderConjugateAssumptions quadL1Problem MA),
      OCA.nu = 1 ∧
      (∀ i : Fin 2, MA.L i = 1) ∧
      (∀ i : Fin 2, MA.gamma i = 0) ∧
      TauCeti.HasLipschitzGrad 1 (fFull quadL1Problem) (gradFFull quadL1Problem) ∧
      TauCeti.IsStrongConvexEReal 1 quadL1Problem.phi ∧
      IsStrongConvexObj quadL1Problem 1 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪v, (fullM quadL1Problem MA.gamma).toEuclideanLin v⟫_ℝ ≤ (1 - 1) * ‖v‖ ^ 2) ∧
      (∀ i : Fin 2, intDomConj quadL1Problem MA.gamma i = Set.univ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ psiObjReal quadL1Problem x) ∧
      psiObjReal quadL1Problem 0 = 0 := by
  let MA : MainAssumptions quadL1Problem :=
    { L := fun _ ↦ 1
      gamma := fun _ ↦ 0
      L_add_gamma_pos := fun _ ↦ by norm_num
      gamma_nonneg := fun _ ↦ le_rfl
      f_smooth := fun _ ↦ by
        simpa [quadL1Problem] using (half_norm_sq_fin1_props 1 zero_lt_one).1
      f_weakConvex := fun _ ↦ by
        rw [NonsmoothOptimization.isWeaklyConvex_iff]
        change ConvexOn ℝ Set.univ
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + 0 / 2 * ‖w‖ ^ 2)
        simpa only [zero_div, zero_mul, add_zero] using
          (half_norm_sq_fin1_props 1 zero_lt_one).2.1
      psiStar := 0
      psi_lower := fun x _ ↦ by
        rw [psiObjReal_apply, fFull_apply]
        have hf : 0 ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, quadL1Problem.f i
            ((quadL1Problem.A i).toEuclideanLin x) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
            dsimp only [quadL1Problem]; positivity)
        have hphi : 0 ≤ (quadL1Problem.phi x).toReal := by
          simp only [quadL1Problem, quadL1Phi_apply, EReal.toReal_coe]
          have hsum : 0 ≤ ∑ j : Fin 2, |x j| :=
            Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)
          linarith [sq_nonneg ‖x‖]
        linarith
      prox_semismooth := fun α hα x ↦
        (isOrderSemismoothWrtAt_quadL1Phi hα x).isSemismoothWrtAt }
  have hhat_eq (i : Fin 2) :
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ (hatFI quadL1Problem MA.gamma i w : EReal)) =
        fun w ↦ (((1 / 2 : ℝ) * (w 0) ^ 2 : ℝ) : EReal) := by
    ext w; simp [hatFI_apply, quadL1Problem, MA]
  have hconj_eq (i : Fin 2) :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (hatFI quadL1Problem MA.gamma i w : EReal)) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ (((1 / 2 : ℝ) * (w 0) ^ 2 : ℝ) : EReal)) := by
    rw [hhat_eq i]
  obtain ⟨hfin, hess, hloc, hord⟩ := quad_conj_all_props 1 zero_lt_one
  have hint_eq (i : Fin 2) : intDomConj quadL1Problem MA.gamma i = Set.univ := by
    rw [intDomConj_def, effDomConj_def, hconj_eq i]
    have hdom : {y : EuclideanSpace ℝ (Fin 1) |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ (((1 / 2 : ℝ) * (w 0) ^ 2 : ℝ) : EReal)) y ≠ ⊤} =
        Set.univ := Set.eq_univ_of_forall hfin
    rw [hdom, interior_univ]
  let OCA : OrderConjugateAssumptions quadL1Problem MA :=
    { conj_essSmooth := fun i ↦ by rw [hconj_eq i]; exact hess
      intDom_nonempty := fun i ↦ by rw [hint_eq i]; exact Set.univ_nonempty
      gradConj_locLip := fun i ↦ by rw [hint_eq i, hconj_eq i]; exact hloc
      gradConj_semismooth := fun i z _ ↦ by rw [hconj_eq i]; exact (hord z).isSemismoothWrtAt
      nu := 1
      nu_pos := zero_lt_one
      nu_le_one := le_rfl
      prox_orderSemismooth := fun α hα x ↦ isOrderSemismoothWrtAt_quadL1Phi hα x
      gradConj_orderSemismooth := fun i z _ ↦ by rw [hconj_eq i]; exact hord z }
  have hf_conv : ConvexOn ℝ Set.univ (fFull quadL1Problem) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [fFull_apply, Nat.cast_ofNat, smul_eq_mul]
    have h0 := (half_norm_sq_fin1_props 1 zero_lt_one).2.1.2
      (Set.mem_univ ((quadL1Problem.A 0).toEuclideanLin x))
      (Set.mem_univ ((quadL1Problem.A 0).toEuclideanLin y)) ha hb hab
    have h1 := (half_norm_sq_fin1_props 1 zero_lt_one).2.1.2
      (Set.mem_univ ((quadL1Problem.A 1).toEuclideanLin x))
      (Set.mem_univ ((quadL1Problem.A 1).toEuclideanLin y)) ha hb hab
    simp only [smul_eq_mul] at h0 h1
    simp only [map_add, map_smul]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [quadL1Problem] at h0 h1 ⊢
    linarith
  have hpsi_sc : IsStrongConvexObj quadL1Problem 1 := by
    rw [isStrongConvexObj_iff, TauCeti.isStrongConvexEReal_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [psiObj_apply]
      change ((fFull quadL1Problem x +
        (∑ j : Fin 2, |x j| + (1 / 2 : ℝ) * ‖x‖ ^ 2) : ℝ) : EReal) ≠ ⊥
      exact EReal.coe_ne_bot _
    · rw [strongConvexOn_iff_convex]
      have hdom : {x : EuclideanSpace ℝ (Fin 2) | psiObj quadL1Problem x ≠ ⊤} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ by
          simp only [Set.mem_ofPred_eq, psiObj_apply, quadL1Problem_phi, quadL1Phi_apply,
            ← EReal.coe_add, ne_eq, EReal.coe_ne_top, not_false_eq_true]
      rw [hdom]
      have hsc_phi := (TauCeti.isStrongConvexEReal_iff.1
        (quadL1Phi_proper_convex_lsc (n := 2)).2.2.2).2
      have hdom_phi : {x : EuclideanSpace ℝ (Fin 2) | quadL1Phi (n := 2) x ≠ ⊤} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
      rw [strongConvexOn_iff_convex, hdom_phi] at hsc_phi
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hf_xy := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hphi_xy := hsc_phi.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hpsi_eq (z : EuclideanSpace ℝ (Fin 2)) :
          (psiObj quadL1Problem z).toReal = fFull quadL1Problem z + (quadL1Phi z).toReal := by
        rw [psiObj_apply, quadL1Problem_phi, quadL1Phi_apply, ← EReal.coe_add, EReal.toReal_coe,
          EReal.toReal_coe]
      dsimp only
      rw [hpsi_eq, hpsi_eq, hpsi_eq]
      simp only [smul_eq_mul] at hf_xy
      simp only [quadL1Phi_apply, EReal.toReal_coe, smul_eq_mul] at hphi_xy ⊢
      linarith
  have hLip1 : TauCeti.HasLipschitzGrad 1 (fFull quadL1Problem) (gradFFull quadL1Problem) := by
    have hbase := (hasLipschitzGrad_fFull MA).1
    have hl_le : (2 : ℝ)⁻¹ * ∑ i : Fin 2, (MA.L i : ℝ) * ‖quadL1Problem.A i‖ ^ 2 ≤ 1 := by
      rw [Fin.sum_univ_two]
      have hA0 : ‖quadL1Problem.A 0‖ ≤ 1 := norm_quadL1_A 0
      have hA1 : ‖quadL1Problem.A 1‖ ≤ 1 := norm_quadL1_A 1
      simp only [MA, NNReal.coe_one, one_mul]
      nlinarith [norm_nonneg (quadL1Problem.A 0), norm_nonneg (quadL1Problem.A 1)]
    exact hbase.mono hl_le
  have hmetric : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, (fullM quadL1Problem MA.gamma).toEuclideanLin v⟫_ℝ ≤ (1 - 1) * ‖v‖ ^ 2 := fun v ↦ by
    have hM0 : fullM quadL1Problem MA.gamma = 0 := by
      ext i j
      simp [fullM_apply, MA]
    rw [hM0]
    simp
  exact ⟨MA, OCA, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hLip1,
    (quadL1Phi_proper_convex_lsc (n := 2)).2.2.2, hpsi_sc, hmetric, hint_eq,
    fun x ↦ MA.psi_lower x (EReal.coe_ne_top _), by
    simp [psiObjReal_apply, fFull_apply, quadL1Problem]⟩

/-- Unconditional non-degenerate joint witness inhabiting both `weaklyConvex_snspp_convergence`
(`thm:general_case`) and `weaklyConvex_snspp_rate` (`cor:general_case_rate`) on `quadL1Problem`
(`N = 2, n = 2, A₀ ≠ 0, A₁ ≠ 0, x₀ ≠ 0`). -/
theorem exists_nondegenerate_weaklyConvex_witness :
    ∃ (MA : MainAssumptions quadL1Problem) (CA : ConjugateAssumptions quadL1Problem MA)
      (PMeas : Measure (ℕ → (Fin 1 → Fin 2))) (_ : IsProbabilityMeasure PMeas)
      (run : SNSPPProcess quadL1Problem MA 1 zero_lt_one (fun _ _ ↦ (1 / 16 : ℝ≥0))
        (fun _ _ ↦ by norm_num) 1 zero_lt_one (by norm_num) .optionI PMeas
        (snsppFiltration 1 2)),
      quadL1Problem.A 0 ≠ 0 ∧ quadL1Problem.A 1 ≠ 0 ∧ run.x0 ≠ 0 ∧
      Tendsto (fun s ↦ ∫ ω, ‖fNat (gradFFull quadL1Problem) quadL1Problem.phi
        (run.xInner s 0 ω)‖ ∂PMeas) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂PMeas, Tendsto (fun s ↦ ‖fNat (gradFFull quadL1Problem) quadL1Problem.phi
        (run.xInner s 0 ω)‖) atTop (𝓝 0)) ∧
      ∀ S : ℕ,
        ∫ p : (ℕ → (Fin 1 → Fin 2)) × (Fin (S + 1) × Fin 1),
          ‖naturalResidual (gradFFull quadL1Problem) quadL1Problem.phi (1 / 16 : ℝ≥0)
            (run.xInner p.2.1 p.2.2 p.1)‖ ^ 2
          ∂(PMeas.prod ((ProbabilityTheory.uniformFinMeasure (S + 1) (Nat.succ_pos S)).prod
            (ProbabilityTheory.uniformFinMeasure 1 le_rfl))) ≤
          2 * ((1 / 16 : ℝ≥0) : ℝ) * (psiObjReal quadL1Problem run.x0 - MA.psiStar) /
            ((1 - (1 / 2 : ℝ)) ^ 3 * (1 : ℝ) * ((S : ℝ) + 1)) := by
  obtain ⟨MA, OCA, _, hL_one, hgamma, hLip1, _, _, _, _, _, _⟩ := quadL1_assumptions
  let PMeas := MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling 1 2)
  have : IsProbabilityMeasure PMeas :=
    isProbabilityMeasure_infinitePi_uniformWithReplacement quadL1Problem.N_pos
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx0 : quadL1Problem.phi x0 ≠ ⊤ := EReal.coe_ne_top _
  let run := mkExactSNSPPProcess quadL1Problem MA OCA.toConjugateAssumptions 1 zero_lt_one
    (fun _ _ ↦ (1 / 16 : ℝ≥0)) (fun _ _ ↦ by norm_num) 1 zero_lt_one (by norm_num) .optionI
    x0 hx0 (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl)
  have hA0 : quadL1Problem.A 0 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [quadL1Problem] at this
  have hA1 : quadL1Problem.A 1 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 1; simp [quadL1Problem] at this
  have hx0_ne : run.x0 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [run, x0] at this
  have hmBar0 : mBar quadL1Problem MA = 0 := by
    rw [mBar_def]
    have hsup : (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i : Fin 2 ↦ MA.gamma i) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hgamma i).le) ?_
      rw [← hgamma 0]; exact Finset.le_sup' (f := fun i : Fin 2 ↦ MA.gamma i) (Finset.mem_univ 0)
    rw [hsup, zero_mul]
  have hlBar_le : lBar quadL1Problem MA ≤ 1 := by
    rw [lBar_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hAi : ‖quadL1Problem.A i‖ ≤ 1 := norm_quadL1_A i
    have hL1 : (MA.L i : ℝ) = 1 := by rw [hL_one i, NNReal.coe_one]
    rw [hL1, one_mul]
    nlinarith [norm_nonneg (quadL1Problem.A i)]
  have hstep_sz : ((1 / 16 : ℝ≥0) : ℝ) *
      max (2 * (1 : ℝ) + mBar quadL1Problem MA)
        ((1 + (1 : ℝ) / Real.sqrt (2 * (1 : ℝ))) * lBar quadL1Problem MA +
          max 1 (mBar quadL1Problem MA)) ≤ 1 / 2 := by
    rw [hmBar0]
    have hl_nn : 0 ≤ lBar quadL1Problem MA := lBar_nonneg MA
    have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have hdiv : (1 : ℝ) / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsqrt (by positivity)
    have hmax : max (2 * (1 : ℝ) + 0) ((1 + 1 / Real.sqrt 2) * lBar quadL1Problem MA +
        max 1 0) ≤ 3 := by
      refine max_le (by norm_num) ?_
      have h1 : (1 + 1 / Real.sqrt 2) * lBar quadL1Problem MA ≤ 2 * 1 :=
        mul_le_mul (by linarith) hlBar_le hl_nn (by norm_num)
      have h2 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
      linarith
    have hmul : ((1 / 16 : ℝ≥0) : ℝ) *
        max (2 * (1 : ℝ) + 0)
          ((1 + 1 / Real.sqrt 2) * lBar quadL1Problem MA + max 1 0) ≤ 1 / 2 := by
      have h16 : (0 : ℝ) ≤ ((1 / 16 : ℝ≥0) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hmax h16
      norm_num at this ⊢
      linarith
    simpa using hmul
  have hconv := weaklyConvex_snspp_convergence MA OCA.toConjugateAssumptions hLip1 zero_lt_one
    (fun _ _ ↦ (by norm_num : (0 : ℝ≥0) < 1 / 16)) zero_lt_one (by norm_num) run
    (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (ηBar := 1 / 2) ⟨by norm_num, by norm_num⟩
    (fun _ _ ↦ ⟨by norm_num, by simpa using hstep_sz⟩)
    (fun hsum ↦ by
      have h0 := hsum.tendsto_atTop_zero
      have hne : Tendsto (fun _ : ℕ ↦ ((1 / 16 : ℝ≥0) : ℝ)) atTop (𝓝 ((1 / 16 : ℝ≥0) : ℝ)) :=
        tendsto_const_nhds
      have heq := tendsto_nhds_unique h0 hne
      norm_num at heq)
    (by simp)
  have hrate (S : ℕ) := (weaklyConvex_snspp_rate MA OCA.toConjugateAssumptions hLip1 zero_lt_one
    (α₀ := 1 / 16) (by norm_num) zero_lt_one (by norm_num) run (fun _ _ ↦ 0)
    (fun _ _ _ ↦ rfl) (ηBar := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by simpa using hstep_sz) S).2
  exact ⟨MA, OCA.toConjugateAssumptions, PMeas, inferInstance, run, hA0, hA1, hx0_ne,
    (hconv 0 zero_lt_one).1, (hconv 0 zero_lt_one).2, fun S ↦ by
      dsimp only [PMeas]
      simpa [uniformWithReplacementSampling_def] using hrate S⟩

/-- Unconditional non-degenerate joint witness inhabiting both
`stronglyConvex_snspp_iterate_convergence` (`thm:str_convex_case`, Option I) and
`stronglyConvex_snspp_obj_convergence` (`thm:str_convex_case_obj`, Option II) on `quadL1Problem`
(`N = 2, n = 2, μ_φ = 1, μ = 1`). -/
theorem exists_nondegenerate_stronglyConvex_witness :
    ∃ (MA : MainAssumptions quadL1Problem) (CA : ConjugateAssumptions quadL1Problem MA)
      (PMeas : Measure (ℕ → (Fin 1 → Fin 2))) (_ : IsProbabilityMeasure PMeas)
      (runI : SNSPPProcess quadL1Problem MA 1 zero_lt_one (fun _ _ ↦ (1 / 32 : ℝ≥0))
        (fun _ _ ↦ by norm_num) 1 zero_lt_one (by norm_num) .optionI PMeas
        (snsppFiltration 1 2))
      (m₀ : ℕ) (δ₀ : ℝ), 0 < m₀ ∧ 0 < δ₀ ∧
      quadL1Problem.A 0 ≠ 0 ∧ quadL1Problem.A 1 ≠ 0 ∧ runI.x0 ≠ 0 ∧
      Tendsto (fun s ↦ ∫ ω, ‖runI.xTilde s ω - 0‖ ^ 2 ∂PMeas) atTop (𝓝 0) ∧
      ∀ (innerLen : ℕ) (innerLen_pos : 0 < innerLen), m₀ ≤ innerLen →
        ∃ (runII : SNSPPProcess quadL1Problem MA innerLen innerLen_pos
            (fun _ _ ↦ (1 / 32 : ℝ≥0)) (fun _ _ ↦ by norm_num) 1 zero_lt_one (by norm_num)
            .optionII PMeas (snsppFiltration 1 2)),
          Tendsto (fun s ↦ ∫ ω, (psiObjReal quadL1Problem (runII.xTilde s ω) -
            psiObjReal quadL1Problem 0) ∂PMeas) atTop (𝓝 0) := by
  obtain ⟨MA, OCA, _, hL_one, hgamma, hLip1, hphi_sc, hpsi_sc, hmetric, _, hpsi_nn, hpsi0⟩ :=
    quadL1_assumptions
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (quadL1Problem.f i) := fun _ ↦
    (half_norm_sq_fin1_props 1 zero_lt_one).2.1
  have hx0_min : IsMinOn (psiObjReal quadL1Problem)
      {z : EuclideanSpace ℝ (Fin 2) | quadL1Problem.phi z ≠ ⊤} 0 :=
    fun z _ ↦ hpsi0 ▸ hpsi_nn z
  have hlBar_le : lBar quadL1Problem MA ≤ 1 := by
    rw [lBar_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hAi : ‖quadL1Problem.A i‖ ≤ 1 := norm_quadL1_A i
    rw [hL_one i, NNReal.coe_one, one_mul]
    nlinarith [norm_nonneg (quadL1Problem.A i)]
  let PMeas := MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformWithReplacementSampling 1 2)
  have : IsProbabilityMeasure PMeas :=
    isProbabilityMeasure_infinitePi_uniformWithReplacement quadL1Problem.N_pos
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx0_dom : quadL1Problem.phi x0 ≠ ⊤ := EReal.coe_ne_top _
  let runI := mkExactSNSPPProcess quadL1Problem MA OCA.toConjugateAssumptions 1 zero_lt_one
    (fun _ _ ↦ (1 / 32 : ℝ≥0)) (fun _ _ ↦ by norm_num) 1 zero_lt_one (by norm_num) .optionI
    x0 hx0_dom (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl)
  have hA0 : quadL1Problem.A 0 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [quadL1Problem] at this
  have hA1 : quadL1Problem.A 1 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 1; simp [quadL1Problem] at this
  have hx0_ne : runI.x0 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [runI, x0] at this
  have hα_le_it : ((1 / 32 : ℝ≥0) : ℝ) *
      ((1 : ℝ) + Real.sqrt (2 / (1 : ℝ)) * (1 : ℝ) * lBar quadL1Problem MA) ≤ 1 := by
    have hl_nn : 0 ≤ lBar quadL1Problem MA := lBar_nonneg MA
    have hsqrt : Real.sqrt (2 / (1 : ℝ)) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hmul : Real.sqrt (2 / (1 : ℝ)) * (1 : ℝ) * lBar quadL1Problem MA ≤ 2 * 1 := by
      have := mul_le_mul hsqrt hlBar_le hl_nn (by norm_num)
      linarith
    norm_num at hmul ⊢
    linarith
  have hit := (stronglyConvex_snspp_iterate_convergence MA OCA.toConjugateAssumptions hLip1
    zero_le_one zero_lt_one hphi_sc hpsi_sc (EReal.coe_ne_top _) hx0_min hmetric zero_lt_one
    (α := 1 / 32) (by norm_num) zero_lt_one (by norm_num) (by simpa using hα_le_it) runI
    (δ := fun s : ℕ ↦ 1 / ((s : ℝ) + 1)) (fun s ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun s k ω _ ↦ by rw [mkExactSNSPPProcess_tol]; positivity)).2
  have hα_le_obj : ((1 / 32 : ℝ≥0) : ℝ) *
      (1 + (lBar quadL1Problem MA / (1 : ℝ)) * (4 / (1 - 2 * (1 / 4 : ℝ)) + 3)) ≤ 1 := by
    have hl_nn : 0 ≤ lBar quadL1Problem MA := lBar_nonneg MA
    norm_num; linarith
  obtain ⟨m₀, δ₀, hm₀, hδ₀, hobj⟩ := stronglyConvex_snspp_obj_convergence MA hf_conv hgamma hLip1
    zero_lt_one hpsi_sc (EReal.coe_ne_top _) hx0_min (α := 1 / 32) (by norm_num) zero_lt_one
    (by norm_num) (θ := 1 / 4) ⟨by norm_num, by norm_num⟩ (by simpa using hα_le_obj)
  refine ⟨MA, OCA.toConjugateAssumptions, PMeas, inferInstance, runI, m₀, δ₀, hm₀, hδ₀,
    hA0, hA1, hx0_ne, hit, fun innerLen innerLen_pos hm_ge ↦ ?_⟩
  let runII := mkExactSNSPPProcess quadL1Problem MA OCA.toConjugateAssumptions innerLen
    innerLen_pos (fun _ _ ↦ (1 / 32 : ℝ≥0)) (fun _ _ ↦ by norm_num) 1 zero_lt_one (by norm_num)
    .optionII x0 hx0_dom (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl)
  let δSeq : ℕ → ℝ := fun s ↦ min δ₀ (1 / ((s : ℝ) + 1))
  have hδSeq_pos : ∀ s, 0 < δSeq s := fun s ↦ lt_min hδ₀ (by positivity)
  have hδSeq_le : ∀ s, δSeq s ≤ δ₀ := fun s ↦ min_le_left _ _
  exact ⟨runII, (hobj innerLen innerLen_pos hm_ge runII hδSeq_pos hδSeq_le
    (fun s k ω _ ↦ by rw [mkExactSNSPPProcess_tol]; positivity)).2.2⟩

/-- Unconditional non-degenerate joint witness inhabiting `ssn_subprob_convergence`,
`ssn_subprob_order_convergence` (`ν = 1`), `ssn_subprob_convergence_univ`, and
`exists_iter_norm_subprobV_le` (`alg:semismooth_newton`, `thm:ssn_convergence`) on `quadL1Problem`
with `A₀ ≠ 0`, `A₁ ≠ 0`, `x ≠ 0`, and `hatXi ≠ 0`. -/
theorem exists_nondegenerate_ssn_subprob_witness :
    ∃ (MA : MainAssumptions quadL1Problem) (OCA : OrderConjugateAssumptions quadL1Problem MA)
      (κ : Fin 1 → Fin 2) (x v : EuclideanSpace ℝ (Fin 2))
      (ξ d : ℕ → PiLp 2 (fun _j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))
      (W : ℕ → PiLp 2 (fun _j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        PiLp 2 (fun _j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))),
      OCA.nu = 1 ∧
      quadL1Problem.A 0 ≠ 0 ∧ quadL1Problem.A 1 ≠ 0 ∧ x ≠ 0 ∧
      (∀ j, W j ∈ hatSurrogateJac quadL1Problem MA.gamma 1 κ x v (ξ j)) ∧
      (∀ j, ‖(W j + ((1 / 2 : ℝ) * min (1 / 2)
          ‖subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖) •
          ContinuousLinearMap.id ℝ
            (PiLp 2 (fun _j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))) (d j) +
        subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖ ≤
        min (1 / 2) (‖subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖ ^ (1 + (1 : ℝ)))) ∧
      (∀ j, ⟪(W j + ((1 / 2 : ℝ) * min (1 / 2)
          ‖subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖) •
          ContinuousLinearMap.id ℝ
            (PiLp 2 (fun _j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))) (d j) +
        subprobV quadL1Problem MA.gamma 1 κ x v (ξ j), d j⟫_ℝ ≤ 0) ∧
      (∀ j, ξ (j + 1) = ξ j + (1 / 2 : ℝ) ^ (subprobArmijoExp quadL1Problem MA.gamma 1 κ x v
        (1 / 4) (1 / 2) (ξ j) (d j)) • d j) ∧
      ∃! hatXi, hatXi ∈ domainD quadL1Problem MA.gamma κ ∧
        hatXi ≠ 0 ∧
        subprobV quadL1Problem MA.gamma 1 κ x v hatXi = 0 ∧
        (∀ j, ξ j ∈ domainD quadL1Problem MA.gamma κ) ∧
        Tendsto ξ atTop (𝓝 hatXi) ∧
        (∀ᶠ j in atTop, ξ (j + 1) = ξ j + d j) ∧
        (fun j ↦ ‖ξ (j + 1) - hatXi‖) =O[atTop]
          (fun j ↦ ‖ξ j - hatXi‖ ^ (1 + min (1 : ℝ) OCA.nu)) := by
  obtain ⟨MA, OCA, hnu, _, hgamma, _, _, _, _, hint_eq, _, _⟩ := quadL1_assumptions
  let κ : Fin 1 → Fin 2 := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let v : EuclideanSpace ℝ (Fin 2) := 0
  have hdom_univ : domainD quadL1Problem MA.gamma κ = Set.univ := by
    ext ζ
    simp only [mem_domainD_iff, hint_eq (κ _), Set.mem_univ, implies_true]
  obtain ⟨hatXi, ⟨hhat_dom, _, hhat_V0, _⟩, _⟩ :=
    existsUnique_minimizer_subprobUEreal MA OCA.toConjugateAssumptions zero_lt_one zero_lt_one
      κ x v
  have hhat_ne : hatXi ≠ 0 := by
    intro h0
    have hV : (subprobV quadL1Problem MA.gamma 1 κ x v hatXi 0) 0 = 0 := by
      rw [hhat_V0]; rfl
    have hγ0 : MA.gamma 0 = 0 := hgamma 0
    rw [subprobV_apply, h0, PiLp.zero_apply] at hV
    have hgrad0 : (gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w : EuclideanSpace ℝ (Fin 1) ↦
            (((1 / 2 : ℝ) * (w 0) ^ 2 : ℝ) : EReal)) y).toReal) 0) 0 = 0 := by
      have hconj : (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
            (fun w : EuclideanSpace ℝ (Fin 1) ↦
              (((1 / 2 : ℝ) * (w 0) ^ 2 : ℝ) : EReal)) y).toReal) =
          fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 := by
        ext y
        rw [(half_norm_sq_fin1_props 1 zero_lt_one).2.2 y, EReal.toReal_coe]
        ring
      rw [hconj]
      have hd0 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
        refine (hd0.comp_hasFDerivAt 0 projFin1.hasFDerivAt).congr_fderiv ?_
        ext u
        simp
      rw [hfd.hasGradientAt.gradient, map_zero]
      rfl
    have hz0 : subprobZ quadL1Problem 1 κ x v 0 = x := by
      simp [subprobZ_apply, x, v]
    have hprox0 : TauCeti.proximalMap quadL1Problem.phi 1 x =
        WithLp.toLp 2 ![1 / 2, 1 / 2] := by
      rw [quadL1Problem_phi, proximalMap_quadL1Phi zero_lt_one x]
      ext i
      fin_cases i <;>
        simp [EuclideanSpace.softThreshold_apply, Real.softThreshold_def, x] <;> norm_num
    rw [hz0, hprox0] at hV
    have hhat0 : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        (hatFI quadL1Problem MA.gamma (κ 0) w : EReal)) =
        fun w : EuclideanSpace ℝ (Fin 1) ↦ (((1 / 2 : ℝ) * (w 0) ^ 2 : ℝ) : EReal) := by
      ext w; simp [hatFI_apply, quadL1Problem_f, κ, hγ0]
    have hA_eval : ((quadL1Problem.A (κ 0)).toEuclideanLin
        (WithLp.toLp 2 ![1 / 2, 1 / 2])) 0 = 1 / 2 := by
      change (((quadL1Problem.A 0).toEuclideanLin (WithLp.toLp 2 ![1 / 2, 1 / 2])).ofLp) 0 = 1 / 2
      simp [quadL1Problem_A]
    rw [hhat0, PiLp.sub_apply, hgrad0, hA_eval] at hV
    norm_num at hV
  have husc := (subprobV_isSemismoothWrtAt MA OCA.toConjugateAssumptions zero_lt_one zero_lt_one
    κ x v hhat_dom).2.1.2 1 zero_lt_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 husc
  obtain ⟨W₀, hW₀⟩ := (hball (Metric.mem_ball_self hr)).1
  let ξ : ℕ → PiLp 2 (fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) := fun _ ↦ hatXi
  let d : ℕ → PiLp 2 (fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) := fun _ ↦ 0
  let W : ℕ → PiLp 2 (fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      PiLp 2 (fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) := fun _ ↦ W₀
  have hres : ∀ j, ‖(W j + ((1 / 2 : ℝ) * min (1 / 2)
      ‖subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖) •
      ContinuousLinearMap.id ℝ
        (PiLp 2 (fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))) (d j) +
    subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖ ≤
    min (1 / 2) (‖subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖ ^ (1 + (1 : ℝ))) := fun j ↦ by
    simp [W, d, ξ, hhat_V0]
  have hgal : ∀ j, ⟪(W j + ((1 / 2 : ℝ) * min (1 / 2)
      ‖subprobV quadL1Problem MA.gamma 1 κ x v (ξ j)‖) •
      ContinuousLinearMap.id ℝ
        (PiLp 2 (fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))) (d j) +
    subprobV quadL1Problem MA.gamma 1 κ x v (ξ j), d j⟫_ℝ ≤ 0 := fun j ↦ by
    simp [W, d, ξ, hhat_V0]
  have hstep : ∀ j, ξ (j + 1) = ξ j + (1 / 2 : ℝ) ^ (subprobArmijoExp quadL1Problem MA.gamma 1
      κ x v (1 / 4) (1 / 2) (ξ j) (d j)) • d j := fun j ↦ by
    simp [ξ, d]
  obtain ⟨hatXi', hmain, huniq⟩ := ssn_subprob_order_convergence MA OCA zero_lt_one zero_lt_one
    κ x v (γHat := 1 / 4) (η := 1 / 2) (ρ := 1 / 2) (τ := 1) (τ₁ := 1 / 2) (τ₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    hhat_dom (fun _ _ ↦ by rw [hdom_univ]; exact Set.mem_univ _) (fun _ ↦ hW₀) hres hgal hstep
  have hhat_eq : hatXi' = hatXi := (huniq hatXi ⟨hhat_dom, hhat_V0, fun _ ↦ hhat_dom,
    tendsto_const_nhds, .of_forall fun _ ↦ (add_zero _).symm, by simp⟩).symm
  have hA0 : quadL1Problem.A 0 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [quadL1Problem] at this
  have hA1 : quadL1Problem.A 1 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 1; simp [quadL1Problem] at this
  have hx_ne : x ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [x] at this
  refine ⟨MA, OCA, κ, x, v, ξ, d, W, hnu, hA0, hA1, hx_ne, fun _ ↦ hW₀, hres, hgal, hstep,
    hatXi, ⟨hhat_dom, hhat_ne, hhat_V0, fun _ ↦ hhat_dom, tendsto_const_nhds,
      .of_forall fun _ ↦ (add_zero _).symm, hhat_eq ▸ hmain.2.2.2.2.2⟩,
    fun η' hη' ↦ (huniq η' ⟨hη'.1, hη'.2.2.1, hη'.2.2.2.1, hη'.2.2.2.2.1, hη'.2.2.2.2.2.1,
      hη'.2.2.2.2.2.2⟩).trans hhat_eq⟩

end JointWitnesses

/-! ### Part C: In-Problem Subproblem Counterexample (`alg:semismooth_newton`) -/

section SubproblemCounterexample

/-- Whenever `ξ ∈ domainD` and `0 < ⟪𝒱(ξ), d⟫`, convexity of `𝒰` on `domainD` implies that
every candidate Armijo step `ξ + ρ ^ ℓ • d ∈ domainD` (`γHat < 1`) strictly violates the Armijo
sufficient-decrease inequality (`alg:semismooth_newton`, `spp_article.tex:450-454`). -/
theorem subprobArmijo_fails_of_inner_pos {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    {α : ℝ≥0} (hα : 0 < α) (hb : 0 < b) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n)) {γHat ρ : ℝ} (hρ0 : 0 < ρ) (hγHat1 : γHat < 1)
    {ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) (hasc : 0 < ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ)
    (ℓ : ℕ) (hstep_dom : ξ + ρ ^ ℓ • d ∈ domainD P MA.gamma κ) :
    subprobU P MA.gamma α κ x v ξ +
      γHat * ρ ^ ℓ * ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ <
      subprobU P MA.gamma α κ x v (ξ + ρ ^ ℓ • d) := by
  have hsc : StrongConvexOn (domainD P MA.gamma κ) (muStar MA)
      (subprobU P MA.gamma α κ x v) := by
    have hsc_e := (subprobUEreal_isStrongConvexEReal MA hα κ x v).2
    refine ⟨convex_domainD MA κ, fun u hu w hw a c ha hc hac ↦ ?_⟩
    have h1 := hsc_e.2
      ((subprobUEreal_ne_top_iff P MA.gamma α κ x v u).2.mpr
        (domainD_subset_effDomainE P MA.gamma κ hu))
      ((subprobUEreal_ne_top_iff P MA.gamma α κ x v w).2.mpr
        (domainD_subset_effDomainE P MA.gamma κ hw))
      ha hc hac
    simpa only [subprobU_def] using h1
  have hfd := (hasGradientAt_subprobU MA CA hα hb κ x v hξ).hasFDerivAt.hasFDerivWithinAt
    (s := domainD P MA.gamma κ)
  have hsub := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hξ hstep_dom hfd
  rw [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply, real_inner_smul_right] at hsub
  have hsq_nn : 0 ≤ (muStar MA / 2) * ‖ρ ^ ℓ • d‖ ^ 2 := by
    positivity [(muStar_pos MA).le]
  have hpow_pos : 0 < ρ ^ ℓ := pow_pos hρ0 ℓ
  have hmul_pos : 0 < ρ ^ ℓ * ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ :=
    mul_pos hpow_pos hasc
  nlinarith

/-- Concrete `CompositeProblem 2 1 (fun _ ↦ 1)` (`f₀(z) = (2/3) z²`, `f₁(z) = (2/399) z²`,
`A₀ = 0`, `A₁ = 0`, `φ ≡ 0`) demonstrating that the regularized linear residual condition
`‖(W + η_j I) d + 𝒱(ξ)‖ ≤ min η ‖𝒱(ξ)‖^{1 + τ}` in Algorithm 4.1 (`alg:semismooth_newton`,
`spp_article.tex:449`) can hold with `0 < ⟪𝒱(ξ), d⟫` (an ascent direction for `𝒰`), causing
Armijo line search to fail at every exponent `ℓ : ℕ` unless CG Galerkin orthogonality
`⟪(W + η_j I) d + 𝒱(ξ), d⟫ ≤ 0` is enforced. -/
theorem exists_compositeProblem_ssn_residual_ascent :
    ∃ (P : CompositeProblem 2 1 (fun _ ↦ 1)) (MA : MainAssumptions P)
      (OCA : OrderConjugateAssumptions P MA)
      (κ : Fin 2 → Fin 2) (x v : EuclideanSpace ℝ (Fin 1))
      (ξ d : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))
      (W : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))),
      OCA.nu = 1 ∧
      ξ ∈ domainD P MA.gamma κ ∧
      W ∈ hatSurrogateJac P MA.gamma 1 κ x v ξ ∧
      ‖(W + ((1 / 2 : ℝ) * min (1 / 2) ‖subprobV P MA.gamma 1 κ x v ξ‖) •
          ContinuousLinearMap.id ℝ
            (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) d +
        subprobV P MA.gamma 1 κ x v ξ‖ ≤
        min (1 / 2) (‖subprobV P MA.gamma 1 κ x v ξ‖ ^ (1 + (1 : ℝ))) ∧
      0 < ⟪subprobV P MA.gamma 1 κ x v ξ, d⟫_ℝ ∧
      ∀ ℓ : ℕ, subprobU P MA.gamma 1 κ x v ξ +
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ⟪subprobV P MA.gamma 1 κ x v ξ, d⟫_ℝ <
        subprobU P MA.gamma 1 κ x v (ξ + (1 / 2 : ℝ) ^ ℓ • d) := by
  let a : Fin 2 → ℝ := ![4 / 3, 4 / 399]
  have ha_pos : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  let P : CompositeProblem 2 1 (fun _ ↦ 1) :=
    { N_pos := by norm_num
      A := fun _ ↦ 0
      f := fun i z ↦ (a i / 2) * (z 0) ^ 2
      gradF := fun i z ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a i * z 0
      f_hasFDerivAt := fun i z ↦ (half_norm_sq_fin1_props (a i) (ha_pos i)).1.hasFDerivAt z
      gradF_continuous := fun i ↦ (half_norm_sq_fin1_props (a i) (ha_pos i)).1.continuous_grad
      phi := fun _ ↦ 0
      phi_proper := TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
      phi_convex := fun p hp q hq c₁ c₂ hc₁ hc₂ _ ↦ by
        simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
        exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg hc₁ (EReal.coe_nonneg.1 hp))
          (mul_nonneg hc₂ (EReal.coe_nonneg.1 hq)))
      phi_lsc := continuous_const.lowerSemicontinuous }
  have hprox_zero (α : ℝ≥0) (hα : 0 < α) :
      TauCeti.proximalMap P.phi α = id := by
    funext z
    exact (TauCeti.proximalMap_eq_self_iff_isMinOn P.phi_proper P.phi_convex P.phi_lsc hα z).2
      (fun _ _ ↦ (le_rfl : (0 : EReal) ≤ 0))
  let MA : MainAssumptions P :=
    { L := fun i ↦ ⟨a i, (ha_pos i).le⟩
      gamma := fun _ ↦ 0
      L_add_gamma_pos := fun i ↦ by
        change 0 < a i + 0; rw [add_zero]; exact ha_pos i
      gamma_nonneg := fun _ ↦ le_rfl
      f_smooth := fun i ↦ (half_norm_sq_fin1_props (a i) (ha_pos i)).1
      f_weakConvex := fun i ↦
        NonsmoothOptimization.isWeaklyConvex_iff.2
          (by simpa using (half_norm_sq_fin1_props (a i) (ha_pos i)).2.1)
      psiStar := 0
      psi_lower := fun x _ ↦ by
        rw [psiObjReal_apply, fFull_apply]
        have hf : 0 ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, P.f i ((P.A i).toEuclideanLin x) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
            simp only [P]; positivity [(ha_pos i).le])
        have hphi : (P.phi x).toReal = 0 := by simp [P]
        linarith
      prox_semismooth := fun α hα z ↦ by
        rw [hprox_zero α hα]
        have hcj : VariationalAnalysis.clarkeJacobian
            (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
            fun _ ↦ {ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))} := by
          ext y M; rw [contDiff_id.contDiffAt.clarkeJacobian_eq_singleton, fderiv_id]
        rw [hcj]
        convert (Optimization.isOrderSemismoothWrtAt_affine zero_lt_one
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 z).isSemismoothWrtAt using 2
        ext y; simp }
  have hhat_eq (i : Fin 2) :
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ (hatFI P MA.gamma i w : EReal)) =
        fun w ↦ (((a i / 2) * (w 0) ^ 2 : ℝ) : EReal) := by
    ext w; simp [hatFI_apply, P, MA]
  have hconj_eq (i : Fin 2) :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ (((a i / 2) * (w 0) ^ 2 : ℝ) : EReal)) := by
    rw [hhat_eq i]
  have hint_eq (i : Fin 2) : intDomConj P MA.gamma i = Set.univ := by
    rw [intDomConj_def, effDomConj_def, hconj_eq i]
    have hdom : {y : EuclideanSpace ℝ (Fin 1) |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ (((a i / 2) * (w 0) ^ 2 : ℝ) : EReal)) y ≠ ⊤} =
        Set.univ :=
      Set.eq_univ_of_forall (quad_conj_all_props (a i) (ha_pos i)).1
    rw [hdom, interior_univ]
  let OCA : OrderConjugateAssumptions P MA :=
    { conj_essSmooth := fun i ↦ by
        rw [hconj_eq i]; exact (quad_conj_all_props (a i) (ha_pos i)).2.1
      intDom_nonempty := fun i ↦ by rw [hint_eq i]; exact Set.univ_nonempty
      gradConj_locLip := fun i ↦ by
        rw [hint_eq i, hconj_eq i]; exact (quad_conj_all_props (a i) (ha_pos i)).2.2.1
      gradConj_semismooth := fun i z _ ↦ by
        rw [hconj_eq i]; exact ((quad_conj_all_props (a i) (ha_pos i)).2.2.2 z).isSemismoothWrtAt
      nu := 1
      nu_pos := zero_lt_one
      nu_le_one := le_rfl
      prox_orderSemismooth := fun α hα z ↦ by
        rw [hprox_zero α hα]
        have hcj : VariationalAnalysis.clarkeJacobian
            (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
            fun _ ↦ {ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))} := by
          ext y M; rw [contDiff_id.contDiffAt.clarkeJacobian_eq_singleton, fderiv_id]
        rw [hcj]
        convert Optimization.isOrderSemismoothWrtAt_affine zero_lt_one
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 z using 2
        ext y; simp
      gradConj_orderSemismooth := fun i z _ ↦ by
        rw [hconj_eq i]; exact (quad_conj_all_props (a i) (ha_pos i)).2.2.2 z }
  let κ : Fin 2 → Fin 2 := fun j ↦ j
  let ξ : PiLp 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1 / 6], WithLp.toLp 2 ![4 / 399]]
  let d : PiLp 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![-1 / 100]]
  have hgrad_conj (j : Fin 2) :
      gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) y).toReal) =
        fun y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (2 * a (κ j))⁻¹ * 2 * y 0 := by
    ext y i
    have hfn : (fun u : EuclideanSpace ℝ (Fin 1) ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) u).toReal) =
        fun u ↦ (2 * a (κ j))⁻¹ * (u 0) ^ 2 := by
      ext u
      rw [hhat_eq (κ j), (half_norm_sq_fin1_props (a (κ j)) (ha_pos (κ j))).2.2 u,
        EReal.toReal_coe]
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * a (κ j))⁻¹ * t ^ 2)
        ((2 * a (κ j))⁻¹ * (2 * y 0)) (y 0) := by
      simpa using (hasDerivAt_pow 2 (y 0)).const_mul (2 * a (κ j))⁻¹
    have hfd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (2 * a (κ j))⁻¹ * (u 0) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (2 * a (κ j))⁻¹ * 2 * y 0)) y := by
      refine (hd1.comp_hasFDerivAt y projFin1.hasFDerivAt).congr_fderiv ?_
      ext u
      simp only [smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change (2 * a (κ j))⁻¹ * (2 * y 0) * u 0 = u 0 * ((2 * a (κ j))⁻¹ * 2 * y 0)
      ring
    rw [hfd.hasGradientAt.gradient,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply]
  let H : ∀ j : Fin 2, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ![((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))),
      ((399 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))]
  let W : PiLp 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      PiLp 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
    Optimization.depBlockDiagCLM H
  have hW_mem : W ∈ hatSurrogateJac P MA.gamma 1 κ 0 0 ξ := by
    rw [mem_hatSurrogateJac_iff]
    refine ⟨H, ContinuousLinearMap.id ℝ _, fun j ↦ ?_, ?_, ?_⟩
    · rw [hgrad_conj j]
      let c : ℝ := (2 * a (κ j))⁻¹ * 2
      have hc : H j = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        fin_cases j <;> ext u i <;> fin_cases i <;> simp [H, c, a, κ]
      have hfd : HasStrictFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ c * y 0)
          (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (ξ j) := by
        have hlin : (fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ c * y 0) =
            ⇑(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
          ext y i; fin_cases i; simp
        rw [hlin]
        exact ContinuousLinearMap.hasStrictFDerivAt _
      rw [hc, hfd.clarkeJacobian_eq_singleton]
      exact Set.mem_singleton _
    · rw [hprox_zero 1 zero_lt_one, contDiff_id.contDiffAt.clarkeJacobian_eq_singleton, fderiv_id]
      exact Set.mem_singleton _
    · have hbf : batchForwardCLM P κ = 0 := by
        ext u j i; simp [batchForwardCLM_apply, P]
      rw [hbf, ContinuousLinearMap.zero_comp]
      simp [W]
  have hV_eq : subprobV P MA.gamma 1 κ 0 0 ξ =
      WithLp.toLp 2 ![WithLp.toLp 2 ![1 / 8], WithLp.toLp 2 ![1]] := by
    ext j i
    rw [subprobV_apply, hgrad_conj j]
    fin_cases j <;> fin_cases i <;> simp [P, ξ, a, κ]; norm_num
  have hV_norm_ge : 1 ≤ ‖subprobV P MA.gamma 1 κ 0 0 ξ‖ := by
    rw [hV_eq, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [PiLp.norm_sq_eq_of_L2]
  have hmin_eta : min (1 / 2 : ℝ) ‖subprobV P MA.gamma 1 κ 0 0 ξ‖ = 1 / 2 :=
    min_eq_left (by linarith)
  have hmin_rhs : min (1 / 2 : ℝ) (‖subprobV P MA.gamma 1 κ 0 0 ξ‖ ^ (1 + (1 : ℝ))) = 1 / 2 :=
    min_eq_left (le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) (by
      simpa using Real.rpow_le_rpow zero_le_one hV_norm_ge (by norm_num : (0 : ℝ) ≤ 1 + 1)))
  have hres : ‖(W + ((1 / 2 : ℝ) * min (1 / 2) ‖subprobV P MA.gamma 1 κ 0 0 ξ‖) •
      ContinuousLinearMap.id ℝ
        (PiLp 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) d +
    subprobV P MA.gamma 1 κ 0 0 ξ‖ ≤
    min (1 / 2) (‖subprobV P MA.gamma 1 κ 0 0 ξ‖ ^ (1 + (1 : ℝ))) := by
    rw [hmin_eta, hmin_rhs]
    have hvec : (W + ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ
        (PiLp 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) d +
        subprobV P MA.gamma 1 κ 0 0 ξ =
        WithLp.toLp 2 ![WithLp.toLp 2 ![3 / 8], WithLp.toLp 2 ![0]] := by
      rw [hV_eq]
      ext j i
      fin_cases j <;> fin_cases i <;>
        simp [W, H, d, Optimization.depBlockDiagCLM_apply] <;> norm_num
    rw [hvec, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_le_sqrt_iff (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [PiLp.norm_sq_eq_of_L2]
    norm_num
  have hasc : 0 < ⟪subprobV P MA.gamma 1 κ 0 0 ξ, d⟫_ℝ := by
    rw [hV_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, d]
    norm_num
  have hξ_dom : ξ ∈ domainD P MA.gamma κ :=
    (mem_domainD_iff P MA.gamma κ ξ).2 fun j ↦ by rw [hint_eq (κ j)]; exact Set.mem_univ _
  refine ⟨P, MA, OCA, κ, 0, 0, ξ, d, W, rfl, hξ_dom, hW_mem, hres, hasc, fun ℓ ↦ ?_⟩
  exact subprobArmijo_fails_of_inner_pos MA OCA.toConjugateAssumptions zero_lt_one (by norm_num)
    κ 0 0 (by norm_num) (by norm_num) hξ_dom hasc ℓ
    ((mem_domainD_iff P MA.gamma κ _).2 fun j ↦ by rw [hint_eq (κ j)]; exact Set.mem_univ _)

end SubproblemCounterexample

end Papers.arxiv_2204_00406
