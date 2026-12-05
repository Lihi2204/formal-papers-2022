module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.FellerSemigroup
public import Papers.arxiv_2204_09354.Concatenation
public import Papers.arxiv_2204_09354.ExampleA.Boundary
public import Papers.arxiv_2204_09354.ExampleB.Boundary
public import Papers.arxiv_2204_09354.ExampleC.Boundary

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sample Generation Theorem for Diffusions on Graphs

Formalizes Section 7 (, `konkusarchiv.tex`, ll. 1198–1292) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`, under standard Lean axioms: graph setup, density & PMP, Theorem `\ref{gen}`
& corollary, Remarks 1–2 (`graphOneExitConcatResolvent`, `MixedComponent`), and `\eqref{asgt:2}`.
-/

public section
noncomputable section
open Filter MeasureTheory Set ProbabilityTheory OperatorSemigroup TauCeti.Semigroups
open scoped BigOperators NNReal Topology
namespace Papers.arxiv_2204_09354

/-! ### 1. Graph state space, boundary functionals, domain, generator, and resolvent -/
private lemma sigmaExtend_sum_apply {N : ℕ} {S : Fin N → Type*} [∀ i, TopologicalSpace (S i)]
    [∀ i, CompactSpace (S i)] (g : ∀ i, C(S i, ℝ)) (j : Fin N) (x : S j) :
    (∑ i : Fin N, sigmaExtend S i (g i)) ⟨j, x⟩ = g j x := by
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single j (fun _ _ h ↦
    sigmaExtend_apply_ne S _ x h.symm) (by simp), sigmaExtend_apply_same]
private lemma concatResolvent_eq_zero_of_disjointUnion {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, OpensMeasurableSpace (S i)] {κ : ι → ℕ} {R : ∀ i, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)) (μ : (Σ i, Fin (κ i)) → Measure (Σ i, S i))
    [∀ c, IsFiniteMeasure (μ c)] {lam : ℝ} (hR : ∀ i, R i lam = 0) :
    concatResolvent S R ℓ μ lam = 0 := by
  have hdu : disjointUnionResolvent R lam = 0 := by ext g ⟨i, x⟩; simp [hR i]
  ext g p; simp [concatResolvent_apply, hdu, concatCoeff_def,
    show concatRHS S R μ lam = 0 by ext; simp [hdu]]

/-- Submodule `C²(S)` of functions on `Σ j : Fin N, IntervalI (r j)` with `C²` edge traces. -/
def graphC2Domain (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    Submodule ℝ C(Σ j : Fin N, IntervalI (r j), ℝ) where
  carrier := { f | ∀ i : Fin N,
    HasContinuousSecondDeriv (r i) (hr i) (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) }
  add_mem' hf hg i := by rw [map_add]; exact hasContinuousSecondDeriv_add (hf i) (hg i)
  zero_mem' i := by rw [map_zero]; exact hasContinuousSecondDeriv_zero (r i) (hr i)
  smul_mem' a _ hf i := by rw [map_smul]; exact hasContinuousSecondDeriv_smul a (hf i)
theorem graphC2Domain_def (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    (graphC2Domain N r hr : Set C(Σ j : Fin N, IntervalI (r j), ℝ)) = { f | ∀ i : Fin N,
      HasContinuousSecondDeriv (r i) (hr i)
        (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) } := by rfl
@[simp] theorem mem_graphC2Domain_iff {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i}
    {f : C(Σ j : Fin N, IntervalI (r j), ℝ)} : f ∈ graphC2Domain N r hr ↔ ∀ i : Fin N,
      HasContinuousSecondDeriv (r i) (hr i)
        (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) := by rfl

/-- Left non-local boundary functional at `(i, 0)` from `\eqref{asgt:1}`. -/
def graphF1 (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))) (i : Fin N)
    (f : C(Σ j : Fin N, IntervalI (r j), ℝ)) : ℝ :=
  exaBF1 (r i) (hr i) (p i) (c i) (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) -
    c i * ∫ q, f q ∂(μ ⟨i, 0⟩)
theorem graphF1_def (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))) (i : Fin N)
    (f : C(Σ j : Fin N, IntervalI (r j), ℝ)) : graphF1 N r hr p c μ i f =
      exaBF1 (r i) (hr i) (p i) (c i) (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) -
        c i * ∫ q, f q ∂(μ ⟨i, 0⟩) := by rfl

/-- Right non-local boundary functional at `(i, r i)` from `\eqref{asgt:1}`. -/
def graphF2 (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))) (i : Fin N)
    (f : C(Σ j : Fin N, IntervalI (r j), ℝ)) : ℝ :=
  exaBF2 (r i) (hr i) (q i) (d i) (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) -
    d i * ∫ q, f q ∂(μ ⟨i, 1⟩)
theorem graphF2_def (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))) (i : Fin N)
    (f : C(Σ j : Fin N, IntervalI (r j), ℝ)) : graphF2 N r hr q d μ i f =
      exaBF2 (r i) (hr i) (q i) (d i) (sigmaRestrict (fun j ↦ IntervalI (r j)) i f) -
        d i * ∫ q, f q ∂(μ ⟨i, 1⟩) := by rfl
theorem graphF1_add {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i} (p c : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (i : Fin N) {f g : C(Σ j : Fin N, IntervalI (r j), ℝ)}
    (hf : f ∈ graphC2Domain N r hr) (hg : g ∈ graphC2Domain N r hr) :
    graphF1 N r hr p c μ i (f + g) = graphF1 N r hr p c μ i f + graphF1 N r hr p c μ i g := by
  simp only [graphF1_def, map_add, exaBF1_add (p i) (c i) (hf i) (hg i), ContinuousMap.add_apply]
  rw [integral_add (integrable_continuous_sigma _ _ f) (integrable_continuous_sigma _ _ g)]; ring
theorem graphF1_smul {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i} (p c : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))) (i : Fin N) (a : ℝ)
    {f : C(Σ j : Fin N, IntervalI (r j), ℝ)} (hf : f ∈ graphC2Domain N r hr) :
    graphF1 N r hr p c μ i (a • f) = a * graphF1 N r hr p c μ i f := by
  simp only [graphF1_def, map_smul, exaBF1_smul (p i) (c i) a (hf i), ContinuousMap.smul_apply]
  rw [integral_smul, smul_eq_mul]; ring
theorem graphF1_sub {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i} (p c : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (i : Fin N) {f g : C(Σ j : Fin N, IntervalI (r j), ℝ)}
    (hf : f ∈ graphC2Domain N r hr) (hg : g ∈ graphC2Domain N r hr) :
    graphF1 N r hr p c μ i (f - g) = graphF1 N r hr p c μ i f - graphF1 N r hr p c μ i g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, graphF1_add p c μ i hf
    ((graphC2Domain N r hr).smul_mem (-1) hg), graphF1_smul p c μ i (-1) hg]; ring
theorem graphF2_add {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i} (q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (i : Fin N) {f g : C(Σ j : Fin N, IntervalI (r j), ℝ)}
    (hf : f ∈ graphC2Domain N r hr) (hg : g ∈ graphC2Domain N r hr) :
    graphF2 N r hr q d μ i (f + g) = graphF2 N r hr q d μ i f + graphF2 N r hr q d μ i g := by
  simp only [graphF2_def, map_add, exaBF2_add (q i) (d i) (hf i) (hg i), ContinuousMap.add_apply]
  rw [integral_add (integrable_continuous_sigma _ _ f) (integrable_continuous_sigma _ _ g)]; ring
theorem graphF2_smul {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i} (q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))) (i : Fin N) (a : ℝ)
    {f : C(Σ j : Fin N, IntervalI (r j), ℝ)} (hf : f ∈ graphC2Domain N r hr) :
    graphF2 N r hr q d μ i (a • f) = a * graphF2 N r hr q d μ i f := by
  simp only [graphF2_def, map_smul, exaBF2_smul (q i) (d i) a (hf i), ContinuousMap.smul_apply]
  rw [integral_smul, smul_eq_mul]; ring
theorem graphF2_sub {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i} (q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (i : Fin N) {f g : C(Σ j : Fin N, IntervalI (r j), ℝ)}
    (hf : f ∈ graphC2Domain N r hr) (hg : g ∈ graphC2Domain N r hr) :
    graphF2 N r hr q d μ i (f - g) = graphF2 N r hr q d μ i f - graphF2 N r hr q d μ i g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, graphF2_add q d μ i hf
    ((graphC2Domain N r hr).smul_mem (-1) hg), graphF2_smul q d μ i (-1) hg]; ring

/-- Domain of the graph diffusion generator `A` satisfying `\eqref{asgt:1}` (`+ d_i f_i(r_i)`). -/
def graphDomain (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] : Submodule ℝ C(Σ j : Fin N, IntervalI (r j), ℝ) where
  carrier := { f | (∀ i : Fin N, HasContinuousSecondDeriv (r i) (hr i)
      (sigmaRestrict (fun j ↦ IntervalI (r j)) i f)) ∧
    ∀ i : Fin N, graphF1 N r hr p c μ i f = 0 ∧ graphF2 N r hr q d μ i f = 0 }
  add_mem' := fun ⟨hf, hfb⟩ ⟨hg, hgb⟩ ↦ ⟨(graphC2Domain N r hr).add_mem hf hg, fun i ↦ by
    simp [graphF1_add p c μ i hf hg, graphF2_add q d μ i hf hg, hfb i, hgb i]⟩
  zero_mem' := ⟨(graphC2Domain N r hr).zero_mem, fun _ ↦ by simp [graphF1_def, graphF2_def,
    exaBF1_def, exaBF2_def, intervalDeriv_zero, intervalDeriv2_zero]⟩
  smul_mem' := fun a _ ⟨hf, hfb⟩ ↦ ⟨(graphC2Domain N r hr).smul_mem a hf, fun i ↦ by
    simp [graphF1_smul p c μ i a hf, graphF2_smul q d μ i a hf, hfb i]⟩
theorem graphDomain_def (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] :
    (graphDomain N r hr p c q d μ : Set C(Σ j : Fin N, IntervalI (r j), ℝ)) =
      { f | (∀ i : Fin N, HasContinuousSecondDeriv (r i) (hr i)
          (sigmaRestrict (fun j ↦ IntervalI (r j)) i f)) ∧
        ∀ i : Fin N, graphF1 N r hr p c μ i f = 0 ∧ graphF2 N r hr q d μ i f = 0 } := by rfl
@[simp] theorem mem_graphDomain_iff {N : ℕ} {r : Fin N → ℝ} {hr : ∀ i, 0 < r i}
    {p c q d : Fin N → ℝ} {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] {f : C(Σ j : Fin N, IntervalI (r j), ℝ)} :
    f ∈ graphDomain N r hr p c q d μ ↔
      (∀ i : Fin N, HasContinuousSecondDeriv (r i) (hr i)
        (sigmaRestrict (fun j ↦ IntervalI (r j)) i f)) ∧
      ∀ i : Fin N, graphF1 N r hr p c μ i f = 0 ∧ graphF2 N r hr q d μ i f = 0 := by rfl

/-- Unbounded graph diffusion generator `A f = (1 / 2) f''` on `C(Σ j, IntervalI (r j), ℝ)`. -/
def graphGenerator (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] :
    C(Σ j : Fin N, IntervalI (r j), ℝ) →ₗ.[ℝ] C(Σ j : Fin N, IntervalI (r j), ℝ) where
  domain := graphDomain N r hr p c q d μ
  toFun :=
    { toFun := fun f ↦ ∑ i : Fin N, sigmaExtend (fun j ↦ IntervalI (r j)) i
        ⟨fun x ↦ (1 / 2 : ℝ) * intervalDeriv2 (r i) (hr i)
          (sigmaRestrict (fun j ↦ IntervalI (r j)) i (f : _)) x,
          continuous_const.mul (continuous_intervalDeriv2 ((mem_graphDomain_iff.mp f.2).1 i))⟩
      map_add' := fun f g ↦ by ext ⟨j, x⟩; simp [sigmaExtend_sum_apply, intervalDeriv2_add
        ((mem_graphDomain_iff.mp f.2).1 j) ((mem_graphDomain_iff.mp g.2).1 j) x, mul_add]
      map_smul' := fun a f ↦ by ext ⟨j, x⟩; simp [ContinuousMap.smul_apply,
        sigmaExtend_sum_apply, intervalDeriv2_smul a ((mem_graphDomain_iff.mp f.2).1 j) x]; ring }
@[simp] theorem graphGenerator_domain (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (p c q d : Fin N → ℝ) (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] :
    (graphGenerator N r hr p c q d μ).domain = graphDomain N r hr p c q d μ := by rfl
@[simp] theorem graphGenerator_apply_sigmaMk (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (p c q d : Fin N → ℝ) (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (f : (graphGenerator N r hr p c q d μ).domain)
    (i : Fin N) (x : IntervalI (r i)) : graphGenerator N r hr p c q d μ f ⟨i, x⟩ = (1 / 2 : ℝ) *
      intervalDeriv2 (r i) (hr i) (sigmaRestrict (fun j ↦ IntervalI (r j)) i (f : _)) x :=
  sigmaExtend_sum_apply (S := fun j ↦ IntervalI (r j)) _ i x

/-- Concatenated resolvent `R_λ^{co}` on the graph `Σ j : Fin N, IntervalI (r j)`. -/
def graphConcatResolvent (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (lam : ℝ) :
    C(Σ j : Fin N, IntervalI (r j), ℝ) →L[ℝ] C(Σ j : Fin N, IntervalI (r j), ℝ) :=
  concatResolvent (fun j : Fin N ↦ IntervalI (r j))
    (fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) (d i))
    (fun i j ↦ Fin.cases (exaBEll1 (r i) (hr i) (p i) (c i) (q i) (d i))
      (fun _ ↦ exaBEll2 (r i) (hr i) (p i) (c i) (q i) (d i)) j) μ lam
theorem graphConcatResolvent_def (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c q d : Fin N → ℝ)
    (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (lam : ℝ) : graphConcatResolvent N r hr p c q d μ lam =
      concatResolvent (fun j : Fin N ↦ IntervalI (r j))
        (fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) (d i))
        (fun i j ↦ Fin.cases (exaBEll1 (r i) (hr i) (p i) (c i) (q i) (d i))
          (fun _ ↦ exaBEll2 (r i) (hr i) (p i) (c i) (q i) (d i)) j) μ lam := by rfl
@[simp] theorem graphConcatResolvent_apply (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (p c q d : Fin N → ℝ) (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] (lam : ℝ) (g : C(Σ j : Fin N, IntervalI (r j), ℝ)) :
    graphConcatResolvent N r hr p c q d μ lam g =
      disjointUnionResolvent (fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) (d i)) lam g +
        ∑ e : Σ _ : Fin N, Fin 2, concatCoeff (fun j : Fin N ↦ IntervalI (r j))
            (fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) (d i))
            (fun i j ↦ Fin.cases (exaBEll1 (r i) (hr i) (p i) (c i) (q i) (d i))
              (fun _ ↦ exaBEll2 (r i) (hr i) (p i) (c i) (q i) (d i)) j) μ lam g e •
            sigmaExtend (fun j : Fin N ↦ IntervalI (r j)) e.1
              (Fin.cases (exaBEll1 (r e.1) (hr e.1) (p e.1) (c e.1) (q e.1) (d e.1))
                (fun _ ↦ exaBEll2 (r e.1) (hr e.1) (p e.1) (c e.1) (q e.1) (d e.1)) e.2 lam) :=
  by rw [graphConcatResolvent_def, concatResolvent_apply]
@[simp] theorem graphConcatResolvent_of_nonpos (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (p c q d : Fin N → ℝ) (μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ e, IsFiniteMeasure (μ e)] {lam : ℝ} (hlam : lam ≤ 0) :
    graphConcatResolvent N r hr p c q d μ lam = 0 :=
  concatResolvent_eq_zero_of_disjointUnion _ _ μ fun _ ↦ exaBResolvent_of_nonpos _ _ _ _ _ _ hlam

/-! ### 2. Density of `graphDomain` and Positive Maximum Principle -/
private lemma pi_offdiag_solve {E : Type*} [Fintype E] [DecidableEq E] (A : E → E → ℝ)
    (diag rhs : E → ℝ) {C_max M_diag : ℝ} (hC : 0 < C_max) (hM : 0 < M_diag)
    (hdiag : ∀ e, M_diag ≤ diag e) (hoff : ∀ e e', e' ≠ e → |A e e'| ≤ C_max)
    (hsmall : (Fintype.card E : ℝ) * C_max / M_diag ≤ 1 / 2) :
    ∃ t : E → ℝ, (∀ e, t e + ∑ e' ∈ Finset.univ.erase e, (t e' / diag e') * A e e' = rhs e) ∧
      ∀ e, |t e / diag e| ≤ 2 * ‖rhs‖ / M_diag := by
  let M : (E → ℝ) →L[ℝ] (E → ℝ) := LinearMap.mkContinuous
    { toFun := fun t e ↦ -∑ e' ∈ Finset.univ.erase e, (t e' / diag e') * A e e'
      map_add' := fun _ _ ↦ by ext; simp [add_div, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by ext; simp [mul_div_assoc, mul_assoc, ← Finset.mul_sum]; ring }
    (1 / 2) fun t ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun e ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_card_nsmul _ _
        (‖t‖ * C_max / M_diag)) fun e' he' ↦ by
          rw [abs_mul, abs_div, abs_of_pos (hM.trans_le (hdiag e')), div_mul_eq_mul_div]
          gcongr; exacts [Real.norm_eq_abs _ ▸ norm_le_pi_norm t e',
            hoff e e' (Finset.ne_of_mem_erase he'), hdiag e']).trans ?_
      rw [nsmul_eq_mul, ← mul_div_assoc, mul_left_comm, mul_div_assoc, mul_comm (1 / 2 : ℝ) ‖t‖]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsmall) (norm_nonneg t)
      gcongr; exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hMn : ‖M‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  let t := Ring.inverse (1 - M) rhs
  have hte : t = rhs + M t := eq_add_of_sub_eq <| by
    simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun
      (Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one (hMn.trans_lt (by norm_num)))) rhs
  have htn : ‖t‖ ≤ 2 * ‖rhs‖ := by
    linarith [(M.le_opNorm t).trans (mul_le_mul_of_nonneg_right hMn (norm_nonneg t)),
      (congrArg norm hte).trans_le (norm_add_le _ _)]
  refine ⟨t, fun e ↦ by have h := congrFun hte e; dsimp [M] at h; linarith, fun e ↦ ?_⟩
  rw [abs_div, abs_of_pos (hM.trans_le (hdiag e))]; exact div_le_div₀ (by positivity)
    ((Real.norm_eq_abs _ ▸ norm_le_pi_norm t e).trans htn) hM (hdiag e)

/-- Density of `graphDomain N r hr p c q d μ` in `C(Σ j, IntervalI (r j), ℝ)`. -/
theorem dense_graphDomain {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) {p c q d : Fin N → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) :
    Dense (graphDomain N r hr p c q d μ : Set C(Σ j : Fin N, IntervalI (r j), ℝ)) := by
  rw [Metric.dense_iff]; intro f ε hε; rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨0, by simpa [show f = 0 by ext ⟨i, _⟩; exact Fin.elim0 i] using hε,
      (graphDomain 0 r hr p c q d μ).zero_mem⟩
  let S : Fin N → Type := fun j ↦ IntervalI (r j)
  choose g₀ hg₀_c2 _ _ hg₀_dist using fun i : Fin N ↦
    exists_hasContinuousSecondDeriv_near_with_bcs (hr i) (hp i) (hq i) (hc i) (hd i)
      (sigmaRestrict S i f) 0 0 (ε / 4) (by positivity)
  let f₀ : C(Σ j, S j, ℝ) := ∑ i : Fin N, sigmaExtend S i (g₀ i)
  have hf₀_c2 : f₀ ∈ graphC2Domain N r hr := fun k ↦
    (show sigmaRestrict S k f₀ = g₀ k by ext x; exact sigmaExtend_sum_apply g₀ k x) ▸ hg₀_c2 k
  have hf₀_dist : ‖f₀ - f‖ ≤ ε / 4 := (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨k, x⟩ ↦
    by rw [ContinuousMap.sub_apply, sigmaExtend_sum_apply g₀ k x]
       exact ((g₀ k - sigmaRestrict S k f).norm_coe_le_norm x).trans (hg₀_dist k).le
  let L : (Σ _ : Fin N, Fin 2) → graphC2Domain N r hr →ₗ[ℝ] ℝ := fun ⟨i, j⟩ ↦
    { toFun := fun g ↦ if j.val = 0 then graphF1 N r hr p c μ i g else graphF2 N r hr q d μ i g
      map_add' := fun f g ↦ by fin_cases j <;> simp [graphF1_add, graphF2_add, f.2, g.2]
      map_smul' := fun a f ↦ by fin_cases j <;> simp [graphF1_smul, graphF2_smul, f.2] }
  let rhs e := -L e ⟨f₀, hf₀_c2⟩; let C_max : ℝ := 1 + ∑ i : Fin N, (c i + d i)
  have hC_pos : 0 < C_max :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ add_nonneg (hc i) (hd i))
  let M_diag : ℝ := 4 * (N : ℝ) * C_max + 16 * (N : ℝ) * ‖rhs‖ / ε + 1
  have hM_pos : 0 < M_diag := by positivity
  have hcard : (Fintype.card (Σ _ : Fin N, Fin 2) : ℝ) = 2 * (N : ℝ) := by simp; ring
  choose be hbe_c2 hbe_1 hbe_2 hbe_n using fun e : Σ _ : Fin N, Fin 2 ↦
    exists_hasContinuousSecondDeriv_near_with_bcs (hr e.1) (hp e.1) (hq e.1) (hc e.1) (hd e.1) 0
      (if e.2 = 0 then M_diag + C_max else 0) (if e.2 = 1 then M_diag + C_max else 0) 1 one_pos
  let b (e : Σ _ : Fin N, Fin 2) : C(Σ j, S j, ℝ) := sigmaExtend S e.1 (be e)
  have hb_c2 e : b e ∈ graphC2Domain N r hr := fun k ↦ by
    rcases eq_or_ne k e.1 with rfl | h <;> [exact (sigmaRestrict_sigmaExtend_self S _ _).symm ▸
      hbe_c2 e; exact (sigmaRestrict_sigmaExtend_ne S _ h) ▸ hasContinuousSecondDeriv_zero _ _]
  have hb_norm e : ‖b e‖ ≤ 1 := by simpa [b, norm_sigmaExtend] using (hbe_n e).le
  have hb_int e₀ e' : |∫ z, b e' z ∂(μ e₀)| ≤ 1 := (Real.norm_eq_abs _ ▸
    norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦
      ((b e').norm_coe_le_norm z).trans (hb_norm e'))).trans <| by
        simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top (hμ e₀)
  have hcd (i : Fin N) : c i ≤ C_max ∧ d i ≤ C_max :=
    have := Finset.single_le_sum (fun k _ ↦ add_nonneg (hc k) (hd k)) (Finset.mem_univ i)
    ⟨by linarith [hd i], by linarith [hc i]⟩
  have hL_eval (e e' : Σ _ : Fin N, Fin 2) :
      |L e ⟨b e', hb_c2 e'⟩ - if e' = e then M_diag + C_max else 0| ≤ C_max := by
    rcases e with ⟨i, j⟩; rcases e' with ⟨i', j'⟩
    have hbd {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C_max) e₀ : |-(x * ∫ z, b ⟨i', j'⟩ z ∂(μ e₀))| ≤
        C_max := by rw [abs_neg, abs_mul, abs_of_nonneg hx]; exact (mul_le_mul_of_nonneg_left
          (hb_int e₀ _) hx).trans ((mul_one _).trans_le hxC)
    rcases eq_or_ne i i' with rfl | hi
    · fin_cases j <;> first
        | simpa [L, graphF1_def, b, S, sigmaRestrict_sigmaExtend_self, hbe_1 ⟨i, j'⟩,
            Sigma.ext_iff, heq_eq_eq] using hbd (hc i) (hcd i).1 ⟨i, 0⟩
        | simpa [L, graphF2_def, b, S, sigmaRestrict_sigmaExtend_self, hbe_2 ⟨i, j'⟩,
            Sigma.ext_iff, heq_eq_eq] using hbd (hd i) (hcd i).2 ⟨i, 1⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h).symm hi, sub_zero]
      fin_cases j <;> first
        | simpa [L, graphF1_def, b, S, sigmaRestrict_sigmaExtend_ne S _ hi, exaBF1_def,
            sigmaExtend_apply_ne S _ _ hi, intervalDeriv_zero, intervalDeriv2_zero] using
            hbd (hc i) (hcd i).1 ⟨i, 0⟩
        | simpa [L, graphF2_def, b, S, sigmaRestrict_sigmaExtend_ne S _ hi, exaBF2_def,
            sigmaExtend_apply_ne S _ _ hi, intervalDeriv_zero, intervalDeriv2_zero] using
            hbd (hd i) (hcd i).2 ⟨i, 1⟩
  have hdiag e : M_diag ≤ L e ⟨b e, hb_c2 e⟩ := by
    have h := (abs_le.mp (hL_eval e e)).1; simp only [↓reduceIte] at h; linarith
  obtain ⟨t, ht_eq, ht_div⟩ := pi_offdiag_solve (fun e e' ↦ L e ⟨b e', hb_c2 e'⟩)
    (fun e ↦ L e ⟨b e, hb_c2 e⟩) rhs hC_pos hM_pos hdiag
    (fun e e' h ↦ by simpa [h] using hL_eval e e') <| (div_le_iff₀ hM_pos).mpr <| by
      rw [hcard]; dsimp only [M_diag]; linarith [show (0 : ℝ) ≤ 16 * N * ‖rhs‖ / ε by positivity]
  let u : graphC2Domain N r hr :=
    ⟨f₀, hf₀_c2⟩ + ∑ e', (t e' / L e' ⟨b e', hb_c2 e'⟩) • ⟨b e', hb_c2 e'⟩
  have hu_bc e : L e u = 0 := by
    simp only [u, map_add, map_sum, map_smul, smul_eq_mul, ← Finset.add_sum_erase
      Finset.univ _ (Finset.mem_univ e), div_mul_cancel₀ _ (hM_pos.trans_le (hdiag e)).ne']
    have hte := ht_eq e; dsimp only [rhs] at hte; linarith
  have hsum : ‖∑ e', (t e' / L e' ⟨b e', hb_c2 e'⟩) • b e'‖ ≤ ε / 4 := (norm_sum_le _ _).trans <|
    ((Finset.sum_le_card_nsmul _ _ (2 * ‖rhs‖ / M_diag)) fun e' _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (ht_div e') (hb_norm e')
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _)).trans <| by
      rw [Finset.card_univ, nsmul_eq_mul, hcard, mul_div_assoc', div_le_iff₀ hM_pos]
      dsimp only [M_diag]; nlinarith [mul_nonneg (by positivity : 0 ≤ (N : ℝ) * C_max) hε.le,
        show 16 * (N : ℝ) * ‖rhs‖ / ε * (ε / 4) = 4 * N * ‖rhs‖ by field_simp; ring]
  refine ⟨u, Metric.mem_ball.mpr <| (dist_eq_norm _ _).trans_lt ?_, u.2, fun i ↦
    ⟨hu_bc ⟨i, 0⟩, hu_bc ⟨i, 1⟩⟩⟩
  dsimp only [S] at hf₀_dist hsum; exact (show (u : C(Σ j : Fin N, IntervalI (r j), ℝ)) - f =
    (f₀ - f) + ∑ e', (t e' / L e' ⟨b e', hb_c2 e'⟩) • b e' by simp [u, S]; abel) ▸
      (norm_add_le _ _).trans_lt (by linarith)

/-- Positive maximum principle for `graphGenerator` (`\eqref{asgt:1}`). -/
theorem positiveMaximumPrinciple_graphGenerator {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q d : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) :
    PositiveMaximumPrinciple (graphGenerator N r hr p c q d μ) := by
  rintro f ⟨i₀, x₀⟩ hx₀ hmax; obtain ⟨hf_c2, hf_bc⟩ := mem_graphDomain_iff.mp f.2
  let F : C(Σ j : Fin N, IntervalI (r j), ℝ) := (f : _)
  have hint e : ∫ q, F q ∂(μ e) ≤ F ⟨i₀, x₀⟩ :=
    ((integral_mono (integrable_continuous_sigma _ (μ e) F) (integrable_const _) hmax).trans_eq
      (by rw [integral_const, smul_eq_mul])).trans (mul_le_of_le_one_left hx₀
      (by simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top (hμ e)))
  rw [graphGenerator_apply_sigmaMk]; refine mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (interval_deriv2_nonpos_of_bcs (hr i₀) (hp i₀) (hq i₀) (hf_c2 i₀) (fun x ↦ hmax ⟨i₀, x⟩)
    (R₁ := c i₀ * (F ⟨i₀, intervalZero (r i₀) (hr i₀)⟩ - ∫ q, F q ∂(μ ⟨i₀, 0⟩)))
    (R₂ := d i₀ * (F ⟨i₀, intervalRight (r i₀) (hr i₀)⟩ - ∫ q, F q ∂(μ ⟨i₀, 1⟩)))
    (fun h0 ↦ mul_nonneg (hc i₀) (sub_nonneg.mpr (by simpa [h0] using hint ⟨i₀, 0⟩)))
    (fun hr0 ↦ mul_nonneg (hd i₀) (sub_nonneg.mpr (by simpa [hr0] using hint ⟨i₀, 1⟩)))
    (by have h := (hf_bc i₀).1; rw [graphF1_def, exaBF1_def, sigmaRestrict_apply] at h; linarith)
    (by have h := (hf_bc i₀).2; rw [graphF2_def, exaBF2_def, sigmaRestrict_apply] at h; linarith))

/-! ### 3. Theorem `\ref{gen}`, Corollary, and Conservativity -/
private lemma exaBEll_pair_sum {r p c q d lam : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hlam : 0 < lam) :
    (∑ j : Fin 2, Fin.cases (exaBEll1 r hr p c q d) (fun _ ↦ exaBEll2 r hr p c q d) j lam) =
      lifetimeExitLaw (exaBResolvent r hr p c q d) lam := by
  rw [Fin.sum_univ_two]; exact (lifetimeExitLaw_exaBResolvent hr hp hq hc hd hlam).symm
private lemma isResolventAt_graphGenerator_nonneg {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q d : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (graphGenerator N r hr p c q d μ) lam
      (graphConcatResolvent N r hr p c q d μ lam) := by
  let S : Fin N → Type := fun j ↦ IntervalI (r j)
  let R k := exaBResolvent (r k) (hr k) (p k) (c k) (q k) (d k)
  let ℓ : (k : Fin N) → Fin 2 → ℝ → C(S k, ℝ) := fun k j ↦
    Fin.cases (exaBEll1 (r k) (hr k) (p k) (c k) (q k) (d k))
      (fun _ ↦ exaBEll2 (r k) (hr k) (p k) (c k) (q k) (d k)) j
  have hR k := (existsUnique_fellerSemigroupC_exaBGenerator (hr k) (hp k) (hq k) (hc k) (hd k)).1
  have hsolve (g : C(Σ j, S j, ℝ)) (i : Fin N) :
      let u := graphConcatResolvent N r hr p c q d μ lam g
      HasContinuousSecondDeriv (r i) (hr i) (sigmaRestrict S i u) ∧
        graphF1 N r hr p c μ i u = 0 ∧ graphF2 N r hr q d μ i u = 0 ∧
        ∀ x : IntervalI (r i), lam * u ⟨i, x⟩ -
          (1 / 2 : ℝ) * intervalDeriv2 (r i) (hr i) (sigmaRestrict S i u) x = g ⟨i, x⟩ := by
    intro u; let a := concatCoeff S R ℓ μ lam g
    have hint e : ∫ x, u x ∂(μ e) = a e := by
      dsimp only [u, a]; rw [graphConcatResolvent_def]
      exact integral_concatResolvent_eq_concatCoeff S hR hμ hlam (fun k j ↦ by
        let h := exaBEll_nonneg (hr k) (hp k) (hq k) (hc k) (hd k) hlam
        fin_cases j <;> [exact h.1; exact h.2]) (fun k ↦ exaBEll_pair_sum (hr k) (hp k)
          (hq k) (hc k) (hd k) hlam) g e
    have hu_eq : sigmaRestrict S i u = exaBResolventOp (r i) (hr i) (p i) (c i) (q i) (d i) lam
        (sigmaRestrict S i g) + a ⟨i, 0⟩ • exaBEll1 (r i) (hr i) (p i) (c i) (q i) (d i) lam +
        a ⟨i, 1⟩ • exaBEll2 (r i) (hr i) (p i) (c i) (q i) (d i) lam := by
      dsimp only [u, a]; rw [graphConcatResolvent_apply, map_add,
        sigmaRestrict_disjointUnionResolvent, map_sum, Fintype.sum_sigma, Finset.sum_eq_single i
          (fun k _ hki ↦ by simp [S, sigmaRestrict_sigmaExtend_ne _ _ hki.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), Fin.sum_univ_two, map_smul, map_smul,
        exaBResolvent_of_pos _ _ _ _ _ _ hlam]
      dsimp only [ℓ]; rw [sigmaRestrict_sigmaExtend_self, sigmaRestrict_sigmaExtend_self]; abel
    have hres_i := isResolventAt_exaBGenerator (hr i) (hp i) (hq i) (hc i) (hd i) hlam
    obtain ⟨hw_c2, hw_f1, hw_f2⟩ := mem_exaBDomain_iff.mp (hres_i.mem_domain _)
    obtain ⟨he1_c2, he2_c2, he1_d2, he2_d2, he1_f1, he2_f1, he1_f2, he2_f2⟩ :=
      exaBEll_ode_and_bcs (hr i) (hp i) (hq i) (hc i) (hd i) hlam
    have hs1 := hasContinuousSecondDeriv_smul (a ⟨i, 0⟩) he1_c2
    have hs2 := hasContinuousSecondDeriv_smul (a ⟨i, 1⟩) he2_c2
    have hwe1 := hasContinuousSecondDeriv_add hw_c2 hs1
    refine ⟨hu_eq ▸ hasContinuousSecondDeriv_add hwe1 hs2, ?_, ?_, fun x ↦ ?_⟩
    · rw [graphF1_def]; dsimp only [S] at hu_eq; rw [hu_eq, exaBF1_add _ _ hwe1 hs2,
        exaBF1_add _ _ hw_c2 hs1, exaBF1_smul _ _ _ he1_c2, exaBF1_smul _ _ _ he2_c2,
        hw_f1, he1_f1, he2_f1, hint ⟨i, 0⟩]; ring
    · rw [graphF2_def]; dsimp only [S] at hu_eq; rw [hu_eq, exaBF2_add _ _ hwe1 hs2,
        exaBF2_add _ _ hw_c2 hs1, exaBF2_smul _ _ _ he1_c2, exaBF2_smul _ _ _ he2_c2,
        hw_f2, he1_f2, he2_f2, hint ⟨i, 1⟩]; ring
    · have hw_x := DFunLike.congr_fun (hres_i.smul_sub_apply (sigmaRestrict S i g)) x
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        exaBGenerator_apply_apply, sigmaRestrict_apply] at hw_x
      rw [← sigmaRestrict_apply S i u x, hu_eq]; simp only [ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, intervalDeriv2_add hwe1 hs2,
        intervalDeriv2_add hw_c2 hs1, intervalDeriv2_smul _ he1_c2, intervalDeriv2_smul _ he2_c2,
        he1_d2, he2_d2]; linarith
  exact isResolventAt_of_right_inv (positiveMaximumPrinciple_graphGenerator hr hp hq hc hd hμ)
    hlam (fun g ↦ mem_graphDomain_iff.mpr ⟨fun i ↦ (hsolve g i).1, fun i ↦
      ⟨(hsolve g i).2.1, (hsolve g i).2.2.1⟩⟩) fun g ↦ by ext ⟨i, x⟩; simpa only
        [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
          graphGenerator_apply_sigmaMk] using (hsolve g i).2.2.2 x

/-- **Theorem `\ref{gen}`**: for `λ > 0`, `graphConcatResolvent` is `(λ I - graphGenerator)⁻¹`. -/
theorem isResolventAt_graphGenerator {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q d : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (graphGenerator N r hr p c q d μ) lam
      (graphConcatResolvent N r hr p c q d μ lam) :=
  isResolventAt_graphGenerator_nonneg hr hp hq (fun i ↦ (hc i).le) (fun i ↦ (hd i).le) hμ hlam

/-- `graphGenerator` is a Feller generator on `C(Σ j, IntervalI (r j), ℝ)`. -/
theorem isFellerGeneratorC_graphGenerator {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q d : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) :
    IsFellerGeneratorC (graphGenerator N r hr p c q d μ) :=
  isFellerGeneratorC_of_one_range
    (dense_graphDomain hr hp hq (fun i ↦ (hc i).le) (fun i ↦ (hd i).le) hμ)
    (positiveMaximumPrinciple_graphGenerator hr hp hq (fun i ↦ (hc i).le) (fun i ↦ (hd i).le) hμ)
    one_pos (isResolventAt_graphGenerator hr hp hq hc hd hμ one_pos).smul_sub_surjective

/-- **Corollary (l. 1276)**: `graphGenerator` is the generator of the unique Feller semigroup
corresponding to `graphConcatResolvent`. -/
theorem graphGenerator_eq_generator_concatResolvent {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q d : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) :
    ∃! T : ContractionSemigroup C(Σ j : Fin N, IntervalI (r j), ℝ), IsFellerSemigroupC T ∧
      T.toStronglyContinuousSemigroup.generator = graphGenerator N r hr p c q d μ ∧
      T.resolventFun = graphConcatResolvent N r hr p c q d μ :=
  (existsUnique_fellerSemigroupC_of_generator
    (isFellerGeneratorC_graphGenerator hr hp hq hc hd hμ)
    (fun _ h ↦ graphConcatResolvent_of_nonpos N r hr p c q d μ h)
    (fun _ h ↦ isResolventAt_graphGenerator hr hp hq hc hd hμ h)).2

/-- When all jump measures `μ e` are probability measures, `graphConcatResolvent` and its Feller
semigroup are conservative. -/
theorem isConservative_graphConcatResolvent_of_prob {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q d : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {μ : (Σ _ : Fin N, Fin 2) → Measure (Σ j : Fin N, IntervalI (r j))}
    [∀ e, IsProbabilityMeasure (μ e)] :
    IsFellerResolvent.isConservative (graphConcatResolvent N r hr p c q d μ) ∧
      ∀ T : ContractionSemigroup C(Σ j : Fin N, IntervalI (r j), ℝ),
        T.resolventFun = graphConcatResolvent N r hr p c q d μ →
          IsFellerSemigroupC.isConservative T := by
  have hcons : IsFellerResolvent.isConservative (graphConcatResolvent N r hr p c q d μ) :=
    (funext (graphConcatResolvent_def N r hr p c q d μ)).symm ▸
      isConservative_concatResolvent_of_prob (fun j ↦ IntervalI (r j)) (fun k ↦
        (existsUnique_fellerSemigroupC_exaBGenerator (hr k) (hp k) (hq k) (hc k).le (hd k).le).1)
        (fun k ↦ Fin.cases (isExitLaw_exaBEll1 (hr k) (hp k) (hq k) (hc k) (hd k).le) fun _ ↦
          isExitLaw_exaBEll2 (hr k) (hp k) (hq k) (hc k).le (hd k)) fun k _ hlam ↦
          exaBEll_pair_sum (hr k) (hp k) (hq k) (hc k).le (hd k).le hlam
  exact ⟨hcons, fun T hT ↦ (isConservative_iff_isConservative_resolventFun T).mpr (hT ▸ hcons)⟩

/-! ### 4. Remarks 1–2 and Erratum `\eqref{asgt:2}` -/
/-- Single-exit concatenated resolvent (`d = 0, q < 1, 0 < c`, Remark 1, ll. 1281–1284). -/
def graphOneExitConcatResolvent (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (p c q : Fin N → ℝ)
    (μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j))) [∀ i, IsFiniteMeasure (μ₁ i)]
    (lam : ℝ) : C(Σ j : Fin N, IntervalI (r j), ℝ) →L[ℝ] C(Σ j : Fin N, IntervalI (r j), ℝ) :=
  concatResolvent (κ := fun _ ↦ 1) (fun j : Fin N ↦ IntervalI (r j))
    (fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) 0)
    (fun i _ ↦ exaBEll1 (r i) (hr i) (p i) (c i) (q i) 0) (fun e : Σ _ : Fin N, Fin 1 ↦ μ₁ e.1)
    lam
theorem graphOneExitConcatResolvent_def (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (p c q : Fin N → ℝ) (μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ i, IsFiniteMeasure (μ₁ i)] (lam : ℝ) : graphOneExitConcatResolvent N r hr p c q μ₁ lam =
      concatResolvent (κ := fun _ ↦ 1) (fun j : Fin N ↦ IntervalI (r j))
        (fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) 0)
        (fun i _ ↦ exaBEll1 (r i) (hr i) (p i) (c i) (q i) 0)
        (fun e : Σ _ : Fin N, Fin 1 ↦ μ₁ e.1) lam := by rfl
@[simp] theorem graphOneExitConcatResolvent_of_nonpos (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (p c q : Fin N → ℝ) (μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ i, IsFiniteMeasure (μ₁ i)] {lam : ℝ} (hlam : lam ≤ 0) :
    graphOneExitConcatResolvent N r hr p c q μ₁ lam = 0 :=
  concatResolvent_eq_zero_of_disjointUnion _ _ _ fun _ ↦ exaBResolvent_of_nonpos _ _ _ _ _ _ hlam
private lemma lifetimeExitLaw_exaBResolvent_d_zero {r p c q lam : ℝ} (hr : 0 < r)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hlam : 0 < lam) :
    exaBEll2 r hr p c q 0 lam = 0 ∧
      lifetimeExitLaw (exaBResolvent r hr p c q 0) lam = exaBEll1 r hr p c q 0 lam :=
  have h2 : exaBEll2 r hr p c q 0 lam = 0 := by ext; simp [exaBEll2_apply]
  ⟨h2, by rw [lifetimeExitLaw_exaBResolvent hr hp hq hc le_rfl hlam, h2, add_zero]⟩
private lemma graphOneExitConcatResolvent_eq_pair {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 ≤ c i) (μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j)))
    [∀ i, IsFiniteMeasure (μ₁ i)] (hμ : ∀ i, μ₁ i Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    graphOneExitConcatResolvent N r hr p c q μ₁ lam =
      graphConcatResolvent N r hr p c q 0 (fun e ↦ μ₁ e.1) lam := by
  let S : Fin N → Type := fun j ↦ IntervalI (r j)
  let R := fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) 0
  let ℓ₁ (i : Fin N) (_ : Fin 1) := exaBEll1 (r i) (hr i) (p i) (c i) (q i) 0
  let ℓ₂ : (i : Fin N) → Fin 2 → ℝ → C(S i, ℝ) :=
    fun i j ↦ Fin.cases (ℓ₁ i 0) (fun _ ↦ exaBEll2 (r i) (hr i) (p i) (c i) (q i) 0) j
  have hR k := (existsUnique_fellerSemigroupC_exaBGenerator (hr k) (hp k) (hq k) (hc k) le_rfl).1
  have hdz k := lifetimeExitLaw_exaBResolvent_d_zero (hr k) (hp k) (hq k) (hc k) hlam
  have hu₁ := isUnit_one_sub_concatConsistencyOp S (ℓ := ℓ₁) hR (fun e ↦ hμ e.1) hlam
    (fun k _ ↦ (exaBEll_nonneg (hr k) (hp k) (hq k) (hc k) le_rfl hlam).1)
    fun k ↦ by simp [ℓ₁, (hdz k).2]
  have hu₂ := isUnit_one_sub_concatConsistencyOp S (ℓ := ℓ₂) hR (fun e ↦ hμ e.1) hlam
    (fun k j ↦ by let h := exaBEll_nonneg (hr k) (hp k) (hq k) (hc k) le_rfl hlam
                  fin_cases j <;> [exact h.1; exact h.2])
    fun k ↦ by simpa [ℓ₂, ℓ₁] using exaBEll_pair_sum (hr k) (hp k) (hq k) (hc k) le_rfl hlam
  ext g q0; let w₁ := concatCoeff S R ℓ₁ (fun e ↦ μ₁ e.1) lam g
  let w₂ : (Σ _ : Fin N, Fin 2) → ℝ := fun e ↦ w₁ ⟨e.1, 0⟩
  have hw₂_eq : w₂ = concatCoeff S R ℓ₂ (fun e ↦ μ₁ e.1) lam g := by
    rw [concatCoeff_def, concatConsistencyInv_def, ← show (1 - concatConsistencyOp S ℓ₂
        (fun e ↦ μ₁ e.1) lam) w₂ = concatRHS S R (fun e ↦ μ₁ e.1) lam g by
      ext ⟨i, j⟩; simpa [w₂, w₁, ContinuousLinearMap.mul_def, concatCoeff_def,
        concatConsistencyInv_def, concatConsistencyOp_apply, concatRHS_apply, Fintype.sum_sigma,
        Fin.sum_univ_one, Fin.sum_univ_two, show ∀ k, ℓ₂ k 0 lam = ℓ₁ k 0 lam from fun _ ↦ rfl,
        show ∀ k, ℓ₂ k 1 lam = 0 from fun k ↦ (hdz k).1] using congrFun (DFunLike.congr_fun
          (Ring.mul_inverse_cancel _ hu₁) (concatRHS S R (fun e ↦ μ₁ e.1) lam g)) ⟨i, 0⟩,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ hu₂, one_apply_eq_self]
  simp only [graphOneExitConcatResolvent_def, graphConcatResolvent_def, concatResolvent_apply,
    ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply, Fintype.sum_sigma,
    Fin.sum_univ_one]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [S, R, ℓ₂, ℓ₁] at hw₂_eq; simp only [Pi.zero_apply]
  rw [Fin.sum_univ_two, ← hw₂_eq]; dsimp [w₂, w₁, S, R, ℓ₁]
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ, (hdz k).1]; simp

/-- **Remark 1 (regular-boundary Feller resolvent, ll. 1281–1284)**: for `d = 0, q < 1, 0 < c`,
`graphOneExitConcatResolvent` is a Feller resolvent with a unique Feller semigroup. -/
theorem isFellerResolvent_graphOneExitConcatResolvent {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hq1 : ∀ i, q i < 1)
    {μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j))} [∀ i, IsFiniteMeasure (μ₁ i)]
    (hμ : ∀ i, μ₁ i Set.univ ≤ 1) :
    IsFellerResolvent (graphOneExitConcatResolvent N r hr p c q μ₁) ∧
      ∃! T : ContractionSemigroup C(Σ j : Fin N, IntervalI (r j), ℝ), IsFellerSemigroupC T ∧
        ∀ lam : ℝ, 0 < lam →
          T.resolventFun lam = graphOneExitConcatResolvent N r hr p c q μ₁ lam := by
  let S : Fin N → Type := fun j ↦ IntervalI (r j)
  let R := fun i ↦ exaBResolvent (r i) (hr i) (p i) (c i) (q i) 0
  have heq : concatResolvent (κ := fun _ ↦ 1) S R (fun i _ ↦ excessiveExitLaw (R i) 1)
      (fun e ↦ μ₁ e.1) = graphOneExitConcatResolvent N r hr p c q μ₁ := funext fun l ↦ by
    rcases le_or_gt l 0 with hl | hl
    · rw [graphOneExitConcatResolvent_of_nonpos N r hr p c q μ₁ hl]
      exact concatResolvent_eq_zero_of_disjointUnion _ _ _ fun _ ↦ by simp [R, hl]
    · have hℓ i : lifetimeExitLaw (R i) l = exaBEll1 (r i) (hr i) (p i) (c i) (q i) 0 l :=
        (lifetimeExitLaw_exaBResolvent_d_zero (hr i) (hp i) (hq i) (hc i).le hl).2
      ext; simp [graphOneExitConcatResolvent_def, concatResolvent_apply, concatCoeff_def,
        concatConsistencyInv_def, excessiveExitLaw_one, hℓ, show concatConsistencyOp S
          (fun i (_ : Fin 1) ↦ lifetimeExitLaw (R i)) (fun e ↦ μ₁ e.1) l = concatConsistencyOp S
          (fun i (_ : Fin 1) ↦ exaBEll1 (r i) (hr i) (p i) (c i) (q i) 0) (fun e ↦ μ₁ e.1) l by
          ext; simp [concatConsistencyOp_apply, hℓ]]; rfl
  exact heq ▸ isFellerResolvent_concatResolvent_of_boundary S (fun _ _ ↦ (1 : C(S _, ℝ)))
    (fun i ↦ (existsUnique_fellerSemigroupC_exaBGenerator (hr i) (hp i) (hq i) (hc i).le
      le_rfl).1) (fun e ↦ hμ e.1) fun i ↦ Or.inr
      (hasRegularFellerBoundary_exaBResolvent_one_left (hr i) (hp i) (hq i) (hc i) (hq1 i)).1

/-- **Remark 1 generation theorem (`d = 0, q < 1, 0 < c`)**: `graphOneExitConcatResolvent` is the
resolvent of the `d = 0` graph generator. -/
theorem isResolventAt_graphGenerator_oneExit {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (_hq1 : ∀ i, q i < 1)
    {μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j))} [∀ i, IsFiniteMeasure (μ₁ i)]
    (hμ : ∀ i, μ₁ i Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (graphGenerator N r hr p c q 0 (fun e ↦ μ₁ e.1)) lam
      (graphOneExitConcatResolvent N r hr p c q μ₁ lam) :=
  (graphOneExitConcatResolvent_eq_pair hr hp hq (fun i ↦ (hc i).le) μ₁ hμ hlam).symm ▸
    isResolventAt_graphGenerator_nonneg hr hp hq (fun i ↦ (hc i).le) (fun _ ↦ le_rfl)
      (fun e ↦ hμ e.1) hlam

/-- **Remark 1 Feller generator theorem (`d = 0, q < 1, 0 < c`)**. -/
theorem isFellerGeneratorC_graphGenerator_oneExit {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hq1 : ∀ i, q i < 1)
    {μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j))} [∀ i, IsFiniteMeasure (μ₁ i)]
    (hμ : ∀ i, μ₁ i Set.univ ≤ 1) :
    IsFellerGeneratorC (graphGenerator N r hr p c q 0 (fun e ↦ μ₁ e.1)) :=
  isFellerGeneratorC_of_one_range
    (dense_graphDomain hr hp hq (fun i ↦ (hc i).le) (fun _ ↦ le_rfl) (fun e ↦ hμ e.1))
    (positiveMaximumPrinciple_graphGenerator hr hp hq (fun i ↦ (hc i).le) (fun _ ↦ le_rfl)
      (fun e ↦ hμ e.1))
    one_pos (isResolventAt_graphGenerator_oneExit hr hp hq hc hq1 hμ one_pos).smul_sub_surjective

/-- **Remark 1 generator uniqueness (`d = 0, q < 1, 0 < c`)**. -/
theorem graphGenerator_eq_generator_oneExit {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {p c q : Fin N → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hc : ∀ i, 0 < c i) (hq1 : ∀ i, q i < 1)
    {μ₁ : Fin N → Measure (Σ j : Fin N, IntervalI (r j))} [∀ i, IsFiniteMeasure (μ₁ i)]
    (hμ : ∀ i, μ₁ i Set.univ ≤ 1) :
    ∃! T : ContractionSemigroup C(Σ j : Fin N, IntervalI (r j), ℝ), IsFellerSemigroupC T ∧
      T.toStronglyContinuousSemigroup.generator = graphGenerator N r hr p c q 0 (fun e ↦ μ₁ e.1) ∧
      T.resolventFun = graphOneExitConcatResolvent N r hr p c q μ₁ :=
  (existsUnique_fellerSemigroupC_of_generator
    (isFellerGeneratorC_graphGenerator_oneExit hr hp hq hc hq1 hμ)
    (fun _ h ↦ graphOneExitConcatResolvent_of_nonpos N r hr p c q μ₁ h)
    (fun _ h ↦ isResolventAt_graphGenerator_oneExit hr hp hq hc hq1 hμ h)).2

/-- Mixed component parametrization (conservative Feller processes, Example A half-lines,
Example B two- and one-exit intervals, and Example C star graphs) for Remark 2. -/
inductive MixedComponent where
  | conservative (S : Type) [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
      [OpensMeasurableSpace S] (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (hR : IsFellerResolvent R)
      (hcons : IsFellerResolvent.isConservative R)
  | halfLine (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hab : 0 < a + b)
  | intervalTwo (r : ℝ) (hr : 0 < r) (p c q d : ℝ) (hp : p ∈ Set.Icc 0 1)
      (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) (hd : 0 < d)
  | intervalOneLeft (r : ℝ) (hr : 0 < r) (p c q : ℝ) (hp : p ∈ Set.Icc 0 1)
      (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) (hq1 : q < 1)
  | intervalOneRight (r : ℝ) (hr : 0 < r) (p q d : ℝ) (hp : p ∈ Set.Icc 0 1)
      (hq : q ∈ Set.Icc 0 1) (hd : 0 < d) (hp1 : p < 1)
  | star (κ : ℕ) (hκ : 0 < κ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ)
      (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j, 0 ≤ α j) (hα_sum : β + ∑ j, α j = 1)
      (hq : q ∈ Set.Icc 0 1) (hd : 0 < d)

/-- Carrier state space associated to a `MixedComponent`. -/
@[reducible, expose] def MixedSpace : MixedComponent → Type
  | @MixedComponent.conservative S _ _ _ _ _ _ _ => S | .halfLine .. => HalfLineComp
  | .intervalTwo r .. | .intervalOneLeft r .. | .intervalOneRight r .. => IntervalI r
  | .star κ _ r .. => StarGraph κ r
@[reducible] instance instTopologicalSpaceMixedSpace (c : MixedComponent) :
    TopologicalSpace (MixedSpace c) := match c with
  | @MixedComponent.conservative _ h _ _ _ _ _ _ => h | .halfLine .. | .intervalTwo ..
  | .intervalOneLeft .. | .intervalOneRight .. | .star .. => inferInstance
instance instCompactSpaceMixedSpace (c : MixedComponent) : CompactSpace (MixedSpace c) :=
  match c with
  | @MixedComponent.conservative _ _ h _ _ _ _ _ => h | .halfLine .. | .intervalTwo ..
  | .intervalOneLeft .. | .intervalOneRight .. | .star .. => inferInstance
@[reducible] instance instMeasurableSpaceMixedSpace (c : MixedComponent) :
    MeasurableSpace (MixedSpace c) := match c with
  | @MixedComponent.conservative _ _ _ h _ _ _ _ => h | .halfLine .. => borel HalfLineComp
  | .intervalTwo .. | .intervalOneLeft .. | .intervalOneRight .. | .star .. => inferInstance
instance instOpensMeasurableSpaceMixedSpace (c : MixedComponent) :
    OpensMeasurableSpace (MixedSpace c) := match c with
  | @MixedComponent.conservative _ _ _ _ h _ _ _ => h
  | .halfLine .. => @OpensMeasurableSpace.mk _ (instTopologicalSpaceMixedSpace _)
      (instMeasurableSpaceMixedSpace _) le_rfl
  | .intervalTwo .. | .intervalOneLeft .. | .intervalOneRight .. | .star .. => inferInstance

/-- Number of regular exit points on a `MixedComponent`. -/
@[reducible, expose] def mixedExitCount : MixedComponent → ℕ
  | @MixedComponent.conservative _ _ _ _ _ _ _ _ => 0
  | .halfLine .. | .intervalOneLeft .. | .intervalOneRight .. => 1
  | .intervalTwo .. => 2 | .star κ .. => κ

/-- Component Feller resolvent associated to a `MixedComponent`. -/
@[expose] def mixedResolvent :
    (c : MixedComponent) → ℝ → C(MixedSpace c, ℝ) →L[ℝ] C(MixedSpace c, ℝ)
  | @MixedComponent.conservative _ _ _ _ _ R _ _ => R
  | .halfLine a b c ha hb hc hab => (exaASemigroup a b c ha hb hc.le hab).resolventFun
  | .intervalTwo r hr p c q d _ _ _ _ => exaBResolvent r hr p c q d
  | .intervalOneLeft r hr p c q _ _ _ _ => exaBResolvent r hr p c q 0
  | .intervalOneRight r hr p q d _ _ _ _ => exaBResolvent r hr p 0 q d
  | .star κ hκ _ hr β α q d _ _ _ _ _ => exaCResolvent κ hκ hr β α q d

/-- Excessive boundary family `nad` on a `MixedComponent`. -/
@[expose] def mixedBoundaryNad :
    (c : MixedComponent) → Fin (mixedExitCount c) → C(MixedSpace c, ℝ)
  | @MixedComponent.conservative _ _ _ _ _ _ _ _ => Fin.elim0
  | .halfLine .. | .intervalOneLeft .. | .intervalOneRight .. => fun _ ↦ 1
  | .intervalTwo r hr p c q d _ _ _ _ => ![exaBPhi1 r hr p c q d, exaBPhi2 r hr p c q d]
  | .star κ hκ _ hr β α q d _ _ _ _ _ => exaCPhi κ hκ hr β α q d
private lemma mixedComponent_isFellerAndBoundary (c : MixedComponent) :
    IsFellerResolvent (mixedResolvent c) ∧
      ((mixedExitCount c = 0 ∧ IsFellerResolvent.isConservative (mixedResolvent c)) ∨
        IsFellerBoundaryFamily (mixedResolvent c) (mixedBoundaryNad c)) := by
  cases c with
  | conservative _ _ hR hcons => exact ⟨hR, Or.inl ⟨rfl, hcons⟩⟩
  | halfLine _ _ _ ha hb hc hab =>
    obtain ⟨nad, hker, hex, hnt, hsum⟩ := hasRegularFellerBoundary_exaASemigroup ha hb hc hab
    have hnad : nad = fun _ : Fin 1 ↦ 1 := by
      ext j x; rw [Subsingleton.elim j 0]; simpa using congrArg (fun g : C(_, ℝ) ↦ g x) hsum
    exact ⟨isFellerResolvent_exaASemigroup ha hb hc.le hab, Or.inr <|
      by dsimp only [mixedResolvent, mixedBoundaryNad]; exact hnad ▸ ⟨hker, hex, hnt, hsum⟩⟩
  | intervalTwo _ hr _ _ _ _ hp hq hc hd => exact ⟨(existsUnique_fellerSemigroupC_exaBGenerator
    hr hp hq hc.le hd.le).1, Or.inr (hasRegularFellerBoundary_exaBResolvent_two hr hp hq hc hd).1⟩
  | intervalOneLeft _ hr _ _ _ hp hq hc hq1 => exact
    ⟨(existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc.le le_rfl).1,
      Or.inr (hasRegularFellerBoundary_exaBResolvent_one_left hr hp hq hc hq1).1⟩
  | intervalOneRight _ hr _ _ _ hp hq hd hp1 => exact
    ⟨(existsUnique_fellerSemigroupC_exaBGenerator hr hp hq le_rfl hd.le).1,
      Or.inr (hasRegularFellerBoundary_exaBResolvent_one_right hr hp hq hd hp1).1⟩
  | star _ hκ _ hr _ _ _ _ hβ hα_nn hα_sum hq hd => exact
    ⟨(existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd.le).1,
      Or.inr (hasRegularFellerBoundary_exaCResolvent hκ hr hβ hα_nn hα_sum hq hd).1⟩

/-- **Remark 2 (mixed finite graph of conservative, half-line, interval, and star-graph
components, ll. 1284–1286)**: concatenation via sub-probability `μ` yields a Feller resolvent. -/
theorem isFellerResolvent_mixedGraph_concatResolvent {ι : Type*} [Fintype ι]
    (comp : ι → MixedComponent)
    {μ : (Σ i : ι, Fin (mixedExitCount (comp i))) → Measure (Σ i, MixedSpace (comp i))}
    [∀ e, IsFiniteMeasure (μ e)] (hμ : ∀ e, μ e Set.univ ≤ 1) :
    let S := fun i ↦ MixedSpace (comp i)
    let R := fun i ↦ mixedResolvent (comp i)
    let ℓ : (i : ι) → Fin (mixedExitCount (comp i)) → ℝ → C(S i, ℝ) :=
      fun i j ↦ excessiveExitLaw (R i) (mixedBoundaryNad (comp i) j)
    IsFellerResolvent (concatResolvent S R ℓ μ) ∧
      ∃! T : ContractionSemigroup C(Σ i, S i, ℝ),
        IsFellerSemigroupC T ∧ ∀ lam : ℝ, 0 < lam →
          T.resolventFun lam = concatResolvent S R ℓ μ lam :=
  isFellerResolvent_concatResolvent_of_boundary _ (fun i ↦ mixedBoundaryNad (comp i))
    (fun i ↦ (mixedComponent_isFellerAndBoundary (comp i)).1) hμ
    fun i ↦ (mixedComponent_isFellerAndBoundary (comp i)).2

/-- Conservativity of the mixed-component concatenated resolvent and semigroup for
probability jump measures `μ`. -/
theorem isConservative_mixedGraph_concatResolvent_of_prob {ι : Type*} [Fintype ι]
    (comp : ι → MixedComponent)
    {μ : (Σ i : ι, Fin (mixedExitCount (comp i))) → Measure (Σ i, MixedSpace (comp i))}
    [∀ e, IsProbabilityMeasure (μ e)] :
    let S := fun i ↦ MixedSpace (comp i)
    let R := fun i ↦ mixedResolvent (comp i)
    let ℓ : (i : ι) → Fin (mixedExitCount (comp i)) → ℝ → C(S i, ℝ) :=
      fun i j ↦ excessiveExitLaw (R i) (mixedBoundaryNad (comp i) j)
    IsFellerResolvent.isConservative (concatResolvent S R ℓ μ) ∧
      ∀ T : ContractionSemigroup C(Σ i, S i, ℝ),
        T.resolventFun = concatResolvent S R ℓ μ → IsFellerSemigroupC.isConservative T := by
  intro S R ℓ; have hR i := (mixedComponent_isFellerAndBoundary (comp i)).1
  have hcons := isConservative_concatResolvent_of_prob (μ := μ) S hR
    (fun i j ↦ (mixedComponent_isFellerAndBoundary (comp i)).2.elim
      (fun h ↦ Fin.elim0 (h.1 ▸ j)) fun h ↦ h.isExitLaw_excessiveExitLaw (hR i) j)
    fun i l hl ↦ (mixedComponent_isFellerAndBoundary (comp i)).2.elim
      (fun h ↦ by rw [Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (h.1 ▸ j), lifetimeExitLaw_def,
        h.2 l hl, sub_self]) fun h ↦ h.sum_excessiveExitLaw_eq_lifetimeExitLaw l
  exact ⟨hcons, fun T hT ↦ (isConservative_iff_isConservative_resolventFun T).mpr (hT ▸ hcons)⟩

/-- **Erratum counterexample for `\eqref{asgt:2}`** (`konkusarchiv.tex`, l. 1228): printed `+ c_i`
instead of `+ d_i` at `r_i`. On `N = 1, r = 1, p = 0, c = 1, q = 0, d = 2, μ = 0`,
`u := graphConcatResolvent ... 1 1` is in `graphDomain` yet fails printed `\eqref{asgt:2}`. -/
theorem asgt_2_erratum_ne :
    let r : Fin 1 → ℝ := fun _ ↦ 1; let hr : ∀ i, 0 < r i := fun _ ↦ one_pos
    let p : Fin 1 → ℝ := fun _ ↦ 0; let c : Fin 1 → ℝ := fun _ ↦ 1
    let q : Fin 1 → ℝ := fun _ ↦ 0; let d : Fin 1 → ℝ := fun _ ↦ 2
    let μ : (Σ _ : Fin 1, Fin 2) → Measure (Σ j : Fin 1, IntervalI (r j)) := fun _ ↦ 0
    let u := graphConcatResolvent 1 r hr p c q d μ 1 1
    u ∈ graphDomain 1 r hr p c q d μ ∧
      exaBF2 (r 0) (hr 0) (q 0) (c 0) (sigmaRestrict (fun j ↦ IntervalI (r j)) 0 u) ≠ 0 ∧
      exaBF2 (r 0) (hr 0) (q 0) (c 0) (sigmaRestrict (fun j ↦ IntervalI (r j)) 0 u) ≠
        d 0 * ∫ z, u z ∂(μ ⟨0, 1⟩) := by
  intro r hr p c q d μ u
  have hp0 : ∀ _ : Fin 1, (0 : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hμ : ∀ e, μ e Set.univ ≤ 1 := fun _ ↦ by simp [μ]
  have hres := isResolventAt_graphGenerator (p := p) (c := c) (q := q) (d := d) (μ := μ) hr
    hp0 hp0 (fun _ ↦ one_pos) (fun _ ↦ by norm_num) hμ one_pos
  have hu_nn : 0 ≤ u := (positiveMaximumPrinciple_graphGenerator hr hp0 hp0 (fun _ ↦ zero_le_one)
    (fun _ ↦ by norm_num) hμ).nonneg_of_smul_sub_nonneg (f := ⟨u, hres.mem_domain 1⟩) one_pos
    (by rw [hres.smul_sub_apply 1]; exact ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one)
  let v := sigmaRestrict (fun j ↦ IntervalI (r j)) 0 u; let vr := intervalRight (r 0) (hr 0)
  obtain ⟨hv_c2, hv_bc⟩ := mem_graphDomain_iff.mp (hres.mem_domain 1)
  have hne0 : exaBF2 (r 0) (hr 0) (q 0) (c 0) v ≠ 0 := fun hz ↦ by
    have h2 := (hv_bc 0).2; dsimp [q, c, d, μ] at h2 hz
    simp only [graphF2_def, exaBF2_def, integral_zero_measure, mul_zero, sub_zero, zero_mul,
      one_mul, zero_add] at h2 hz
    have hd2 := intervalDeriv2_nonpos_of_isMax_left_step (hasContinuousSecondDeriv_smul (-1)
      (hv_c2 0)) (x₀ := vr) (hr 0) (fun x ↦ show (-1 : ℝ) * v x ≤ (-1 : ℝ) * v vr by
        linarith [show 0 ≤ v x from hu_nn ⟨0, x⟩])
      (by rw [intervalDeriv_smul (-1) (hv_c2 0)]; linarith)
    have hpde := DFunLike.congr_fun (hres.smul_sub_apply 1) ⟨0, vr⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      graphGenerator_apply_sigmaMk, ContinuousMap.one_apply, intervalDeriv2_smul (-1) (hv_c2 0),
      one_mul] at hpde hd2
    change v vr - (1 / 2 : ℝ) * intervalDeriv2 (r 0) (hr 0) v vr = 1 at hpde; linarith
  exact ⟨hres.mem_domain 1, hne0, by simpa [μ] using hne0⟩
end Papers.arxiv_2204_09354
end
