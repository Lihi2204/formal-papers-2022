module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial Domains, Smooth Source Mollifier, Ray Geometry, and Phase Kernel for the Stationary RTE

This module formalizes the geometric domains, regularized point-source mollifier, unit ray-direction
field, directional-ratio estimates, and Henyey–Greenstein scattering kernel underlying the
stationary radiative transport equation (RTE) and its coefficient inverse problem in
$\mathbb{R}^{n+1}$ (`EuclideanSpace ℝ (Fin (n + 1))`), where `Fin.castSucc i`
($i \in \mathrm{Fin}\,n$) indexes horizontal coordinates $x_1, \dots, x_n$ and `Fin.last n`
indexes the vertical coordinate $y$.

## Main declarations

* `rtePrism`, `rteClosedPrism`, `closure_rtePrism_eq`,
  `rteBottomBoundary`, `rteClosedBottomBoundary`,
  `rteTopBoundary`, `rteLateralBoundary`, `rteSlab`,
  `rteUpperSlab`, `rteClosedUpperSlab`, `rteSourcePoint`,
  `rteSourceSegment`, `disjoint_rteSourceSegment_rteClosedPrism`,
  `last_le_norm_sub_rteSourcePoint`, `rteSourcePoint_ne_of_last_pos`:
  prisms $\Omega, \overline{\Omega}$, boundary faces, slabs, and source segment $\Gamma_d$.
* `rteLiteralBumpRaw`, `lintegral_rteLiteralBumpRaw_eq_top`,
  `not_integrableOn_rteLiteralBumpRaw`,
  `not_exists_normConst_rteLiteralBumpRaw`,
  `not_continuous_smul_rteLiteralBumpRaw`: divergence and discontinuity of the literal
  positive-exponent bump formula on $B(0, \varepsilon)$ for $\varepsilon > 0$.
* `rteBumpRaw`, `rteSourceMollifier`, `rteBumpRaw_eq_ite`,
  `contDiff_rteSourceMollifier`, `hasCompactSupport_rteSourceMollifier`,
  `integral_rteSourceMollifier`, `setIntegral_ball_rteSourceMollifier`,
  `rteSourceMollifier_sub_eq_zero_of_mem_rteClosedPrism`: smooth radial unit-mass source
  mollifier vanishing on $\overline{\Omega} - \Gamma_d$ for $\varepsilon \le a$.
* `rteRayDir`, `norm_rteRayDir_eq_one`, `rteRayDir_last_pos`,
  `contDiffAt_rteRayDir`, `hasDerivAt_rteRayDir_coord`,
  `rteRayRatioBound`, `abs_rteRayDir_div_last_le`,
  `abs_deriv_rteRayDir_div_last_le`, `henyeyGreensteinKernel`,
  `henyeyGreensteinKernel_pos`, `contDiff_henyeyGreensteinKernel`:
  unit ray vector $\nu(\mathbf{x}, \alpha)$, $O(1 / a)$ ratio bounds, and Henyey–Greenstein kernel.

## Source correspondence

* `arXiv:2206.11675v1`, Section 2, `(2.0)`–`(2.6)`, `(2.13)`, `(2.40)`, `(2.130)`:
  `rtePrism`, `rteClosedPrism`, `rteBottomBoundary`, `rteClosedBottomBoundary`, `rteTopBoundary`,
  `rteLateralBoundary`, `rteSlab`, `rteUpperSlab`, `rteClosedUpperSlab`, `rteSourcePoint`,
  `rteSourceSegment`, `rteLiteralBumpRaw`, `rteBumpRaw`, `rteSourceMollifier`, `rteRayDir`.
* `arXiv:2206.11675v1`, Section 3.1, `(3.6)` and Section 6.1, `(6.2)`:
  `rteRayRatioBound`, `abs_rteRayDir_div_last_le`, `abs_deriv_rteRayDir_div_last_le`,
  `henyeyGreensteinKernel`, `henyeyGreensteinKernel_pos`, `contDiff_henyeyGreensteinKernel`.

## Formalization notes

* **Missing minus sign in the source mollifier exponent (`arXiv:2206.11675v1`, Section 2,
  `(2.5)`–`(2.50)`)**: Printing $\exp(|\mathbf{x}|^2 / (\varepsilon^2 - |\mathbf{x}|^2))$ rather
  than $\exp(-|\mathbf{x}|^2 / (\varepsilon^2 - |\mathbf{x}|^2))$ on $|\mathbf{x}| < \varepsilon$
  gives an infinite integral on $B(0, \varepsilon)$ (`lintegral_rteLiteralBumpRaw_eq_top`,
  `not_integrableOn_rteLiteralBumpRaw`), admits no constant satisfying `(2.50)`
  (`not_exists_normConst_rteLiteralBumpRaw`), and has no nonzero continuous multiple
  (`not_continuous_smul_rteLiteralBumpRaw`). Defining `rteBumpRaw` via
  $e \cdot \mathrm{expNegInvGlue}(1 - \|\mathbf{x}\|^2 / \varepsilon^2)$ yields the intended
  radially symmetric $C^\infty$ unit-mass mollifier `rteSourceMollifier`.
* **Vertical component in equation `(3.6)` (`arXiv:2206.11675v1`, Section 3.1)**: Equation `(3.6)`
  states $k = 1, \dots, n$, while `(3.8)` also uses $k = n + 1$; `abs_deriv_rteRayDir_div_last_le`
  proves the $O(1 / a)$ bound for all $k \in \mathrm{Fin}\,(n + 1)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal RealInnerProductSpace

/-! ### Section 1: Spatial Domains and External Source Segment -/

/-- Open prism $\Omega = \{\mathbf{x} : (\forall i < n,\, x_i \in (-A, A)) \land y \in (a, b)\}$. -/
def rtePrism (n : ℕ) (A a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) ∈ Set.Ioo a b}
/-- Definitional set expression for `rtePrism`. -/
theorem rtePrism_def (n : ℕ) (A a b : ℝ) : rtePrism n A a b =
    {x | (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) ∈ Set.Ioo a b} := by rfl
@[simp, grind =] theorem mem_rtePrism {n : ℕ} {A a b : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rtePrism n A a b ↔
      (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) ∈ Set.Ioo a b := by rfl
/-- Closed prism
$\overline{\Omega} = \{\mathbf{x} : (\forall i < n,\, x_i \in [-A, A]) \land y \in [a, b]\}$. -/
def rteClosedPrism (n : ℕ) (A a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧ x (Fin.last n) ∈ Set.Icc a b}
/-- Definitional set expression for `rteClosedPrism`. -/
theorem rteClosedPrism_def (n : ℕ) (A a b : ℝ) : rteClosedPrism n A a b =
    {x | (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧ x (Fin.last n) ∈ Set.Icc a b} := by rfl
@[simp, grind =] theorem mem_rteClosedPrism {n : ℕ} {A a b : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} : x ∈ rteClosedPrism n A a b ↔
      (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧ x (Fin.last n) ∈ Set.Icc a b := by rfl

/-- Openness of `rtePrism n A a b` in $\mathbb{R}^{n+1}$. -/
theorem isOpen_rtePrism (n : ℕ) (A a b : ℝ) : IsOpen (rtePrism n A a b) := by
  have h_eq : rtePrism n A a b =
      (⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i.castSucc) ⁻¹' Set.Ioo (-A) A) ∩
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n)) ⁻¹' Set.Ioo a b := by ext x; simp
  exact h_eq ▸ (isOpen_iInter_of_finite fun i : Fin n ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i.castSucc)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (Fin.last n)))
/-- Closedness of `rteClosedPrism n A a b` in $\mathbb{R}^{n+1}$. -/
theorem isClosed_rteClosedPrism (n : ℕ) (A a b : ℝ) : IsClosed (rteClosedPrism n A a b) := by
  have h_eq : rteClosedPrism n A a b =
      (⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i.castSucc) ⁻¹' Set.Icc (-A) A) ∩
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n)) ⁻¹' Set.Icc a b := by ext x; simp
  exact h_eq ▸ (isClosed_iInter fun i : Fin n ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i.castSucc)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (Fin.last n)))
/-- Compactness of `rteClosedPrism n A a b` in $\mathbb{R}^{n+1}$. -/
theorem isCompact_rteClosedPrism (n : ℕ) (A a b : ℝ) : IsCompact (rteClosedPrism n A a b) := by
  let M : ℝ := max |A| (max |a| |b|)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt ((n + 1 : ℝ) * M ^ 2)))
    (isClosed_rteClosedPrism n A a b) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hM : 0 ≤ M := (abs_nonneg A).trans (le_max_left _ _)
  have hcoord : ∀ k : Fin (n + 1), (x k) ^ 2 ≤ M ^ 2 := Fin.lastCases
    (sq_le_sq.mpr <| by
      rw [abs_of_nonneg hM]
      exact (abs_le.mpr ⟨by linarith [hx.2.1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [hx.2.2, le_abs_self b, le_max_right |a| |b|]⟩).trans (le_max_right |A| _))
    (fun i ↦ sq_le_sq.mpr <| by
      rw [abs_of_nonneg hM]
      exact (abs_le.mpr ⟨by linarith [(hx.1 i).1, le_abs_self A],
        by linarith [(hx.1 i).2, le_abs_self A]⟩).trans (le_max_left |A| _))
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_le_sum fun k _ ↦ hcoord k).trans_eq (by simp)
/-- Inclusion of `rtePrism n A a b` in `rteClosedPrism n A a b`. -/
theorem rtePrism_subset_rteClosedPrism (n : ℕ) (A a b : ℝ) :
    rtePrism n A a b ⊆ rteClosedPrism n A a b :=
  fun _ hx ↦ ⟨fun i ↦ Set.Ioo_subset_Icc_self (hx.1 i), Set.Ioo_subset_Icc_self hx.2⟩
/-- When $A > 0$ and $a < b$, `closure (rtePrism n A a b) = rteClosedPrism n A a b`. -/
theorem closure_rtePrism_eq {n : ℕ} {A a b : ℝ} (hA : 0 < A) (hab : a < b) :
    closure (rtePrism n A a b) = rteClosedPrism n A a b := by
  refine Subset.antisymm
    (closure_minimal (rtePrism_subset_rteClosedPrism n A a b) (isClosed_rteClosedPrism n A a b))
    fun x hx ↦ ?_
  let c : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.lastCases ((a + b) / 2) fun _ : Fin n ↦ (0 : ℝ))
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ (1 - t) • x + t • c
  have hγ0 : γ 0 = x := by simp [γ]
  have h_tendsto : Tendsto γ (𝓝[Set.Ioo 0 1] 0) (𝓝 x) := by
    have hcont : Continuous γ := by fun_prop
    rw [← hγ0]; exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h_neBot : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  refine mem_closure_of_tendsto h_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hc : c i.castSucc = 0 := by simp [c]
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, mul_zero, add_zero, Set.mem_Ioo]
    constructor <;> nlinarith [ht.1, ht.2, (hx.1 i).1, (hx.1 i).2]
  · have hc : c (Fin.last n) = (a + b) / 2 := by simp [c]
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, Set.mem_Ioo]
    constructor <;> nlinarith [ht.1, ht.2, hx.2.1, hx.2.2]

/-- Open bottom face $\partial_1 \Omega$ where $x_i \in (-A, A)$ and $y = a$. -/
def rteBottomBoundary (n : ℕ) (A a : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) = a}
/-- Definitional set expression for `rteBottomBoundary`. -/
theorem rteBottomBoundary_def (n : ℕ) (A a : ℝ) : rteBottomBoundary n A a =
    {x | (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) = a} := by rfl
@[simp, grind =] theorem mem_rteBottomBoundary {n : ℕ} {A a : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} : x ∈ rteBottomBoundary n A a ↔
      (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) = a := by rfl
/-- Closed bottom face $\overline{\partial_1 \Omega} = \{\mathbf{x} :
\forall i < n,\, x_i \in [-A, A],\, y = a\}$. -/
def rteClosedBottomBoundary (n : ℕ) (A a : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧ x (Fin.last n) = a}
/-- Definitional set expression for `rteClosedBottomBoundary`. -/
theorem rteClosedBottomBoundary_def (n : ℕ) (A a : ℝ) : rteClosedBottomBoundary n A a =
    {x | (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧ x (Fin.last n) = a} := by rfl
@[simp, grind =] theorem mem_rteClosedBottomBoundary {n : ℕ} {A a : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} : x ∈ rteClosedBottomBoundary n A a ↔
      (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧ x (Fin.last n) = a := by rfl
private lemma rteClosedBottomBoundary_eq_rteClosedPrism (n : ℕ) (A a : ℝ) :
    rteClosedBottomBoundary n A a = rteClosedPrism n A a a := by ext x; simp
/-- Closedness of `rteClosedBottomBoundary n A a`. -/
theorem isClosed_rteClosedBottomBoundary (n : ℕ) (A a : ℝ) :
    IsClosed (rteClosedBottomBoundary n A a) :=
  rteClosedBottomBoundary_eq_rteClosedPrism n A a ▸ isClosed_rteClosedPrism n A a a
/-- Compactness of `rteClosedBottomBoundary n A a`. -/
theorem isCompact_rteClosedBottomBoundary (n : ℕ) (A a : ℝ) :
    IsCompact (rteClosedBottomBoundary n A a) :=
  rteClosedBottomBoundary_eq_rteClosedPrism n A a ▸ isCompact_rteClosedPrism n A a a
/-- Nonemptiness of `rteClosedBottomBoundary n A a` whenever $0 \le A$. -/
theorem rteClosedBottomBoundary_nonempty {n : ℕ} {A a : ℝ} (hA : 0 ≤ A) :
    (rteClosedBottomBoundary n A a).Nonempty := by
  refine ⟨WithLp.toLp 2 (Fin.lastCases a fun _ : Fin n ↦ (0 : ℝ)), ?_⟩
  simp only [mem_rteClosedBottomBoundary, Fin.lastCases_castSucc, Fin.lastCases_last, Set.mem_Icc,
    and_true]
  exact fun _ ↦ ⟨by linarith, hA⟩
/-- Inclusion of `rteBottomBoundary n A a` into `rteClosedBottomBoundary n A a`. -/
theorem rteBottomBoundary_subset_rteClosedBottomBoundary (n : ℕ) (A a : ℝ) :
    rteBottomBoundary n A a ⊆ rteClosedBottomBoundary n A a :=
  fun _ hx ↦ ⟨fun i ↦ Set.Ioo_subset_Icc_self (hx.1 i), hx.2⟩
/-- Inclusion of `rteClosedBottomBoundary n A a` into `rteClosedPrism n A a b` when $a \le b$. -/
theorem rteClosedBottomBoundary_subset_rteClosedPrism {n : ℕ} {A a b : ℝ} (hab : a ≤ b) :
    rteClosedBottomBoundary n A a ⊆ rteClosedPrism n A a b := by
  intro x hx; rw [mem_rteClosedPrism, hx.2]; exact ⟨hx.1, le_rfl, hab⟩
/-- Open top face $\partial_2 \Omega$ where $x_i \in (-A, A)$ and $y = b$. -/
def rteTopBoundary (n : ℕ) (A b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) = b}
/-- Definitional set expression for `rteTopBoundary`. -/
theorem rteTopBoundary_def (n : ℕ) (A b : ℝ) : rteTopBoundary n A b =
    {x | (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) = b} := by rfl
@[simp, grind =] theorem mem_rteTopBoundary {n : ℕ} {A b : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} : x ∈ rteTopBoundary n A b ↔
      (∀ i : Fin n, x i.castSucc ∈ Set.Ioo (-A) A) ∧ x (Fin.last n) = b := by rfl
/-- Lateral boundary $\partial_3 \Omega = \{\mathbf{x} : \forall i < n,\, x_i \in [-A, A],\,
(\exists i < n,\, x_i = \pm A),\, y \in (a, b)\}$. -/
def rteLateralBoundary (n : ℕ) (A a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧
    (∃ i : Fin n, x i.castSucc = A ∨ x i.castSucc = -A) ∧ x (Fin.last n) ∈ Set.Ioo a b}
/-- Definitional set expression for `rteLateralBoundary`. -/
theorem rteLateralBoundary_def (n : ℕ) (A a b : ℝ) : rteLateralBoundary n A a b =
    {x | (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧
      (∃ i : Fin n, x i.castSucc = A ∨ x i.castSucc = -A) ∧
      x (Fin.last n) ∈ Set.Ioo a b} := by rfl
@[simp, grind =] theorem mem_rteLateralBoundary {n : ℕ} {A a b : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} : x ∈ rteLateralBoundary n A a b ↔
      (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-A) A) ∧
        (∃ i : Fin n, x i.castSucc = A ∨ x i.castSucc = -A) ∧
        x (Fin.last n) ∈ Set.Ioo a b := by rfl
/-- Closed horizontal slab $\overline{D^{n+1}} = \{\mathbf{x} : y \in [0, b]\}$. -/
def rteSlab (n : ℕ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x (Fin.last n) ∈ Set.Icc 0 b}
/-- Definitional set expression for `rteSlab`. -/
theorem rteSlab_def (n : ℕ) (b : ℝ) : rteSlab n b = {x | x (Fin.last n) ∈ Set.Icc 0 b} := by rfl
@[simp, grind =] theorem mem_rteSlab {n : ℕ} {b : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rteSlab n b ↔ x (Fin.last n) ∈ Set.Icc 0 b := by rfl
/-- Closedness of the slab `rteSlab n b`. -/
theorem isClosed_rteSlab (n : ℕ) (b : ℝ) : IsClosed (rteSlab n b) :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (Fin.last n))
/-- Upper horizontal slab $D_a^{n+1} = \{\mathbf{x} : y \in (a, b]\}$. -/
def rteUpperSlab (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x (Fin.last n) ∈ Set.Ioc a b}
/-- Definitional set expression for `rteUpperSlab`. -/
theorem rteUpperSlab_def (n : ℕ) (a b : ℝ) :
    rteUpperSlab n a b = {x | x (Fin.last n) ∈ Set.Ioc a b} := by rfl
@[simp, grind =] theorem mem_rteUpperSlab {n : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rteUpperSlab n a b ↔ x (Fin.last n) ∈ Set.Ioc a b := by rfl
/-- Closed upper horizontal slab $\overline{D_a^{n+1}} = \{\mathbf{x} : y \in [a, b]\}$. -/
def rteClosedUpperSlab (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x (Fin.last n) ∈ Set.Icc a b}
/-- Definitional set expression for `rteClosedUpperSlab`. -/
theorem rteClosedUpperSlab_def (n : ℕ) (a b : ℝ) :
    rteClosedUpperSlab n a b = {x | x (Fin.last n) ∈ Set.Icc a b} := by rfl
@[simp, grind =] theorem mem_rteClosedUpperSlab {n : ℕ} {a b : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rteClosedUpperSlab n a b ↔ x (Fin.last n) ∈ Set.Icc a b := by rfl
/-- Closedness of `rteClosedUpperSlab n a b`. -/
theorem isClosed_rteClosedUpperSlab (n : ℕ) (a b : ℝ) : IsClosed (rteClosedUpperSlab n a b) :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (Fin.last n))
/-- External point source $\mathbf{x}_\alpha = (\alpha, 0, \dots, 0) \in \mathbb{R}^{n+1}$. -/
def rteSourcePoint (n : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 α
/-- Definitional formula for `rteSourcePoint`. -/
theorem rteSourcePoint_def (n : ℕ) (α : ℝ) :
    rteSourcePoint n α = EuclideanSpace.single 0 α := by rfl
@[simp, grind =] theorem rteSourcePoint_apply (n : ℕ) (α : ℝ) (k : Fin (n + 1)) :
    rteSourcePoint n α k = if k = 0 then α else 0 := by simp [rteSourcePoint]
@[simp, grind =] theorem rteSourcePoint_zero (n : ℕ) : rteSourcePoint n 0 = 0 := by ext k; simp
private def rteSourcePointCLM (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := rteSourcePoint n
      map_add' := fun a b ↦ by ext k; simp [rteSourcePoint_apply]; split_ifs <;> ring
      map_smul' := fun c a ↦ by ext k; simp [rteSourcePoint_apply] }
private lemma coe_rteSourcePointCLM (n : ℕ) : ⇑(rteSourcePointCLM n) = rteSourcePoint n := rfl
/-- External source segment $\Gamma_d = \{\mathbf{x}_\alpha : \alpha \in [-d, d]\}$. -/
def rteSourceSegment (n : ℕ) (d : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  rteSourcePoint n '' Set.Icc (-d) d
/-- Definitional formula for `rteSourceSegment`. -/
theorem rteSourceSegment_def (n : ℕ) (d : ℝ) :
    rteSourceSegment n d = rteSourcePoint n '' Set.Icc (-d) d := by rfl
@[simp, grind =] theorem mem_rteSourceSegment {n : ℕ} {d : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rteSourceSegment n d ↔ ∃ α ∈ Set.Icc (-d) d, rteSourcePoint n α = x := by rfl
/-- For $n \ge 1$, the vertical coordinate `Fin.last n` of $\mathbf{x}_\alpha$ vanishes. -/
theorem rteSourcePoint_last_eq_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    rteSourcePoint n α (Fin.last n) = 0 := by
  have hne : (Fin.last n : Fin (n + 1)) ≠ 0 := fun h ↦ by
    have hval := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hval; omega
  simp [hne]
/-- For $n \ge 1$ and $a > 0$, $\Gamma_d$ is disjoint from $\overline{\Omega}$. -/
theorem disjoint_rteSourceSegment_rteClosedPrism {n : ℕ} {A a b d : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) : Disjoint (rteSourceSegment n d) (rteClosedPrism n A a b) := by
  refine Set.disjoint_left.mpr fun x hxSrc hxPrism ↦ ?_
  rcases hxSrc with ⟨α, -, rfl⟩
  linarith [rteSourcePoint_last_eq_zero hn α, hxPrism.2.1]
/-- For $n \ge 1$ and $y \ge 0$, $\|\mathbf{x} - \mathbf{x}_\alpha\|$ dominates $y$. -/
theorem last_le_norm_sub_rteSourcePoint {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hn : 1 ≤ n) (hy : 0 ≤ x (Fin.last n)) : x (Fin.last n) ≤ ‖x - rteSourcePoint n α‖ := by
  calc x (Fin.last n)
      = |x (Fin.last n) - rteSourcePoint n α (Fin.last n)| := by
        rw [rteSourcePoint_last_eq_zero hn α, sub_zero, abs_of_nonneg hy]
    _ = ‖(x - rteSourcePoint n α) (Fin.last n)‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖x - rteSourcePoint n α‖ := PiLp.norm_apply_le (x - rteSourcePoint n α) (Fin.last n)
/-- For $n \ge 1$, any $\mathbf{x}$ with $y > 0$ satisfies $\mathbf{x} \neq \mathbf{x}_\alpha$. -/
theorem rteSourcePoint_ne_of_last_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hn : 1 ≤ n) (hy : 0 < x (Fin.last n)) : x ≠ rteSourcePoint n α := fun h ↦ by
  have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z (Fin.last n)) h
  rw [rteSourcePoint_last_eq_zero hn α] at hlast; exact hy.ne' hlast

/-! ### Section 2: Source Bump Function, Positive-Exponent Divergence, and Smooth Mollifier -/

/-- Unnormalized literal positive-exponent bump
$\mathbf{x} \mapsto \exp(\|\mathbf{x}\|^2 / (\varepsilon^2 - \|\mathbf{x}\|^2))$ on
$B(0, \varepsilon)$ and $0$ outside. -/
def rteLiteralBumpRaw (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if ‖x‖ < ε then Real.exp (‖x‖ ^ 2 / (ε ^ 2 - ‖x‖ ^ 2)) else 0
/-- Definitional formula for `rteLiteralBumpRaw`. -/
theorem rteLiteralBumpRaw_def (n : ℕ) (ε : ℝ) : rteLiteralBumpRaw n ε =
    fun x ↦ if ‖x‖ < ε then Real.exp (‖x‖ ^ 2 / (ε ^ 2 - ‖x‖ ^ 2)) else 0 := by rfl
/-- Pointwise evaluation of `rteLiteralBumpRaw`. -/
theorem rteLiteralBumpRaw_apply (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteLiteralBumpRaw n ε x =
      if ‖x‖ < ε then Real.exp (‖x‖ ^ 2 / (ε ^ 2 - ‖x‖ ^ 2)) else 0 := by rfl
@[simp, grind =]
theorem rteLiteralBumpRaw_neg (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteLiteralBumpRaw n ε (-x) = rteLiteralBumpRaw n ε x := by simp [rteLiteralBumpRaw]

private lemma rteLiteralBumpRaw_nonneg (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ rteLiteralBumpRaw n ε x := by
  rw [rteLiteralBumpRaw_apply]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- For every $n \in \mathbb{N}$ and $\varepsilon > 0$, the Lebesgue lower integral of
`rteLiteralBumpRaw n ε` over $B(0, \varepsilon)$ is $+\infty$. -/
theorem lintegral_rteLiteralBumpRaw_eq_top {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε,
      ENNReal.ofReal (rteLiteralBumpRaw n ε x) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hω_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hω_top : volume (Metric.ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  let v₁ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos hω_pos.ne' hω_top.ne
  have hv₁_ofReal : ENNReal.ofReal v₁ = volume (Metric.ball (0 : E) 1) :=
    ENNReal.ofReal_toReal hω_top.ne
  let c : ℝ := ε ^ 2 / 256 * (ε / 2) ^ n * v₁
  have hc_pos : 0 < c := by positivity
  by_contra h_ne_top
  set I := ∫⁻ x in Metric.ball (0 : E) ε, ENNReal.ofReal (rteLiteralBumpRaw n ε x)
  let M : ℝ := I.toReal + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (ε / 2) (c / M)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hc_pos hM_pos)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_cM : δ ≤ c / M := min_le_right _ _
  let r : ℝ := ε - δ
  let s : ℝ := (r + ε) / 2
  have hr_ge : ε / 2 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hrs : r < s := by dsimp [r, s]; linarith
  have hs_lt : s < ε := by dsimp [r, s]; linarith
  have hs_pos : 0 < s := hr_pos.trans hrs
  let S : Set E := Metric.ball (0 : E) s \ Metric.ball (0 : E) r
  have hS_sub : S ⊆ Metric.ball (0 : E) ε :=
    Set.sdiff_subset.trans (Metric.ball_subset_ball hs_lt.le)
  have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have h_pt : ∀ x ∈ S, Real.exp (ε / (8 * δ)) ≤ rteLiteralBumpRaw n ε x := fun x hx ↦ by
    have hxs : ‖x‖ < s := by simpa using hx.1
    have hxr : r ≤ ‖x‖ := by
      have hx_not : x ∉ Metric.ball (0 : E) r := hx.2; simpa [not_lt] using hx_not
    have hxε : ‖x‖ < ε := hxs.trans hs_lt
    rw [rteLiteralBumpRaw_apply]; split_ifs with hlt
    · refine Real.exp_le_exp.mpr ?_
      have h_num : (ε / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hr_ge, hxr]
      have h_den_pos : 0 < ε ^ 2 - ‖x‖ ^ 2 := by nlinarith [hxε, norm_nonneg x]
      have h_den_le : ε ^ 2 - ‖x‖ ^ 2 ≤ 2 * ε * δ := by
        dsimp [r] at hxr; nlinarith [hxr, hδ_pos, hε]
      calc ε / (8 * δ)
          = (ε / 2) ^ 2 / (2 * ε * δ) := by field_simp; ring
        _ ≤ ‖x‖ ^ 2 / (2 * ε * δ) := by gcongr
        _ ≤ ‖x‖ ^ 2 / (ε ^ 2 - ‖x‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h_den_pos h_den_le
    · exact absurd hxε hlt
  have h_vol : ENNReal.ofReal (δ / 2 * (ε / 2) ^ n * v₁) ≤ volume S := by
    have h_ball_s : volume (Metric.ball (0 : E) s) = ENNReal.ofReal (s ^ (n + 1) * v₁) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hs_pos, finrank_euclideanSpace_fin,
        ← hv₁_ofReal, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
    have h_ball_r : volume (Metric.ball (0 : E) r) = ENNReal.ofReal (r ^ (n + 1) * v₁) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hr_pos, finrank_euclideanSpace_fin,
        ← hv₁_ofReal, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
    rw [measure_sdiff (Metric.ball_subset_ball hrs.le) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, h_ball_s, h_ball_r,
      ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hr_pos.le _) hv₁_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrn_le_sn : r ^ n ≤ s ^ n := pow_le_pow_left₀ hr_pos.le hrs.le n
    have hrn_ge : (ε / 2) ^ n ≤ r ^ n := pow_le_pow_left₀ (half_pos hε).le hr_ge n
    have h_shell : (s - r) * r ^ n ≤ s ^ (n + 1) - r ^ (n + 1) :=
      (le_add_of_nonneg_right (mul_nonneg hs_pos.le (sub_nonneg.mpr hrn_le_sn))).trans_eq (by ring)
    have hs_sub_r : s - r = δ / 2 := by dsimp [r, s]; ring
    have h_step : δ / 2 * (ε / 2) ^ n ≤ s ^ (n + 1) - r ^ (n + 1) :=
      (mul_le_mul_of_nonneg_left hrn_ge (by positivity)).trans (hs_sub_r ▸ h_shell)
    nlinarith [hv₁_pos]
  have h_lintegral : ENNReal.ofReal M ≤ I := by
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (c / δ) :=
          ENNReal.ofReal_le_ofReal (by rwa [le_div_iff₀ hδ_pos, mul_comm, ← le_div_iff₀ hM_pos])
      _ ≤ ENNReal.ofReal (Real.exp (ε / (8 * δ))) *
            ENNReal.ofReal (δ / 2 * (ε / 2) ^ n * v₁) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht : 0 ≤ ε / (8 * δ) := by positivity
          have hexp_quad : (ε / (8 * δ)) ^ 2 / 2 ≤ Real.exp (ε / (8 * δ)) := by
            linarith [ht, Real.quadratic_le_exp_of_nonneg ht]
          have h_alg : (ε / (8 * δ)) ^ 2 / 2 * (δ / 2 * (ε / 2) ^ n * v₁) = c / δ := by
            dsimp [c]; field_simp; ring
          exact h_alg ▸ mul_le_mul_of_nonneg_right hexp_quad (by positivity)
      _ ≤ ENNReal.ofReal (Real.exp (ε / (8 * δ))) * volume S := by gcongr
      _ = ∫⁻ _x in S, ENNReal.ofReal (Real.exp (ε / (8 * δ))) := by simp
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (rteLiteralBumpRaw n ε x) :=
          setLIntegral_mono' hS_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (h_pt x hx)
      _ ≤ I := lintegral_mono_set hS_sub
  have h_le : M ≤ I.toReal := by
    have h1 := ENNReal.toReal_mono h_ne_top h_lintegral
    rwa [ENNReal.toReal_ofReal hM_pos.le] at h1
  dsimp [M] at h_le; linarith

/-- For $n \in \mathbb{N}$ and $\varepsilon > 0$, `rteLiteralBumpRaw n ε` is not integrable on
$B(0, \varepsilon)$. -/
theorem not_integrableOn_rteLiteralBumpRaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ¬ MeasureTheory.IntegrableOn (rteLiteralBumpRaw n ε) (Metric.ball 0 ε)
      MeasureTheory.volume := fun hInt ↦ by
  have h_fin := hInt.2
  rw [HasFiniteIntegral,
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (rteLiteralBumpRaw_nonneg n ε x),
    lintegral_rteLiteralBumpRaw_eq_top hε] at h_fin
  exact lt_irrefl ⊤ h_fin

/-- For $n \in \mathbb{N}$ and $\varepsilon > 0$, no constant $C \in \mathbb{R}$ normalizes the
Bochner integral of `rteLiteralBumpRaw n ε` on $B(0, \varepsilon)$ to $1$. -/
theorem not_exists_normConst_rteLiteralBumpRaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C : ℝ, C * (∫ x in Metric.ball 0 ε, rteLiteralBumpRaw n ε x) = 1 := by
  rintro ⟨C, hC⟩
  rw [integral_undef (not_integrableOn_rteLiteralBumpRaw hε), mul_zero] at hC
  exact zero_ne_one hC

/-- For $n \in \mathbb{N}$, $\varepsilon > 0$, and $C \neq 0$, `fun x ↦ C * rteLiteralBumpRaw n ε x`
is discontinuous on $\mathbb{R}^{n+1}$. -/
theorem not_continuous_smul_rteLiteralBumpRaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : C ≠ 0) :
    ¬ Continuous (fun x ↦ C * rteLiteralBumpRaw n ε x) := fun hcont ↦ by
  have hγ_cont : Continuous (rteSourcePoint n) :=
    coe_rteSourcePointCLM n ▸ (rteSourcePointCLM n).continuous
  have hg_cont : Continuous (fun t : ℝ ↦ |C * rteLiteralBumpRaw n ε (rteSourcePoint n t)|) :=
    continuous_abs.comp (hcont.comp hγ_cont)
  have hnorm : ∀ t : ℝ, ‖rteSourcePoint n t‖ = |t| := fun t ↦ by
    simp [rteSourcePoint, PiLp.norm_single]
  have hg_at_ε : |C * rteLiteralBumpRaw n ε (rteSourcePoint n ε)| = 0 := by
    have hε_norm : ¬ ‖rteSourcePoint n ε‖ < ε := by rw [hnorm ε, abs_of_pos hε]; exact lt_irrefl ε
    simp [rteLiteralBumpRaw, hε_norm]
  have h_tendsto :
      Tendsto (fun t : ℝ ↦ |C * rteLiteralBumpRaw n ε (rteSourcePoint n t)|)
        (𝓝[Set.Ioo 0 ε] ε) (𝓝 0) :=
    hg_at_ε ▸ (hg_cont.continuousAt (x := ε)).tendsto.mono_left nhdsWithin_le_nhds
  have h_neBot : (𝓝[Set.Ioo 0 ε] ε).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hε.ne]; simp [hε.le])
  have h_ge : ∀ᶠ t in 𝓝[Set.Ioo 0 ε] ε,
      |C| ≤ |C * rteLiteralBumpRaw n ε (rteSourcePoint n t)| := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_norm : ‖rteSourcePoint n t‖ < ε := by rw [hnorm t, abs_of_pos ht.1]; exact ht.2
    rw [rteLiteralBumpRaw_apply]; split_ifs
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine le_mul_of_one_le_right (abs_nonneg C) (Real.one_le_exp ?_)
    exact div_nonneg (sq_nonneg _) (by nlinarith [ht_norm, norm_nonneg (rteSourcePoint n t)])
  exact (abs_pos.mpr hC).not_ge (ge_of_tendsto h_tendsto h_ge)

/-- Repaired smooth radial bump
$\mathbf{x} \mapsto e \cdot \mathrm{expNegInvGlue}(1 - \|\mathbf{x}\|^2 / \varepsilon^2)$ for
$\varepsilon > 0$ (and $0$ for $\varepsilon \le 0$). -/
def rteBumpRaw (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if 0 < ε then Real.exp 1 * expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2) else 0
/-- Definitional formula for `rteBumpRaw`. -/
theorem rteBumpRaw_def (n : ℕ) (ε : ℝ) : rteBumpRaw n ε =
    fun x ↦ if 0 < ε then Real.exp 1 * expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2) else 0 := by rfl
/-- Pointwise evaluation of `rteBumpRaw`. -/
theorem rteBumpRaw_apply (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : rteBumpRaw n ε x =
    if 0 < ε then Real.exp 1 * expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2) else 0 := by rfl
@[simp, grind =] theorem rteBumpRaw_neg (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteBumpRaw n ε (-x) = rteBumpRaw n ε x := by simp [rteBumpRaw]

/-- Normalized unit-mass source mollifier
$f_\varepsilon(\mathbf{x}) = (\int \mathrm{rteBumpRaw}\,n\,\varepsilon)^{-1}
\cdot \mathrm{rteBumpRaw}\,n\,\varepsilon(\mathbf{x})$. -/
def rteSourceMollifier (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∫ y, rteBumpRaw n ε y)⁻¹ * rteBumpRaw n ε x
/-- Definitional formula for `rteSourceMollifier`. -/
theorem rteSourceMollifier_def (n : ℕ) (ε : ℝ) :
    rteSourceMollifier n ε = fun x ↦ (∫ y, rteBumpRaw n ε y)⁻¹ * rteBumpRaw n ε x := by rfl
/-- Pointwise evaluation of `rteSourceMollifier`. -/
theorem rteSourceMollifier_apply (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteSourceMollifier n ε x = (∫ y, rteBumpRaw n ε y)⁻¹ * rteBumpRaw n ε x := by rfl
@[simp, grind =]
theorem rteSourceMollifier_neg (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteSourceMollifier n ε (-x) = rteSourceMollifier n ε x := by simp [rteSourceMollifier]

/-- For $\varepsilon > 0$, `rteBumpRaw n ε x` equals
$\exp(-\|\mathbf{x}\|^2 / (\varepsilon^2 - \|\mathbf{x}\|^2))$ on $\|\mathbf{x}\| < \varepsilon$
and $0$ on $\|\mathbf{x}\| \ge \varepsilon$. -/
theorem rteBumpRaw_eq_ite {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteBumpRaw n ε x =
      if ‖x‖ < ε then Real.exp (-‖x‖ ^ 2 / (ε ^ 2 - ‖x‖ ^ 2)) else 0 := by
  have hraw : rteBumpRaw n ε x = Real.exp 1 * expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2) := by
    rw [rteBumpRaw_apply]; split_ifs; rfl
  rw [hraw]; split_ifs with hx
  · have hsq : ‖x‖ ^ 2 < ε ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x), abs_of_pos hε])
    have hpos : 0 < 1 - ‖x‖ ^ 2 / ε ^ 2 := by
      rw [sub_pos, div_lt_one (pow_pos hε 2)]; exact hsq
    have hden_ne : ε ^ 2 - ‖x‖ ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.ne'
    have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    have hglue : expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2) = Real.exp (-(1 - ‖x‖ ^ 2 / ε ^ 2)⁻¹) := by
      rw [expNegInvGlue]; split_ifs with hle
      · exfalso; linarith
      · rfl
    rw [hglue, ← Real.exp_add]; congr 1; field_simp; ring
  · have hsq : ε ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg x)]; exact not_lt.mp hx)
    have hnonpos : 1 - ‖x‖ ^ 2 / ε ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (pow_pos hε 2)]; exact hsq
    rw [expNegInvGlue.zero_of_nonpos hnonpos, mul_zero]

/-- $C^\infty$ smoothness of `rteBumpRaw n ε` on $\mathbb{R}^{n+1}$ for $\varepsilon > 0$. -/
theorem contDiff_rteBumpRaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (rteBumpRaw n ε) := by
  have h_eq : rteBumpRaw n ε = fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp 1 * expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2) := by ext x; simp [rteBumpRaw, hε]
  exact h_eq ▸ contDiff_const.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const (ε ^ 2))))

private lemma rteBumpRaw_nonneg (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ rteBumpRaw n ε x := by
  rw [rteBumpRaw_apply]; split_ifs
  · exact mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)
  · exact le_rfl
private lemma rteBumpRaw_pos_iff {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 < rteBumpRaw n ε x ↔ ‖x‖ < ε := by
  rw [rteBumpRaw_eq_ite hε x]; split_ifs with hx <;> simp [hx, Real.exp_pos]
private lemma rteBumpRaw_eq_zero_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ε ≤ ‖x‖) : rteBumpRaw n ε x = 0 := by
  rw [rteBumpRaw_eq_ite hε x]; split_ifs with hlt
  · exfalso; linarith
  · rfl
private lemma hasCompactSupport_rteBumpRaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rteBumpRaw n ε) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ε) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
  by_contra! hgt; exact hx (rteBumpRaw_eq_zero_of_le hε hgt.le)
private lemma integrable_rteBumpRaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (rteBumpRaw n ε) volume :=
  (contDiff_rteBumpRaw hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_rteBumpRaw hε)
private lemma integral_rteBumpRaw_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < ∫ y, rteBumpRaw n ε y :=
  integral_pos_of_integrable_nonneg_ne_zero (contDiff_rteBumpRaw hε).continuous
    (integrable_rteBumpRaw hε) (rteBumpRaw_nonneg n ε)
    (((rteBumpRaw_pos_iff hε 0).mpr (by simpa using hε)).ne')

/-- $C^\infty$ smoothness of `rteSourceMollifier n ε` for $\varepsilon > 0$. -/
theorem contDiff_rteSourceMollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (rteSourceMollifier n ε) := by
  rw [rteSourceMollifier_def]; exact contDiff_const.mul (contDiff_rteBumpRaw hε)
/-- Pointwise nonnegativity of `rteSourceMollifier n ε` for all $\varepsilon \in \mathbb{R}$. -/
theorem rteSourceMollifier_nonneg {n : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ rteSourceMollifier n ε x := by
  rw [rteSourceMollifier_apply]
  exact mul_nonneg (inv_nonneg.mpr (integral_nonneg (rteBumpRaw_nonneg n ε)))
    (rteBumpRaw_nonneg n ε x)
/-- For $\varepsilon > 0$, `0 < rteSourceMollifier n ε x ↔ ‖x‖ < ε`. -/
theorem rteSourceMollifier_pos_iff {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 < rteSourceMollifier n ε x ↔ ‖x‖ < ε := by
  rw [rteSourceMollifier_apply,
    mul_pos_iff_of_pos_left (inv_pos.mpr (integral_rteBumpRaw_pos hε))]
  exact rteBumpRaw_pos_iff hε x
/-- For $\varepsilon > 0$, `rteSourceMollifier n ε x = 0` when $\varepsilon \le \|\mathbf{x}\|$. -/
theorem rteSourceMollifier_eq_zero_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ε ≤ ‖x‖) : rteSourceMollifier n ε x = 0 := by
  rw [rteSourceMollifier_apply, rteBumpRaw_eq_zero_of_le hε hx, mul_zero]
/-- Compact support of `rteSourceMollifier n ε` for $\varepsilon > 0$. -/
theorem hasCompactSupport_rteSourceMollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rteSourceMollifier n ε) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ε) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
  by_contra! hgt; exact hx (rteSourceMollifier_eq_zero_of_le hε hgt.le)
/-- Global Lebesgue integrability of `rteSourceMollifier n ε` for $\varepsilon > 0$. -/
theorem integrable_rteSourceMollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (rteSourceMollifier n ε) volume :=
  (contDiff_rteSourceMollifier hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_rteSourceMollifier hε)
/-- Unit total mass $\int_{\mathbb{R}^{n+1}} f_\varepsilon = 1$ for $\varepsilon > 0$. -/
theorem integral_rteSourceMollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x, rteSourceMollifier n ε x = 1 := by
  rw [rteSourceMollifier_def, integral_const_mul,
    inv_mul_cancel₀ (integral_rteBumpRaw_pos hε).ne']
/-- Unit mass $\int_{\|\mathbf{x}\| < \varepsilon} f_\varepsilon = 1$ for $\varepsilon > 0$. -/
theorem setIntegral_ball_rteSourceMollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Metric.ball 0 ε, rteSourceMollifier n ε x = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    rteSourceMollifier_eq_zero_of_le hε (by simpa [not_lt] using hx)]
  exact integral_rteSourceMollifier hε
/-- Radial symmetry of `rteSourceMollifier n ε`. -/
theorem rteSourceMollifier_eq_of_norm_eq {n : ℕ} (ε : ℝ)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hxy : ‖x‖ = ‖y‖) :
    rteSourceMollifier n ε x = rteSourceMollifier n ε y := by
  simp only [rteSourceMollifier_apply, rteBumpRaw_apply, hxy]
/-- For $n \ge 1$ and $0 < \varepsilon \le a$, $f_\varepsilon(\mathbf{x} - \mathbf{x}_\alpha) = 0$
for all $\mathbf{x} \in \overline{\Omega}$ and $\alpha \in \mathbb{R}$. -/
theorem rteSourceMollifier_sub_eq_zero_of_mem_rteClosedPrism {n : ℕ} {A a b ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hεa : ε ≤ a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) (α : ℝ) :
    rteSourceMollifier n ε (x - rteSourcePoint n α) = 0 :=
  rteSourceMollifier_eq_zero_of_le hε
    ((hεa.trans hx.2.1).trans
      (last_le_norm_sub_rteSourcePoint hn ((hε.le.trans hεa).trans hx.2.1)))

/-! ### Section 3: Unit Ray Vector and Directional Ratio Bounds -/

/-- Unit ray-direction vector $\nu(\mathbf{x}, \alpha)$ from $\mathbf{x}_\alpha$ to $\mathbf{x}$. -/
def rteRayDir (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖x - rteSourcePoint n α‖⁻¹ • (x - rteSourcePoint n α)
/-- Definitional formula for `rteRayDir`. -/
theorem rteRayDir_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteRayDir n x α = ‖x - rteSourcePoint n α‖⁻¹ • (x - rteSourcePoint n α) := by rfl
/-- Coordinate evaluation of `rteRayDir`. -/
theorem rteRayDir_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) (k : Fin (n + 1)) :
    rteRayDir n x α k = (x k - rteSourcePoint n α k) / ‖x - rteSourcePoint n α‖ := by
  simp [rteRayDir, div_eq_inv_mul]
@[simp, grind =] theorem rteRayDir_self (n : ℕ) (α : ℝ) :
    rteRayDir n (rteSourcePoint n α) α = 0 := by simp [rteRayDir]
/-- For $n \ge 1$, `rteRayDir n x α (Fin.last n) = x (Fin.last n) / ‖x - rteSourcePoint n α‖`. -/
theorem rteRayDir_last_eq {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteRayDir n x α (Fin.last n) = x (Fin.last n) / ‖x - rteSourcePoint n α‖ := by
  rw [rteRayDir_apply, rteSourcePoint_last_eq_zero hn α, sub_zero]
/-- Whenever $\mathbf{x} \neq \mathbf{x}_\alpha$, `rteRayDir n x α` has unit Euclidean norm. -/
theorem norm_rteRayDir_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (h : x ≠ rteSourcePoint n α) : ‖rteRayDir n x α‖ = 1 := by
  rw [rteRayDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
/-- Every coordinate of `rteRayDir n x α` has absolute value at most $1$. -/
theorem abs_rteRayDir_coord_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ)
    (k : Fin (n + 1)) : |rteRayDir n x α k| ≤ 1 := by
  by_cases h : x = rteSourcePoint n α
  · subst h; simp
  · exact (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (rteRayDir n x α) k).trans_eq (norm_rteRayDir_eq_one h))
/-- For $n \ge 1$ and $y > 0$, $\nu_{n+1}(\mathbf{x}, \alpha) > 0$. -/
theorem rteRayDir_last_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hn : 1 ≤ n) (hy : 0 < x (Fin.last n)) (α : ℝ) : 0 < rteRayDir n x α (Fin.last n) := by
  rw [rteRayDir_last_eq hn x α]
  exact div_pos hy (norm_pos_iff.mpr (sub_ne_zero.mpr (rteSourcePoint_ne_of_last_pos hn hy)))
/-- Joint $C^\infty$ smoothness of $(\mathbf{x}, \alpha) \mapsto \nu(\mathbf{x}, \alpha)$ at every
$p = (\mathbf{x}, \alpha)$ satisfying $\mathbf{x} \neq \mathbf{x}_\alpha$. -/
theorem contDiffAt_rteRayDir {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ}
    (hp : p.1 ≠ rteSourcePoint n p.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteRayDir n q.1 q.2) p := by
  have hsrc : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteSourcePoint n q.2) :=
    coe_rteSourcePointCLM n ▸ (rteSourcePointCLM n).contDiff.comp contDiff_snd
  have hsub := contDiff_fst.contDiffAt.sub (hsrc.contDiffAt (x := p))
  have hne : p.1 - rteSourcePoint n p.2 ≠ 0 := sub_ne_zero.mpr hp
  exact ((hsub.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hsub
/-- Explicit coordinate derivative of $\beta \mapsto \nu_k(\mathbf{x}, \beta)$ at $\alpha$ for all
$k \in \mathrm{Fin}\,(n + 1)$ whenever $\mathbf{x} \neq \mathbf{x}_\alpha$. -/
theorem hasDerivAt_rteRayDir_coord {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hx : x ≠ rteSourcePoint n α) (k : Fin (n + 1)) :
    HasDerivAt (fun β ↦ rteRayDir n x β k)
      ((-(if k = 0 then (1 : ℝ) else 0) + rteRayDir n x α 0 * rteRayDir n x α k) /
        ‖x - rteSourcePoint n α‖) α := by
  let z : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun β ↦ x - rteSourcePoint n β
  have hnorm_pos : 0 < ‖z α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hnorm_ne : ‖z α‖ ≠ 0 := hnorm_pos.ne'
  have hz_deriv : HasDerivAt z (-rteSourcePoint n 1) α := by
    have hsrc : HasDerivAt (rteSourcePoint n) (rteSourcePoint n 1) α := by
      rw [← coe_rteSourcePointCLM n]
      simpa [coe_rteSourcePointCLM] using (rteSourcePointCLM n).hasFDerivAt.hasDerivAt (x := α)
    exact HasDerivAt.const_sub x hsrc
  have hinner : ⟪z α, -rteSourcePoint n 1⟫ = -(x 0 - α) := by
    rw [inner_neg_right, rteSourcePoint_def, EuclideanSpace.inner_single_right]; simp [z]
  have hsq_deriv : HasDerivAt (fun β ↦ ‖z β‖ ^ 2) (2 * -(x 0 - α)) α := by
    simpa [hinner] using hz_deriv.norm_sq
  have hnorm_deriv : HasDerivAt (fun β ↦ ‖z β‖) (-(x 0 - α) / ‖z α‖) α := by
    have hsqrt := hsq_deriv.sqrt (pow_ne_zero 2 hnorm_ne)
    have hfun : (fun β ↦ Real.sqrt (‖z β‖ ^ 2)) = fun β ↦ ‖z β‖ := by
      ext β; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq hnorm_pos.le] at hsqrt
    convert hsqrt using 1; field_simp
  have hinv_deriv : HasDerivAt (fun β ↦ ‖z β‖⁻¹) ((x 0 - α) / ‖z α‖ ^ 3) α := by
    convert hnorm_deriv.inv hnorm_ne using 1; field_simp
  have hcoord_deriv :
      HasDerivAt (fun β ↦ x k - rteSourcePoint n β k) (-(if k = 0 then (1 : ℝ) else 0)) α := by
    by_cases hk : k = 0
    · subst hk; simpa [rteSourcePoint_apply] using HasDerivAt.const_sub (x 0) (hasDerivAt_id α)
    · simpa [rteSourcePoint_apply, hk] using hasDerivAt_const α (x k)
  have hfun_eq : (fun β ↦ rteRayDir n x β k) = fun β ↦ (x k - rteSourcePoint n β k) * ‖z β‖⁻¹ := by
    ext β; rw [rteRayDir_apply, div_eq_mul_inv]
  rw [hfun_eq]
  convert hcoord_deriv.mul hinv_deriv using 1
  rw [rteRayDir_apply, rteRayDir_apply, rteSourcePoint_apply]
  have hk0 : (if (0 : Fin (n + 1)) = 0 then α else 0) = α := by simp
  rw [hk0]
  change (-(if k = 0 then (1 : ℝ) else 0) +
      (x 0 - α) / ‖z α‖ * ((x k - rteSourcePoint n α k) / ‖z α‖)) / ‖z α‖ =
    -(if k = 0 then (1 : ℝ) else 0) * ‖z α‖⁻¹ +
      (x k - rteSourcePoint n α k) * ((x 0 - α) / ‖z α‖ ^ 3)
  field_simp
/-- Value of `deriv (fun β ↦ rteRayDir n x β k) α` whenever $\mathbf{x} \neq \mathbf{x}_\alpha$. -/
theorem deriv_rteRayDir_coord {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hx : x ≠ rteSourcePoint n α) (k : Fin (n + 1)) :
    deriv (fun β ↦ rteRayDir n x β k) α =
      (-(if k = 0 then (1 : ℝ) else 0) + rteRayDir n x α 0 * rteRayDir n x α k) /
        ‖x - rteSourcePoint n α‖ :=
  (hasDerivAt_rteRayDir_coord hx k).deriv
/-- Explicit directional-ratio constant $M_3(A, d) = \max(2, \max(A + d, A(A + d)))$. -/
def rteRayRatioBound (A d : ℝ) : ℝ := max 2 (max (A + d) (A * (A + d)))
/-- Definitional formula for `rteRayRatioBound`. -/
theorem rteRayRatioBound_def (A d : ℝ) :
    rteRayRatioBound A d = max 2 (max (A + d) (A * (A + d))) := by rfl
/-- Strict positivity of `rteRayRatioBound A d` for all $A, d \in \mathbb{R}$. -/
theorem rteRayRatioBound_pos (A d : ℝ) : 0 < rteRayRatioBound A d :=
  lt_of_lt_of_le zero_lt_two (le_max_left 2 _)
/-- Horizontal-to-vertical ray-component ratio bound
$|\nu_i(\mathbf{x}, \alpha) / \nu_{n+1}(\mathbf{x}, \alpha)| \le M_3(A, d) / a$ on
$\overline{\Omega} \times [-d, d]$ for $n \ge 1$ and $a > 0$. -/
theorem abs_rteRayDir_div_last_le {n : ℕ} {A a b d : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (hx : x ∈ rteClosedPrism n A a b) (hα : α ∈ Set.Icc (-d) d)
    (i : Fin n) :
    |rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)| ≤ rteRayRatioBound A d / a := by
  have hy_ge : a ≤ x (Fin.last n) := hx.2.1
  have hy_pos : 0 < x (Fin.last n) := ha.trans_le hy_ge
  have hnorm_ne : ‖x - rteSourcePoint n α‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (rteSourcePoint_ne_of_last_pos hn hy_pos))
  have hdiv : rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n) =
      (x i.castSucc - rteSourcePoint n α i.castSucc) / x (Fin.last n) := by
    rw [rteRayDir_apply, rteRayDir_last_eq hn x α]; field_simp
  have hnum : |x i.castSucc - rteSourcePoint n α i.castSucc| ≤ A + d := by
    have hd_nonneg : 0 ≤ d := by linarith [hα.1, hα.2]
    have hsrc : |rteSourcePoint n α i.castSucc| ≤ d := by
      rw [rteSourcePoint_apply]; split_ifs
      · exact abs_le.mpr hα
      · simpa using hd_nonneg
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hx.1 i)) hsrc)
  have hAd_le : A + d ≤ rteRayRatioBound A d :=
    (le_max_left (A + d) _).trans (le_max_right 2 _)
  rw [hdiv, abs_div, abs_of_pos hy_pos]
  exact (div_le_div_of_nonneg_right hnum hy_pos.le).trans
    ((div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum) ha hy_ge).trans
      (div_le_div_of_nonneg_right hAd_le ha.le))
/-- Derivative-to-vertical ray-component ratio bound
$|\partial_\alpha \nu_k(\mathbf{x}, \alpha) / \nu_{n+1}(\mathbf{x}, \alpha)| \le M_3(A, d) / a$
for all $k \in \mathrm{Fin}\,(n + 1)$ whenever $n \ge 1$, $a > 0$, and
$\mathbf{x} \in \overline{\Omega}$. -/
theorem abs_deriv_rteRayDir_div_last_le {n : ℕ} {A a b d : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (hx : x ∈ rteClosedPrism n A a b) (k : Fin (n + 1)) :
    |deriv (fun β ↦ rteRayDir n x β k) α / rteRayDir n x α (Fin.last n)| ≤
      rteRayRatioBound A d / a := by
  have hy_ge : a ≤ x (Fin.last n) := hx.2.1
  have hy_pos : 0 < x (Fin.last n) := ha.trans_le hy_ge
  have hne : x ≠ rteSourcePoint n α := rteSourcePoint_ne_of_last_pos hn hy_pos
  have hnorm_ne : ‖x - rteSourcePoint n α‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hdiv : deriv (fun β ↦ rteRayDir n x β k) α / rteRayDir n x α (Fin.last n) =
      (-(if k = 0 then (1 : ℝ) else 0) + rteRayDir n x α 0 * rteRayDir n x α k) /
        x (Fin.last n) := by
    rw [deriv_rteRayDir_coord hne k, rteRayDir_last_eq hn x α]; field_simp
  have hnum :
      |-(if k = 0 then (1 : ℝ) else 0) + rteRayDir n x α 0 * rteRayDir n x α k| ≤ 2 := by
    have hprod : |rteRayDir n x α 0 * rteRayDir n x α k| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_rteRayDir_coord_le_one n x α 0) (abs_rteRayDir_coord_le_one n x α k)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hdelta : |-(if k = 0 then (1 : ℝ) else 0)| ≤ 1 := by rw [abs_neg]; split_ifs <;> norm_num
    exact (abs_add_le _ _).trans ((add_le_add hdelta hprod).trans_eq one_add_one_eq_two)
  rw [hdiv, abs_div, abs_of_pos hy_pos]
  exact (div_le_div_of_nonneg_right hnum hy_pos.le).trans
    ((div_le_div_of_nonneg_left zero_le_two ha hy_ge).trans
      (div_le_div_of_nonneg_right (le_max_left 2 _) ha.le))

/-! ### Section 4: Henyey–Greenstein Scattering Phase Kernel -/

/-- Henyey–Greenstein scattering phase kernel
$H(\alpha, \beta) = \frac{1}{2d}\,\frac{1 - g^2}{1 + g^2 - 2g \cos(\alpha - \beta)}$. -/
def henyeyGreensteinKernel (d g α β : ℝ) : ℝ :=
  (2 * d)⁻¹ * ((1 - g ^ 2) / (1 + g ^ 2 - 2 * g * Real.cos (α - β)))
/-- Definitional formula for `henyeyGreensteinKernel`. -/
theorem henyeyGreensteinKernel_def (d g α β : ℝ) : henyeyGreensteinKernel d g α β =
    (2 * d)⁻¹ * ((1 - g ^ 2) / (1 + g ^ 2 - 2 * g * Real.cos (α - β))) := by rfl
/-- Pointwise evaluation of `henyeyGreensteinKernel`. -/
theorem henyeyGreensteinKernel_apply (d g α β : ℝ) : henyeyGreensteinKernel d g α β =
    (2 * d)⁻¹ * ((1 - g ^ 2) / (1 + g ^ 2 - 2 * g * Real.cos (α - β))) := by rfl
@[simp, grind =] theorem henyeyGreensteinKernel_zero_anisotropy (d α β : ℝ) :
    henyeyGreensteinKernel d 0 α β = (2 * d)⁻¹ := by simp [henyeyGreensteinKernel]
/-- Symmetry $H(\beta, \alpha) = H(\alpha, \beta)$ of `henyeyGreensteinKernel`. -/
theorem henyeyGreensteinKernel_symm (d g α β : ℝ) :
    henyeyGreensteinKernel d g β α = henyeyGreensteinKernel d g α β := by
  simp only [henyeyGreensteinKernel_apply, show β - α = -(α - β) by ring, Real.cos_neg]
private lemma henyeyGreensteinDenom_pos {g : ℝ} (hg : |g| < 1) (α β : ℝ) :
    0 < 1 + g ^ 2 - 2 * g * Real.cos (α - β) := by
  have hcos : |Real.cos (α - β)| ≤ 1 := Real.abs_cos_le_one (α - β)
  have hprod : 2 * g * Real.cos (α - β) ≤ 2 * |g| :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left hcos (by positivity)).trans_eq (mul_one _)
  exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hg) 2) (by nlinarith [hprod, sq_abs g])
/-- Strict positivity of `henyeyGreensteinKernel d g α β` whenever $d > 0$ and $|g| < 1$. -/
theorem henyeyGreensteinKernel_pos {d g : ℝ} (hd : 0 < d) (hg : |g| < 1) (α β : ℝ) :
    0 < henyeyGreensteinKernel d g α β := by
  rw [henyeyGreensteinKernel_apply]
  have hnum : 0 < 1 - g ^ 2 := by rw [← sq_abs]; nlinarith [hg, abs_nonneg g]
  exact mul_pos (inv_pos.mpr (by positivity)) (div_pos hnum (henyeyGreensteinDenom_pos hg α β))
/-- Joint $C^\infty$ smoothness of
$(\mathbf{x}, \alpha, \beta) \mapsto \mathrm{henyeyGreensteinKernel}\,d\,g\,\alpha\,\beta$ on
$\mathbb{R}^{n+1} \times \mathbb{R} \times \mathbb{R}$ whenever $|g| < 1$. -/
theorem contDiff_henyeyGreensteinKernel {n : ℕ} {d g : ℝ} (hg : |g| < 1) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦
        henyeyGreensteinKernel d g p.2.1 p.2.2) := by
  simp only [henyeyGreensteinKernel_apply]
  have hcos : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ Real.cos (p.2.1 - p.2.2)) :=
    Real.contDiff_cos.comp ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd))
  exact contDiff_const.mul <| contDiff_const.div
    (contDiff_const.sub (contDiff_const.mul hcos))
    fun p ↦ (henyeyGreensteinDenom_pos hg p.2.1 p.2.2).ne'

end Papers.arxiv_2206_11675
