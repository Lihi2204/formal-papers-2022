module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Wing Tat Leung, Hayden
   Schaeffer, "BelNet: Basis enhanced learning, a mesh-free neural operator", arXiv:2212.07336
   (v1), https://arxiv.org/abs/2212.07336. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.OperatorApproximation.BranchTrunk
public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import Papers.arxiv_2212_07336.BelNetFormulation
public import Papers.arxiv_2212_07336.FourierConnection
public import Papers.arxiv_2212_07336.LagrangeQuadrature

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Operator Universal Approximation, DeepONet, and FNO Architecture

Formalization under standard Lean axioms of the universal approximation theorems (`UAP-O` and
DeepONet), Fourier neural operator (FNO) layers and linearity (both general multi-channel
$d$-dimensional periodic lattices and Section 3.1's 1D scalar specialization), and viscous Burgers
operator domain witness from Sections 1, 2, 3.1, and 4.1 of Zecheng Zhang, Wing Tat Leung, and
Hayden Schaeffer, *BelNet: Basis enhanced learning, a mesh-free neural operator*
(`arXiv:2212.07336v1`; *Proceedings of the Royal Society A* **479**, 20230043, 2023, DOI
`10.1098/rspa.2023.0043`).

## Main declarations and source correspondence

* **Chen–Chen UAP (`main.tex` lines 123–130, Theorem 2.1 `UAP-O`)**: `chenChenOperatorEval`,
  `uap_operator`, `uap_operator_general`, `not_exists_pos_sensors_of_empty`,
  `chenChenOperatorEval_fin_one_zero_bias_eq_nonlinearBasisEval`.
* **DeepONet (`main.tex` lines 132–150, `deepo.tex`)**: `unstackedDeepONetEval`,
  `stackedDeepONetEval`, `stackedDeepONetEval_eq_unstackedDeepONetEval`,
  `unstackedDeepONetEval_eq_stackedDeepONetEval`, `continuous_toLp_branch_iff`, `deeponet_uap`,
  `deeponet_uap_general`, `stacked_deeponet_uap`, `stacked_deeponet_uap_general`.
* **Multi-channel $d$-torus FNO architecture (`main.tex` lines 152–162, Eq. `intro_fno`)**:
  `multiFnoLayer`, `multiFnoLayerLinearMap`, `multiFnoLayer_id_zero_bias_linear`,
  `MultiFnoLayerParams.eval`, `MultiFnoLayerParams.ofScalar`, `multiFnoEval`,
  `multiFnoEval_id_zero_bias_linear`, `multiFnoLayer_zmod_one_eq_fnoLayer`,
  `multiFnoEval_zmod_one_eq_fnoEval`, `multiFnoEval_torus2x2_twoChannel_witness`.
* **1D scalar FNO specialization (`main.tex` lines 152–162, 316–341)**: `fnoLayer`,
  `fnoLayer_dft_multiplier_eq`, `fnoLayer_pure_spectral_eq_discreteConv`,
  `fnoLayer_pure_spectral_eq_linearBelNetEval`, `fnoLayerLinearMap`, `fnoLayer_id_zero_bias_linear`,
  `FnoLayerParams.eval`, `FnoLayerParams.pureSpectral`, `fnoEval`, `fnoEval_id_zero_bias_linear`,
  `fnoEval_single_pureSpectral_eq_discreteConv`, `fnoEval_single_pureSpectral_eq_linearBelNetEval`,
  `witnessFnoLayerOne`, `witnessFnoLayerTwo`, `fnoEval_twoLayer_zmodFour_witness`.
* **Viscous Burgers witness (`main.tex` Section 4.1)**: `burgersSpaceTimeDomain`,
  `isCompact_burgersSpaceTimeDomain`, `burgersInitProfile`, `burgersInitProfile_apply`,
  `burgersDomain_nonlinear_operator_witness`. (Multi-scale aliasing and mesh-free BelNet properties
  are formalized in `Papers.arxiv_2212_07336.MeshFreeProperties`.)
-/

public section

namespace Papers.arxiv_2212_07336

open PaperLib
open scoped BigOperators InnerProductSpace Matrix Real

/-! ### 1. Chen–Chen universal approximation theorem for nonlinear operators (`UAP-O`) -/

section ChenChenUAP

/-- Two-layer Chen–Chen operator network evaluation
$\sum_{k=1}^K \sum_{i=1}^M c_i^k\, g(\sum_{j=1}^N \varepsilon_{ij}^k u(y_j) + \theta_i^k)\,
g(\langle \omega_k, x \rangle_{\mathbb{R}} + \zeta_k)$ on $u \in C(K_1, \mathbb{R})$ and
$x \in \mathbb{R}^d$. -/
noncomputable def chenChenOperatorEval (g : ℝ → ℝ) {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin M,
    c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) * g (⟪ω k, x⟫_ℝ + ζ k)

/-- Definitional unfolding of `chenChenOperatorEval`. -/
theorem chenChenOperatorEval_def (g : ℝ → ℝ) {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → K₁) :
    chenChenOperatorEval g c ζ θ εCoeff ω y = fun u x ↦
      ∑ k : Fin K, ∑ i : Fin M,
        c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) * g (⟪ω k, x⟫_ℝ + ζ k) := by rfl

@[simp, grind =]
theorem chenChenOperatorEval_apply (g : ℝ → ℝ) {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    chenChenOperatorEval g c ζ θ εCoeff ω y u x =
      ∑ k : Fin K, ∑ i : Fin M,
        c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) * g (⟪ω k, x⟫_ℝ + ζ k) := by rfl

/-- Universal approximation theorem for nonlinear continuous operators (`UAP-O`): for any
`Real.IsTauberWiener` activation $g : \mathbb{R} \to \mathbb{R}$, topological space $X$, nonempty
$K_1 \subseteq X$, compact $K_2 \subseteq \mathbb{R}^d$, compact $V \subseteq C(K_1, \mathbb{R})$,
continuous $G : V \to C(K_2, \mathbb{R})$, and $\varepsilon > 0$, there exist $M, N, K > 0$ and
parameters uniformly approximating $G$ within $\varepsilon$ on $V \times K_2$. -/
theorem uap_operator {g : ℝ → ℝ} (hg : Real.IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} (hK₁ : K₁.Nonempty) {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁),
      ∀ (u : V) (x : K₂),
        |G u x - chenChenOperatorEval g c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε := by
  obtain ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hpt, -, -⟩ :=
    hg.exists_pos_operator_approx hK₁ hK₂ hV hG hε
  exact ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, fun u x ↦ by
    simpa only [chenChenOperatorEval_apply] using hpt u x⟩

/-- General-domain Chen–Chen `UAP-O` without requiring `K₁.Nonempty`, allowing `N = 0` sensors
when `K₁ = ∅` while retaining positive `0 < M` and `0 < K`. -/
theorem uap_operator_general {g : ℝ → ℝ} (hg : Real.IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁),
      ∀ (u : V) (x : K₂),
        |G u x - chenChenOperatorEval g c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε := by
  obtain ⟨M, N, K, hM, hK, c, ζ, θ, εCoeff, ω, y, hpt, -, -⟩ :=
    hg.exists_operator_approx hK₂ hV hG hε
  exact ⟨M, N, K, hM, hK, c, ζ, θ, εCoeff, ω, y, fun u x ↦ by
    simpa only [chenChenOperatorEval_apply] using hpt u x⟩

/-- Necessity of `K₁.Nonempty` when `0 < N` sensors `y : Fin N → K₁` are required in
`uap_operator` and `deeponet_uap`: no positive-length sensor family exists into `∅`. -/
theorem not_exists_pos_sensors_of_empty {X : Type*} :
    ¬ ∃ (N : ℕ) (_ : 0 < N), Nonempty (Fin N → (∅ : Set X)) := by
  rintro ⟨N, hN, ⟨y⟩⟩
  exact (y ⟨0, hN⟩).2

/-- A width-$1$ zero-bias Chen–Chen operator (`M = 1`, `θ = 0`) is an exact instance of
`nonlinearBasisEval`. -/
theorem chenChenOperatorEval_fin_one_zero_bias_eq_nonlinearBasisEval (g : ℝ → ℝ)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d N K : ℕ}
    (c : Fin K → Fin 1 → ℝ) (ζ : Fin K → ℝ) (εCoeff : Fin K → Fin 1 → Fin N → ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin d)) (y : Fin N → K₁)
    (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    chenChenOperatorEval g c ζ 0 εCoeff ω y u x =
      nonlinearBasisEval (fun k z ↦ c k 0 * g (⟪ω k, z⟫_ℝ + ζ k)) g
        (fun k j ↦ εCoeff k 0 j) y (fun pt ↦ u pt) x := by
  rw [chenChenOperatorEval_apply, nonlinearBasisEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_one]
  simp only [Pi.zero_apply, add_zero]
  ring

end ChenChenUAP

/-! ### 2. Unstacked and stacked DeepONet architectures and universal approximation -/

section DeepONetUAP

/-- Unstacked DeepONet evaluation $\langle g(u(y_1), \dots, u(y_N)), f(x) \rangle_{\mathbb{R}}$
with branch map $g : \mathbb{R}^N \to \mathbb{R}^K$ and trunk map
$f : \mathbb{R}^d \to \mathbb{R}^K$. -/
noncomputable def unstackedDeepONetEval {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d N K : ℕ} (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪g (WithLp.toLp 2 fun j ↦ u (y j)), f x⟫_ℝ

/-- Definitional unfolding of `unstackedDeepONetEval`. -/
theorem unstackedDeepONetEval_def {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d N K : ℕ} (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)) (y : Fin N → K₁) :
    unstackedDeepONetEval g f y = fun u x ↦ ⟪g (WithLp.toLp 2 fun j ↦ u (y j)), f x⟫_ℝ := by rfl

@[simp, grind =] theorem unstackedDeepONetEval_apply {X : Type*} [TopologicalSpace X]
    {K₁ : Set X} {d N K : ℕ} (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    unstackedDeepONetEval g f y u x = ⟪g (WithLp.toLp 2 fun j ↦ u (y j)), f x⟫_ℝ := by rfl

/-- Stacked DeepONet evaluation $\sum_{k=1}^K b_k(u(y_1), \dots, u(y_N))\, f_k(x)$ with $K$
scalar branch subnetworks $b_k : \mathbb{R}^N \to \mathbb{R}$ and trunk network
$f : \mathbb{R}^d \to \mathbb{R}^K$. -/
def stackedDeepONetEval {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d N K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, b k (WithLp.toLp 2 fun j ↦ u (y j)) * f x k

/-- Definitional unfolding of `stackedDeepONetEval`. -/
theorem stackedDeepONetEval_def {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d N K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)) (y : Fin N → K₁) :
    stackedDeepONetEval b f y =
      fun u x ↦ ∑ k : Fin K, b k (WithLp.toLp 2 fun j ↦ u (y j)) * f x k := by rfl

@[simp, grind =] theorem stackedDeepONetEval_apply {X : Type*} [TopologicalSpace X]
    {K₁ : Set X} {d N K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    stackedDeepONetEval b f y u x = ∑ k : Fin K, b k (WithLp.toLp 2 fun j ↦ u (y j)) * f x k := by
  rfl

/-- Exact equivalence between stacked and unstacked DeepONet when stacking $K$ scalar branch maps
into `EuclideanSpace ℝ (Fin K)`. -/
theorem stackedDeepONetEval_eq_unstackedDeepONetEval {X : Type*} [TopologicalSpace X]
    {K₁ : Set X} {d N K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    stackedDeepONetEval b f y u x =
      unstackedDeepONetEval (fun z ↦ WithLp.toLp 2 fun k ↦ b k z) f y u x := by
  rw [stackedDeepONetEval_apply, unstackedDeepONetEval_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Conversely, every unstacked DeepONet equals the stacked DeepONet formed by its $K$ coordinate
projections. -/
theorem unstackedDeepONetEval_eq_stackedDeepONetEval {X : Type*} [TopologicalSpace X]
    {K₁ : Set X} {d N K : ℕ} (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (y : Fin N → K₁) (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    unstackedDeepONetEval g f y u x = stackedDeepONetEval (fun k z ↦ g z k) f y u x := by
  rw [stackedDeepONetEval_eq_unstackedDeepONetEval]

/-- Continuity of a stacked Euclidean branch map $z \mapsto (b_1(z), \dots, b_K(z))$ is equivalent
to continuity of each scalar branch subnetwork $b_k$. -/
theorem continuous_toLp_branch_iff {N K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 fun k : Fin K ↦ b k z) ↔
      ∀ k : Fin K, Continuous (b k) :=
  ⟨fun h k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp h,
    fun h ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi h)⟩

/-- DeepONet universal approximation theorem: for any topological space $X$, nonempty
$K_1 \subseteq X$, compact $K_2 \subseteq \mathbb{R}^d$, compact $V \subseteq C(K_1, \mathbb{R})$,
continuous $G : V \to C(K_2, \mathbb{R})$, and $\varepsilon > 0$, there exist $N, K > 0$, continuous
$f : \mathbb{R}^d \to \mathbb{R}^K$ and $g : \mathbb{R}^N \to \mathbb{R}^K$, and fixed sensors
$y_1, \dots, y_N \in K_1$ uniformly approximating $G$ within $\varepsilon$ on $V \times K_2$. -/
theorem deeponet_uap {X : Type*} [TopologicalSpace X] {K₁ : Set X} (hK₁ : K₁.Nonempty) {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) (y : Fin N → K₁),
      Continuous f ∧ Continuous g ∧ ∀ (u : V) (x : K₂),
        |G u x - ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
          f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < ε := by
  obtain ⟨N, K, hN, hK, y, g, f, hg, hf, h⟩ :=
    ContinuousMap.exists_pos_branch_trunk_approx hK₁ hK₂ hV hG hε
  exact ⟨N, K, hN, hK, f, g, y, hf, hg, h⟩

/-- Stacked DeepONet universal approximation corollary: every continuous operator
$G : V \to C(K_2, \mathbb{R})$ on compact $V \subseteq C(K_1, \mathbb{R})$ and compact
$K_2 \subseteq \mathbb{R}^d$ is uniformly approximated within $\varepsilon$ by $K$ continuous
scalar branch subnetworks $b_k : \mathbb{R}^N \to \mathbb{R}$ and a continuous trunk map
$f : \mathbb{R}^d \to \mathbb{R}^K$. -/
theorem stacked_deeponet_uap {X : Type*} [TopologicalSpace X] {K₁ : Set X} (hK₁ : K₁.Nonempty)
    {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
      (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → K₁),
      Continuous f ∧ (∀ k : Fin K, Continuous (b k)) ∧ ∀ (u : V) (x : K₂),
        |G u x - stackedDeepONetEval b f y (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε := by
  obtain ⟨N, K, hN, hK, f, g, y, hf, hg, h⟩ := deeponet_uap hK₁ hK₂ hV hG hε
  refine ⟨N, K, hN, hK, f, fun k z ↦ g z k, y, hf,
    (continuous_toLp_branch_iff (fun k z ↦ g z k)).mp hg, fun u x ↦ ?_⟩
  rw [← unstackedDeepONetEval_eq_stackedDeepONetEval, unstackedDeepONetEval_apply]; exact h u x

/-- General-domain DeepONet UAP without requiring `K₁.Nonempty`, allowing `N = 0` sensors when
`K₁ = ∅` while retaining positive latent width `0 < K`. -/
theorem deeponet_uap_general {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < K) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) (y : Fin N → K₁),
      Continuous f ∧ Continuous g ∧ ∀ (u : V) (x : K₂),
        |G u x - ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
          f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < ε := by
  obtain ⟨N, K, hK, y, g, f, hg, hf, h⟩ :=
    ContinuousMap.exists_branch_trunk_approx hK₂ hV hG hε
  exact ⟨N, K, hK, f, g, y, hf, hg, h⟩

/-- General-domain stacked DeepONet UAP corollary without requiring `K₁.Nonempty`, allowing
`N = 0` sensors when `K₁ = ∅`. -/
theorem stacked_deeponet_uap_general {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < K) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
      (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → K₁),
      Continuous f ∧ (∀ k : Fin K, Continuous (b k)) ∧ ∀ (u : V) (x : K₂),
        |G u x - stackedDeepONetEval b f y (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε := by
  obtain ⟨N, K, hK, f, g, y, hf, hg, h⟩ := deeponet_uap_general hK₂ hV hG hε
  refine ⟨N, K, hK, f, fun k z ↦ g z k, y, hf,
    (continuous_toLp_branch_iff (fun k z ↦ g z k)).mp hg, fun u x ↦ ?_⟩
  rw [← unstackedDeepONetEval_eq_stackedDeepONetEval, unstackedDeepONetEval_apply]; exact h u x

end DeepONetUAP

/-! ### 3. Fourier neural operator layers, linearity, and iterated composition -/

section FNOArchitecture

/-- Single Fourier neural operator (FNO) layer
$\mathcal{L}(u)(x) = \sigma(w \, u(x) + b(x) + \mathcal{F}^{-1}(P \cdot \mathcal{F}(u))(x))$ on the
discrete lattice `ZMod M → ℂ`. -/
noncomputable def fnoLayer {M : ℕ} [NeZero M]
    (σ : ℂ → ℂ) (w : ℂ) (b P : ZMod M → ℂ) (u : ZMod M → ℂ) (x : ZMod M) : ℂ :=
  σ (w * u x + b x + idft (fun k ↦ P k * dft u k) x)

/-- Definitional unfolding of `fnoLayer`. -/
theorem fnoLayer_def {M : ℕ} [NeZero M]
    (σ : ℂ → ℂ) (w : ℂ) (b P : ZMod M → ℂ) (u : ZMod M → ℂ) :
    fnoLayer σ w b P u = fun x ↦ σ (w * u x + b x + idft (fun k ↦ P k * dft u k) x) := by rfl

@[simp, grind =]
theorem fnoLayer_apply {M : ℕ} [NeZero M]
    (σ : ℂ → ℂ) (w : ℂ) (b P : ZMod M → ℂ) (u : ZMod M → ℂ) (x : ZMod M) :
    fnoLayer σ w b P u x = σ (w * u x + b x + idft (fun k ↦ P k * dft u k) x) := by rfl

/-- Any FNO layer whose Fourier multiplier is `dft h` evaluates in physical space as
$\sigma(w \, u(x) + b(x) + (u * h)(x))$. -/
theorem fnoLayer_dft_multiplier_eq {M : ℕ} [NeZero M] (σ : ℂ → ℂ) (w : ℂ)
    (b h u : ZMod M → ℂ) (x : ZMod M) :
    fnoLayer σ w b (dft h) u x = σ (w * u x + b x + discreteConv u h x) := by
  rw [fnoLayer_apply, show (fun k : ZMod M ↦ dft h k * dft u k) = fun k ↦ dft u k * dft h k from
    funext fun _ ↦ mul_comm _ _, ← discreteConv_eq_idft_mul]

/-- Pure spectral linear FNO layer (`σ = id`, `w = 0`, `b = 0`, `P = dft h`) coincides with
`discreteConv u h`. -/
theorem fnoLayer_pure_spectral_eq_discreteConv {M : ℕ} [NeZero M]
    (h u : ZMod M → ℂ) (x : ZMod M) :
    fnoLayer id 0 0 (dft h) u x = discreteConv u h x := by
  rw [fnoLayer_dft_multiplier_eq]; simp

/-- Pure spectral linear FNO layer (`σ = id`, `w = 0`, `b = 0`, `P = dft h`) is an exact special
case of `linearBelNetEval` via `idftBasis` and `fnoBelNetWeight`. -/
theorem fnoLayer_pure_spectral_eq_linearBelNetEval {M : ℕ} [NeZero M]
    (h u : ZMod M → ℂ) (x : ZMod M) :
    fnoLayer id 0 0 (dft h) u x =
      linearBelNetEval (fun k m ↦ idftBasis M k m) (fun k n ↦ fnoBelNetWeight h n k) id u x := by
  rw [fnoLayer_pure_spectral_eq_discreteConv, discreteConv_eq_linearBelNetEval]

/-- Linear FNO layer `fnoLayer id w 0 P` bundled as a $\mathbb{C}$-linear map
`(ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)`. -/
noncomputable def fnoLayerLinearMap {M : ℕ} [NeZero M] (w : ℂ) (P : ZMod M → ℂ) :
    (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ) where
  toFun := fnoLayer id w 0 P
  map_add' u₁ u₂ := by
    ext x
    have hdft : dft (u₁ + u₂) = dft u₁ + dft u₂ := by
      simpa only [dftLinearEquiv_apply] using (dftLinearEquiv M).map_add u₁ u₂
    have hidft : idft (fun k ↦ P k * dft (u₁ + u₂) k) =
        idft (fun k ↦ P k * dft u₁ k) + idft (fun k ↦ P k * dft u₂ k) := by
      rw [show (fun k ↦ P k * dft (u₁ + u₂) k) =
        (fun k ↦ P k * dft u₁ k) + (fun k ↦ P k * dft u₂ k) by ext k; simp [hdft, mul_add]]
      simpa only [dftLinearEquiv_symm_apply] using (dftLinearEquiv M).symm.map_add _ _
    simp only [fnoLayer_apply, id_eq, Pi.zero_apply, add_zero, Pi.add_apply, hidft]; ring
  map_smul' c u := by
    ext x
    have hdft : dft (c • u) = c • dft u := by
      simpa only [dftLinearEquiv_apply] using (dftLinearEquiv M).map_smul c u
    have hidft : idft (fun k ↦ P k * dft (c • u) k) =
        c • idft (fun k ↦ P k * dft u k) := by
      rw [show (fun k ↦ P k * dft (c • u) k) = c • (fun k ↦ P k * dft u k) by
        ext k; simp [hdft]; ring]
      simpa only [dftLinearEquiv_symm_apply] using (dftLinearEquiv M).symm.map_smul c _
    simp only [fnoLayer_apply, id_eq, Pi.zero_apply, add_zero, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul, hidft]; ring

@[simp, grind =]
theorem fnoLayerLinearMap_apply {M : ℕ} [NeZero M] (w : ℂ) (P : ZMod M → ℂ)
    (u : ZMod M → ℂ) (x : ZMod M) :
    fnoLayerLinearMap w P u x = fnoLayer id w 0 P u x := by rfl

/-- Any FNO layer with identity activation and zero spatial bias `fnoLayer id w 0 P` is
$\mathbb{C}$-linear in $u$. -/
theorem fnoLayer_id_zero_bias_linear {M : ℕ} [NeZero M] (w : ℂ) (P : ZMod M → ℂ) :
    IsLinearMap ℂ (fnoLayer id w 0 P) :=
  ⟨(fnoLayerLinearMap w P).map_add, (fnoLayerLinearMap w P).map_smul⟩

namespace FnoLayerParams

/-- Evaluates a single parameterized FNO layer with activation `σ`. -/
noncomputable def eval {M : ℕ} [NeZero M] (θ : FnoLayerParams M)
    (σ : ℂ → ℂ) (u : ZMod M → ℂ) : ZMod M → ℂ :=
  fnoLayer σ θ.weight θ.bias θ.multiplier u

/-- Definitional unfolding of `FnoLayerParams.eval`. -/
theorem eval_def {M : ℕ} [NeZero M] (θ : FnoLayerParams M) (σ : ℂ → ℂ) :
    θ.eval σ = fnoLayer σ θ.weight θ.bias θ.multiplier := by rfl

@[simp, grind =]
theorem eval_apply {M : ℕ} [NeZero M] (θ : FnoLayerParams M)
    (σ : ℂ → ℂ) (u : ZMod M → ℂ) (x : ZMod M) :
    θ.eval σ u x = fnoLayer σ θ.weight θ.bias θ.multiplier u x := by rfl

/-- Pure spectral FNO layer parameters `(0, 0, dft h)` induced by a kernel `h : ZMod M → ℂ`. -/
noncomputable def pureSpectral {M : ℕ} [NeZero M] (h : ZMod M → ℂ) : FnoLayerParams M :=
  ⟨0, 0, dft h⟩

/-- Definitional unfolding of `FnoLayerParams.pureSpectral`. -/
theorem pureSpectral_def {M : ℕ} [NeZero M] (h : ZMod M → ℂ) :
    pureSpectral h = ⟨0, 0, dft h⟩ := by rfl

@[simp, grind =] theorem pureSpectral_weight {M : ℕ} [NeZero M] (h : ZMod M → ℂ) :
    (pureSpectral h).weight = 0 := by rfl
@[simp, grind =] theorem pureSpectral_bias {M : ℕ} [NeZero M] (h : ZMod M → ℂ) :
    (pureSpectral h).bias = 0 := by rfl
@[simp, grind =] theorem pureSpectral_multiplier {M : ℕ} [NeZero M] (h : ZMod M → ℂ) :
    (pureSpectral h).multiplier = dft h := by rfl

/-- Evaluating `FnoLayerParams.pureSpectral h` with `id` computes `discreteConv u h`. -/
theorem eval_pureSpectral_eq_discreteConv {M : ℕ} [NeZero M] (h u : ZMod M → ℂ) (x : ZMod M) :
    (pureSpectral h).eval id u x = discreteConv u h x := by
  rw [eval_apply, pureSpectral_weight, pureSpectral_bias, pureSpectral_multiplier,
    fnoLayer_pure_spectral_eq_discreteConv]

end FnoLayerParams

/-- Full iterated Fourier neural operator
$\mathcal{FNO}(u) = Q \circ \mathcal{L}_L \circ \dots \circ \mathcal{L}_1 \circ R(u)$ on
`ZMod M → ℂ`. -/
noncomputable def fnoEval {M : ℕ} [NeZero M] (σ : ℂ → ℂ)
    (liftOp projOp : (ZMod M → ℂ) → (ZMod M → ℂ))
    (layers : List (FnoLayerParams M)) (u : ZMod M → ℂ) : ZMod M → ℂ :=
  projOp (layers.foldl (fun v θ ↦ θ.eval σ v) (liftOp u))

/-- Definitional unfolding of `fnoEval`. -/
theorem fnoEval_def {M : ℕ} [NeZero M] (σ : ℂ → ℂ)
    (liftOp projOp : (ZMod M → ℂ) → (ZMod M → ℂ))
    (layers : List (FnoLayerParams M)) (u : ZMod M → ℂ) :
    fnoEval σ liftOp projOp layers u = projOp (layers.foldl (fun v θ ↦ θ.eval σ v) (liftOp u)) := by
  rfl

@[simp, grind =] theorem fnoEval_nil {M : ℕ} [NeZero M] (σ : ℂ → ℂ)
    (liftOp projOp : (ZMod M → ℂ) → (ZMod M → ℂ)) (u : ZMod M → ℂ) :
    fnoEval σ liftOp projOp [] u = projOp (liftOp u) := by rfl

@[simp, grind =] theorem fnoEval_cons {M : ℕ} [NeZero M] (σ : ℂ → ℂ)
    (liftOp projOp : (ZMod M → ℂ) → (ZMod M → ℂ))
    (θ : FnoLayerParams M) (layers : List (FnoLayerParams M)) (u : ZMod M → ℂ) :
    fnoEval σ liftOp projOp (θ :: layers) u =
      fnoEval σ (fun w ↦ θ.eval σ (liftOp w)) projOp layers u := by rfl

/-- Iterated linear FNO network `fnoEval id R Q layers` with identity activation,
$\mathbb{C}$-linear lifting and projection operators `R, Q : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)`,
and zero spatial bias `θ.bias = 0` in every hidden layer is $\mathbb{C}$-linear in $u$. -/
theorem fnoEval_id_zero_bias_linear {M : ℕ} [NeZero M]
    (R Q : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)) (layers : List (FnoLayerParams M))
    (hlayers : ∀ θ ∈ layers, θ.bias = 0) :
    IsLinearMap ℂ (fnoEval id R Q layers) := by
  induction layers generalizing R with
  | nil =>
    have heq : fnoEval id R Q [] = ⇑(Q.comp R) := by ext u x; simp [fnoEval_nil]
    rw [heq]
    exact ⟨(Q.comp R).map_add, (Q.comp R).map_smul⟩
  | cons θ rest ih =>
    have hb : θ.bias = 0 := hlayers θ List.mem_cons_self
    have hfn : (fun w ↦ θ.eval id (R w)) =
        ⇑((fnoLayerLinearMap θ.weight θ.multiplier).comp R) := by
      ext w x; simp [FnoLayerParams.eval_apply, hb]
    have hcons : fnoEval id (⇑R) (⇑Q) (θ :: rest) =
        fnoEval id ⇑((fnoLayerLinearMap θ.weight θ.multiplier).comp R) (⇑Q) rest := by
      ext u x; rw [fnoEval_cons, hfn]
    rw [hcons]
    exact ih ((fnoLayerLinearMap θ.weight θ.multiplier).comp R)
      (fun θ' hθ' ↦ hlayers θ' (List.mem_cons_of_mem θ hθ'))

/-- Single-layer pure-spectral `fnoEval` computes `discreteConv u h`. -/
theorem fnoEval_single_pureSpectral_eq_discreteConv {M : ℕ} [NeZero M]
    (h u : ZMod M → ℂ) (x : ZMod M) :
    fnoEval id id id [FnoLayerParams.pureSpectral h] u x = discreteConv u h x := by
  simp only [fnoEval_cons, fnoEval_nil, id_eq]
  exact FnoLayerParams.eval_pureSpectral_eq_discreteConv h u x

/-- Single-layer pure-spectral `fnoEval` coincides with `linearBelNetEval` equipped with
`idftBasis` and `fnoBelNetWeight`. -/
theorem fnoEval_single_pureSpectral_eq_linearBelNetEval {M : ℕ} [NeZero M]
    (h u : ZMod M → ℂ) (x : ZMod M) :
    fnoEval id id id [FnoLayerParams.pureSpectral h] u x =
      linearBelNetEval (fun k m ↦ idftBasis M k m) (fun k n ↦ fnoBelNetWeight h n k) id u x := by
  rw [fnoEval_single_pureSpectral_eq_discreteConv, discreteConv_eq_linearBelNetEval]

private lemma discreteConv_single_right {M : ℕ} [NeZero M] (v : ZMod M → ℂ) (s x : ZMod M) :
    discreteConv v (Pi.single s 1) x = v (x - s) := by
  rw [discreteConv_apply, Finset.sum_eq_single (x - s)]
  · simp
  · intro n _ hn
    simp [Pi.single_eq_of_ne (fun h : x - n = s ↦ hn (by rw [← h]; abel))]
  · intro hx; exact absurd (Finset.mem_univ (x - s)) hx

/-- First hidden layer of a two-layer `FnoLayerParams 4` witness with nonzero weight, bias, and
Fourier multiplier. -/
noncomputable def witnessFnoLayerOne : FnoLayerParams 4 :=
  ⟨2, Pi.single 0 1, dft (Pi.single 1 1)⟩

/-- Second hidden layer of a two-layer `FnoLayerParams 4` witness with nonzero weight, bias, and
Fourier multiplier. -/
noncomputable def witnessFnoLayerTwo : FnoLayerParams 4 :=
  ⟨2, fun _ ↦ 1, dft (Pi.single 2 1)⟩

/-- Concrete two-layer nonlinear `fnoEval` witness on `ZMod 4` with quadratic activation
`z ↦ z ^ 2` and strictly nonzero parameters, evaluating `Pi.single 0 1` to `(361, 9, 100, 4)`. -/
theorem fnoEval_twoLayer_zmodFour_witness :
    let σ : ℂ → ℂ := fun z ↦ z ^ 2
    let u : ZMod 4 → ℂ := Pi.single 0 1
    witnessFnoLayerOne.weight ≠ 0 ∧ witnessFnoLayerOne.bias ≠ 0 ∧
      witnessFnoLayerOne.multiplier ≠ 0 ∧ witnessFnoLayerTwo.weight ≠ 0 ∧
      witnessFnoLayerTwo.bias ≠ 0 ∧ witnessFnoLayerTwo.multiplier ≠ 0 ∧
      fnoEval σ id id [witnessFnoLayerOne, witnessFnoLayerTwo] u 0 = 361 ∧
      fnoEval σ id id [witnessFnoLayerOne, witnessFnoLayerTwo] u 1 = 9 ∧
      fnoEval σ id id [witnessFnoLayerOne, witnessFnoLayerTwo] u 2 = 100 ∧
      fnoEval σ id id [witnessFnoLayerOne, witnessFnoLayerTwo] u 3 = 4 := by
  dsimp only
  let σ : ℂ → ℂ := fun z ↦ z ^ 2
  let u : ZMod 4 → ℂ := Pi.single 0 1
  have hmul_ne (s : ZMod 4) : dft (Pi.single s (1 : ℂ)) ≠ 0 := fun h0 ↦ by
    have hlin : dftLinearEquiv 4 (Pi.single s 1) = 0 := by rw [dftLinearEquiv_apply, h0]
    have hs := congrFun ((dftLinearEquiv 4).map_eq_zero_iff.mp hlin) s
    simp at hs
  have hb1_ne : witnessFnoLayerOne.bias ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp [witnessFnoLayerOne] at h
  have hb2_ne : witnessFnoLayerTwo.bias ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp [witnessFnoLayerTwo] at h
  let v₁ : ZMod 4 → ℂ := witnessFnoLayerOne.eval σ u
  have hv₁_eq (x : ZMod 4) : v₁ x = (2 * u x + u x + u (x - 1)) ^ 2 := by
    simp only [v₁, FnoLayerParams.eval_apply, witnessFnoLayerOne,
      fnoLayer_dft_multiplier_eq, discreteConv_single_right, σ, u]
  have hv₁_0 : v₁ 0 = 9 := by
    rw [hv₁_eq]; simp [u, Pi.single_eq_of_ne (by decide : (-1 : ZMod 4) ≠ 0)]; norm_num
  have hv₁_1 : v₁ 1 = 1 := by
    rw [hv₁_eq, sub_self]; simp [u, Pi.single_eq_of_ne (by decide : (1 : ZMod 4) ≠ 0)]
  have hv₁_2 : v₁ 2 = 0 := by
    rw [hv₁_eq]; simp [u, Pi.single_eq_of_ne (by decide : (2 : ZMod 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 - 1 : ZMod 4) ≠ 0)]
  have hv₁_3 : v₁ 3 = 0 := by
    rw [hv₁_eq]; simp [u, Pi.single_eq_of_ne (by decide : (3 : ZMod 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 - 1 : ZMod 4) ≠ 0)]
  have hv₂_eq (x : ZMod 4) : fnoEval σ id id [witnessFnoLayerOne, witnessFnoLayerTwo] u x =
      (2 * v₁ x + 1 + v₁ (x - 2)) ^ 2 := by
    simp only [fnoEval_cons, fnoEval_nil, id_eq, FnoLayerParams.eval_apply,
      witnessFnoLayerTwo, fnoLayer_dft_multiplier_eq, discreteConv_single_right]; rfl
  refine ⟨by norm_num [witnessFnoLayerOne], hb1_ne, hmul_ne 1,
    by norm_num [witnessFnoLayerTwo], hb2_ne, hmul_ne 2, ?_, ?_, ?_, ?_⟩
  · rw [hv₂_eq, show (0 - 2 : ZMod 4) = 2 by decide, hv₁_0, hv₁_2]; norm_num
  · rw [hv₂_eq, show (1 - 2 : ZMod 4) = 3 by decide, hv₁_1, hv₁_3]; norm_num
  · rw [hv₂_eq, sub_self, hv₁_2, hv₁_0]; norm_num
  · rw [hv₂_eq, show (3 - 2 : ZMod 4) = 1 by decide, hv₁_3, hv₁_1]; norm_num

/-! ### 3b. Multi-channel $d$-dimensional torus FNO architecture (Equation `intro_fno`) -/

/-- Single multi-channel Fourier neural operator (FNO) layer
$\mathcal{L}(u)(x) = \sigma(W u(x) + b(x) + \mathcal{F}^{-1}(P(k)\,\mathcal{F}(u)(k))(x))$
on a finite periodic abelian group `G` (such as `TorusGrid dims`) with `C` channels. -/
noncomputable def multiFnoLayer {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ)) (W : Matrix (Fin C) (Fin C) ℂ)
    (b : G → Fin C → ℂ) (P : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ)
    (u : G → Fin C → ℂ) (x : G) : Fin C → ℂ :=
  σ (W.mulVec (u x) + b x + AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft u k)) x)

/-- Definitional unfolding of `multiFnoLayer`. -/
theorem multiFnoLayer_def {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ)) (W : Matrix (Fin C) (Fin C) ℂ)
    (b : G → Fin C → ℂ) (P : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ)
    (u : G → Fin C → ℂ) :
    multiFnoLayer σ W b P u =
      fun x ↦ σ (W.mulVec (u x) + b x +
        AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft u k)) x) := by rfl

@[simp, grind =]
theorem multiFnoLayer_apply {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ)) (W : Matrix (Fin C) (Fin C) ℂ)
    (b : G → Fin C → ℂ) (P : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ)
    (u : G → Fin C → ℂ) (x : G) :
    multiFnoLayer σ W b P u x =
      σ (W.mulVec (u x) + b x +
        AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft u k)) x) := by rfl

/-- Linear multi-channel FNO layer `multiFnoLayer id W 0 P` bundled as a $\mathbb{C}$-linear map
`(G → Fin C → ℂ) →ₗ[ℂ] (G → Fin C → ℂ)`. -/
noncomputable def multiFnoLayerLinearMap {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (W : Matrix (Fin C) (Fin C) ℂ) (P : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ) :
    (G → Fin C → ℂ) →ₗ[ℂ] (G → Fin C → ℂ) where
  toFun := multiFnoLayer id W 0 P
  map_add' u₁ u₂ := by
    ext x c
    have hdft : AddChar.dft (u₁ + u₂) = AddChar.dft u₁ + AddChar.dft u₂ :=
      AddChar.dft_add u₁ u₂
    have hmul : (fun k ↦ (P k).mulVec (AddChar.dft (u₁ + u₂) k)) =
        (fun k ↦ (P k).mulVec (AddChar.dft u₁ k)) +
          (fun k ↦ (P k).mulVec (AddChar.dft u₂ k)) := by
      ext k
      rw [hdft, Pi.add_apply, Matrix.mulVec_add]; rfl
    have hidft : AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft (u₁ + u₂) k)) =
        AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft u₁ k)) +
          AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft u₂ k)) := by
      rw [hmul, AddChar.dftInv_add]
    simp only [multiFnoLayer_apply, id_eq, Pi.zero_apply, add_zero, Pi.add_apply,
      Matrix.mulVec_add, hidft]
    ring
  map_smul' r u := by
    ext x c
    have hdft : AddChar.dft (r • u) = r • AddChar.dft u := AddChar.dft_smul r u
    have hmul : (fun k ↦ (P k).mulVec (AddChar.dft (r • u) k)) =
        r • (fun k ↦ (P k).mulVec (AddChar.dft u k)) := by
      ext k
      rw [hdft, Pi.smul_apply, Matrix.mulVec_smul]; rfl
    have hidft : AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft (r • u) k)) =
        r • AddChar.dftInv (fun k ↦ (P k).mulVec (AddChar.dft u k)) := by
      rw [hmul, AddChar.dftInv_smul]
    simp only [multiFnoLayer_apply, id_eq, Pi.zero_apply, add_zero, RingHom.id_apply,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul, hidft, smul_eq_mul]
    ring

@[simp, grind =]
theorem multiFnoLayerLinearMap_apply {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (W : Matrix (Fin C) (Fin C) ℂ) (P : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ)
    (u : G → Fin C → ℂ) (x : G) :
    multiFnoLayerLinearMap W P u x = multiFnoLayer id W 0 P u x := by rfl

/-- Any multi-channel FNO layer with identity activation and zero bias
`multiFnoLayer id W 0 P` is $\mathbb{C}$-linear in `u`. -/
theorem multiFnoLayer_id_zero_bias_linear {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (W : Matrix (Fin C) (Fin C) ℂ) (P : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ) :
    IsLinearMap ℂ (multiFnoLayer id W 0 P) :=
  ⟨(multiFnoLayerLinearMap W P).map_add, (multiFnoLayerLinearMap W P).map_smul⟩

namespace MultiFnoLayerParams

/-- Evaluates a single parameterized multi-channel FNO layer with activation `σ`. -/
noncomputable def eval {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (θ : MultiFnoLayerParams G C) (σ : (Fin C → ℂ) → (Fin C → ℂ))
    (u : G → Fin C → ℂ) : G → Fin C → ℂ :=
  multiFnoLayer σ θ.weight θ.bias θ.multiplier u

/-- Definitional unfolding of `MultiFnoLayerParams.eval`. -/
theorem eval_def {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (θ : MultiFnoLayerParams G C) (σ : (Fin C → ℂ) → (Fin C → ℂ)) :
    θ.eval σ = multiFnoLayer σ θ.weight θ.bias θ.multiplier := by rfl

@[simp, grind =]
theorem eval_apply {G : Type*} [AddCommGroup G] [Fintype G] {C : ℕ}
    (θ : MultiFnoLayerParams G C) (σ : (Fin C → ℂ) → (Fin C → ℂ))
    (u : G → Fin C → ℂ) (x : G) :
    θ.eval σ u x = multiFnoLayer σ θ.weight θ.bias θ.multiplier u x := by rfl

end MultiFnoLayerParams

/-- Full multi-channel iterated Fourier neural operator
$\mathcal{FNO}(u) = Q \circ \mathcal{L}_L \circ \dots \circ \mathcal{L}_1 \circ R(u)$ on a
finite periodic group `G` (e.g. `TorusGrid dims`), lifting from `C_in` to `C` channels and
projecting to `C_out` channels (Equation `intro_fno`, `main.tex` lines 153–162). -/
noncomputable def multiFnoEval {G : Type*} [AddCommGroup G] [Fintype G] {C_in C C_out : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ))
    (liftOp : (G → Fin C_in → ℂ) → (G → Fin C → ℂ))
    (projOp : (G → Fin C → ℂ) → (G → Fin C_out → ℂ))
    (layers : List (MultiFnoLayerParams G C)) (u : G → Fin C_in → ℂ) : G → Fin C_out → ℂ :=
  projOp (layers.foldl (fun v θ ↦ θ.eval σ v) (liftOp u))

/-- Definitional unfolding of `multiFnoEval`. -/
theorem multiFnoEval_def {G : Type*} [AddCommGroup G] [Fintype G] {C_in C C_out : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ))
    (liftOp : (G → Fin C_in → ℂ) → (G → Fin C → ℂ))
    (projOp : (G → Fin C → ℂ) → (G → Fin C_out → ℂ))
    (layers : List (MultiFnoLayerParams G C)) (u : G → Fin C_in → ℂ) :
    multiFnoEval σ liftOp projOp layers u =
      projOp (layers.foldl (fun v θ ↦ θ.eval σ v) (liftOp u)) := by rfl

@[simp, grind =]
theorem multiFnoEval_nil {G : Type*} [AddCommGroup G] [Fintype G] {C_in C C_out : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ))
    (liftOp : (G → Fin C_in → ℂ) → (G → Fin C → ℂ))
    (projOp : (G → Fin C → ℂ) → (G → Fin C_out → ℂ))
    (u : G → Fin C_in → ℂ) :
    multiFnoEval σ liftOp projOp [] u = projOp (liftOp u) := by rfl

@[simp, grind =]
theorem multiFnoEval_cons {G : Type*} [AddCommGroup G] [Fintype G] {C_in C C_out : ℕ}
    (σ : (Fin C → ℂ) → (Fin C → ℂ))
    (liftOp : (G → Fin C_in → ℂ) → (G → Fin C → ℂ))
    (projOp : (G → Fin C → ℂ) → (G → Fin C_out → ℂ))
    (θ : MultiFnoLayerParams G C) (layers : List (MultiFnoLayerParams G C))
    (u : G → Fin C_in → ℂ) :
    multiFnoEval σ liftOp projOp (θ :: layers) u =
      multiFnoEval σ (fun w ↦ θ.eval σ (liftOp w)) projOp layers u := by rfl

/-- Iterated multi-channel linear FNO network `multiFnoEval id R Q layers` with identity
activation, $\mathbb{C}$-linear lifting and projection operators `R, Q`, and zero spatial bias in
every hidden layer is $\mathbb{C}$-linear in `u`. -/
theorem multiFnoEval_id_zero_bias_linear {G : Type*} [AddCommGroup G] [Fintype G]
    {C_in C C_out : ℕ}
    (R : (G → Fin C_in → ℂ) →ₗ[ℂ] (G → Fin C → ℂ))
    (Q : (G → Fin C → ℂ) →ₗ[ℂ] (G → Fin C_out → ℂ))
    (layers : List (MultiFnoLayerParams G C))
    (hlayers : ∀ θ ∈ layers, θ.bias = 0) :
    IsLinearMap ℂ (multiFnoEval id R Q layers) := by
  induction layers generalizing R with
  | nil =>
    have heq : multiFnoEval id R Q [] = ⇑(Q.comp R) := by ext u x c; simp [multiFnoEval_nil]
    rw [heq]
    exact ⟨(Q.comp R).map_add, (Q.comp R).map_smul⟩
  | cons θ rest ih =>
    have hb : θ.bias = 0 := hlayers θ List.mem_cons_self
    have hfn : (fun w ↦ θ.eval id (R w)) =
        ⇑((multiFnoLayerLinearMap θ.weight θ.multiplier).comp R) := by
      ext w x c; simp [MultiFnoLayerParams.eval_apply, hb]
    have hcons : multiFnoEval id (⇑R) (⇑Q) (θ :: rest) =
        multiFnoEval id ⇑((multiFnoLayerLinearMap θ.weight θ.multiplier).comp R) (⇑Q) rest := by
      ext u x c; rw [multiFnoEval_cons, hfn]
    rw [hcons]
    exact ih ((multiFnoLayerLinearMap θ.weight θ.multiplier).comp R)
      (fun θ' hθ' ↦ hlayers θ' (List.mem_cons_of_mem θ hθ'))

private lemma zmodMulShift_bijective (M : ℕ) [NeZero M] :
    Function.Bijective (ZMod.stdAddChar.mulShift : ZMod M → AddChar (ZMod M) ℂ) := by
  have hinj : Function.Injective (ZMod.stdAddChar.mulShift : ZMod M → AddChar (ZMod M) ℂ) := by
    intro k₁ k₂ hk
    by_contra hne
    have hprim := ZMod.isPrimitive_stdAddChar M (sub_ne_zero.mpr hne)
    have hsum0 : (∑ x : ZMod M, ZMod.stdAddChar.mulShift (k₁ - k₂) x) = 0 :=
      AddChar.sum_eq_zero_of_ne_one hprim
    have h1 : ∀ x : ZMod M, ZMod.stdAddChar.mulShift (k₁ - k₂) x = 1 := fun x ↦ by
      have hkx := DFunLike.congr_fun hk x
      rw [AddChar.mulShift_apply, AddChar.mulShift_apply] at hkx
      rw [AddChar.mulShift_apply, show (k₁ - k₂) * x = k₁ * x + -(k₂ * x) by ring,
        AddChar.map_add_eq_mul, hkx, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    have hM : (M : ℂ) = 0 := by
      simpa [h1, ZMod.card] using hsum0
    exact (Nat.cast_ne_zero.mpr (NeZero.ne M)) hM
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, (AddChar.card_eq (α := ZMod M)).symm⟩

/-- Canonical equivalence between `ZMod M` and its Pontryagin dual `AddChar (ZMod M) ℂ` via
`ZMod.stdAddChar.mulShift`. -/
noncomputable def zmodDualEquiv (M : ℕ) [NeZero M] : ZMod M ≃ AddChar (ZMod M) ℂ :=
  Equiv.ofBijective ZMod.stdAddChar.mulShift (zmodMulShift_bijective M)

/-- Lift a 1D scalar `FnoLayerParams M` into a 1-channel `MultiFnoLayerParams (ZMod M) 1`. -/
noncomputable def MultiFnoLayerParams.ofScalar {M : ℕ} [NeZero M]
    (θ : FnoLayerParams M) : MultiFnoLayerParams (ZMod M) 1 where
  weight := Matrix.of fun _ _ ↦ θ.weight
  bias := fun x _ ↦ θ.bias x
  multiplier := fun χ ↦ Matrix.of fun _ _ ↦ θ.multiplier ((zmodDualEquiv M).symm χ)

/-- Exact specialization: evaluating `multiFnoLayer` on `ZMod M` with `C = 1` channel recovers
the 1D scalar `fnoLayer`. -/
theorem multiFnoLayer_zmod_one_eq_fnoLayer {M : ℕ} [NeZero M]
    (σ : ℂ → ℂ) (w : ℂ) (b P : ZMod M → ℂ) (u : ZMod M → ℂ) (x : ZMod M) :
    multiFnoLayer (fun (v : Fin 1 → ℂ) _ ↦ σ (v 0)) (Matrix.of fun _ _ ↦ w) (fun z _ ↦ b z)
      (fun χ ↦ Matrix.of fun _ _ ↦ P ((zmodDualEquiv M).symm χ)) (fun y _ ↦ u y) x 0 =
      fnoLayer σ w b P u x := by
  simp only [multiFnoLayer_apply, fnoLayer_apply, Pi.add_apply]
  congr 1
  have hmulVec : (Matrix.of fun (_ _ : Fin 1) ↦ w).mulVec (fun _ ↦ u x) 0 = w * u x := by
    simp [Matrix.mulVec, dotProduct]
  have hidft :
      AddChar.dftInv
        (fun χ : AddChar (ZMod M) ℂ ↦
          (Matrix.of fun (_ _ : Fin 1) ↦ P ((zmodDualEquiv M).symm χ)).mulVec
            (AddChar.dft (fun y _ ↦ u y) χ)) x 0 =
      idft (fun k ↦ P k * dft u k) x := by
    rw [AddChar.dftInv_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, idft_apply]
    have hsum :
        (∑ χ : AddChar (ZMod M) ℂ,
          (χ x • (Matrix.of fun (_ _ : Fin 1) ↦ P ((zmodDualEquiv M).symm χ)).mulVec
            (AddChar.dft (fun y _ ↦ u y) χ)) 0) =
        ∑ k : ZMod M, (P k * dft u k) * (M : ℂ) * idftBasis M k x := by
      rw [← (zmodDualEquiv M).sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hχ : zmodDualEquiv M k = ZMod.stdAddChar.mulShift k := rfl
      have hsymm : (zmodDualEquiv M).symm (zmodDualEquiv M k) = k :=
        (zmodDualEquiv M).symm_apply_apply k
      have hdft0 :
          AddChar.dft (fun y (_ : Fin 1) ↦ u y) (ZMod.stdAddChar.mulShift k) 0 = dft u k := by
        rw [dft_eq_addChar_dft, AddChar.dft_apply, AddChar.dft_apply]
        simp [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_one]
      rw [hsymm, hχ, hdft0, idftBasis_eq_inv_mul_stdAddChar, AddChar.mulShift_apply, mul_comm k x]
      have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      field_simp [hM]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [ZMod.card]; field_simp [hM]
  rw [hmulVec, hidft]

/-- Exact specialization: iterating `multiFnoEval` on `ZMod M` with `C_in = C = C_out = 1`
recovers the 1D scalar `fnoEval`. -/
theorem multiFnoEval_zmod_one_eq_fnoEval {M : ℕ} [NeZero M] (σ : ℂ → ℂ)
    (liftOp projOp : (ZMod M → ℂ) → (ZMod M → ℂ))
    (layers : List (FnoLayerParams M)) (u : ZMod M → ℂ) (x : ZMod M) :
    multiFnoEval (fun (v : Fin 1 → ℂ) _ ↦ σ (v 0))
      (fun (v : ZMod M → Fin 1 → ℂ) z (_ : Fin 1) ↦ liftOp (fun y ↦ v y 0) z)
      (fun (v : ZMod M → Fin 1 → ℂ) z (_ : Fin 1) ↦ projOp (fun y ↦ v y 0) z)
      (layers.map MultiFnoLayerParams.ofScalar) (fun y (_ : Fin 1) ↦ u y) x 0 =
      fnoEval σ liftOp projOp layers u x := by
  induction layers generalizing liftOp with
  | nil => simp [multiFnoEval_nil, fnoEval_nil]
  | cons θ rest ih =>
    simp only [List.map_cons, multiFnoEval_cons, fnoEval_cons]
    have hstep : (fun (w : ZMod M → Fin 1 → ℂ) (z : ZMod M) (_ : Fin 1) ↦
        (θ.eval σ (liftOp fun y ↦ w y 0)) z) =
        fun (w : ZMod M → Fin 1 → ℂ) ↦
          (MultiFnoLayerParams.ofScalar θ).eval (fun (v : Fin 1 → ℂ) _ ↦ σ (v 0))
            (fun z (_ : Fin 1) ↦ liftOp (fun y ↦ w y 0) z) := by
      ext w z i
      fin_cases i
      exact (multiFnoLayer_zmod_one_eq_fnoLayer σ θ.weight θ.bias θ.multiplier
        (liftOp fun y ↦ w y 0) z).symm
    rw [← hstep]
    exact ih (fun v ↦ θ.eval σ (liftOp v))

/-- Concrete 2D multi-channel witness on `TorusGrid (fun _ : Fin 2 ↦ 2)` ($\mathbb{Z}/2\mathbb{Z}
\times \mathbb{Z}/2\mathbb{Z}$) with lifting $C_{\mathrm{in}} = 1 \to C = 2$, channel-mixing
local weight matrix $W$, spatially varying bias $b$, spectral matrix multiplier $P$, and
projection $C = 2 \to C_{\mathrm{out}} = 2$. -/
theorem multiFnoEval_torus2x2_twoChannel_witness :
    let G := TorusGrid (fun _ : Fin 2 ↦ 2)
    let R : (G → Fin 1 → ℂ) →ₗ[ℂ] (G → Fin 2 → ℂ) :=
      { toFun := fun v x ↦ ![v x 0, 2 * v x 0]
        map_add' := fun v₁ v₂ ↦ by ext x i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r v ↦ by ext x i; fin_cases i <;> simp; ring }
    let Q : (G → Fin 2 → ℂ) →ₗ[ℂ] (G → Fin 2 → ℂ) := LinearMap.id
    let θ : MultiFnoLayerParams G 2 :=
      { weight := !![1, 2; 0, 1]
        bias := fun x ↦ if x = 0 then ![1, 0] else ![0, 1]
        multiplier := fun χ ↦ if χ = 1 then !![1, 0; 0, 2] else 0 }
    let σ : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v c ↦ v c ^ 2
    let u : G → Fin 1 → ℂ := fun x _ ↦ if x = 0 then 4 else 0
    θ.weight ≠ 0 ∧ θ.bias ≠ 0 ∧ θ.multiplier ≠ 0 ∧
      multiFnoEval σ R Q [θ] u 0 0 = 484 ∧
      multiFnoEval σ R Q [θ] u 0 1 = 144 ∧
      IsLinearMap ℂ (multiFnoEval id R Q [⟨θ.weight, 0, θ.multiplier⟩]) := by
  dsimp only
  let G := TorusGrid (fun _ : Fin 2 ↦ 2)
  let R : (G → Fin 1 → ℂ) →ₗ[ℂ] (G → Fin 2 → ℂ) :=
    { toFun := fun v x ↦ ![v x 0, 2 * v x 0]
      map_add' := fun v₁ v₂ ↦ by ext x i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext x i; fin_cases i <;> simp; ring }
  let Q : (G → Fin 2 → ℂ) →ₗ[ℂ] (G → Fin 2 → ℂ) := LinearMap.id
  let θ : MultiFnoLayerParams G 2 :=
    { weight := !![1, 2; 0, 1]
      bias := fun x ↦ if x = 0 then ![1, 0] else ![0, 1]
      multiplier := fun χ ↦ if χ = 1 then !![1, 0; 0, 2] else 0 }
  let σ : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v c ↦ v c ^ 2
  let u : G → Fin 1 → ℂ := fun x _ ↦ if x = 0 then 4 else 0
  have hw_ne : θ.weight ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [θ] at h00
  have hb_ne : θ.bias ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [θ] at h00
  have hm_ne : θ.multiplier ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun (congrFun h0 1) 0) 0; simp [θ] at h00
  have hcard : Fintype.card G = 4 := by
    dsimp only [G]
    rw [Fintype.card_pi]
    simp [ZMod.card]
  have hdft1 : AddChar.dft (R u) (1 : AddChar G ℂ) = ![4, 8] := by
    ext c
    rw [AddChar.dft_apply]
    simp only [one_apply, one_smul, Finset.sum_apply]
    rw [Finset.sum_eq_single (0 : G)]
    · fin_cases c
      · simp [R, u]
      · simp [R, u]; norm_num
    · intro x _ hx; fin_cases c <;> simp [R, u, hx]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hidft : AddChar.dftInv (fun k ↦ (θ.multiplier k).mulVec (AddChar.dft (R u) k)) 0 =
      ![1, 4] := by
    rw [AddChar.dftInv_apply]
    have hsum : (∑ χ : AddChar G ℂ, χ 0 • (θ.multiplier χ).mulVec (AddChar.dft (R u) χ)) =
        (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![4, 8] := by
      rw [Finset.sum_eq_single (1 : AddChar G ℂ)]
      · rw [hdft1]; simp [θ]
      · intro χ _ hχ; simp [θ, hχ]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    rw [hsum, hcard]
    ext c
    fin_cases c
    · simp
    · simp; norm_num
  have hev0 : multiFnoEval σ R Q [θ] u 0 0 = 484 := by
    simp only [multiFnoEval_cons, multiFnoEval_nil, MultiFnoLayerParams.eval_apply,
      multiFnoLayer_apply, Q, LinearMap.id_apply, σ]
    rw [hidft]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      θ, R, u, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  have hev1 : multiFnoEval σ R Q [θ] u 0 1 = 144 := by
    simp only [multiFnoEval_cons, multiFnoEval_nil, MultiFnoLayerParams.eval_apply,
      multiFnoLayer_apply, Q, LinearMap.id_apply, σ]
    rw [hidft]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      θ, R, u, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  have hlin : IsLinearMap ℂ (multiFnoEval id R Q [⟨θ.weight, 0, θ.multiplier⟩]) :=
    multiFnoEval_id_zero_bias_linear R Q _ (fun θ' hθ' ↦ by
      simp only [List.mem_singleton] at hθ'; subst hθ'; rfl)
  exact ⟨hw_ne, hb_ne, hm_ne, hev0, hev1, hlin⟩

end FNOArchitecture

/-! ### 4. Intended-domain viscous Burgers space-time nonlinear operator witness -/

section BurgersDomainWitness

/-- Compact space-time prediction domain $[0, 2\pi] \times [0, 3 / 10] \subset \mathbb{R}^2$ used in
the viscous Burgers benchmark. -/
def burgersSpaceTimeDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ x 1 ∈ Set.Icc (0 : ℝ) (3 / 10)}

/-- Definitional unfolding of `burgersSpaceTimeDomain`. -/
theorem burgersSpaceTimeDomain_def :
    burgersSpaceTimeDomain =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ x 1 ∈ Set.Icc (0 : ℝ) (3 / 10)} := by rfl

@[simp, grind =]
theorem mem_burgersSpaceTimeDomain (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ burgersSpaceTimeDomain ↔
      x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ x 1 ∈ Set.Icc (0 : ℝ) (3 / 10) := by rfl

/-- Compactness of `burgersSpaceTimeDomain`. -/
theorem isCompact_burgersSpaceTimeDomain : IsCompact burgersSpaceTimeDomain := by
  let embed : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have hembed : Continuous embed := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> first | exact continuous_fst | exact continuous_snd)
  have himg : embed '' (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (3 / 10)) =
      burgersSpaceTimeDomain := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨(x 0, x 1), (mem_burgersSpaceTimeDomain x).mp hx,
      by ext i; fin_cases i <;> rfl⟩⟩
    rintro ⟨⟨x₀, x₁⟩, hx, rfl⟩; exact (mem_burgersSpaceTimeDomain _).mpr hx
  rw [← himg]; exact (isCompact_Icc.prod isCompact_Icc).image hembed

/-- Parametric sinusoidal initial profile $u_s(y) = s \sin(y)$ on $[0, 2\pi]$. -/
noncomputable def burgersInitProfile (s : ℝ) : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ) :=
  ⟨fun y ↦ s * Real.sin (y : ℝ),
    continuous_const.mul (Real.continuous_sin.comp continuous_subtype_val)⟩

/-- Definitional unfolding of `burgersInitProfile`. -/
theorem burgersInitProfile_def (s : ℝ) :
    burgersInitProfile s =
      ⟨fun y ↦ s * Real.sin (y : ℝ),
        continuous_const.mul (Real.continuous_sin.comp continuous_subtype_val)⟩ := by rfl

@[simp, grind =] theorem burgersInitProfile_apply (s : ℝ) (y : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    burgersInitProfile s y = s * Real.sin (y : ℝ) := by rfl

/-- Joint intended-domain non-vacuity witness on $K_1 = [0, 2\pi] \subset \mathbb{R}$ and
$K_2 = [0, 2\pi] \times [0, 3 / 10] \subset \mathbb{R}^2$ (`burgersSpaceTimeDomain`) over the
compact initial family $V = \{s \sin(y) : s \in [0, 4]\}$: constructs a continuous strictly
nonlinear operator $G_0 : C(K_1, \mathbb{R}) \to C(K_2, \mathbb{R})$ satisfying `uap_operator`
(`Real.tanh` and `Real.heavisideStep`), `deeponet_uap`, and `stacked_deeponet_uap` at $\varepsilon =
  1/100$. -/
theorem burgersDomain_nonlinear_operator_witness :
    let K₁ : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := burgersSpaceTimeDomain
    let V : Set C(K₁, ℝ) := burgersInitProfile '' Set.Icc (0 : ℝ) 4
    K₁.Nonempty ∧ IsCompact K₂ ∧ IsCompact V ∧
      ∃ (G₀ : C(K₁, ℝ) → C(K₂, ℝ)) (u₁ : C(K₁, ℝ)),
        Continuous G₀ ∧ u₁ ∈ V ∧ u₁ + u₁ ∈ V ∧ G₀ (u₁ + u₁) ≠ G₀ u₁ + G₀ u₁ ∧
        (∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
          (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 2))
          (y : Fin N → K₁), ∀ (u : V) (x : K₂),
            |G₀ u x - chenChenOperatorEval Real.tanh c ζ θ εCoeff ω y
              (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin 2))| < 1 / 100) ∧
        (∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
          (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 2))
          (y : Fin N → K₁), ∀ (u : V) (x : K₂),
            |G₀ u x - chenChenOperatorEval Real.heavisideStep c ζ θ εCoeff ω y
              (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin 2))| < 1 / 100) ∧
        (∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K)
          (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin K))
          (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) (y : Fin N → K₁),
          Continuous f ∧ Continuous g ∧ ∀ (u : V) (x : K₂),
            |G₀ u x - ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
              f (x : EuclideanSpace ℝ (Fin 2))⟫_ℝ| < 1 / 100) ∧
        (∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K)
          (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin K))
          (b : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → K₁),
          Continuous f ∧ (∀ k : Fin K, Continuous (b k)) ∧ ∀ (u : V) (x : K₂),
            |G₀ u x - stackedDeepONetEval b f y
              (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin 2))| < 1 / 100) := by
  dsimp only
  let K₁ : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := burgersSpaceTimeDomain
  let V : Set C(K₁, ℝ) := burgersInitProfile '' Set.Icc (0 : ℝ) 4
  have hK₁_ne : K₁.Nonempty := ⟨0, le_rfl, by positivity⟩
  have hK₂_comp : IsCompact K₂ := isCompact_burgersSpaceTimeDomain
  have hprof_cont : Continuous burgersInitProfile := by
    let u₀ : C(K₁, ℝ) := ⟨fun y ↦ Real.sin (y : ℝ), Real.continuous_sin.comp continuous_subtype_val⟩
    rw [show burgersInitProfile = fun s : ℝ ↦ s • u₀ by ext s y; simp [u₀]]
    exact continuous_id.smul continuous_const
  have hV_comp : IsCompact V := isCompact_Icc.image hprof_cont
  let yPeak : K₁ := ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  let stMode : C(K₂, ℝ) :=
    ⟨fun x ↦ Real.exp (-((x : EuclideanSpace ℝ (Fin 2)) 1)) *
        Real.sin ((x : EuclideanSpace ℝ (Fin 2)) 0), by
      have hc0 : Continuous (fun x : K₂ ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
      have hc1 : Continuous (fun x : K₂ ↦ (x : EuclideanSpace ℝ (Fin 2)) 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
      exact (Real.continuous_exp.comp hc1.neg).mul (Real.continuous_sin.comp hc0)⟩
  let G₀ : C(K₁, ℝ) → C(K₂, ℝ) := fun u ↦ (u yPeak ^ 2) • stMode
  have hG₀_cont : Continuous G₀ := by
    change Continuous (fun u : C(K₁, ℝ) ↦ (u yPeak ^ 2) • stMode)
    fun_prop
  have hG_cont : Continuous (fun u : V ↦ G₀ (u : C(K₁, ℝ))) := hG₀_cont.comp continuous_subtype_val
  let u₁ : C(K₁, ℝ) := burgersInitProfile 1
  have hu₁_mem : u₁ ∈ V := ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hu₂_mem : u₁ + u₁ ∈ V := ⟨2, ⟨by norm_num, by norm_num⟩, by ext y; simp [u₁]; ring⟩
  have hnonlin : G₀ (u₁ + u₁) ≠ G₀ u₁ + G₀ u₁ := fun heq ↦ by
    let x₀ : K₂ := ⟨WithLp.toLp 2 ![Real.pi / 2, 0],
      (mem_burgersSpaceTimeDomain _).mpr
        ⟨⟨by simp only [Fin.isValue, Matrix.cons_val_zero]; positivity,
          by simp only [Fin.isValue, Matrix.cons_val_zero]; linarith [Real.pi_pos]⟩,
         ⟨by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, le_refl],
          by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num⟩⟩⟩
    have hval := DFunLike.congr_fun heq x₀
    have hx₀_mode : stMode x₀ = 1 := by
      change Real.exp (-((WithLp.toLp 2 ![Real.pi / 2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1)) *
        Real.sin ((WithLp.toLp 2 ![Real.pi / 2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0) = 1
      simp
    have hu₁_peak : u₁ yPeak = 1 := by
      change burgersInitProfile 1 yPeak = 1; rw [burgersInitProfile_apply]; simp [yPeak]
    simp only [G₀, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      hu₁_peak, hx₀_mode] at hval
    norm_num at hval
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  exact ⟨hK₁_ne, hK₂_comp, hV_comp, G₀, u₁, hG₀_cont, hu₁_mem, hu₂_mem, hnonlin,
    uap_operator Real.isTauberWiener_tanh hK₁_ne hK₂_comp hV_comp hG_cont hε,
    uap_operator Real.isTauberWiener_heavisideStep hK₁_ne hK₂_comp hV_comp hG_cont hε,
    deeponet_uap hK₁_ne hK₂_comp hV_comp hG_cont hε,
    stacked_deeponet_uap hK₁_ne hK₂_comp hV_comp hG_cont hε⟩

end BurgersDomainWitness

end Papers.arxiv_2212_07336
