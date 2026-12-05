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

/-!
# Operator Universal Approximation, DeepONet, and FNO Architecture

Formalization under standard Lean axioms of the universal approximation theorems (`UAP-O` and
DeepONet), Fourier neural operator (FNO) layers and linearity, and viscous Burgers operator domain
witness from Sections 1, 2, 3.1, and 4.1 of Zecheng Zhang, Wing Tat Leung, and Hayden Schaeffer,
*BelNet: Basis enhanced learning, a mesh-free neural operator* (`arXiv:2212.07336v1`; *Proceedings
of the Royal Society A* **479**, 20230043, 2023, DOI `10.1098/rspa.2023.0043`).

## Main declarations and source correspondence

* **Chen–Chen UAP (`main.tex` lines 123–130, Theorem 2.1 `UAP-O`)**: `chenChenOperatorEval`,
  `uap_operator`, `chenChenOperatorEval_fin_one_zero_bias_eq_nonlinearBasisEval`.
* **DeepONet (`main.tex` lines 132–150, `deepo.tex`)**: `unstackedDeepONetEval`,
  `stackedDeepONetEval`, `stackedDeepONetEval_eq_unstackedDeepONetEval`,
  `unstackedDeepONetEval_eq_stackedDeepONetEval`, `continuous_toLp_branch_iff`, `deeponet_uap`,
  `stacked_deeponet_uap`.
* **FNO architecture (`main.tex` lines 152–162, 316–341)**: `fnoLayer`,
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
