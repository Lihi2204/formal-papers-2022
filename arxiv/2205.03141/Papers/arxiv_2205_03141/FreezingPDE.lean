module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Burdzy, Adam J. Ostaszewski,
   "Freezing in space-time: A functional equation linked with a PDE system", arXiv:2205.03141,
   https://arxiv.org/abs/2205.03141, DOI: https://doi.org/10.1016/j.jmaa.2023.127018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2205_03141.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# PDEs with Freezing and Traveling-Wave Construction

Formalization of Section 4A (Theorem 4.1 and Remarks 4.2–4.3) of Burdzy and Ostaszewski,
*"Freezing in space-time: A functional equation linked with a PDE system"* (`arXiv:2205.03141`).

We formalize the generator functional equation $G(x - 2 G(x)) = -G(x)$, its exact scaling
equivalence with $F(x + F(x)) = -F(x)$ via $F(x) = -G(2x)$, and its realization by the inverse
$G = g^{-1}$ of $g(x) = x - T(x)$; the reflection identity $\varphi(-T(x) \pm x) = -T(x) \mp x$
for the associated Zampieri involution; the first-order hyperbolic system
$$\frac{\partial \mu}{\partial t} = -\frac{\partial \sigma}{\partial x}, \qquad
  \frac{\partial \sigma}{\partial t} = -\frac{\partial \mu}{\partial x},$$
its traveling-wave solutions $\sigma(x, t) = f(x - t) + f(-x - t)$,
$\mu(x, t) = f(x - t) - f(-x - t)$, the induced wave equation
$\partial_t^2 \sigma = \partial_x^2 \sigma$, and the superluminal freezing-front speed bound
$|\partial_t X(t)| > 1$; a counterexample refuting the unguarded boundary-time sign in the
published statement of Theorem 4.1 when $T(a) < 0$; and the canonical wave-profile construction
and sharp repaired existence theorem under $0 \le T(a)$.

## Main declarations

- `IsFreezingGeneratorOn`, `IsFreezingGenerator`,
  `isFreezingEqOn_neg_comp_mul_two_iff_isFreezingGeneratorOn`,
  `isFreezingEq_neg_comp_mul_two_iff_isFreezingGenerator`:
  the generator functional equation $G(x - 2 G(x)) = -G(x)$ and its equivalence with
  $F(x + F(x)) = -F(x)$ under $F(x) = -G(2x)$.
- `image_id_sub_eq_Icc`, `invFunOn_id_sub_apply`, `invFunOn_id_sub_mem_Icc`,
  `invFunOn_id_sub_sub_apply`, `isFreezingGeneratorOn_invFunOn_id_sub`:
  inversion of $g(x) = x - T(x)$ on $[-a, a]$ and verification that $G = g^{-1}$ solves
  $G(z - 2 G(z)) = -G(z)$ on $[-a - T(a), a - T(a)]$.
- `zampieriInvolution_neg_sub_add`, `zampieriInvolution_neg_sub_sub`:
  reflection of $-T(x) \pm x$ across $-T(x)$ under `zampieriInvolution a (-T)`.
- `travelingWave_freezing_pde`, `wave_eq_of_freezing_pde`,
  `wave_eq_sigma_and_mu_of_freezing_pde`, `one_lt_abs_deriv_of_hasDerivAt_inv`,
  `hasDerivAt_invFunOn_and_one_lt_abs_deriv`:
  the traveling-wave system, deduction of the one-dimensional wave equation via symmetry of second
  Fréchet derivatives, and superluminal speed of the freezing front.
- `not_exists_freezing_pde_solution_without_nonneg`:
  explicit counterexample (`a = 1`, `h = id`, $T(x) = -1 - \tfrac{1}{4} x^2$) showing that all
  original hypotheses of Theorem 4.1 hold while no function $\sigma$ can satisfy
  $\inf \{t \ge 0 : \sigma(x, t) = 0\} = T(x)$ at $x = 0$.
- `freezingWaveProfile`, `freezingStdDev`, `freezingMeanVel`,
  `freezingStdDev_and_freezingMeanVel_spec`, `exists_freezing_pde_solution`,
  `exists_freezing_pde_solution_quadratic_witness`:
  canonical $C^1$-glued traveling-wave profile, space-time standard deviation $\sigma$ and mean
  velocity $\mu$, complete specification theorem, sharp repaired existence theorem under
  $0 \le T(a)$, and concrete nonlinear intended-domain witness.

## Source correspondence

- `main.tex`:
  - Theorem 4.1 (Eqs. (4.1)–(4.4), lines 398–413, proof lines 479–572 with Eqs. (4.8)–(4.16)).
  - Remark 4.2(iii) (Eq. (4.5), lines 431–441: wave equation and freezing front speed).
  - Remark 4.2(iv) (Eqs. (4.6)–(4.7), lines 442–468: generator functional equation and inverse
    relationship with $T$).
  - Remark 4.3 (Eqs. (4.17)–(4.18), lines 574–588: reflection in $-T(x)$).

## Formalization Notes

- Theorem 4.1 (lines 398–413) omits the nonnegativity hypothesis $T(a) \ge 0$
  (equivalently $T(x) \ge 0$ for all $x \in [-a, a]$, since $T$ is even and strictly decreasing
  on $[0, a]$). Without $T(a) \ge 0$, $T(0)$ can be strictly negative whereas
  $\inf \{t \ge 0 : \sigma(0, t) = 0\} \ge 0$ for every $\sigma$; this is refuted in
  `not_exists_freezing_pde_solution_without_nonneg` and sharply repaired by adding
  `0 ≤ T a` in `exists_freezing_pde_solution`.
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section GeneratorEquation

/-- A function $G \colon \mathbb{R} \to \mathbb{R}$ is a domain-invariant **freezing generator**
on $S \subseteq \mathbb{R}$ if $x - 2 G(x) \in S$ and $G(x - 2 G(x)) = -G(x)$ for every
$x \in S$. -/
@[expose, nolint defsWithUnderscore]
def IsFreezingGeneratorOn (G : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Set.MapsTo (fun x ↦ x - 2 * G x) S S ∧ ∀ x ∈ S, G (x - 2 * G x) = -G x

/-- Definitional unfolding of `IsFreezingGeneratorOn`. -/
theorem isFreezingGeneratorOn_def (G : ℝ → ℝ) (S : Set ℝ) :
    IsFreezingGeneratorOn G S =
      (Set.MapsTo (fun x ↦ x - 2 * G x) S S ∧ ∀ x ∈ S, G (x - 2 * G x) = -G x) :=
  rfl

/-- Characterization of `IsFreezingGeneratorOn`. -/
@[simp, grind =]
theorem isFreezingGeneratorOn_iff {G : ℝ → ℝ} {S : Set ℝ} :
    IsFreezingGeneratorOn G S ↔
      Set.MapsTo (fun x ↦ x - 2 * G x) S S ∧ ∀ x ∈ S, G (x - 2 * G x) = -G x :=
  Iff.rfl

/-- Forward invariance of $x \mapsto x - 2 G(x)$ on $S$ for a freezing generator on $S$. -/
theorem IsFreezingGeneratorOn.mapsTo {G : ℝ → ℝ} {S : Set ℝ}
    (hG : IsFreezingGeneratorOn G S) :
    Set.MapsTo (fun x ↦ x - 2 * G x) S S :=
  hG.1

/-- Pointwise generator identity $G(x - 2 G(x)) = -G(x)$ for $x \in S$. -/
theorem IsFreezingGeneratorOn.apply_sub_two_mul {G : ℝ → ℝ} {S : Set ℝ}
    (hG : IsFreezingGeneratorOn G S) {x : ℝ} (hx : x ∈ S) :
    G (x - 2 * G x) = -G x :=
  hG.2 x hx

/-- A function $G \colon \mathbb{R} \to \mathbb{R}$ is a global **freezing generator** if
$G(x - 2 G(x)) = -G(x)$ holds for every $x \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsFreezingGenerator (G : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, G (x - 2 * G x) = -G x

/-- Definitional unfolding of `IsFreezingGenerator`. -/
theorem isFreezingGenerator_def (G : ℝ → ℝ) :
    IsFreezingGenerator G = ∀ x : ℝ, G (x - 2 * G x) = -G x :=
  rfl

/-- Pointwise characterization of `IsFreezingGenerator`. -/
@[simp, grind =]
theorem isFreezingGenerator_iff {G : ℝ → ℝ} :
    IsFreezingGenerator G ↔ ∀ x : ℝ, G (x - 2 * G x) = -G x :=
  Iff.rfl

/-- Equivalence of `IsFreezingGenerator G` with `IsFreezingGeneratorOn G Set.univ`. -/
theorem isFreezingGenerator_iff_isFreezingGeneratorOn_univ {G : ℝ → ℝ} :
    IsFreezingGenerator G ↔ IsFreezingGeneratorOn G Set.univ := by
  simp [IsFreezingGenerator, IsFreezingGeneratorOn, Set.MapsTo]

/-- The zero function $G \equiv 0$ is a global freezing generator. -/
theorem isFreezingGenerator_zero : IsFreezingGenerator 0 := by
  intro x
  simp

/-- The constant function $G \equiv 1$ is not a global freezing generator. -/
theorem not_isFreezingGenerator_const_one :
    ¬ IsFreezingGenerator (fun _ ↦ (1 : ℝ)) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- Domain-localized scaling equivalence between the freezing equation $F(x + F(x)) = -F(x)$ for
$F(x) = -G(2x)$ on $\{x \in \mathbb{R} \mid 2x \in S\}$ and the generator equation
$G(z - 2 G(z)) = -G(z)$ on $S$. -/
theorem isFreezingEqOn_neg_comp_mul_two_iff_isFreezingGeneratorOn {G : ℝ → ℝ} {S : Set ℝ} :
    IsFreezingEqOn (fun x ↦ -G (2 * x)) {x : ℝ | 2 * x ∈ S} ↔ IsFreezingGeneratorOn G S := by
  simp only [isFreezingEqOn_iff, isFreezingGeneratorOn_iff, Set.MapsTo, freezingAssocMap_apply,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hM, hE⟩ ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun ⟨hM, hE⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have h2 : 2 * (z / 2) = z := by ring
    have hhalf : 2 * (z / 2) ∈ S := by rwa [h2]
    have hm := hM hhalf
    have harg : 2 * (z / 2 + -G (2 * (z / 2))) = z - 2 * G z := by
      rw [h2]
      ring
    rwa [harg] at hm
  · have h2 : 2 * (z / 2) = z := by ring
    have hhalf : 2 * (z / 2) ∈ S := by rwa [h2]
    have he := hE (z / 2) hhalf
    have harg : 2 * (z / 2 + -G (2 * (z / 2))) = z - 2 * G z := by
      rw [h2]
      ring
    rw [harg, h2] at he
    linarith
  · have hm := hM hx
    have harg : 2 * (x + -G (2 * x)) = 2 * x - 2 * G (2 * x) := by ring
    rwa [← harg] at hm
  · have he := hE (2 * x) hx
    have harg : 2 * (x + -G (2 * x)) = 2 * x - 2 * G (2 * x) := by ring
    rw [harg, he, neg_neg]

/-- Global equivalence between $F(x + F(x)) = -F(x)$ for $F(x) = -G(2x)$ and the generator
functional equation $G(z - 2 G(z)) = -G(z)$ on $\mathbb{R}$. -/
theorem isFreezingEq_neg_comp_mul_two_iff_isFreezingGenerator {G : ℝ → ℝ} :
    IsFreezingEq (fun x ↦ -G (2 * x)) ↔ IsFreezingGenerator G := by
  rw [isFreezingEq_iff_isFreezingEqOn_univ, isFreezingGenerator_iff_isFreezingGeneratorOn_univ]
  simpa using (isFreezingEqOn_neg_comp_mul_two_iff_isFreezingGeneratorOn (G := G) (S := Set.univ))

private theorem id_sub_eq_id_add_neg (T : ℝ → ℝ) :
    (fun x ↦ x - T x) = fun x ↦ x + (-T) x := by
  ext x
  exact sub_eq_add_neg x (T x)

/-- For $a \ge 0$ and a continuous even function $T$ on $[-a, a]$ such that $x \mapsto x - T(x)$ is
strictly increasing on $[-a, a]$, the image of $[-a, a]$ under $x \mapsto x - T(x)$ is the closed
interval $[-a - T(a), a - T(a)]$. -/
theorem image_id_sub_eq_Icc {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hCont : ContinuousOn T (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a)) :
    (fun x ↦ x - T x) '' Set.Icc (-a) a = Set.Icc (-a - T a) (a - T a) := by
  have hEven_neg : ∀ x ∈ Set.Icc (-a) a, (-T) (-x) = (-T) x :=
    fun x hx ↦ congrArg Neg.neg (hEven x hx)
  have hMono_neg : StrictMonoOn (fun x ↦ x + (-T) x) (Set.Icc (-a) a) := by
    rwa [← id_sub_eq_id_add_neg]
  simpa only [← id_sub_eq_id_add_neg, Pi.neg_apply, ← sub_eq_add_neg] using
    image_id_add_eq_Icc ha hEven_neg hCont.neg hMono_neg

/-- Left-inverse identity $G(x - T(x)) = x$ on $[-a, a]$ for
$G = \mathrm{invFunOn}(x \mapsto x - T(x), [-a, a])$ whenever $x \mapsto x - T(x)$ is strictly
increasing on $[-a, a]$. -/
theorem invFunOn_id_sub_apply {a : ℝ} {T : ℝ → ℝ}
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a) (x - T x) = x :=
  hMono.injOn.leftInvOn_invFunOn hx

/-- For $a \ge 0$ and an even continuous function $T$ on $[-a, a]$ with $x \mapsto x - T(x)$
strictly increasing on $[-a, a]$, the inverse $G = \mathrm{invFunOn}(x \mapsto x - T(x), [-a, a])$
maps $[-a - T(a), a - T(a)]$ into $[-a, a]$. -/
theorem invFunOn_id_sub_mem_Icc {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hCont : ContinuousOn T (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a))
    {z : ℝ} (hz : z ∈ Set.Icc (-a - T a) (a - T a)) :
    Function.invFunOn (fun x ↦ x - T x) (Set.Icc (-a) a) z ∈ Set.Icc (-a) a := by
  have himg := image_id_sub_eq_Icc ha hEven hCont hMono
  have hz_ex : ∃ x ∈ Set.Icc (-a) a, x - T x = z := by
    rwa [← Set.mem_image, himg]
  exact (Function.invFunOn_pos hz_ex).1

/-- Right-inverse identity $G(z) - T(G(z)) = z$ on $[-a - T(a), a - T(a)]$ for
$G = \mathrm{invFunOn}(x \mapsto x - T(x), [-a, a])$. -/
theorem invFunOn_id_sub_sub_apply {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hCont : ContinuousOn T (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a))
    {z : ℝ} (hz : z ∈ Set.Icc (-a - T a) (a - T a)) :
    let G := Function.invFunOn (fun x ↦ x - T x) (Set.Icc (-a) a)
    G z - T (G z) = z := by
  intro G
  have himg := image_id_sub_eq_Icc ha hEven hCont hMono
  have hz_ex : ∃ x ∈ Set.Icc (-a) a, x - T x = z := by
    rwa [← Set.mem_image, himg]
  exact (Function.invFunOn_pos hz_ex).2

/-- For $a \ge 0$ and an even continuous function $T$ on $[-a, a]$ with $x \mapsto x - T(x)$
strictly increasing on $[-a, a]$, the inverse $G = \mathrm{invFunOn}(x \mapsto x - T(x), [-a, a])$
satisfies the generator functional equation $G(z - 2 G(z)) = -G(z)$ on $[-a - T(a), a - T(a)]$. -/
theorem isFreezingGeneratorOn_invFunOn_id_sub {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hCont : ContinuousOn T (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a)) :
    IsFreezingGeneratorOn (Function.invFunOn (fun x ↦ x - T x) (Set.Icc (-a) a))
      (Set.Icc (-a - T a) (a - T a)) := by
  have hEven_neg : ∀ x ∈ Set.Icc (-a) a, (-T) (-x) = (-T) x :=
    fun x hx ↦ congrArg Neg.neg (hEven x hx)
  have hMono_neg : StrictMonoOn (fun x ↦ x + (-T) x) (Set.Icc (-a) a) := by
    rwa [← id_sub_eq_id_add_neg]
  have hInv : IsInvolutionOn (zampieriInvolution a (-T)) (Set.Icc (-a - T a) (a - T a)) := by
    simpa only [Pi.neg_apply, ← sub_eq_add_neg] using
      isInvolutionOn_zampieriInvolution ha hEven_neg hCont.neg hMono_neg
  have hF : IsFreezingEqOn (freezingOfInvolution (zampieriInvolution a (-T)))
      (Set.Icc (-a - T a) (a - T a)) :=
    isFreezingEqOn_freezingOfInvolution_iff.mpr hInv
  set G := Function.invFunOn (fun x ↦ x - T x) (Set.Icc (-a) a)
  have hφ_eq : zampieriInvolution a (-T) = fun z ↦ z - 2 * G z := by
    ext z
    simp only [zampieriInvolution_def, G, id_sub_eq_id_add_neg]
  have hF_eq : freezingOfInvolution (zampieriInvolution a (-T)) = fun z ↦ -2 * G z := by
    ext z
    rw [freezingOfInvolution_apply, hφ_eq]
    ring
  refine ⟨?_, fun z hz ↦ ?_⟩
  · simpa only [hφ_eq] using hInv.mapsTo
  · have hz_eq := hF.solvesFreezingEqOn z hz
    simp only [hF_eq] at hz_eq
    have harg : z + -2 * G z = z - 2 * G z := by ring
    rw [harg] at hz_eq
    linarith

end GeneratorEquation

section ReflectionInNegT

/-- Reflection identity $\varphi(-T(x) + x) = -T(x) - x$ for $\varphi = \mathrm{zampieriInvolution}
\, a \, (-T)$ and every $x \in [-a, a]$ when $x \mapsto x - T(x)$ is strictly increasing on
$[-a, a]$. -/
theorem zampieriInvolution_neg_sub_add {a : ℝ} {T : ℝ → ℝ}
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    zampieriInvolution a (-T) (-T x + x) = -T x - x := by
  have hMono_neg : StrictMonoOn (fun u ↦ u + (-T) u) (Set.Icc (-a) a) := by
    rwa [← id_sub_eq_id_add_neg]
  have h1 := zampieriInvolution_apply_add hMono_neg hx
  have harg : x + (-T) x = -T x + x := by
    simp only [Pi.neg_apply]
    ring
  rw [← harg, h1]
  simp only [Pi.neg_apply]
  ring

/-- Dual reflection identity $\varphi(-T(x) - x) = -T(x) + x$ for
$\varphi = \mathrm{zampieriInvolution} \, a \, (-T)$ and every $x \in [-a, a]$ when $T$ is even on
$[-a, a]$ and $x \mapsto x - T(x)$ is strictly increasing on $[-a, a]$. -/
theorem zampieriInvolution_neg_sub_sub {a : ℝ} {T : ℝ → ℝ}
    (hEven : ∀ u ∈ Set.Icc (-a) a, T (-u) = T u)
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    zampieriInvolution a (-T) (-T x - x) = -T x + x := by
  have hnx : -x ∈ Set.Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := zampieriInvolution_neg_sub_add hMono hnx
  rw [hEven x hx] at h1
  have harg : -T x + -x = -T x - x := by ring
  have hrhs : -T x - -x = -T x + x := by ring
  rw [← harg, h1, hrhs]

end ReflectionInNegT

section WaveSystem

/-- Superposition of forward and backward unit-speed traveling waves: for any $f \colon \mathbb{R}
\to \mathbb{R}$ differentiable at $x - t$ and $-x - t$, the functions
$\sigma(p) = f(p_1 - p_2) + f(-p_1 - p_2)$ and $\mu(p) = f(p_1 - p_2) - f(-p_1 - p_2)$ are Fréchet
differentiable at $(x, t)$ and satisfy $\partial_t \mu(x, t) = -\partial_x \sigma(x, t)$ and
$\partial_t \sigma(x, t) = -\partial_x \mu(x, t)$. -/
theorem travelingWave_freezing_pde {f : ℝ → ℝ} {x t : ℝ}
    (hf₁ : DifferentiableAt ℝ f (x - t)) (hf₂ : DifferentiableAt ℝ f (-x - t)) :
    let σ : ℝ × ℝ → ℝ := fun p ↦ f (p.1 - p.2) + f (-p.1 - p.2)
    let μ : ℝ × ℝ → ℝ := fun p ↦ f (p.1 - p.2) - f (-p.1 - p.2)
    DifferentiableAt ℝ σ (x, t) ∧
      DifferentiableAt ℝ μ (x, t) ∧
      deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
      deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x := by
  intro σ μ
  have hd_sub : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 - p.2) (x, t) :=
    differentiableAt_fst.sub differentiableAt_snd
  have hd_neg_sub : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -p.1 - p.2) (x, t) :=
    differentiableAt_fst.neg.sub differentiableAt_snd
  have hd₁ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f (p.1 - p.2)) (x, t) :=
    DifferentiableAt.comp (x, t) hf₁ hd_sub
  have hd₂ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f (-p.1 - p.2)) (x, t) :=
    DifferentiableAt.comp (x, t) hf₂ hd_neg_sub
  have h_xs₁ : HasDerivAt (fun s ↦ f (x - s)) (-deriv f (x - t)) t :=
    (hf₁.hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have h_xs₂ : HasDerivAt (fun s ↦ f (-x - s)) (-deriv f (-x - t)) t :=
    (hf₂.hasDerivAt.comp t ((hasDerivAt_const t (-x)).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have h_yt₁ : HasDerivAt (fun y ↦ f (y - t)) (deriv f (x - t)) x :=
    (hf₁.hasDerivAt.comp x ((hasDerivAt_id x).sub (hasDerivAt_const x t))).congr_deriv (by ring)
  have h_yt₂ : HasDerivAt (fun y ↦ f (-y - t)) (-deriv f (-x - t)) x :=
    (hf₂.hasDerivAt.comp x ((hasDerivAt_id x).neg.sub (hasDerivAt_const x t))).congr_deriv (by ring)
  have hμ_s : HasDerivAt (fun s ↦ μ (x, s)) (-deriv f (x - t) - -deriv f (-x - t)) t :=
    h_xs₁.sub h_xs₂
  have hσ_s : HasDerivAt (fun s ↦ σ (x, s)) (-deriv f (x - t) + -deriv f (-x - t)) t :=
    h_xs₁.add h_xs₂
  have hσ_y : HasDerivAt (fun y ↦ σ (y, t)) (deriv f (x - t) + -deriv f (-x - t)) x :=
    h_yt₁.add h_yt₂
  have hμ_y : HasDerivAt (fun y ↦ μ (y, t)) (deriv f (x - t) - -deriv f (-x - t)) x :=
    h_yt₁.sub h_yt₂
  refine ⟨hd₁.add hd₂, hd₁.sub hd₂, ?_, ?_⟩
  · rw [hμ_s.deriv, hσ_y.deriv]
    ring
  · rw [hσ_s.deriv, hμ_y.deriv]
    ring

/-- Any solution $(\sigma, \mu)$ of the first-order freezing system
$\partial_t \mu = -\partial_x \sigma$, $\partial_t \sigma = -\partial_x \mu$ on an open set
$U \subseteq \mathbb{R}^2$ with $\mu \in C^2(U)$ satisfies the one-dimensional unit-speed wave
equation $\partial_t^2 \sigma(x, t) = \partial_x^2 \sigma(x, t)$ for all $(x, t) \in U$. -/
theorem wave_eq_of_freezing_pde {σ μ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hμ : ContDiffOn ℝ 2 μ U)
    (hμ_t : ∀ x t, (x, t) ∈ U → deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x)
    (hσ_t : ∀ x t, (x, t) ∈ U → deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x)
    {x t : ℝ} (hxt : (x, t) ∈ U) :
    deriv (fun s ↦ deriv (fun τ ↦ σ (x, τ)) s) t =
      deriv (fun y ↦ deriv (fun ξ ↦ σ (ξ, t)) y) x := by
  have hμ_at : ContDiffAt ℝ 2 μ (x, t) := hμ.contDiffAt (hU.mem_nhds hxt)
  have hsymm : fderiv ℝ (fderiv ℝ μ) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ μ) (x, t) (1, 0) (0, 1) :=
    hμ_at.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  have hdf_μ : DifferentiableAt ℝ (fderiv ℝ μ) (x, t) :=
    (hμ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_ev_t : (fun s ↦ deriv (fun τ ↦ σ (x, τ)) s) =ᶠ[nhds t]
      fun s ↦ -fderiv ℝ μ (x, s) (1, 0) := by
    have ht_nhds : {s : ℝ | (x, s) ∈ U} ∈ nhds t :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hxt)
    filter_upwards [ht_nhds] with s hs
    rw [hσ_t x s hs]
    have hμ_diff_s : DifferentiableAt ℝ μ (x, s) :=
      (hμ.contDiffAt (hU.mem_nhds hs)).differentiableAt two_ne_zero
    have hemb : HasFDerivAt (fun y : ℝ ↦ (y, s))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hd_y : HasDerivAt (fun y ↦ μ (y, s)) (fderiv ℝ μ (x, s) (1, 0)) x :=
      (hμ_diff_s.hasFDerivAt.comp x hemb).hasDerivAt
    rw [hd_y.deriv]
  have h_ev_x : (fun y ↦ deriv (fun ξ ↦ σ (ξ, t)) y) =ᶠ[nhds x]
      fun y ↦ -fderiv ℝ μ (y, t) (0, 1) := by
    have hx_nhds : {y : ℝ | (y, t) ∈ U} ∈ nhds x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hxt)
    filter_upwards [hx_nhds] with y hy
    have h1 := hμ_t y t hy
    have heq : deriv (fun ξ ↦ σ (ξ, t)) y = -deriv (fun s ↦ μ (y, s)) t := by linarith
    rw [heq]
    have hμ_diff_y : DifferentiableAt ℝ μ (y, t) :=
      (hμ.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
    have hemb : HasFDerivAt (fun s : ℝ ↦ (y, s))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
      (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
    have hd_s : HasDerivAt (fun s ↦ μ (y, s)) (fderiv ℝ μ (y, t) (0, 1)) t :=
      (hμ_diff_y.hasFDerivAt.comp t hemb).hasDerivAt
    rw [hd_s.deriv]
  have hd_lhs : HasDerivAt (fun s ↦ -fderiv ℝ μ (x, s) (1, 0))
      (-(fderiv ℝ (fderiv ℝ μ) (x, t) (0, 1) (1, 0))) t := by
    have hcomp : HasFDerivAt (fun s : ℝ ↦ fderiv ℝ μ (x, s))
        ((fderiv ℝ (fderiv ℝ μ) (x, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
      hdf_μ.hasFDerivAt.comp t ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))
    have heval : HasFDerivAt (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0))
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ μ (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt
    exact ((heval.comp t hcomp).hasDerivAt).neg
  have hd_rhs : HasDerivAt (fun y ↦ -fderiv ℝ μ (y, t) (0, 1))
      (-(fderiv ℝ (fderiv ℝ μ) (x, t) (1, 0) (0, 1))) x := by
    have hcomp : HasFDerivAt (fun y : ℝ ↦ fderiv ℝ μ (y, t))
        ((fderiv ℝ (fderiv ℝ μ) (x, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x :=
      hdf_μ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    have heval : HasFDerivAt (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1))
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ μ (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt
    exact ((heval.comp x hcomp).hasDerivAt).neg
  rw [h_ev_t.deriv_eq, h_ev_x.deriv_eq, hd_lhs.deriv, hd_rhs.deriv, hsymm]

/-- Symmetric $C^2$ wave-equation corollary: if $\sigma, \mu \in C^2(U)$ solve
$\partial_t \mu = -\partial_x \sigma$ and $\partial_t \sigma = -\partial_x \mu$ on an open set
$U \subseteq \mathbb{R}^2$, then both $\sigma$ and $\mu$ satisfy the unit-speed one-dimensional
wave equation on $U$. -/
theorem wave_eq_sigma_and_mu_of_freezing_pde {σ μ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hσ : ContDiffOn ℝ 2 σ U) (hμ : ContDiffOn ℝ 2 μ U)
    (hμ_t : ∀ x t, (x, t) ∈ U → deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x)
    (hσ_t : ∀ x t, (x, t) ∈ U → deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x)
    {x t : ℝ} (hxt : (x, t) ∈ U) :
    deriv (fun s ↦ deriv (fun τ ↦ σ (x, τ)) s) t =
        deriv (fun y ↦ deriv (fun ξ ↦ σ (ξ, t)) y) x ∧
      deriv (fun s ↦ deriv (fun τ ↦ μ (x, τ)) s) t =
        deriv (fun y ↦ deriv (fun ξ ↦ μ (ξ, t)) y) x :=
  ⟨wave_eq_of_freezing_pde hU hμ hμ_t hσ_t hxt,
    wave_eq_of_freezing_pde hU hσ hσ_t hμ_t hxt⟩

/-- Superluminal freezing-front speed: if $|\mathrm{deriv} \, T \, x| < 1$ and
$\mathrm{deriv} \, T \, x \neq 0$, and an inverse freezing-front position $X$ satisfies
`HasDerivAt X (deriv T x)⁻¹ (T x)`, then $1 < |\mathrm{deriv} \, X \, (T(x))|$. -/
theorem one_lt_abs_deriv_of_hasDerivAt_inv {T X : ℝ → ℝ} {x : ℝ}
    (hT_lt : |deriv T x| < 1) (hT_ne : deriv T x ≠ 0)
    (hX : HasDerivAt X (deriv T x)⁻¹ (T x)) :
    1 < |deriv X (T x)| := by
  rw [hX.deriv, abs_inv]
  exact (one_lt_inv₀ (abs_pos.mpr hT_ne)).mpr hT_lt

private theorem continuousOn_invFunOn_of_isCompact_image {g : ℝ → ℝ} {S K : Set ℝ}
    (hS : IsCompact S) (hg : ContinuousOn g S) (hinj : Set.InjOn g S) (hK : g '' S = K) :
    ContinuousOn (Function.invFunOn g S) K := by
  refine continuousOn_iff_isClosed.mpr fun F hF ↦ ?_
  refine ⟨g '' (S ∩ F),
    ((hS.inter_right hF).image_of_continuousOn (hg.mono Set.inter_subset_left)).isClosed, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨hzF, hzK⟩ ↦ ⟨?_, hzK⟩, fun ⟨⟨y, ⟨hyS, hyF⟩, hyz⟩, hzK⟩ ↦ ⟨?_, hzK⟩⟩
  · have hz_ex : ∃ y ∈ S, g y = z := (Set.mem_image g S z).mp (hK ▸ hzK)
    obtain ⟨hyS, hy_eq⟩ := Function.invFunOn_pos hz_ex
    exact ⟨Function.invFunOn g S z, ⟨hyS, hzF⟩, hy_eq⟩
  · subst hyz
    rwa [hinj.leftInvOn_invFunOn hyS]

/-- Inverse freezing-front derivative and superluminal speed on $(0, a)$: if $T$ is continuous and
strictly decreasing on $[0, a]$ with $0 < a$, and differentiable at $x \in (0, a)$ with
$|\mathrm{deriv} \, T \, x| < 1$ and $\mathrm{deriv} \, T \, x \neq 0$, then
$X = \mathrm{invFunOn}(T, [0, a])$ has derivative $(\mathrm{deriv} \, T \, x)^{-1}$ at $T(x)$ and
satisfies $1 < |\mathrm{deriv} \, X \, (T(x))|$. -/
theorem hasDerivAt_invFunOn_and_one_lt_abs_deriv {a : ℝ} {T : ℝ → ℝ} (ha : 0 < a)
    (hT_cont : ContinuousOn T (Set.Icc 0 a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 a)
    (hT_diff : DifferentiableAt ℝ T x)
    (hT_lt : |deriv T x| < 1) (hT_ne : deriv T x ≠ 0) :
    let X := Function.invFunOn T (Set.Icc 0 a)
    HasDerivAt X (deriv T x)⁻¹ (T x) ∧ 1 < |deriv X (T x)| := by
  intro X
  have himg_cc : T '' Set.Icc 0 a = Set.Icc (T a) (T 0) :=
    hT_cont.image_Icc_of_antitoneOn ha.le hT_anti.antitoneOn
  have himg_oo : T '' Set.Ioo 0 a = Set.Ioo (T a) (T 0) :=
    hT_cont.image_Ioo_of_strictAntiOn ha.le hT_anti
  have hTx_oo : T x ∈ Set.Ioo (T a) (T 0) := by
    rw [← himg_oo]
    exact ⟨x, hx, rfl⟩
  have hX_cont_on : ContinuousOn X (Set.Icc (T a) (T 0)) :=
    continuousOn_invFunOn_of_isCompact_image isCompact_Icc hT_cont hT_anti.injOn himg_cc
  have hX_eq_x : X (T x) = x :=
    hT_anti.injOn.leftInvOn_invFunOn (Set.Ioo_subset_Icc_self hx)
  have hX_cont_at : ContinuousAt X (T x) :=
    (hX_cont_on (T x) (Set.Ioo_subset_Icc_self hTx_oo)).continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hTx_oo) Set.Ioo_subset_Icc_self)
  have h_ev : ∀ᶠ t in nhds (T x), T (X t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hTx_oo] with t ht
    have ht_ex : ∃ y ∈ Set.Icc 0 a, T y = t := by
      rw [← Set.mem_image, himg_cc]
      exact Set.Ioo_subset_Icc_self ht
    exact Function.invFunOn_eq ht_ex
  have hT_deriv_at : HasDerivAt T (deriv T x) (X (T x)) := by
    rw [hX_eq_x]
    exact hT_diff.hasDerivAt
  have hX_deriv : HasDerivAt X (deriv T x)⁻¹ (T x) :=
    hT_deriv_at.of_local_left_inverse hX_cont_at hT_ne h_ev
  exact ⟨hX_deriv, one_lt_abs_deriv_of_hasDerivAt_inv hT_lt hT_ne hX_deriv⟩

end WaveSystem

section ErratumCounterexample

/-- Without the nonnegativity condition $0 \le T(a)$, all remaining hypotheses on $(a, h, T)$ for
the freezing PDE boundary-value problem are jointly satisfied by $a = 1$, $h(x) = x$, and
$T(x) = -1 - \tfrac{1}{4} x^2$, yet no function $\sigma \colon \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ satisfies $\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = T(x)$ for all $x \in [-a, a]$. -/
theorem not_exists_freezing_pde_solution_without_nonneg :
    ∃ (a : ℝ) (h T : ℝ → ℝ),
      0 < a ∧
      StrictMonoOn h (Set.Icc (-a) a) ∧
      DifferentiableOn ℝ h (Set.Icc (-a) a) ∧
      (∀ x ∈ Set.Icc (-a) a, h (-x) = -h x) ∧
      (∀ x ∈ Set.Icc (-a) a, T (-x) = T x) ∧
      DifferentiableOn ℝ T (Set.Icc (-a) a) ∧
      StrictAntiOn T (Set.Icc 0 a) ∧
      (∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1) ∧
      ¬ ∃ σ : ℝ × ℝ → ℝ,
        ∀ x ∈ Set.Icc (-a) a, sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x := by
  let T : ℝ → ℝ := fun x ↦ -1 - (1 / 4 : ℝ) * x ^ 2
  refine ⟨1, id, T, zero_lt_one, strictMono_id.strictMonoOn _, differentiableOn_id,
    fun _ _ ↦ rfl, fun x _ ↦ by simp [T], by fun_prop, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [T]
    nlinarith [hx.1, hy.1]
  · intro x hx
    have hd : HasDerivAt T (-(1 / 2 : ℝ) * x) x :=
      ((hasDerivAt_const x (-1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
    rw [hd.deriv, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · rintro ⟨σ, hσ⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 : ℝ)) 1 := ⟨by norm_num, by norm_num⟩
    have h0_eq := hσ 0 h0_mem
    have hsInf_nonneg : 0 ≤ sInf {t : ℝ | 0 ≤ t ∧ σ (0, t) = 0} :=
      Real.sInf_nonneg fun _ ht ↦ ht.1
    have hT0 : T 0 = -1 := by norm_num [T]
    linarith

end ErratumCounterexample

section FreezingPDEConstruction

/-- Canonical $C^1$-glued wave profile $f \colon \mathbb{R} \to \mathbb{R}$ associated with spatial
half-width $a$, terminal velocity $h$, and freezing-time profile $T$: equal to
$\tfrac{1}{2} h(g^{-1}(z))$ for $z \le a - T(a)$ (where $g(u) = u - T(u)$ on $[-a, a]$) and
extended for $z > a - T(a)$ by a strictly increasing quadratic matching the left value and left
derivative at $a - T(a)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def freezingWaveProfile (a : ℝ) (h T : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ a - T a then
    (1 / 2 : ℝ) * h (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a) z)
  else
    (1 / 2 : ℝ) * h a +
      (derivWithin h (Set.Icc (-a) a) a /
        (2 * (1 - derivWithin T (Set.Icc (-a) a) a))) * (z - (a - T a)) +
      (z - (a - T a)) ^ 2

/-- Definitional unfolding of `freezingWaveProfile`. -/
theorem freezingWaveProfile_def (a : ℝ) (h T : ℝ → ℝ) (z : ℝ) :
    freezingWaveProfile a h T z =
      if z ≤ a - T a then
        (1 / 2 : ℝ) * h (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a) z)
      else
        (1 / 2 : ℝ) * h a +
          (derivWithin h (Set.Icc (-a) a) a /
            (2 * (1 - derivWithin T (Set.Icc (-a) a) a))) * (z - (a - T a)) +
          (z - (a - T a)) ^ 2 :=
  rfl

/-- Evaluation of `freezingWaveProfile` on $(-\infty, a - T(a)]$. -/
theorem freezingWaveProfile_of_le {a : ℝ} {h T : ℝ → ℝ} {z : ℝ} (hz : z ≤ a - T a) :
    freezingWaveProfile a h T z =
      (1 / 2 : ℝ) * h (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a) z) :=
  ite_eq_left hz

/-- Evaluation of `freezingWaveProfile` on $(a - T(a), \infty)$. -/
theorem freezingWaveProfile_of_gt {a : ℝ} {h T : ℝ → ℝ} {z : ℝ} (hz : a - T a < z) :
    freezingWaveProfile a h T z =
      (1 / 2 : ℝ) * h a +
        (derivWithin h (Set.Icc (-a) a) a /
          (2 * (1 - derivWithin T (Set.Icc (-a) a) a))) * (z - (a - T a)) +
        (z - (a - T a)) ^ 2 :=
  ite_eq_right (not_le_of_gt hz)

/-- Canonical space-time standard deviation $\sigma \colon \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ defined by $f(x - t) + f(-x - t)$ prior to freezing ($t < T(x)$) and $0$ for
$t \ge T(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def freezingStdDev (a : ℝ) (h T : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < T p.1 then
    freezingWaveProfile a h T (p.1 - p.2) + freezingWaveProfile a h T (-p.1 - p.2)
  else
    0

/-- Definitional unfolding of `freezingStdDev`. -/
theorem freezingStdDev_def (a : ℝ) (h T : ℝ → ℝ) (p : ℝ × ℝ) :
    freezingStdDev a h T p =
      if p.2 < T p.1 then
        freezingWaveProfile a h T (p.1 - p.2) + freezingWaveProfile a h T (-p.1 - p.2)
      else
        0 :=
  rfl

/-- Evaluation of `freezingStdDev` in the unfrozen region $t < T(x)$. -/
theorem freezingStdDev_of_lt {a : ℝ} {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 < T p.1) :
    freezingStdDev a h T p =
      freezingWaveProfile a h T (p.1 - p.2) + freezingWaveProfile a h T (-p.1 - p.2) :=
  ite_eq_left hp

/-- Evaluation of `freezingStdDev` in the frozen region $T(x) \le t$. -/
theorem freezingStdDev_of_ge {a : ℝ} {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : T p.1 ≤ p.2) :
    freezingStdDev a h T p = 0 :=
  ite_eq_right (not_lt_of_ge hp)

/-- Canonical space-time mean velocity $\mu \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
defined by $f(x - t) - f(-x - t)$ prior to freezing ($t < T(x)$) and $h(x)$ for $t \ge T(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def freezingMeanVel (a : ℝ) (h T : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < T p.1 then
    freezingWaveProfile a h T (p.1 - p.2) - freezingWaveProfile a h T (-p.1 - p.2)
  else
    h p.1

/-- Definitional unfolding of `freezingMeanVel`. -/
theorem freezingMeanVel_def (a : ℝ) (h T : ℝ → ℝ) (p : ℝ × ℝ) :
    freezingMeanVel a h T p =
      if p.2 < T p.1 then
        freezingWaveProfile a h T (p.1 - p.2) - freezingWaveProfile a h T (-p.1 - p.2)
      else
        h p.1 :=
  rfl

/-- Evaluation of `freezingMeanVel` in the unfrozen region $t < T(x)$. -/
theorem freezingMeanVel_of_lt {a : ℝ} {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 < T p.1) :
    freezingMeanVel a h T p =
      freezingWaveProfile a h T (p.1 - p.2) - freezingWaveProfile a h T (-p.1 - p.2) :=
  ite_eq_left hp

/-- Evaluation of `freezingMeanVel` in the frozen region $T(x) \le t$. -/
theorem freezingMeanVel_of_ge {a : ℝ} {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : T p.1 ≤ p.2) :
    freezingMeanVel a h T p = h p.1 :=
  ite_eq_right (not_lt_of_ge hp)

private theorem strictMonoOn_id_sub_of_hyp {a : ℝ} {T : ℝ → ℝ}
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1) :
    StrictMonoOn (fun u ↦ u - T u) (Set.Icc (-a) a) := by
  have hCont : ContinuousOn (-T) (Set.Icc (-a) a) := hT_diff.continuousOn.neg
  have hDiff : DifferentiableOn ℝ (-T) (Set.Ioo (-a) a) :=
    (hT_diff.mono Set.Ioo_subset_Icc_self).neg
  have hDeriv : ∀ u ∈ Set.Ioo (-a) a, |deriv (-T) u| < 1 := by
    intro u hu
    rw [deriv.neg, abs_neg]
    exact hT_deriv u hu
  rw [id_sub_eq_id_add_neg]
  exact strictMonoOn_id_add_of_abs_deriv_lt_one hCont hDiff hDeriv

private theorem apply_end_le_of_even_strictAntiOn {a : ℝ} {T : ℝ → ℝ} (ha : 0 < a)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    T a ≤ T x := by
  have habs_mem : |x| ∈ Set.Icc 0 a := ⟨abs_nonneg x, abs_le.mpr hx⟩
  have hTabs : T |x| = T x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg hx0, hT_even x hx]
  rw [← hTabs]
  rcases eq_or_lt_of_le habs_mem.2 with heq | hlt
  · rw [heq]
  · exact (hT_anti habs_mem ⟨ha.le, le_rfl⟩ hlt).le

private theorem derivWithin_nonneg_of_strictMonoOn_end {a : ℝ} {h : ℝ → ℝ} (ha : 0 < a)
    (hh_mono : StrictMonoOn h (Set.Icc (-a) a))
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a)) :
    0 ≤ derivWithin h (Set.Icc (-a) a) a := by
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hu_diff : UniqueDiffWithinAt ℝ (Set.Icc (-a) a) a :=
    uniqueDiffOn_Icc (by linarith) a ha_mem
  have hd : HasDerivWithinAt h (derivWithin h (Set.Icc (-a) a) a) (Set.Icc (-a) a) a :=
    (hh_diff a ha_mem).hasDerivWithinAt
  have hsub : Set.Ioo 0 a ⊆ Set.Icc (-a) a \ {a} :=
    fun u hu ↦ ⟨⟨by linarith [hu.1], hu.2.le⟩, ne_of_lt hu.2⟩
  have htend : Filter.Tendsto (slope h a) (nhdsWithin a (Set.Ioo 0 a))
      (nhds (derivWithin h (Set.Icc (-a) a) a)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono a hsub)
  have hne : (nhdsWithin a (Set.Ioo 0 a)).NeBot := right_nhdsWithin_Ioo_neBot ha
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [slope_def_field]
  have hu_mem : u ∈ Set.Icc (-a) a := ⟨by linarith [hu.1], hu.2.le⟩
  have hlt : h u < h a := hh_mono hu_mem ha_mem hu.2
  exact div_nonneg_of_nonpos (by linarith) (by linarith [hu.2])

private theorem derivWithin_nonpos_of_strictAntiOn_end {a : ℝ} {T : ℝ → ℝ} (ha : 0 < a)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a)) :
    derivWithin T (Set.Icc (-a) a) a ≤ 0 := by
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hd : HasDerivWithinAt T (derivWithin T (Set.Icc (-a) a) a) (Set.Icc (-a) a) a :=
    (hT_diff a ha_mem).hasDerivWithinAt
  have hsub : Set.Ioo 0 a ⊆ Set.Icc (-a) a \ {a} :=
    fun u hu ↦ ⟨⟨by linarith [hu.1], hu.2.le⟩, ne_of_lt hu.2⟩
  have htend : Filter.Tendsto (slope T a) (nhdsWithin a (Set.Ioo 0 a))
      (nhds (derivWithin T (Set.Icc (-a) a) a)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono a hsub)
  have hne : (nhdsWithin a (Set.Ioo 0 a)).NeBot := right_nhdsWithin_Ioo_neBot ha
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [slope_def_field]
  have hgt : T a < T u := hT_anti ⟨hu.1.le, hu.2.le⟩ ⟨ha.le, le_rfl⟩ hu.2
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hu.2])

private theorem continuousOn_invFunOn_id_sub {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_cont : ContinuousOn T (Set.Icc (-a) a))
    (hg_mono : StrictMonoOn (fun u ↦ u - T u) (Set.Icc (-a) a)) :
    ContinuousOn (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a))
      (Set.Icc (-a - T a) (a - T a)) :=
  continuousOn_invFunOn_of_isCompact_image isCompact_Icc (continuousOn_id.sub hT_cont)
    hg_mono.injOn (image_id_sub_eq_Icc ha hT_even hT_cont hg_mono)

private theorem strictMonoOn_invFunOn_id_sub {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_cont : ContinuousOn T (Set.Icc (-a) a))
    (hg_mono : StrictMonoOn (fun u ↦ u - T u) (Set.Icc (-a) a)) :
    StrictMonoOn (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a))
      (Set.Icc (-a - T a) (a - T a)) := by
  intro z₁ hz₁ z₂ hz₂ hz
  have hu₁ := invFunOn_id_sub_mem_Icc ha hT_even hT_cont hg_mono hz₁
  have hu₂ := invFunOn_id_sub_mem_Icc ha hT_even hT_cont hg_mono hz₂
  have heq₁ := invFunOn_id_sub_sub_apply ha hT_even hT_cont hg_mono hz₁
  have heq₂ := invFunOn_id_sub_sub_apply ha hT_even hT_cont hg_mono hz₂
  by_contra hnot
  have hle : (fun u ↦ u - T u)
      (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a) z₂) ≤
      (fun u ↦ u - T u)
      (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a) z₁) :=
    hg_mono.monotoneOn hu₂ hu₁ (le_of_not_gt hnot)
  dsimp only at heq₁ heq₂ hle
  linarith

private theorem hasDerivWithinAt_invFunOn_id_sub_right_end {a : ℝ} {T : ℝ → ℝ} (ha : 0 < a)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1) :
    HasDerivWithinAt (Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a))
      (1 - derivWithin T (Set.Icc (-a) a) a)⁻¹
      (Set.Icc (-a - T a) (a - T a)) (a - T a) := by
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  have hT_cont := hT_diff.continuousOn
  set G := Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a)
  set cNeg := -a - T a
  set cPos := a - T a
  set γ := 1 - derivWithin T (Set.Icc (-a) a) a
  have hγ_pos : 0 < γ := by
    have hd_nonpos := derivWithin_nonpos_of_strictAntiOn_end ha hT_diff hT_anti
    linarith
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hcPos_mem : cPos ∈ Set.Icc cNeg cPos := ⟨by linarith, le_rfl⟩
  have hGa : G cPos = a := invFunOn_id_sub_apply hg_mono ha_mem
  have hg_deriv_a : HasDerivWithinAt (fun u ↦ u - T u) γ (Set.Icc (-a) a) a :=
    (hasDerivWithinAt_id a (Set.Icc (-a) a)).sub (hT_diff a ha_mem).hasDerivWithinAt
  have hG_cont : ContinuousOn G (Set.Icc cNeg cPos) :=
    continuousOn_invFunOn_id_sub ha.le hT_even hT_cont hg_mono
  have hG_tend_nhds : Filter.Tendsto G
      (nhdsWithin cPos (Set.Icc cNeg cPos \ {cPos})) (nhds a) := by
    rw [← hGa]
    exact (hG_cont cPos hcPos_mem).tendsto.mono_left
      (nhdsWithin_mono cPos Set.sdiff_subset)
  have hG_tend : Filter.Tendsto G
      (nhdsWithin cPos (Set.Icc cNeg cPos \ {cPos}))
      (nhdsWithin a (Set.Icc (-a) a \ {a})) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within G hG_tend_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with w ⟨hw_mem, hw_ne⟩
    refine ⟨invFunOn_id_sub_mem_Icc ha.le hT_even hT_cont hg_mono hw_mem, ?_⟩
    intro hGw_eq
    have hw_eq : G w - T (G w) = w :=
      invFunOn_id_sub_sub_apply ha.le hT_even hT_cont hg_mono hw_mem
    rw [hGw_eq] at hw_eq
    exact hw_ne hw_eq.symm
  have hslope_g : Filter.Tendsto (fun w ↦ slope (fun u ↦ u - T u) a (G w))
      (nhdsWithin cPos (Set.Icc cNeg cPos \ {cPos})) (nhds γ) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv_a).comp hG_tend
  have hslope_inv : Filter.Tendsto (fun w ↦ (slope (fun u ↦ u - T u) a (G w))⁻¹)
      (nhdsWithin cPos (Set.Icc cNeg cPos \ {cPos})) (nhds γ⁻¹) :=
    hslope_g.inv₀ hγ_pos.ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hslope_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w ⟨hw_mem, _⟩
  have hw_eq : G w - T (G w) = w :=
    invFunOn_id_sub_sub_apply ha.le hT_even hT_cont hg_mono hw_mem
  rw [slope_def_field, slope_def_field, hw_eq, hGa, inv_div]

private theorem continuousOn_freezingWaveProfile {a : ℝ} {h T : ℝ → ℝ} (ha : 0 < a)
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a))
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1) :
    ContinuousOn (freezingWaveProfile a h T) (Set.Ici (-a - T a)) := by
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  set cNeg := -a - T a
  set cPos := a - T a
  set G := Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a)
  set β := derivWithin h (Set.Icc (-a) a) a /
    (2 * (1 - derivWithin T (Set.Icc (-a) a) a))
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hGa : G cPos = a := invFunOn_id_sub_apply hg_mono ha_mem
  have hG_cont : ContinuousOn G (Set.Icc cNeg cPos) :=
    continuousOn_invFunOn_id_sub ha.le hT_even hT_diff.continuousOn hg_mono
  have hG_maps : Set.MapsTo G (Set.Icc cNeg cPos) (Set.Icc (-a) a) :=
    fun z hz ↦ invFunOn_id_sub_mem_Icc ha.le hT_even hT_diff.continuousOn hg_mono hz
  have hf_left : ContinuousOn (freezingWaveProfile a h T) (Set.Icc cNeg cPos) := by
    refine ((continuousOn_const (c := (1 / 2 : ℝ))).mul
      (hh_diff.continuousOn.comp hG_cont hG_maps)).congr ?_
    intro z hz
    exact freezingWaveProfile_of_le hz.2
  let q : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * h a + β * (z - cPos) + (z - cPos) ^ 2
  have hq_cont : ContinuousOn q (Set.Ici cPos) := by fun_prop
  have hf_cPos : freezingWaveProfile a h T cPos = (1 / 2 : ℝ) * h a := by
    rw [freezingWaveProfile_of_le (le_rfl : cPos ≤ a - T a)]
    exact congrArg ((1 / 2 : ℝ) * h ·) hGa
  have hf_right : ContinuousOn (freezingWaveProfile a h T) (Set.Ici cPos) := by
    refine hq_cont.congr fun z hz ↦ ?_
    rcases eq_or_lt_of_le hz with rfl | hgt
    · rw [hf_cPos]
      simp [q]
    · exact freezingWaveProfile_of_gt hgt
  have hunion : Set.Icc cNeg cPos ∪ Set.Ici cPos = Set.Ici cNeg := by
    ext z
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h ↦ h.elim And.left fun h2 ↦ by linarith,
      fun h ↦ (le_or_gt z cPos).imp (fun hle ↦ ⟨h, hle⟩) le_of_lt⟩
  rw [← hunion]
  exact continuousOn_union_of_ordConnected_inter_nonempty
    Set.ordConnected_Icc Set.ordConnected_Ici
    ⟨cPos, ⟨by linarith, le_rfl⟩, le_rfl⟩ hf_left hf_right

private theorem strictMonoOn_freezingWaveProfile {a : ℝ} {h T : ℝ → ℝ} (ha : 0 < a)
    (hh_mono : StrictMonoOn h (Set.Icc (-a) a))
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a))
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1) :
    StrictMonoOn (freezingWaveProfile a h T) (Set.Ici (-a - T a)) := by
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  set cNeg := -a - T a
  set cPos := a - T a
  set G := Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a)
  set α := derivWithin h (Set.Icc (-a) a) a
  set γ := 1 - derivWithin T (Set.Icc (-a) a) a
  set β := α / (2 * γ)
  have hα_nonneg : 0 ≤ α := derivWithin_nonneg_of_strictMonoOn_end ha hh_mono hh_diff
  have hγ_pos : 0 < γ := by
    have hd_nonpos := derivWithin_nonpos_of_strictAntiOn_end ha hT_diff hT_anti
    linarith
  have hβ_nonneg : 0 ≤ β := div_nonneg hα_nonneg (by linarith)
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hGa : G cPos = a := invFunOn_id_sub_apply hg_mono ha_mem
  have hG_mono : StrictMonoOn G (Set.Icc cNeg cPos) :=
    strictMonoOn_invFunOn_id_sub ha.le hT_even hT_diff.continuousOn hg_mono
  have hf_left_mono : StrictMonoOn (freezingWaveProfile a h T) (Set.Icc cNeg cPos) := by
    intro z₁ hz₁ z₂ hz₂ hlt
    rw [freezingWaveProfile_of_le hz₁.2, freezingWaveProfile_of_le hz₂.2]
    have hu₁ := invFunOn_id_sub_mem_Icc ha.le hT_even hT_diff.continuousOn hg_mono hz₁
    have hu₂ := invFunOn_id_sub_mem_Icc ha.le hT_even hT_diff.continuousOn hg_mono hz₂
    have hGu_lt : G z₁ < G z₂ := hG_mono hz₁ hz₂ hlt
    have hhu_lt : h (G z₁) < h (G z₂) := hh_mono hu₁ hu₂ hGu_lt
    linarith
  have hf_cPos : freezingWaveProfile a h T cPos = (1 / 2 : ℝ) * h a := by
    rw [freezingWaveProfile_of_le (le_rfl : cPos ≤ a - T a)]
    exact congrArg ((1 / 2 : ℝ) * h ·) hGa
  have hf_right_mono : StrictMonoOn (freezingWaveProfile a h T) (Set.Ici cPos) := by
    intro z₁ hz₁ z₂ hz₂ hlt
    have hz₂_gt : cPos < z₂ := lt_of_le_of_lt hz₁ hlt
    rw [freezingWaveProfile_of_gt hz₂_gt]
    rcases eq_or_lt_of_le hz₁ with rfl | hz₁_gt
    · rw [hf_cPos]
      have hd_pos : 0 < z₂ - cPos := sub_pos.mpr hz₂_gt
      have hmul : 0 ≤ β * (z₂ - cPos) := mul_nonneg hβ_nonneg hd_pos.le
      nlinarith
    · rw [freezingWaveProfile_of_gt hz₁_gt]
      have hd₁ : 0 < z₁ - cPos := sub_pos.mpr hz₁_gt
      have hd₁₂ : z₁ - cPos < z₂ - cPos := sub_lt_sub_right hlt cPos
      have hmul : β * (z₁ - cPos) ≤ β * (z₂ - cPos) :=
        mul_le_mul_of_nonneg_left hd₁₂.le hβ_nonneg
      nlinarith
  intro z₁ hz₁ z₂ hz₂ hlt
  rcases le_or_gt z₂ cPos with hz₂_le | hz₂_gt
  · exact hf_left_mono ⟨hz₁, hlt.le.trans hz₂_le⟩ ⟨hz₂, hz₂_le⟩ hlt
  · rcases le_or_gt z₁ cPos with hz₁_le | hz₁_gt
    · have hle₁ : freezingWaveProfile a h T z₁ ≤ freezingWaveProfile a h T cPos :=
        hf_left_mono.monotoneOn ⟨hz₁, hz₁_le⟩ ⟨by linarith, le_rfl⟩ hz₁_le
      have hlt₂ : freezingWaveProfile a h T cPos < freezingWaveProfile a h T z₂ :=
        hf_right_mono le_rfl hz₂_gt.le hz₂_gt
      exact hle₁.trans_lt hlt₂
    · exact hf_right_mono hz₁_gt.le hz₂_gt.le hlt

private theorem differentiableAt_freezingWaveProfile_of_gt {a : ℝ} {h T : ℝ → ℝ} (ha : 0 < a)
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a))
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1)
    {z : ℝ} (hz : -a - T a < z) :
    DifferentiableAt ℝ (freezingWaveProfile a h T) z := by
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  set cNeg := -a - T a
  set cPos := a - T a
  set G := Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a)
  set α := derivWithin h (Set.Icc (-a) a) a
  set γ := 1 - derivWithin T (Set.Icc (-a) a) a
  set β := α / (2 * γ)
  rcases lt_trichotomy z cPos with hlt | rfl | hgt
  · have hz_oo : z ∈ Set.Ioo cNeg cPos := ⟨hz, hlt⟩
    have himg_cc := image_id_sub_eq_Icc ha.le hT_even hT_diff.continuousOn hg_mono
    have himg_oo : (fun u ↦ u - T u) '' Set.Ioo (-a) a = Set.Ioo cNeg cPos := by
      have hg_cont : ContinuousOn (fun u ↦ u - T u) (Set.Icc (-a) a) :=
        continuousOn_id.sub hT_diff.continuousOn
      rw [hg_cont.image_Ioo_of_strictMonoOn (by linarith) hg_mono,
        hT_even a ⟨by linarith, le_rfl⟩]
    obtain ⟨u, hu_oo, rfl⟩ : z ∈ (fun u ↦ u - T u) '' Set.Ioo (-a) a := himg_oo.symm ▸ hz_oo
    have hGu : G (u - T u) = u := invFunOn_id_sub_apply hg_mono (Set.Ioo_subset_Icc_self hu_oo)
    have hG_cont_on : ContinuousOn G (Set.Icc cNeg cPos) :=
      continuousOn_invFunOn_id_sub ha.le hT_even hT_diff.continuousOn hg_mono
    have hG_cont_at : ContinuousAt G (u - T u) :=
      (hG_cont_on (u - T u) (Set.Ioo_subset_Icc_self hz_oo)).continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz_oo) Set.Ioo_subset_Icc_self)
    have h_ev_G : ∀ᶠ w in nhds (u - T u), G w - T (G w) = w := by
      filter_upwards [isOpen_Ioo.mem_nhds hz_oo] with w hw
      exact invFunOn_id_sub_sub_apply ha.le hT_even hT_diff.continuousOn hg_mono
        (Set.Ioo_subset_Icc_self hw)
    have hIcc_nhds : Set.Icc (-a) a ∈ nhds u :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu_oo) Set.Ioo_subset_Icc_self
    have hTu_diff : DifferentiableAt ℝ T u :=
      (hT_diff u (Set.Ioo_subset_Icc_self hu_oo)).differentiableAt hIcc_nhds
    have hg_deriv_u : HasDerivAt (fun v ↦ v - T v) (1 - deriv T u) (G (u - T u)) := by
      rw [hGu]
      exact (hasDerivAt_id u).sub hTu_diff.hasDerivAt
    have hg_ne : 1 - deriv T u ≠ 0 := by
      linarith [(abs_lt.mp (hT_deriv u hu_oo)).2]
    have hG_deriv : HasDerivAt G (1 - deriv T u)⁻¹ (u - T u) :=
      hg_deriv_u.of_local_left_inverse hG_cont_at hg_ne h_ev_G
    have hhu_diff : DifferentiableAt ℝ h (G (u - T u)) := by
      rw [hGu]
      exact (hh_diff u (Set.Ioo_subset_Icc_self hu_oo)).differentiableAt hIcc_nhds
    have hcomp_diff : DifferentiableAt ℝ (fun w ↦ (1 / 2 : ℝ) * h (G w)) (u - T u) :=
      (differentiableAt_const (1 / 2 : ℝ)).mul (hhu_diff.comp (u - T u) hG_deriv.differentiableAt)
    refine hcomp_diff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz_oo] with w hw
    exact freezingWaveProfile_of_le hw.2.le
  · have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
    have hGa : G cPos = a := invFunOn_id_sub_apply hg_mono ha_mem
    have hγ_pos : 0 < γ := by
      have hd_nonpos := derivWithin_nonpos_of_strictAntiOn_end ha hT_diff hT_anti
      linarith
    have hG_left : HasDerivWithinAt G γ⁻¹ (Set.Icc cNeg cPos) cPos :=
      hasDerivWithinAt_invFunOn_id_sub_right_end ha hT_even hT_diff hT_anti hT_deriv
    have hh_a : HasDerivWithinAt h α (Set.Icc (-a) a) a :=
      (hh_diff a ha_mem).hasDerivWithinAt
    have hG_maps : Set.MapsTo G (Set.Icc cNeg cPos) (Set.Icc (-a) a) :=
      fun w hw ↦ invFunOn_id_sub_mem_Icc ha.le hT_even hT_diff.continuousOn hg_mono hw
    have hhG_left : HasDerivWithinAt (fun w ↦ h (G w)) (α * γ⁻¹) (Set.Icc cNeg cPos) cPos := by
      have hh_a' : HasDerivWithinAt h α (Set.Icc (-a) a) (G cPos) := by rwa [hGa]
      exact hh_a'.comp cPos hG_left hG_maps
    have hhalf_cc : HasDerivWithinAt (fun w ↦ (1 / 2 : ℝ) * h (G w)) β
        (Set.Icc cNeg cPos) cPos := by
      refine (hhG_left.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp only [β]
      field_simp [hγ_pos.ne']
    have hcc_nhds : Set.Icc cNeg cPos ∈ nhdsWithin cPos (Set.Iic cPos) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioi cNeg, isOpen_Ioi, hz, fun w ⟨hw₁, hw₂⟩ ↦ ⟨le_of_lt hw₁, hw₂⟩⟩
    have hleft_raw : HasDerivWithinAt (fun w ↦ (1 / 2 : ℝ) * h (G w)) β
        (Set.Iic cPos) cPos :=
      hhalf_cc.mono_of_mem_nhdsWithin hcc_nhds
    have h_left : HasDerivWithinAt (freezingWaveProfile a h T) β (Set.Iic cPos) cPos :=
      hleft_raw.congr (fun w hw ↦ freezingWaveProfile_of_le hw)
        (freezingWaveProfile_of_le le_rfl)
    let q : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * h a + β * (w - cPos) + (w - cPos) ^ 2
    have hq_deriv : HasDerivAt q β cPos := by
      have hd_lin : HasDerivAt (fun w ↦ β * (w - cPos)) β cPos :=
        (((hasDerivAt_id cPos).sub_const cPos).const_mul β).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun w ↦ (w - cPos) ^ 2) 0 cPos :=
        (((hasDerivAt_id cPos).sub_const cPos).pow 2).congr_deriv (by simp only [id_eq]; ring)
      exact (((hasDerivAt_const cPos ((1 / 2 : ℝ) * h a)).add hd_lin).add hd_sq).congr_deriv
        (by ring)
    have hf_cPos : freezingWaveProfile a h T cPos = (1 / 2 : ℝ) * h a := by
      rw [freezingWaveProfile_of_le (le_rfl : cPos ≤ a - T a)]
      exact congrArg ((1 / 2 : ℝ) * h ·) hGa
    have h_right : HasDerivWithinAt (freezingWaveProfile a h T) β (Set.Ici cPos) cPos := by
      refine hq_deriv.hasDerivWithinAt.congr (fun w hw ↦ ?_) ?_
      · rcases eq_or_lt_of_le hw with rfl | hw_gt
        · rw [hf_cPos]
          simp [q]
        · exact freezingWaveProfile_of_gt hw_gt
      · rw [hf_cPos]
        simp [q]
    have h_both := h_left.union h_right
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_both
    exact h_both.differentiableAt
  · let q : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * h a + β * (w - cPos) + (w - cPos) ^ 2
    have hq_diff : DifferentiableAt ℝ q z := by fun_prop
    refine hq_diff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with w hw
    exact freezingWaveProfile_of_gt hw

private theorem freezingWaveProfile_boundary_sum_and_sub {a : ℝ} {h T : ℝ → ℝ}
    (hh_odd : ∀ x ∈ Set.Icc (-a) a, h (-x) = -h x)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    freezingWaveProfile a h T (x - T x) + freezingWaveProfile a h T (-x - T x) = 0 ∧
      freezingWaveProfile a h T (x - T x) - freezingWaveProfile a h T (-x - T x) = h x := by
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith [hx.1, hx.2], le_rfl⟩
  have hnx : -x ∈ Set.Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hz₁_le : x - T x ≤ a - T a := hg_mono.monotoneOn hx ha_mem hx.2
  have hnx_eq : -x - T x = -x - T (-x) := by rw [hT_even x hx]
  have hz₂_le : -x - T x ≤ a - T a := by
    rw [hnx_eq]
    exact hg_mono.monotoneOn hnx ha_mem hnx.2
  have hf₁ : freezingWaveProfile a h T (x - T x) = (1 / 2 : ℝ) * h x := by
    rw [freezingWaveProfile_of_le hz₁_le, invFunOn_id_sub_apply hg_mono hx]
  have hf₂ : freezingWaveProfile a h T (-x - T x) = -(1 / 2 : ℝ) * h x := by
    rw [freezingWaveProfile_of_le hz₂_le, hnx_eq, invFunOn_id_sub_apply hg_mono hnx, hh_odd x hx]
    ring
  rw [hf₁, hf₂]
  exact ⟨by ring, by ring⟩

private theorem sub_and_neg_sub_mem_Ici {a : ℝ} {T : ℝ → ℝ} (ha : 0 < a)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hg_mono : StrictMonoOn (fun u ↦ u - T u) (Set.Icc (-a) a))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) {t : ℝ} (ht : t ≤ T x) :
    x - t ∈ Set.Ici (-a - T a) ∧ -x - t ∈ Set.Ici (-a - T a) := by
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hneg_a_mem : -a ∈ Set.Icc (-a) a := ⟨le_rfl, by linarith⟩
  have hnx : -x ∈ Set.Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcNeg_eq : (-a) - T (-a) = -a - T a := by rw [hT_even a ha_mem]
  have hx_ge : -a - T a ≤ x - T x := by
    rw [← hcNeg_eq]
    exact hg_mono.monotoneOn hneg_a_mem hx hx.1
  have hnx_ge : -a - T a ≤ -x - T x := by
    rw [← hcNeg_eq, ← hT_even x hx]
    exact hg_mono.monotoneOn hneg_a_mem hnx hnx.1
  simp only [Set.mem_Ici]
  exact ⟨by linarith, by linarith⟩

private theorem continuousOn_freezingStdDev_and_freezingMeanVel {a : ℝ} {h T : ℝ → ℝ}
    (ha : 0 < a)
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a))
    (hh_odd : ∀ x ∈ Set.Icc (-a) a, h (-x) = -h x)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1) :
    ContinuousOn (freezingStdDev a h T) (Set.Icc (-a) a ×ˢ Set.univ) ∧
      ContinuousOn (freezingMeanVel a h T) (Set.Icc (-a) a ×ˢ Set.univ) := by
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  have hf_cont := continuousOn_freezingWaveProfile ha hh_diff hT_even hT_diff hT_deriv
  set f := freezingWaveProfile a h T
  let S : Set (ℝ × ℝ) := Set.Icc (-a) a ×ˢ Set.univ
  have hT_sub_cont : Continuous fun q : S ↦ T q.1.1 :=
    hT_diff.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun q ↦ q.2.1
  have ht_sub_cont : Continuous fun q : S ↦ q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hf₁_sub_cont : ContinuousOn (fun q : S ↦ f (q.1.1 - q.1.2))
      {q : S | q.1.2 ≤ T q.1.1} :=
    hf_cont.comp ((continuous_fst.comp continuous_subtype_val).sub ht_sub_cont).continuousOn
      fun q hq ↦ (sub_and_neg_sub_mem_Ici ha hT_even hg_mono q.2.1 hq).1
  have hf₂_sub_cont : ContinuousOn (fun q : S ↦ f (-q.1.1 - q.1.2))
      {q : S | q.1.2 ≤ T q.1.1} :=
    hf_cont.comp ((continuous_fst.comp continuous_subtype_val).neg.sub ht_sub_cont).continuousOn
      fun q hq ↦ (sub_and_neg_sub_mem_Ici ha hT_even hg_mono q.2.1 hq).2
  refine ⟨?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h_if_cont : Continuous fun q : S ↦
        if q.1.2 ≤ T q.1.1 then f (q.1.1 - q.1.2) + f (-q.1.1 - q.1.2) else 0 :=
      continuous_if_le ht_sub_cont hT_sub_cont
        (hf₁_sub_cont.add hf₂_sub_cont) continuousOn_const fun q hq ↦ by
          rw [hq]
          exact (freezingWaveProfile_boundary_sum_and_sub hh_odd hT_even hT_diff hT_deriv
            q.2.1).1
    refine h_if_cont.congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, freezingStdDev_def]
    rcases lt_trichotomy q.1.2 (T q.1.1) with hlt | heq | hgt
    · rw [ite_eq_left hlt.le, ite_eq_left hlt]
    · rw [heq, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
      exact (freezingWaveProfile_boundary_sum_and_sub hh_odd hT_even hT_diff hT_deriv q.2.1).1
    · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_lt_of_gt hgt)]
  · rw [continuousOn_iff_continuous_domRestrict]
    have hh_sub_cont : Continuous fun q : S ↦ h q.1.1 :=
      hh_diff.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun q ↦ q.2.1
    have h_if_cont : Continuous fun q : S ↦
        if q.1.2 ≤ T q.1.1 then f (q.1.1 - q.1.2) - f (-q.1.1 - q.1.2) else h q.1.1 :=
      continuous_if_le ht_sub_cont hT_sub_cont
        (hf₁_sub_cont.sub hf₂_sub_cont) hh_sub_cont.continuousOn fun q hq ↦ by
          rw [hq]
          exact (freezingWaveProfile_boundary_sum_and_sub hh_odd hT_even hT_diff hT_deriv
            q.2.1).2
    refine h_if_cont.congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, freezingMeanVel_def]
    rcases lt_trichotomy q.1.2 (T q.1.1) with hlt | heq | hgt
    · rw [ite_eq_left hlt.le, ite_eq_left hlt]
    · rw [heq, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
      exact (freezingWaveProfile_boundary_sum_and_sub hh_odd hT_even hT_diff hT_deriv q.2.1).2
    · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_lt_of_gt hgt)]

/-- Complete specification of `freezingStdDev` and `freezingMeanVel`: for $a > 0$, odd
strictly increasing differentiable $h \colon [-a, a] \to \mathbb{R}$, and even differentiable
$T \colon [-a, a] \to \mathbb{R}$ strictly decreasing on $[0, a]$ with $|\mathrm{deriv} \, T| < 1$
on $(-a, a)$ and $0 \le T(a)$, the canonical pair $(\sigma, \mu)$ is continuous on
$[-a, a] \times \mathbb{R}$, satisfies $\sigma \ge 0$ with $\sigma(x, t) > 0 \iff t < T(x)$ on
$[-a, a] \times \mathbb{R}$, is jointly Fréchet differentiable and solves the first-order freezing
PDE system on $\{(x, t) \in (-a, a) \times \mathbb{R} \mid \sigma(x, t) > 0\}$, and achieves first
freezing time $T(x)$ and terminal velocity $h(x)$ for every $x \in [-a, a]$. -/
theorem freezingStdDev_and_freezingMeanVel_spec {a : ℝ} {h T : ℝ → ℝ}
    (ha : 0 < a)
    (hh_mono : StrictMonoOn h (Set.Icc (-a) a))
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a))
    (hh_odd : ∀ x ∈ Set.Icc (-a) a, h (-x) = -h x)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1)
    (hT_nonneg : 0 ≤ T a) :
    let σ := freezingStdDev a h T
    let μ := freezingMeanVel a h T
    ContinuousOn σ (Set.Icc (-a) a ×ˢ Set.univ) ∧
      ContinuousOn μ (Set.Icc (-a) a ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc (-a) a, ∀ t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x ∈ Set.Icc (-a) a, ∀ t : ℝ, 0 < σ (x, t) ↔ t < T x) ∧
      (∀ x ∈ Set.Ioo (-a) a, ∀ t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x ∈ Set.Icc (-a) a,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x) ∧
      (∀ x ∈ Set.Icc (-a) a, μ (x, T x) = h x) := by
  intro σ μ
  have hg_mono := strictMonoOn_id_sub_of_hyp hT_diff hT_deriv
  have hf_mono := strictMonoOn_freezingWaveProfile ha hh_mono hh_diff hT_even hT_diff hT_anti
    hT_deriv
  obtain ⟨hσ_cont, hμ_cont⟩ :=
    continuousOn_freezingStdDev_and_freezingMeanVel ha hh_diff hh_odd hT_even hT_diff hT_deriv
  set f := freezingWaveProfile a h T
  set cNeg := -a - T a
  have h_arg_mem : ∀ x ∈ Set.Icc (-a) a, ∀ t : ℝ, t ≤ T x →
      x - t ∈ Set.Ici cNeg ∧ -x - t ∈ Set.Ici cNeg :=
    fun x hx t ht ↦ sub_and_neg_sub_mem_Ici ha hT_even hg_mono hx ht
  have hσ_pos_iff : ∀ x ∈ Set.Icc (-a) a, ∀ t : ℝ, 0 < σ (x, t) ↔ t < T x := by
    intro x hx t
    rcases lt_or_ge t (T x) with hlt | hge
    · refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
      change 0 < freezingStdDev a h T (x, t)
      rw [freezingStdDev_of_lt (p := (x, t)) hlt]
      obtain ⟨hz₁_mem, hz₂_mem⟩ := h_arg_mem x hx (T x) le_rfl
      obtain ⟨hw₁_mem, hw₂_mem⟩ := h_arg_mem x hx t hlt.le
      have hlt₁ : f (x - T x) < f (x - t) :=
        hf_mono hz₁_mem hw₁_mem (by linarith)
      have hlt₂ : f (-x - T x) < f (-x - t) :=
        hf_mono hz₂_mem hw₂_mem (by linarith)
      have hsum0 :=
        (freezingWaveProfile_boundary_sum_and_sub hh_odd hT_even hT_diff hT_deriv hx).1
      linarith
    · change 0 < freezingStdDev a h T (x, t) ↔ t < T x
      rw [freezingStdDev_of_ge (p := (x, t)) hge]
      exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun hlt ↦ (not_lt_of_ge hge hlt).elim⟩
  have hσ_nonneg : ∀ x ∈ Set.Icc (-a) a, ∀ t : ℝ, 0 ≤ σ (x, t) := by
    intro x hx t
    rcases lt_or_ge t (T x) with hlt | hge
    · exact ((hσ_pos_iff x hx t).mpr hlt).le
    · change 0 ≤ freezingStdDev a h T (x, t)
      rw [freezingStdDev_of_ge (p := (x, t)) hge]
  refine ⟨hσ_cont, hμ_cont, hσ_nonneg, hσ_pos_iff, ?_, ?_, ?_⟩
  · intro x hx t hσ_pos
    have hx_cc : x ∈ Set.Icc (-a) a := Set.Ioo_subset_Icc_self hx
    have ht_lt : t < T x := (hσ_pos_iff x hx_cc t).mp hσ_pos
    obtain ⟨hz₁_T, hz₂_T⟩ := h_arg_mem x hx_cc (T x) le_rfl
    have hz₁_gt : cNeg < x - t := lt_of_le_of_lt hz₁_T (by linarith)
    have hz₂_gt : cNeg < -x - t := lt_of_le_of_lt hz₂_T (by linarith)
    have hf₁_diff : DifferentiableAt ℝ f (x - t) :=
      differentiableAt_freezingWaveProfile_of_gt ha hh_diff hT_even hT_diff hT_anti hT_deriv
        hz₁_gt
    have hf₂_diff : DifferentiableAt ℝ f (-x - t) :=
      differentiableAt_freezingWaveProfile_of_gt ha hh_diff hT_even hT_diff hT_anti hT_deriv
        hz₂_gt
    obtain ⟨hd_tw_σ, hd_tw_μ, hpde₁, hpde₂⟩ := travelingWave_freezing_pde hf₁_diff hf₂_diff
    have hT_cont_x : ContinuousAt T x :=
      (hT_diff.continuousOn x hx_cc).continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self)
    have h_nhds_lt : ∀ᶠ p : ℝ × ℝ in nhds (x, t), p.2 < T p.1 :=
      continuousAt_snd.eventually_lt (hT_cont_x.comp continuousAt_fst) ht_lt
    have hσ_ev : σ =ᶠ[nhds (x, t)] fun p ↦ f (p.1 - p.2) + f (-p.1 - p.2) :=
      h_nhds_lt.mono fun p hp ↦ freezingStdDev_of_lt hp
    have hμ_ev : μ =ᶠ[nhds (x, t)] fun p ↦ f (p.1 - p.2) - f (-p.1 - p.2) :=
      h_nhds_lt.mono fun p hp ↦ freezingMeanVel_of_lt hp
    have h_nhds_s : ∀ᶠ s : ℝ in nhds t, s < T x := isOpen_Iio.mem_nhds ht_lt
    have h_nhds_y : ∀ᶠ y : ℝ in nhds x, t < T y :=
      continuousAt_const.eventually_lt hT_cont_x ht_lt
    have hμ_s_ev : (fun s ↦ μ (x, s)) =ᶠ[nhds t] fun s ↦ f (x - s) - f (-x - s) :=
      h_nhds_s.mono fun s hs ↦ freezingMeanVel_of_lt hs
    have hσ_s_ev : (fun s ↦ σ (x, s)) =ᶠ[nhds t] fun s ↦ f (x - s) + f (-x - s) :=
      h_nhds_s.mono fun s hs ↦ freezingStdDev_of_lt hs
    have hσ_y_ev : (fun y ↦ σ (y, t)) =ᶠ[nhds x] fun y ↦ f (y - t) + f (-y - t) :=
      h_nhds_y.mono fun y hy ↦ freezingStdDev_of_lt hy
    have hμ_y_ev : (fun y ↦ μ (y, t)) =ᶠ[nhds x] fun y ↦ f (y - t) - f (-y - t) :=
      h_nhds_y.mono fun y hy ↦ freezingMeanVel_of_lt hy
    refine ⟨hd_tw_σ.congr_of_eventuallyEq hσ_ev, hd_tw_μ.congr_of_eventuallyEq hμ_ev, ?_, ?_⟩
    · rw [hμ_s_ev.deriv_eq, hσ_y_ev.deriv_eq]
      exact hpde₁
    · rw [hσ_s_ev.deriv_eq, hμ_y_ev.deriv_eq]
      exact hpde₂
  · intro x hx
    have hTx_nonneg : 0 ≤ T x :=
      hT_nonneg.trans (apply_end_le_of_even_strictAntiOn ha hT_even hT_anti hx)
    have hTx_mem : T x ∈ {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} :=
      ⟨hTx_nonneg, freezingStdDev_of_ge le_rfl⟩
    have h_least : IsLeast {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} (T x) := by
      refine ⟨hTx_mem, fun t ⟨_, ht0⟩ ↦ ?_⟩
      by_contra hnot
      have hpos : 0 < σ (x, t) := (hσ_pos_iff x hx t).mpr (lt_of_not_ge hnot)
      linarith
    exact ⟨⟨T x, hTx_mem⟩, ⟨0, fun _ ht ↦ ht.1⟩, h_least.csInf_eq⟩
  · intro x _
    exact freezingMeanVel_of_ge le_rfl

/-- Existence of space-time freezing PDE solutions matching prescribed terminal velocity $h$ and
freezing-time profile $T$: if $a > 0$, $h \colon [-a, a] \to \mathbb{R}$ is strictly increasing,
differentiable, and odd, and $T \colon [-a, a] \to \mathbb{R}$ is even, differentiable, strictly
decreasing on $[0, a]$, satisfies $|\mathrm{deriv} \, T(x)| < 1$ on $(-a, a)$, and obeys
$0 \le T(a)$, then there exist continuous functions $\sigma, \mu$ on $[-a, a] \times \mathbb{R}$
with $\sigma \ge 0$ solving $\partial_t \mu = -\partial_x \sigma$ and
$\partial_t \sigma = -\partial_x \mu$ on $\{(x, t) \in (-a, a) \times \mathbb{R} \mid
\sigma(x, t) > 0\}$ such that $\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = T(x)$ and
$\mu(x, T(x)) = h(x)$ for every $x \in [-a, a]$. -/
theorem exists_freezing_pde_solution {a : ℝ} {h T : ℝ → ℝ}
    (ha : 0 < a)
    (hh_mono : StrictMonoOn h (Set.Icc (-a) a))
    (hh_diff : DifferentiableOn ℝ h (Set.Icc (-a) a))
    (hh_odd : ∀ x ∈ Set.Icc (-a) a, h (-x) = -h x)
    (hT_even : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hT_diff : DifferentiableOn ℝ T (Set.Icc (-a) a))
    (hT_anti : StrictAntiOn T (Set.Icc 0 a))
    (hT_deriv : ∀ x ∈ Set.Ioo (-a) a, |deriv T x| < 1)
    (hT_nonneg : 0 ≤ T a) :
    ∃ σ μ : ℝ × ℝ → ℝ,
      ContinuousOn σ (Set.Icc (-a) a ×ˢ Set.univ) ∧
      ContinuousOn μ (Set.Icc (-a) a ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc (-a) a, ∀ t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x ∈ Set.Ioo (-a) a, ∀ t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x ∈ Set.Icc (-a) a,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x) ∧
      (∀ x ∈ Set.Icc (-a) a, μ (x, T x) = h x) := by
  obtain ⟨hσ_cont, hμ_cont, hσ_nonneg, _, hpde, hsInf, hterm⟩ :=
    freezingStdDev_and_freezingMeanVel_spec ha hh_mono hh_diff hh_odd hT_even hT_diff hT_anti
      hT_deriv hT_nonneg
  exact ⟨freezingStdDev a h T, freezingMeanVel a h T,
    hσ_cont, hμ_cont, hσ_nonneg, hpde, hsInf, hterm⟩

/-- Concrete nonlinear progressive-freezing witness: for $a = 1$, $h(x) = x^3 + x$, and
$T(x) = 1 - \tfrac{1}{4} x^2$, all hypotheses of `exists_freezing_pde_solution` hold and yield
a continuous non-degenerate solution $(\sigma, \mu)$ on $[-1, 1] \times \mathbb{R}$. -/
theorem exists_freezing_pde_solution_quadratic_witness :
    let h : ℝ → ℝ := fun x ↦ x ^ 3 + x
    let T : ℝ → ℝ := fun x ↦ 1 - (1 / 4 : ℝ) * x ^ 2
    ∃ σ μ : ℝ × ℝ → ℝ,
      ContinuousOn σ (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
      ContinuousOn μ (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc (-1) 1, ∀ t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x ∈ Set.Ioo (-1) 1, ∀ t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x ∈ Set.Icc (-1) 1,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x) ∧
      (∀ x ∈ Set.Icc (-1) 1, μ (x, T x) = h x) := by
  intro h T
  refine exists_freezing_pde_solution zero_lt_one ?_ (by fun_prop)
    (fun x _ ↦ by simp [h]; ring) (fun x _ ↦ by simp [T]) (by fun_prop) ?_ ?_ (by norm_num [T])
  · intro x _ y _ hxy
    simp only [h]
    have hsq : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
      have h1 : x ^ 2 + x * y + y ^ 2 = (x + y / 2) ^ 2 + (3 / 4 : ℝ) * y ^ 2 := by ring
      rw [h1]
      positivity
    have hdiff : (y ^ 3 + y) - (x ^ 3 + x) = (y - x) * (x ^ 2 + x * y + y ^ 2 + 1) := by ring
    nlinarith
  · intro x hx y hy hxy
    simp only [T]
    nlinarith [hx.1, hy.1]
  · intro x hx
    have hd : HasDerivAt T (-(1 / 2 : ℝ) * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
    rw [hd.deriv, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

end FreezingPDEConstruction

end Papers.arxiv_2205_03141
