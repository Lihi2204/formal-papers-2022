module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099v2, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11099.RadialCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Repulsive Euler–Poisson and Cold-Plasma PDE Systems, Affine Solutions, and Simple Waves

Classical PDE solution predicates (`IsEulerPoissonSolOn`, `IsColdPlasmaEMSolOn`,
`IsColdPlasmaSolOn`, `IsPolarColdPlasmaSolOn`), admissible Cauchy data (`IsInitialData`),
electromagnetic and Euler–Poisson radial reductions, and affine (`IsAffineFieldOn`,
`IsAffineColdPlasmaSolOn`) and simple-wave (`simpleWaveDet`, `IsSimpleWaveProfileOn`,
`IsSimpleWaveSolOn`, `simpleWaveInitDet`, `IsSimpleWaveInitData`) characterizations for Olga S.
Rozanova, *On the behavior of multidimensional radially symmetric solutions of the repulsive
Euler-Poisson equations* (`arXiv:2201.11099v2`).

## Main declarations

- PDE predicates and reductions: `IsEulerPoissonSolOn`, `IsColdPlasmaEMSolOn`,
  `IsColdPlasmaSolOn`, `isColdPlasmaSolOn_of_emSolOn_radialMag`, `IsPolarColdPlasmaSolOn`,
  `IsInitialData`, `isColdPlasmaSolOn_radialField_iff`, `isEulerPoissonSolOn_radialField`,
  `isColdPlasmaEMSolOn_radialField`.
- Affine solutions: `IsAffineFieldOn`, `IsAffineColdPlasmaSolOn`,
  `isAffineFieldOn_radialField_iff`, `isAffineColdPlasmaSolOn_radialField_iff`,
  `isPolarColdPlasmaSolOn_const_rad_iff`.
- Simple waves: `simpleWaveDet`, `IsSimpleWaveProfileOn`, `IsSimpleWaveSolOn`,
  `simpleWaveInitDet`, `IsSimpleWaveInitData`, `simpleWaveDet_eq_of_polarSol`,
  `isSimpleWaveProfileOn_of_const_rad`,
  `isSimpleWaveSolOn_of_isAffineColdPlasmaSolOn_radialField`, `simpleWaveDet_eq_zero_of_comp`,
  `isSimpleWaveProfileOn_of_comp`, `isSimpleWaveSolOn_radialField_of_comp`.
- Intended-carrier witnesses: `isInitialData_zero_neg_sq_and_not_simpleWave`,
  `stationaryEquilibrium_solutions`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 1 (Eqs. (1)–(7),
Definitions 1–2, lines 112–231), Section 2 polar Cauchy problem (Eqs. (8)–(9), lines 287–300),
and Section 5 simple-wave determinant (line 760).

## Formalization Notes

`IsEulerPoissonSolOn` includes joint `(t, x)`-continuity of `euclideanDiv (n t • V t) x` on
`I × univ` (the classical space-time continuity of `∂_t n = -div(n V)` in Eq. (1)), which is
automatic for radial solutions with `F ∈ C¹`, `G ∈ C²`. See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2201_11099

public noncomputable section

open Filter Interval Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix

private def radialRayPt {d : ℕ} (hd : 1 ≤ d) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  r • EuclideanSpace.single ⟨0, by omega⟩ 1
private lemma norm_radialRayPt {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    ‖radialRayPt hd r‖ = r := by simp [radialRayPt, norm_smul, abs_of_nonneg hr]

/-! ### Classical PDE Solution Predicates, Polar Reductions, Affine Solutions, and Simple Waves -/
section PDESystemsAndReductions

/-- Classical solution predicate for the multidimensional Euler–Poisson system
(Eq. (1), `Radial_EP_5.tex:116-120`), including joint space-time continuity of
`div(n V) = -∂_t n` on `I × ℝ^d`. -/
def IsEulerPoissonSolOn (d : ℕ) (k n₀ : ℝ) (I : Set ℝ)
    (n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ∈ I, Continuous (n t)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (V t)) ∧
  (∀ t ∈ I, ContDiff ℝ 1 (fun x ↦ n t x • V t x)) ∧ (∀ t ∈ I, ContDiff ℝ 2 (Φ t)) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    euclideanDiv (fun y ↦ n p.1 y • V p.1 y) p.2) (I ×ˢ univ) ∧
  (∀ t ∈ I, ∀ x,
    HasDerivWithinAt (fun s ↦ n s x) (-euclideanDiv (fun y ↦ n t y • V t y) x) I t) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ V s x)
    (k • euclideanGrad (Φ t) x - convectiveDeriv (V t) x) I t) ∧
  (∀ t ∈ I, ∀ x, euclideanLaplacian (Φ t) x = n t x - n₀)

@[simp, grind =] theorem isEulerPoissonSolOn_def (d : ℕ) (k n₀ : ℝ) (I : Set ℝ)
    (n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsEulerPoissonSolOn d k n₀ I n Φ V ↔
      (∀ t ∈ I, Continuous (n t)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (V t)) ∧
      (∀ t ∈ I, ContDiff ℝ 1 (fun x ↦ n t x • V t x)) ∧ (∀ t ∈ I, ContDiff ℝ 2 (Φ t)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        euclideanDiv (fun y ↦ n p.1 y • V p.1 y) p.2) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ n s x)
        (-euclideanDiv (fun y ↦ n t y • V t y) x) I t) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ V s x)
        (k • euclideanGrad (Φ t) x - convectiveDeriv (V t) x) I t) ∧
      (∀ t ∈ I, ∀ x, euclideanLaplacian (Φ t) x = n t x - n₀) := by rfl

/-- Classical solution predicate for 3D electromagnetic cold plasma (Eqs. (2)–(3)). -/
def IsColdPlasmaEMSolOn (I : Set ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (V E B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ I, Continuous (n t)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (V t)) ∧
  (∀ t ∈ I, ContDiff ℝ 1 (fun x ↦ n t x • V t x)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (E t)) ∧
  (∀ t ∈ I, ContDiff ℝ 1 (B t)) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ n s x)
    (-euclideanDiv (fun y ↦ n t y • V t y) x) I t) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ V s x)
    (-convectiveDeriv (V t) x - E t x - crossProd3 (V t x) (B t x)) I t) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ E s x)
    (n t x • V t x + euclideanCurl3 (B t) x) I t) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ B s x) (-euclideanCurl3 (E t) x) I t) ∧
  (∀ t ∈ I, ∀ x, euclideanDiv (B t) x = 0)
@[simp, grind =] theorem isColdPlasmaEMSolOn_def (I : Set ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (V E B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsColdPlasmaEMSolOn I n V E B ↔
      (∀ t ∈ I, Continuous (n t)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (V t)) ∧
      (∀ t ∈ I, ContDiff ℝ 1 (fun x ↦ n t x • V t x)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (E t)) ∧
      (∀ t ∈ I, ContDiff ℝ 1 (B t)) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ n s x)
        (-euclideanDiv (fun y ↦ n t y • V t y) x) I t) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ V s x)
        (-convectiveDeriv (V t) x - E t x - crossProd3 (V t x) (B t x)) I t) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ E s x)
        (n t x • V t x + euclideanCurl3 (B t) x) I t) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ B s x) (-euclideanCurl3 (E t) x) I t) ∧
      (∀ t ∈ I, ∀ x, euclideanDiv (B t) x = 0) := by rfl

/-- Classical solution predicate for the reduced cold-plasma system (Eq. (6)). -/
def IsColdPlasmaSolOn (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ∈ I, ContDiff ℝ 1 (V t)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (E t)) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ V s x) (-convectiveDeriv (V t) x - E t x) I t) ∧
  (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ E s x)
    (V t x - euclideanDiv (E t) x • V t x) I t)
@[simp, grind =] theorem isColdPlasmaSolOn_def (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsColdPlasmaSolOn d I V E ↔
      (∀ t ∈ I, ContDiff ℝ 1 (V t)) ∧ (∀ t ∈ I, ContDiff ℝ 1 (E t)) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ V s x) (-convectiveDeriv (V t) x - E t x) I t) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ E s x)
        (V t x - euclideanDiv (E t) x • V t x) I t) := by rfl

/-- Any radial magnetic component $\mathbf{B}(t, \mathbf{x}) = Q(t, \|\mathbf{x}\|)\mathbf{x}$
of a 3D electromagnetic cold-plasma solution vanishes identically, reducing to
`IsColdPlasmaSolOn 3`. -/
theorem isColdPlasmaSolOn_of_emSolOn_radialMag {I : Set ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {V E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {Q : ℝ → ℝ → ℝ}
    (hem : IsColdPlasmaEMSolOn I n V E (fun t ↦ radialField (Q t)))
    (hQ : ∀ t ∈ I, ContDiffOn ℝ 1 (Q t) (Ici 0))
    (hn : ∀ t ∈ I, ∀ x, n t x = 1 - euclideanDiv (E t) x) :
    (∀ t ∈ I, radialField (d := 3) (Q t) = 0) ∧ IsColdPlasmaSolOn 3 I V E := by
  rcases hem with ⟨_, hV1, _, hE1, _, _, hVeq, hEeq, _, hBdiv⟩
  have hB0 : ∀ t ∈ I, radialField (d := 3) (Q t) = 0 := fun t ht ↦
    radialField_eq_zero_of_euclideanDiv_eq_zero (hQ t ht) (hBdiv t ht)
  refine ⟨hB0, hV1, hE1, ?_, ?_⟩
  · intro t ht x; have h := hVeq t ht x; dsimp only at h
    rwa [hB0 t ht, Pi.zero_apply, crossProd3_zero_right, sub_zero] at h
  · intro t ht x; have h := hEeq t ht x; dsimp only at h
    rwa [hB0 t ht, euclideanCurl3_zero, add_zero, hn t ht x, sub_smul, one_smul] at h

/-- Polar radial cold-plasma PDE system (Eq. (8)) on $I \times [0, \infty)$. -/
def IsPolarColdPlasmaSolOn (d : ℕ) (I : Set ℝ) (F G : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0) ∧
  ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0) ∧
  (∀ t ∈ I, ∀ r ≥ 0, derivWithin (fun s ↦ G s r) I t +
    F t r * r * derivWithin (G t) (Ici 0) r = F t r - (d : ℝ) * F t r * G t r) ∧
  (∀ t ∈ I, ∀ r ≥ 0, derivWithin (fun s ↦ F s r) I t +
    F t r * r * derivWithin (F t) (Ici 0) r = -F t r ^ 2 - G t r)
@[simp, grind =] theorem isPolarColdPlasmaSolOn_def (d : ℕ) (I : Set ℝ) (F G : ℝ → ℝ → ℝ) :
    IsPolarColdPlasmaSolOn d I F G ↔
      ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0) ∧
      (∀ t ∈ I, ∀ r ≥ 0, derivWithin (fun s ↦ G s r) I t +
        F t r * r * derivWithin (G t) (Ici 0) r = F t r - (d : ℝ) * F t r * G t r) ∧
      (∀ t ∈ I, ∀ r ≥ 0, derivWithin (fun s ↦ F s r) I t +
        F t r * r * derivWithin (F t) (Ici 0) r = -F t r ^ 2 - G t r) := by rfl

/-- Admissible radial Cauchy data (Eqs. (7) and (9)): $C^2([0, \infty))$ with
$n_0(r) > 0$. -/
def IsInitialData (d : ℕ) (F₀ G₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 F₀ (Ici 0) ∧ ContDiffOn ℝ 2 G₀ (Ici 0) ∧
  ∀ r ≥ 0, 0 < radialDensityProfile d G₀ r
@[simp, grind =] theorem isInitialData_def (d : ℕ) (F₀ G₀ : ℝ → ℝ) :
    IsInitialData d F₀ G₀ ↔ ContDiffOn ℝ 2 F₀ (Ici 0) ∧ ContDiffOn ℝ 2 G₀ (Ici 0) ∧
      ∀ r ≥ 0, 0 < radialDensityProfile d G₀ r := by rfl

private lemma contDiffOn_slice_right {n : ℕ∞ω} {I : Set ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ n (Function.uncurry H) (I ×ˢ Ici 0)) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ n (H t) (Ici 0) :=
  hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩

private lemma hasDerivWithinAt_prod_left (I : Set ℝ) (t r : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ (s, r)) (1, 0) I t := by
  simpa using (((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_id t)).add_const ((0 : ℝ), r)).hasDerivWithinAt (s := I)

private lemma hasDerivWithinAt_prod_right (S : Set ℝ) (t r : ℝ) :
    HasDerivWithinAt (fun ρ : ℝ ↦ (t, ρ)) (0, 1) S r := by
  simpa using (((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_id r)).const_add (t, (0 : ℝ))).hasDerivWithinAt (s := S)

private lemma hasDerivWithinAt_time_of_contDiffOn {I : Set ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0)) {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s ↦ H s r)
      (fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (1, 0)) I t := by
  have hf := ((hH.differentiableOn one_ne_zero) (t, r) ⟨ht, hr⟩).hasFDerivWithinAt
  have hmap : Set.MapsTo (fun s : ℝ ↦ (s, r)) I (I ×ˢ Ici 0) := fun _ hs ↦ ⟨hs, hr⟩
  exact hf.comp_hasDerivWithinAt t (hasDerivWithinAt_prod_left I t r) hmap
private lemma derivWithin_time_eq_fderivWithin {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {H : ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0))
    {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    derivWithin (fun s ↦ H s r) I t =
      fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (1, 0) :=
  (hasDerivWithinAt_time_of_contDiffOn hH ht hr).derivWithin (hI t ht)
private lemma hasDerivWithinAt_rad_of_contDiffOn {I : Set ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0)) {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (H t)
      (fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (0, 1)) (Ici 0) r :=
  (((hH.differentiableOn one_ne_zero) (t, r) ⟨ht, hr⟩).hasFDerivWithinAt).comp_hasDerivWithinAt r
    (hasDerivWithinAt_prod_right (Ici 0) t r) fun _ hρ ↦ ⟨ht, hρ⟩
private lemma derivWithin_rad_eq_fderivWithin {I : Set ℝ}
    {H : ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0))
    {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    derivWithin (H t) (Ici 0) r =
      fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (0, 1) :=
  (hasDerivWithinAt_rad_of_contDiffOn hH ht hr).derivWithin (uniqueDiffOn_Ici 0 r hr)
private lemma continuousOn_derivWithin_time {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {H : ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0)) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun r ↦ derivWithin (fun s ↦ H s r) I t) (Ici 0) := by
  have hS : UniqueDiffOn ℝ (I ×ˢ Ici (0 : ℝ)) := UniqueDiffOn.prod hI (uniqueDiffOn_Ici 0)
  have hcomp : ContinuousOn
      (fun r ↦ fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (1, 0)) (Ici 0) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hH.continuousOn_fderivWithin hS le_rfl).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨ht, hr⟩)
  exact hcomp.congr fun _ hr ↦ derivWithin_time_eq_fderivWithin hI hH ht hr
private lemma eq_on_Ici_of_eq_on_Ioi {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (heq : ∀ r > 0, f r = g r) {r : ℝ} (hr : 0 ≤ r) : f r = g r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hf 0 self_mem_Ici).mono Ioi_subset_Ici_self
    have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (hg 0 self_mem_Ici).mono Ioi_subset_Ici_self
    have hfg : f =ᶠ[𝓝[>] (0 : ℝ)] g := eventually_nhdsWithin_of_forall fun s hs ↦ heq s hs
    have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (hf0.congr' hfg) hg0
  · exact heq r (lt_of_le_of_ne hr (Ne.symm hr0))

private lemma hasDerivWithinAt_radialField_time {d : ℕ} {I : Set ℝ} {H : ℝ → ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0))
    {t : ℝ} (ht : t ∈ I) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun s ↦ radialField (H s) x)
      (derivWithin (fun s ↦ H s ‖x‖) I t • x) I t := by
  have htH := hasDerivWithinAt_time_of_contDiffOn hH ht (norm_nonneg x)
  rw [← derivWithin_time_eq_fderivWithin hI hH ht (norm_nonneg x)] at htH
  simpa [radialField_def] using htH.smul_const x

private lemma eq_of_hasDerivWithinAt_radialRay {d : ℕ} {I : Set ℝ} (hd : 1 ≤ d)
    (hI : UniqueDiffOn ℝ I) {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0))
    {t : ℝ} (ht : t ∈ I) {c : ℝ → ℝ}
    (hderiv : ∀ ρ > 0, HasDerivWithinAt (fun s ↦ radialField (H s) (radialRayPt hd ρ))
      (c ρ • radialRayPt hd ρ) I t) {ρ : ℝ} (hρ : 0 < ρ) :
    derivWithin (fun s ↦ H s ρ) I t = c ρ := by
  have h1 := hasDerivWithinAt_radialField_time hI hH ht (radialRayPt hd ρ)
  rw [norm_radialRayPt hd hρ.le] at h1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, by omega⟩)
    ((h1.derivWithin (hI t ht)).symm.trans ((hderiv ρ hρ).derivWithin (hI t ht)))
  simp only [radialRayPt, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one] at h0
  exact mul_right_cancel₀ hρ.ne' h0

/-- Equivalence between the spatial cold-plasma PDE Eq. (6) for radial fields and the polar
PDE system Eq. (8) for $d \ge 1$. -/
theorem isColdPlasmaSolOn_radialField_iff {d : ℕ} {I : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hd : 1 ≤ d) (hI : UniqueDiffOn ℝ I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0)) :
    IsColdPlasmaSolOn d I (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ↔
      IsPolarColdPlasmaSolOn d I F G := by
  constructor
  · rintro ⟨_, _, hVeq, hEeq⟩
    refine ⟨hF, hG, ?_, ?_⟩
    · intro t ht r hr
      have hGt_cont : ContinuousOn (fun ρ ↦
          derivWithin (fun s ↦ G s ρ) I t + F t ρ * ρ * derivWithin (G t) (Ici 0) ρ) (Ici 0) :=
        (continuousOn_derivWithin_time hI hG ht).add
          (((contDiffOn_slice_right hF ht).continuousOn.mul continuousOn_id).mul
            ((contDiffOn_slice_right hG ht).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl))
      have hGrhs_cont : ContinuousOn (fun ρ ↦ F t ρ - (d : ℝ) * F t ρ * G t ρ) (Ici 0) :=
        (contDiffOn_slice_right hF ht).continuousOn.sub
          ((continuousOn_const.mul (contDiffOn_slice_right hF ht).continuousOn).mul
            (contDiffOn_slice_right hG ht).continuousOn)
      refine eq_on_Ici_of_eq_on_Ioi hGt_cont hGrhs_cont (fun ρ hρ ↦ ?_) hr
      have heq := eq_of_hasDerivWithinAt_radialRay hd hI hG ht
        (c := fun ρ ↦ F t ρ - radialDivProfile d (G t) ρ * F t ρ) (fun s hs ↦ by
          have h := hEeq t ht (radialRayPt hd s); dsimp only at h
          rw [euclideanDiv_radialField (contDiffOn_slice_right hG ht), radialField_def,
            norm_radialRayPt hd hs.le, smul_smul, ← sub_smul] at h
          exact h) hρ
      rw [radialDivProfile_def] at heq; linarith
    · intro t ht r hr
      have hFt_cont : ContinuousOn (fun ρ ↦
          derivWithin (fun s ↦ F s ρ) I t + F t ρ * ρ * derivWithin (F t) (Ici 0) ρ) (Ici 0) :=
        (continuousOn_derivWithin_time hI hF ht).add
          (((contDiffOn_slice_right hF ht).continuousOn.mul continuousOn_id).mul
            ((contDiffOn_slice_right hF ht).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl))
      have hFrhs_cont : ContinuousOn (fun ρ ↦ -F t ρ ^ 2 - G t ρ) (Ici 0) :=
        ((contDiffOn_slice_right hF ht).continuousOn.pow 2).neg.sub
          (contDiffOn_slice_right hG ht).continuousOn
      refine eq_on_Ici_of_eq_on_Ioi hFt_cont hFrhs_cont (fun ρ hρ ↦ ?_) hr
      have heq := eq_of_hasDerivWithinAt_radialRay hd hI hF ht
        (c := fun ρ ↦ -(F t ρ ^ 2 + ρ * F t ρ * derivWithin (F t) (Ici 0) ρ + G t ρ))
        (fun s hs ↦ by
          have h := hVeq t ht (radialRayPt hd s); dsimp only at h
          rw [convectiveDeriv_radialField (contDiffOn_slice_right hF ht), radialField_def,
            norm_radialRayPt hd hs.le] at h
          convert h using 2; ext i; simp; ring) hρ
      linarith
  · rintro ⟨_, _, hGpol, hFpol⟩
    refine ⟨fun t ht ↦ contDiff_radialField_of_contDiffOn (contDiffOn_slice_right hF ht),
      fun t ht ↦ contDiff_radialField_of_contDiffOn (contDiffOn_slice_right hG ht), ?_, ?_⟩
    · intro t ht x; dsimp only
      convert hasDerivWithinAt_radialField_time hI hF ht x using 1
      rw [convectiveDeriv_radialField (contDiffOn_slice_right hF ht), radialField_def]
      have hp := hFpol t ht ‖x‖ (norm_nonneg x)
      ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(x.ofLp i) * hp
    · intro t ht x; dsimp only
      convert hasDerivWithinAt_radialField_time hI hG ht x using 1
      rw [euclideanDiv_radialField (contDiffOn_slice_right hG ht), radialDivProfile_def,
        radialField_def]
      have hp := hGpol t ht ‖x‖ (norm_nonneg x)
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(x.ofLp i) * hp

private lemma subset_closure_interior_of_convex_uniqueDiffOn {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hconv : Convex ℝ I) : I ⊆ closure (interior I) := by
  intro t ht
  have hex : ∃ t' ∈ I, t' ≠ t := by
    by_contra! hall
    have h0 : HasDerivWithinAt (id : ℝ → ℝ) 0 I t :=
      (hasDerivWithinAt_const t I t).congr (fun s hs ↦ hall s hs) rfl
    have h1 : HasDerivWithinAt (id : ℝ → ℝ) 1 I t := (hasDerivAt_id t).hasDerivWithinAt
    have h01 : (0 : ℝ) = 1 := (h0.derivWithin (hI t ht)).symm.trans (h1.derivWithin (hI t ht))
    norm_num at h01
  rcases hex with ⟨t', ht', hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine closure_mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hconv.ordConnected.out ht' ht)) isOpen_Ioo) ?_
    rw [closure_Ioo hlt.ne]; exact right_mem_Icc.mpr hlt.le
  · refine closure_mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hconv.ordConnected.out ht ht')) isOpen_Ioo) ?_
    rw [closure_Ioo hgt.ne]; exact left_mem_Icc.mpr hgt.le

private lemma hasDerivWithinAt_derivWithin_rad_of_contDiffOn_two {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hconv : Convex ℝ I) {G : ℝ → ℝ → ℝ}
    (hG2 : ContDiffOn ℝ 2 (Function.uncurry G) (I ×ˢ Ici 0))
    {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s ↦ derivWithin (G s) (Ici 0) r)
      (derivWithin (fun ρ ↦ derivWithin (fun s ↦ G s ρ) I t) (Ici 0) r) I t := by
  let S : Set (ℝ × ℝ) := I ×ˢ Ici 0
  have hS : UniqueDiffOn ℝ S := UniqueDiffOn.prod hI (uniqueDiffOn_Ici 0)
  have hG1 : ContDiffOn ℝ 1 (Function.uncurry G) S := hG2.of_le one_le_two
  have hDG1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry G) S) S :=
    hG2.fderivWithin hS (m := 1) le_rfl
  have hDG_diff : HasFDerivWithinAt (fderivWithin ℝ (Function.uncurry G) S)
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) S) S (t, r)) S (t, r) :=
    ((hDG1.differentiableOn one_ne_zero) (t, r) ⟨ht, hr⟩).hasFDerivWithinAt
  have hmem_cl : (t, r) ∈ closure (interior S) := by
    rw [show S = I ×ˢ Ici (0 : ℝ) from rfl, interior_prod_eq, closure_prod_eq,
      interior_Ici, closure_Ioi]
    exact ⟨subset_closure_interior_of_convex_uniqueDiffOn hI hconv ht, hr⟩
  have hsymm : IsSymmSndFDerivWithinAt ℝ (Function.uncurry G) S (t, r) :=
    (hG2 (t, r) ⟨ht, hr⟩).isSymmSndFDerivWithinAt (by simp) hS hmem_cl ⟨ht, hr⟩
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hmap_rt : Set.MapsTo (fun s : ℝ ↦ (s, r)) I S := fun _ hs ↦ ⟨hs, hr⟩
  have h_rt := (ev01.hasFDerivAt.comp_hasFDerivWithinAt (t, r)
    hDG_diff).comp_hasDerivWithinAt t (hasDerivWithinAt_prod_left I t r) hmap_rt
  have h_rt' : HasDerivWithinAt (fun s ↦ derivWithin (G s) (Ici 0) r)
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) S) S (t, r) (1, 0) (0, 1)) I t :=
    h_rt.congr (fun _ hs ↦ derivWithin_rad_eq_fderivWithin hG1 hs hr)
      (derivWithin_rad_eq_fderivWithin hG1 ht hr)
  have h_tr := (ev10.hasFDerivAt.comp_hasFDerivWithinAt (t, r)
    hDG_diff).comp_hasDerivWithinAt r (hasDerivWithinAt_prod_right (Ici 0) t r)
    fun _ hρ ↦ ⟨ht, hρ⟩
  have h_tr' : HasDerivWithinAt (fun ρ ↦ derivWithin (fun s ↦ G s ρ) I t)
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) S) S (t, r) (0, 1) (1, 0))
      (Ici 0) r :=
    h_tr.congr (fun _ hρ ↦ derivWithin_time_eq_fderivWithin hI hG1 ht hρ)
      (derivWithin_time_eq_fderivWithin hI hG1 ht hr)
  rw [h_tr'.derivWithin (uniqueDiffOn_Ici 0 r hr), ← hsymm.eq (1, 0) (0, 1)]
  exact h_rt'

private lemma radialDensity_continuity_eq {d : ℕ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hconv : Convex ℝ I) {F G : ℝ → ℝ → ℝ}
    (hpol : IsPolarColdPlasmaSolOn d I F G)
    (hG2 : ContDiffOn ℝ 2 (Function.uncurry G) (I ×ˢ Ici 0)) :
    (∀ t ∈ I, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      1 - euclideanDiv (radialField (G t)) x)) ∧
    (∀ t ∈ I, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - euclideanDiv (radialField (G t)) x) • radialField (F t) x)) ∧
    (∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivWithinAt (fun s ↦ 1 - euclideanDiv (radialField (G s)) x)
        (-euclideanDiv (fun y ↦
          (1 - euclideanDiv (radialField (G t)) y) • radialField (F t) y) x) I t) := by
  rcases hpol with ⟨hF1, hG1, hGeq, _⟩
  have hρ_c1 : ∀ t ∈ I, ContDiffOn ℝ 1 (radialDensityProfile d (G t)) (Ici 0) := fun t ht ↦ by
    have hGt2 := contDiffOn_slice_right hG2 ht
    have h_eq : radialDensityProfile d (G t) =
        fun r ↦ 1 - ((d : ℝ) * G t r + r * derivWithin (G t) (Ici 0) r) :=
      funext fun r ↦ by rw [radialDensityProfile_def, radialDivProfile_def]
    rw [h_eq]
    exact contDiffOn_const.sub ((contDiffOn_const.mul (hGt2.of_le one_le_two)).add
      (contDiffOn_id.mul (hGt2.derivWithin (uniqueDiffOn_Ici 0) le_rfl)))
  have hflux_eq : ∀ t ∈ I,
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (1 - euclideanDiv (radialField (G t)) y) • radialField (F t) y) =
      radialField (fun r ↦ radialDensityProfile d (G t) r * F t r) := fun t ht ↦ by
    ext y i; rw [euclideanDiv_radialField (contDiffOn_slice_right hG1 ht)]
    simp [radialDensityProfile_def, radialField_def, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - euclideanDiv (radialField (G t)) x) =
        fun x ↦ radialDensityProfile d (G t) ‖x‖ := by
      ext x; rw [euclideanDiv_radialField (contDiffOn_slice_right hG1 ht), radialDensityProfile_def]
    rw [heq]; exact (hρ_c1 t ht).continuousOn.comp_continuous continuous_norm norm_nonneg
  · intro t ht; rw [hflux_eq t ht]
    exact contDiff_radialField_of_contDiffOn ((hρ_c1 t ht).mul (contDiffOn_slice_right hF1 ht))
  · intro t ht x; set r : ℝ := ‖x‖; have hr : 0 ≤ r := norm_nonneg x
    have h_n_eq : ∀ s ∈ I, 1 - euclideanDiv (radialField (G s)) x =
        1 - ((d : ℝ) * G s r + r * derivWithin (G s) (Ici 0) r) := fun s hs ↦ by
      rw [euclideanDiv_radialField (contDiffOn_slice_right hG1 hs), radialDivProfile_def]
    have hGt_deriv : HasDerivWithinAt (fun s ↦ G s r) (derivWithin (fun s ↦ G s r) I t) I t := by
      have h := hasDerivWithinAt_time_of_contDiffOn hG1 ht hr
      rwa [← derivWithin_time_eq_fderivWithin hI hG1 ht hr] at h
    have hGr_deriv := hasDerivWithinAt_derivWithin_rad_of_contDiffOn_two hI hconv hG2 ht hr
    have hn_deriv : HasDerivWithinAt
        (fun s ↦ 1 - ((d : ℝ) * G s r + r * derivWithin (G s) (Ici 0) r))
        (0 - ((d : ℝ) * derivWithin (fun s ↦ G s r) I t +
          r * derivWithin (fun ρ ↦ derivWithin (fun s ↦ G s ρ) I t) (Ici 0) r)) I t :=
      (hasDerivWithinAt_const t I (1 : ℝ)).sub
        ((hGt_deriv.const_mul (d : ℝ)).add (hGr_deriv.const_mul r))
    have hn_deriv' := hn_deriv.congr (fun s hs ↦ h_n_eq s hs) (h_n_eq t ht)
    have hGt_eq_flux : ∀ ρ ∈ Ici (0 : ℝ),
        derivWithin (fun s ↦ G s ρ) I t = radialDensityProfile d (G t) ρ * F t ρ := fun ρ hρ ↦ by
      have hp := hGeq t ht ρ hρ; rw [radialDensityProfile_def, radialDivProfile_def]; linarith
    rw [hflux_eq t ht,
      euclideanDiv_radialField ((hρ_c1 t ht).mul (contDiffOn_slice_right hF1 ht)),
      radialDivProfile_def]
    convert hn_deriv' using 1
    rw [zero_sub, hGt_eq_flux r hr, derivWithin_congr hGt_eq_flux (hGt_eq_flux r hr)]

/-- Repulsive Euler–Poisson bridge (`k = 1, n₀ = 1`, `Radial_EP_5.tex:196-198`): every polar
solution $(F, G)$ with $G \in C^2$ induces a solution of `IsEulerPoissonSolOn d 1 1 I`. -/
theorem isEulerPoissonSolOn_radialField {d : ℕ} {I : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hconv : Convex ℝ I)
    (hpol : IsPolarColdPlasmaSolOn d I F G)
    (hG2 : ContDiffOn ℝ 2 (Function.uncurry G) (I ×ˢ Ici 0)) :
    IsEulerPoissonSolOn d 1 1 I
      (fun t x ↦ 1 - euclideanDiv (radialField (G t)) x)
      (fun t ↦ radialPotential (G t)) (fun t ↦ radialField (F t)) := by
  obtain ⟨hn_cont, hflux_c1, hn_eq⟩ := radialDensity_continuity_eq hI hconv hpol hG2
  rcases hpol with ⟨hF1, hG1, _, hFpol⟩
  have hdiv_flux_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      euclideanDiv (fun y ↦ (1 - euclideanDiv (radialField (G p.1)) y) •
        radialField (F p.1) y) p.2) (I ×ˢ univ) := by
    have hS_ud : UniqueDiffOn ℝ (I ×ˢ Ici (0 : ℝ)) := hI.prod (uniqueDiffOn_Ici 0)
    have hGr_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ derivWithin (G p.1) (Ici 0) p.2)
        (I ×ˢ Ici 0) := by
      have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry G) (I ×ˢ Ici 0))
          (I ×ˢ Ici 0) := hG2.fderivWithin hS_ud (m := 1) le_rfl
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfd).congr
        fun p hp ↦ derivWithin_rad_eq_fderivWithin hG1 hp.1 hp.2
    let h : ℝ → ℝ → ℝ := fun t r ↦ radialDensityProfile d (G t) r * F t r
    have hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (I ×ˢ Ici 0) := by
      have heq : Function.uncurry h = fun p : ℝ × ℝ ↦
          (1 - ((d : ℝ) * G p.1 p.2 + p.2 * derivWithin (G p.1) (Ici 0) p.2)) * F p.1 p.2 :=
        funext fun p ↦ by
          dsimp [h, Function.uncurry]; rw [radialDensityProfile_def, radialDivProfile_def]
      rw [heq]
      exact (contDiffOn_const.sub ((contDiffOn_const.mul hG1).add
        (contDiffOn_snd.mul hGr_c1))).mul hF1
    have hdiv_eq : ∀ t ∈ I, ∀ y : EuclideanSpace ℝ (Fin d),
        euclideanDiv (fun z ↦ (1 - euclideanDiv (radialField (G t)) z) •
          radialField (F t) z) y =
          (d : ℝ) * h t ‖y‖ +
            ‖y‖ * fderivWithin ℝ (Function.uncurry h) (I ×ˢ Ici 0) (t, ‖y‖) (0, 1) := by
      intro t ht y
      have hW_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 - euclideanDiv (radialField (G t)) z) • radialField (F t) z) =
          radialField (h t) := funext fun z ↦ by
        dsimp [h]
        rw [radialField_def, radialField_def,
          euclideanDiv_radialField (contDiffOn_slice_right hG1 ht),
          radialDensityProfile_def, smul_smul]
      rw [hW_eq, euclideanDiv_radialField (contDiffOn_slice_right hh_c1 ht), radialDivProfile_def,
        derivWithin_rad_eq_fderivWithin hh_c1 ht (norm_nonneg y)]
    have hmap : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, ‖p.2‖)) (I ×ˢ univ)
        (I ×ˢ Ici 0) := fun p hp ↦ ⟨hp.1, norm_nonneg p.2⟩
    have hc_map : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, ‖p.2‖)) :=
      continuous_fst.prodMk (continuous_norm.comp continuous_snd)
    have hcont_rhs : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (d : ℝ) * h p.1 ‖p.2‖ +
          ‖p.2‖ * fderivWithin ℝ (Function.uncurry h) (I ×ˢ Ici 0) (p.1, ‖p.2‖) (0, 1))
        (I ×ˢ univ) :=
      (continuousOn_const.mul (hh_c1.continuousOn.comp hc_map.continuousOn hmap)).add
        ((continuous_norm.comp continuous_snd).continuousOn.mul
          (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
            (hh_c1.continuousOn_fderivWithin hS_ud le_rfl)).comp hc_map.continuousOn hmap))
    exact hcont_rhs.congr fun p hp ↦ hdiv_eq p.1 hp.1 p.2
  refine ⟨hn_cont,
    fun t ht ↦ contDiff_radialField_of_contDiffOn (contDiffOn_slice_right hF1 ht),
    hflux_c1, fun t ht ↦ contDiff_two_radialPotential (contDiffOn_slice_right hG1 ht),
    hdiv_flux_cont, hn_eq, ?_, ?_⟩
  · intro t ht x; dsimp only
    convert hasDerivWithinAt_radialField_time hI hF1 ht x using 1
    rw [one_smul, euclideanGrad_radialPotential (contDiffOn_slice_right hG1 ht).continuousOn,
      convectiveDeriv_radialField (contDiffOn_slice_right hF1 ht), radialField_def]
    have hp := hFpol t ht ‖x‖ (norm_nonneg x)
    ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(x.ofLp i) * hp
  · intro t ht x; dsimp only
    rw [euclideanLaplacian_radialPotential_eq_density_sub_one (contDiffOn_slice_right hG1 ht),
      euclideanDiv_radialField (contDiffOn_slice_right hG1 ht), radialDensityProfile_def]

/-- 3D electromagnetic reconstruction from a polar cold-plasma solution $(F, G)$ with
$\mathbf{B} = 0$. -/
theorem isColdPlasmaEMSolOn_radialField {I : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hconv : Convex ℝ I)
    (hpol : IsPolarColdPlasmaSolOn 3 I F G)
    (hG2 : ContDiffOn ℝ 2 (Function.uncurry G) (I ×ˢ Ici 0)) :
    IsColdPlasmaEMSolOn I (fun t x ↦ 1 - euclideanDiv (radialField (G t)) x)
      (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) 0 := by
  obtain ⟨hn_cont, hflux_c1, hn_eq⟩ := radialDensity_continuity_eq hI hconv hpol hG2
  rcases (isColdPlasmaSolOn_radialField_iff (by decide) hI hpol.1 hpol.2.1).mpr hpol with
    ⟨hV1, hE1, hVeq, hEeq⟩
  refine ⟨hn_cont, hV1, hflux_c1, hE1, fun _ _ ↦ contDiff_const, hn_eq,
    fun t ht x ↦ by simpa using hVeq t ht x,
    fun t ht x ↦ by simpa [sub_smul, one_smul] using hEeq t ht x, ?_,
    fun _ _ x ↦ euclideanDiv_zero x⟩
  intro t ht x; dsimp only
  rw [euclideanCurl3_radialField (contDiffOn_slice_right hpol.2.1 ht), neg_zero]
  exact hasDerivWithinAt_const t I 0

/-! ### Definition 1: Affine Cold-Plasma Solutions -/

/-- Spatially linear (affine, Definition 1) field pair
$\mathbf{V} = \mathfrak{V}(t)\mathbf{x}$, $\mathbf{E} = \mathfrak{E}(t)\mathbf{x}$. -/
def IsAffineFieldOn (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ, ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
    V t x = WithLp.toLp 2 (𝔙 t *ᵥ x.ofLp) ∧ E t x = WithLp.toLp 2 (𝔈 t *ᵥ x.ofLp)

@[simp, grind =] theorem isAffineFieldOn_def (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAffineFieldOn d I V E ↔
      ∃ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ, ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
        V t x = WithLp.toLp 2 (𝔙 t *ᵥ x.ofLp) ∧ E t x = WithLp.toLp 2 (𝔈 t *ᵥ x.ofLp) := by rfl

/-- Affine cold-plasma solution on $I$ (Definition 1, lines 219–224). -/
def IsAffineColdPlasmaSolOn (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsColdPlasmaSolOn d I V E ∧ IsAffineFieldOn d I V E

@[simp, grind =] theorem isAffineColdPlasmaSolOn_def (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAffineColdPlasmaSolOn d I V E ↔
      IsColdPlasmaSolOn d I V E ∧ IsAffineFieldOn d I V E := by rfl

/-- Radial fields $(F(t, \|\mathbf{x}\|)\mathbf{x}, G(t, \|\mathbf{x}\|)\mathbf{x})$ ($d \ge 1$,
continuous in $r \ge 0$) are affine on $I$ iff $F, G$ are radially constant
($\mathfrak{V}(t) = F(t, 0) I_d$, $\mathfrak{E}(t) = G(t, 0) I_d$). -/
theorem isAffineFieldOn_radialField_iff {d : ℕ} {I : Set ℝ} {F G : ℝ → ℝ → ℝ} (hd : 1 ≤ d)
    (hF : ∀ t ∈ I, ContinuousOn (F t) (Ici 0)) (hG : ∀ t ∈ I, ContinuousOn (G t) (Ici 0)) :
    IsAffineFieldOn d I (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ↔
      ∀ t ∈ I, ∀ r ≥ 0, F t r = F t 0 ∧ G t r = G t 0 := by
  constructor
  · rintro ⟨𝔙, 𝔈, hlin⟩ t ht r hr
    have hconst_pos : ∀ (H : ℝ → ℝ) (M : Matrix (Fin d) (Fin d) ℝ), ContinuousOn H (Ici 0) →
        (∀ x : EuclideanSpace ℝ (Fin d), radialField H x = WithLp.toLp 2 (M *ᵥ x.ofLp)) →
        H r = H 0 := fun H M hH_cont hHM ↦ by
      have hpos : ∀ ρ > 0, H ρ = H 1 := fun ρ hρ ↦ by
        let e₀ : EuclideanSpace ℝ (Fin d) := radialRayPt hd 1
        have he1 : radialRayPt hd ρ = ρ • e₀ := by ext i; simp [radialRayPt, e₀]
        have hρ_eq := hHM (radialRayPt hd ρ); have h1_eq := hHM e₀
        rw [radialField_def, norm_radialRayPt hd hρ.le, he1, smul_smul] at hρ_eq
        have hlin_smul : WithLp.toLp 2 (M *ᵥ (ρ • e₀).ofLp) =
            ρ • WithLp.toLp 2 (M *ᵥ e₀.ofLp) := by ext i; simp [Matrix.mulVec_smul]
        rw [hlin_smul, ← h1_eq, radialField_def, norm_radialRayPt hd zero_le_one,
          smul_smul] at hρ_eq
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, by omega⟩) hρ_eq
        simp only [e₀, radialRayPt, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul, mul_one] at h0
        exact mul_right_cancel₀ hρ.ne' (by linarith)
      have h01 : H 0 = H 1 := eq_on_Ici_of_eq_on_Ioi hH_cont continuousOn_const hpos le_rfl
      exact (eq_on_Ici_of_eq_on_Ioi hH_cont continuousOn_const hpos hr).trans h01.symm
    exact ⟨hconst_pos (F t) (𝔙 t) (hF t ht) (fun x ↦ (hlin t ht x).1),
      hconst_pos (G t) (𝔈 t) (hG t ht) (fun x ↦ (hlin t ht x).2)⟩
  · intro hconst
    refine ⟨fun t ↦ F t 0 • (1 : Matrix (Fin d) (Fin d) ℝ),
      fun t ↦ G t 0 • (1 : Matrix (Fin d) (Fin d) ℝ), fun t ht x ↦ ?_⟩
    obtain ⟨hFr, hGr⟩ := hconst t ht ‖x‖ (norm_nonneg x)
    exact ⟨by ext i; simp [radialField_def, hFr, Matrix.smul_mulVec],
      by ext i; simp [radialField_def, hGr, Matrix.smul_mulVec]⟩

/-- Characterization of radial affine cold-plasma solutions (`IsAffineColdPlasmaSolOn`). -/
theorem isAffineColdPlasmaSolOn_radialField_iff {d : ℕ} {I : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hd : 1 ≤ d) (hI : UniqueDiffOn ℝ I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0)) :
    IsAffineColdPlasmaSolOn d I (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ↔
      IsPolarColdPlasmaSolOn d I F G ∧ ∀ t ∈ I, ∀ r ≥ 0, F t r = F t 0 ∧ G t r = G t 0 := by
  rw [isAffineColdPlasmaSolOn_def, isColdPlasmaSolOn_radialField_iff hd hI hF hG,
    isAffineFieldOn_radialField_iff hd
      (fun t ht ↦ (contDiffOn_slice_right hF ht).continuousOn)
      (fun t ht ↦ (contDiffOn_slice_right hG ht).continuousOn)]

/-- Radially constant profiles $(f(t), g(t))$ solve `IsPolarColdPlasmaSolOn` iff $f, g \in C^1(I)$
satisfy $g' = f - d f g$ and $f' = -f^2 - g$. -/
theorem isPolarColdPlasmaSolOn_const_rad_iff {d : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} :
    IsPolarColdPlasmaSolOn d I (fun t _ ↦ f t) (fun t _ ↦ g t) ↔
      ContDiffOn ℝ 1 f I ∧ ContDiffOn ℝ 1 g I ∧
      (∀ t ∈ I, derivWithin g I t = f t - (d : ℝ) * f t * g t) ∧
      (∀ t ∈ I, derivWithin f I t = -f t ^ 2 - g t) := by
  have hc_iff : ∀ h : ℝ → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry fun t (_ : ℝ) ↦ h t) (I ×ˢ Ici (0 : ℝ)) ↔
        ContDiffOn ℝ 1 h I := fun h ↦
    ⟨fun hh ↦ hh.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht ↦ ⟨ht, le_rfl⟩,
     fun hh ↦ hh.comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1⟩
  have hzero_r : ∀ (c : ℝ) {r : ℝ}, 0 ≤ r → derivWithin (fun _ : ℝ ↦ c) (Ici 0) r = 0 :=
    fun c {r} hr ↦ (hasDerivWithinAt_const r (Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 r hr)
  rw [isPolarColdPlasmaSolOn_def, hc_iff f, hc_iff g]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hg, hf⟩ ↦ ?_, fun ⟨hg, hf⟩ ↦ ?_⟩
  · exact ⟨fun t ht ↦ by simpa [hzero_r (g t) le_rfl] using hg t ht 0 le_rfl,
      fun t ht ↦ by simpa [hzero_r (f t) le_rfl] using hf t ht 0 le_rfl⟩
  · exact ⟨fun t ht r hr ↦ by simpa [hzero_r (g t) hr] using hg t ht,
      fun t ht r hr ↦ by simpa [hzero_r (f t) hr] using hf t ht⟩

/-! ### Definition 2: Simple Waves and Functional-Dependence Determinant -/

/-- Functional-dependence Jacobian $\Delta(t, r) = F_r(t, r) G_t(t, r) - F_t(t, r) G_r(t, r)$. -/
def simpleWaveDet (I : Set ℝ) (F G : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  derivWithin (F t) (Ici 0) r * derivWithin (fun s ↦ G s r) I t -
    derivWithin (fun s ↦ F s r) I t * derivWithin (G t) (Ici 0) r
theorem simpleWaveDet_def (I : Set ℝ) (F G : ℝ → ℝ → ℝ) (t r : ℝ) :
    simpleWaveDet I F G t r =
      derivWithin (F t) (Ici 0) r * derivWithin (fun s ↦ G s r) I t -
        derivWithin (fun s ↦ F s r) I t * derivWithin (G t) (Ici 0) r := by rfl

/-- Polar simple-wave profile predicate: $\Delta(t, r) = 0$ on $I \times [0, \infty)$. -/
def IsSimpleWaveProfileOn (I : Set ℝ) (F G : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ r ≥ 0, simpleWaveDet I F G t r = 0
@[simp, grind =] theorem isSimpleWaveProfileOn_def (I : Set ℝ) (F G : ℝ → ℝ → ℝ) :
    IsSimpleWaveProfileOn I F G ↔ ∀ t ∈ I, ∀ r ≥ 0, simpleWaveDet I F G t r = 0 := by rfl

/-- Simple-wave solution of Eq. (6) on $I$ (Definition 2, lines 226–230). -/
def IsSimpleWaveSolOn (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsColdPlasmaSolOn d I V E ∧ ∃ F G : ℝ → ℝ → ℝ,
    ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0) ∧
    ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0) ∧
    (∀ t ∈ I, ∀ x, V t x = radialField (F t) x ∧ E t x = radialField (G t) x) ∧
    IsSimpleWaveProfileOn I F G
@[simp, grind =] theorem isSimpleWaveSolOn_def (d : ℕ) (I : Set ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSimpleWaveSolOn d I V E ↔
      IsColdPlasmaSolOn d I V E ∧ ∃ F G : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0) ∧
        (∀ t ∈ I, ∀ x, V t x = radialField (F t) x ∧ E t x = radialField (G t) x) ∧
        IsSimpleWaveProfileOn I F G := by rfl

/-- Spatial simple-wave determinant $F_0(r)(1 - d G_0(r)) F_0'(r) + (F_0(r)^2 + G_0(r)) G_0'(r)$. -/
def simpleWaveInitDet (d : ℕ) (F₀ G₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  F₀ r * (1 - (d : ℝ) * G₀ r) * derivWithin F₀ (Ici 0) r +
    (F₀ r ^ 2 + G₀ r) * derivWithin G₀ (Ici 0) r
theorem simpleWaveInitDet_def (d : ℕ) (F₀ G₀ : ℝ → ℝ) (r : ℝ) :
    simpleWaveInitDet d F₀ G₀ r =
      F₀ r * (1 - (d : ℝ) * G₀ r) * derivWithin F₀ (Ici 0) r +
        (F₀ r ^ 2 + G₀ r) * derivWithin G₀ (Ici 0) r := by rfl

/-- Initial data $(F_0, G_0)$ satisfying the simple-wave compatibility relation on $[0, \infty)$. -/
def IsSimpleWaveInitData (d : ℕ) (F₀ G₀ : ℝ → ℝ) : Prop :=
  ∀ r ≥ 0, simpleWaveInitDet d F₀ G₀ r = 0
@[simp, grind =] theorem isSimpleWaveInitData_def (d : ℕ) (F₀ G₀ : ℝ → ℝ) :
    IsSimpleWaveInitData d F₀ G₀ ↔ ∀ r ≥ 0, simpleWaveInitDet d F₀ G₀ r = 0 := by rfl

/-- Along `IsPolarColdPlasmaSolOn`, `simpleWaveDet` reduces spatially to `simpleWaveInitDet`. -/
theorem simpleWaveDet_eq_of_polarSol {d : ℕ} {I : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hpol : IsPolarColdPlasmaSolOn d I F G) {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    simpleWaveDet I F G t r = simpleWaveInitDet d (F t) (G t) r := by
  have hGeq := hpol.2.2.1 t ht r hr; have hFeq := hpol.2.2.2 t ht r hr
  rw [simpleWaveDet_def, simpleWaveInitDet_def]
  linear_combination derivWithin (F t) (Ici 0) r * hGeq - derivWithin (G t) (Ici 0) r * hFeq

/-- Radially constant profiles satisfy `IsSimpleWaveProfileOn I F G`. -/
theorem isSimpleWaveProfileOn_of_const_rad {I : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hconst : ∀ t ∈ I, ∀ r ≥ 0, F t r = F t 0 ∧ G t r = G t 0) :
    IsSimpleWaveProfileOn I F G := fun t ht r hr ↦ by
  have hF0 : derivWithin (F t) (Ici 0) r = 0 := by
    rw [derivWithin_congr (fun ρ hρ ↦ (hconst t ht ρ hρ).1) (hconst t ht r hr).1]
    exact (hasDerivWithinAt_const r (Ici 0) (F t 0)).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hG0 : derivWithin (G t) (Ici 0) r = 0 := by
    rw [derivWithin_congr (fun ρ hρ ↦ (hconst t ht ρ hρ).2) (hconst t ht r hr).2]
    exact (hasDerivWithinAt_const r (Ici 0) (G t 0)).derivWithin (uniqueDiffOn_Ici 0 r hr)
  simp [simpleWaveDet_def, hF0, hG0]

/-- Every radial affine cold-plasma solution with $C^1(I \times [0, \infty))$ profiles in dimension
$d \ge 1$ is a simple-wave solution (`IsSimpleWaveSolOn`). -/
theorem isSimpleWaveSolOn_of_isAffineColdPlasmaSolOn_radialField
    {d : ℕ} {I : Set ℝ} {F G : ℝ → ℝ → ℝ} (hd : 1 ≤ d)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (haff : IsAffineColdPlasmaSolOn d I (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t))) :
    IsSimpleWaveSolOn d I (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) := by
  rcases haff with ⟨hcp, hlin⟩
  have hconst := (isAffineFieldOn_radialField_iff hd
    (fun t ht ↦ (contDiffOn_slice_right hF ht).continuousOn)
    (fun t ht ↦ (contDiffOn_slice_right hG ht).continuousOn)).mp hlin
  exact ⟨hcp, F, G, hF, hG, fun _ _ _ ↦ ⟨rfl, rfl⟩, isSimpleWaveProfileOn_of_const_rad hconst⟩

/-- Any $C^1$ profile pair satisfying $F(t, r) = \Psi(G(t, r))$ for differentiable $\Psi$ has
vanishing `simpleWaveDet I F G t r`. -/
theorem simpleWaveDet_eq_zero_of_comp {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ} (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (hΨ : Differentiable ℝ Ψ) (hFG : ∀ t ∈ I, ∀ r ≥ 0, F t r = Ψ (G t r))
    {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) : simpleWaveDet I F G t r = 0 := by
  have hGt : HasDerivWithinAt (fun s ↦ G s r) (derivWithin (fun s ↦ G s r) I t) I t := by
    have h := hasDerivWithinAt_time_of_contDiffOn hG ht hr
    rwa [← derivWithin_time_eq_fderivWithin hI hG ht hr] at h
  have hGr : HasDerivWithinAt (G t) (derivWithin (G t) (Ici 0) r) (Ici 0) r := by
    have h := hasDerivWithinAt_rad_of_contDiffOn hG ht hr
    rwa [← derivWithin_rad_eq_fderivWithin hG ht hr] at h
  have hFt : derivWithin (fun s ↦ F s r) I t =
      deriv Ψ (G t r) * derivWithin (fun s ↦ G s r) I t :=
    (((hΨ (G t r)).hasDerivAt.comp_hasDerivWithinAt t hGt).congr
      (fun s hs ↦ hFG s hs r hr) (hFG t ht r hr)).derivWithin (hI t ht)
  have hFr : derivWithin (F t) (Ici 0) r =
      deriv Ψ (G t r) * derivWithin (G t) (Ici 0) r :=
    (((hΨ (G t r)).hasDerivAt.comp_hasDerivWithinAt r hGr).congr
      (fun ρ hρ ↦ hFG t ht ρ hρ) (hFG t ht r hr)).derivWithin (uniqueDiffOn_Ici 0 r hr)
  rw [simpleWaveDet_def, hFt, hFr]; ring

/-- Functional dependence $F(t, r) = \Psi(G(t, r))$ with differentiable $\Psi$ implies
`IsSimpleWaveProfileOn I F G`. -/
theorem isSimpleWaveProfileOn_of_comp {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ} (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (hΨ : Differentiable ℝ Ψ) (hFG : ∀ t ∈ I, ∀ r ≥ 0, F t r = Ψ (G t r)) :
    IsSimpleWaveProfileOn I F G := fun _ ht _ hr ↦ simpleWaveDet_eq_zero_of_comp hI hG hΨ hFG ht hr

/-- Any polar cold-plasma solution $(F, G)$ on $I$ satisfying $F(t, r) = \Psi(G(t, r))$ induces a
radial simple-wave solution `IsSimpleWaveSolOn`. -/
theorem isSimpleWaveSolOn_radialField_of_comp {d : ℕ} {I : Set ℝ} (hd : 1 ≤ d)
    (hI : UniqueDiffOn ℝ I) {F G : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    (hΨ : Differentiable ℝ Ψ) (hFG : ∀ t ∈ I, ∀ r ≥ 0, F t r = Ψ (G t r)) :
    IsSimpleWaveSolOn d I (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) :=
  ⟨(isColdPlasmaSolOn_radialField_iff hd hI hpol.1 hpol.2.1).mpr hpol, F, G, hpol.1, hpol.2.1,
    fun _ _ _ ↦ ⟨rfl, rfl⟩, isSimpleWaveProfileOn_of_comp hI hpol.2.1 hΨ hFG⟩

/-! ### Benchmark Witnesses on Intended Carriers -/

/-- Non-affine admissible initial data $(0, -r^2)$ satisfy `IsInitialData d` with $n_0 > 0$
while violating `IsSimpleWaveInitData d`. -/
theorem isInitialData_zero_neg_sq_and_not_simpleWave (d : ℕ) :
    IsInitialData d (fun _ ↦ 0) (fun r ↦ -r ^ 2) ∧
      ¬ IsSimpleWaveInitData d (fun _ ↦ 0) (fun r ↦ -r ^ 2) := by
  have hderiv : ∀ r ≥ (0 : ℝ), derivWithin (fun s : ℝ ↦ -s ^ 2) (Ici 0) r = -2 * r := fun r hr ↦ by
    have hd : HasDerivWithinAt (fun s : ℝ ↦ -s ^ 2) (-(2 * r ^ (2 - 1))) (Ici 0) r :=
      (hasDerivAt_pow 2 r).fun_neg.hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 r hr)]; ring
  refine ⟨⟨contDiff_const.contDiffOn, (contDiff_id.pow 2).neg.contDiffOn, fun r hr ↦ ?_⟩, ?_⟩
  · rw [radialDensityProfile_def, radialDivProfile_def, hderiv r hr]
    have hnn : 0 ≤ ((d : ℝ) + 2) * r ^ 2 := by positivity
    linarith
  · intro hsw; have h1 := hsw 1 zero_le_one
    rw [simpleWaveInitDet_def, hderiv 1 zero_le_one] at h1; norm_num at h1

/-- Stationary equilibrium $(F, G) = (0, 0)$ ($n \equiv 1$, $\Phi \equiv 0$,
$\mathbf{V} = \mathbf{E} = 0$) simultaneously inhabits `IsPolarColdPlasmaSolOn`,
`IsAffineColdPlasmaSolOn`, `IsSimpleWaveSolOn`, and `IsEulerPoissonSolOn` in every dimension
$d \ge 1$. -/
theorem stationaryEquilibrium_solutions (d : ℕ) (hd : 1 ≤ d) :
    IsPolarColdPlasmaSolOn d univ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
    IsAffineColdPlasmaSolOn d univ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
    IsSimpleWaveSolOn d univ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
    IsEulerPoissonSolOn d 1 1 univ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hpol : IsPolarColdPlasmaSolOn d univ (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [isPolarColdPlasmaSolOn_const_rad_iff]
    exact ⟨contDiff_const.contDiffOn, contDiff_const.contDiffOn,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hrad_pt : radialField (d := d) (fun _ ↦ 0) = 0 := by ext x i; simp
  have hrad0 : (fun _ : ℝ ↦ radialField (d := d) (fun _ ↦ 0)) = fun _ _ ↦ 0 := by ext t x i; simp
  have haff : IsAffineColdPlasmaSolOn d univ (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [← hrad0, isAffineColdPlasmaSolOn_radialField_iff hd uniqueDiffOn_univ
      contDiff_const.contDiffOn contDiff_const.contDiffOn]
    exact ⟨hpol, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have hsw : IsSimpleWaveSolOn d univ (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [← hrad0]
    exact isSimpleWaveSolOn_of_isAffineColdPlasmaSolOn_radialField hd
      contDiff_const.contDiffOn contDiff_const.contDiffOn (hrad0.symm ▸ haff)
  have hep := isEulerPoissonSolOn_radialField uniqueDiffOn_univ convex_univ hpol
    contDiff_const.contDiffOn
  have hn1 : (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
      1 - euclideanDiv (radialField (fun _ ↦ (0 : ℝ))) x) = fun _ _ ↦ 1 := by
    ext t x; simp [hrad_pt]
  have hpot0 : (fun _ : ℝ ↦ radialPotential (d := d) (fun _ ↦ 0)) = fun _ _ ↦ 0 := by
    ext t x; simp [radialPotential_def]
  rw [hn1, hpot0, hrad0] at hep
  exact ⟨hpol, haff, hsw, hep⟩

end PDESystemsAndReductions

end

end Papers.arxiv_2201_11099
