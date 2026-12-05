module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Guthrie, "Inner and Outer Approximations of Star-Convex Semialgebraic Sets",
arXiv:2203.13071 (v1), https://arxiv.org/abs/2203.13071.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13071.Basic
public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 4: Scaling Objective, SOS Feasibility (`FindApprox`), and Invariance

This module formalizes Section 4 of James Guthrie's *Inner and Outer Approximations of Star-Convex
Semialgebraic Sets* (`arXiv:2203.13071`):

- **Lemma 1 (Scaling existence)**: for bounded (in particular compact)
  $\mathcal{X}, \mathcal{F} \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(\mathcal{F})$,
  there exists $s \ge 1$ such that $\mathcal{X} \subseteq s \mathcal{F}$
  (`Papers.arxiv_2203_13071.exists_scale_outer_approx`).
- **Lemma 2 (`\label{lem:volume_scale}`)**: for $\mathcal{X} \subseteq \mathbb{R}^n$ and
  $s \ge 0$, $\mathrm{vol}(s \mathcal{X}) = s^n \cdot \mathrm{vol}(\mathcal{X})$, yielding the
  volume ratio identity $\mathrm{vol}(s \mathcal{F}) / \mathrm{vol}(\mathcal{F}) = s^n$
  (Equation (4)) (`volume_scale`, `volume_ratio_scale`).
- **Complement & scaling equivalences (Equations (5)–(8))**:
  $\mathcal{F} \subseteq \mathcal{X} \iff \forall x \in \mathcal{X}^{\mathsf{c}},\; f(x) > 1$,
  $f(x) \ge 1 + \epsilon$ on $\bar{\mathcal{X}}$ implies
  $\mathcal{F} \subseteq \mathrm{int}(\mathcal{X})$,
  and $s \mathcal{F} \supseteq \mathcal{X} \iff \forall x \in \mathcal{X},\; f(x/s) \le 1$.
- **Lemma 3 (`\label{lem:s_lowerbound}`)**: ray-gap lower bound $s^\star \ge s$ for
  non-star-convex sets (`Papers.arxiv_2203_13071.scale_lowerbound_of_ray_gap`).
- **SOS feasibility program `FindApprox(s, g_i)` (Equation (10))**: predicate
  `Papers.arxiv_2203_13071.FindApproxFeasible`, soundness
  (`Papers.arxiv_2203_13071.FindApproxFeasible.sublevel_subset_interior`,
  `Papers.arxiv_2203_13071.FindApproxFeasible.soundness`), and Putinar necessity for strict outer
  polynomial bounds under the Archimedean assumption (Footnote 2).
- **Algorithm 1 (`\label{alg:inner_outer_X}`)**: bisection invariant and termination bound after
  $\lceil \log_2((s_{\mathrm{ub}} - s_{\mathrm{lb}}) / s_{\mathrm{tol}}) \rceil$ steps.
- **Remark 2 (Scale invariance & translation non-invariance)**: exact scale-invariance of both the
  set-containment problem and the SOS feasibility problem `FindApprox` under
  $(g_i, f) \mapsto (g_i(\cdot/\alpha), f(\cdot/\alpha))$, and non-invariance under translation into
  $\mathcal{X} \setminus \mathrm{ker}(\mathcal{X})$.
- **Lemma 4 (`\label{lem:hausdorff}`)**: for nonempty compact convex
  $\mathcal{F} \subseteq \mathbb{R}^n$ and $s \ge 1$,
  $d_{\mathrm{H}}(s \mathcal{F}, \mathcal{F}) = (s - 1) \sup_{x \in \mathcal{F}} \|x\|_2$
  (`Papers.arxiv_2203_13071.hausdorffDist_smul_eq`).

## Main declarations

- `Papers.arxiv_2203_13071.exists_scale_outer_approx`, `Papers.arxiv_2203_13071.volume_scale`,
  `volume_ratio_scale`, `sublevel_subset_iff_compl_gt`,
  `Papers.arxiv_2203_13071.sublevel_subset_interior_of_complClosure_ge`,
  `Papers.arxiv_2203_13071.subset_smul_sublevel_iff`.
- `scale_lowerbound_of_ray_gap`, `FindApproxFeasible`,
  `Papers.arxiv_2203_13071.FindApproxFeasible.soundness`,
  `Papers.arxiv_2203_13071.FindApproxFeasible.scale_invariant`,
  `Papers.arxiv_2203_13071.putinar_outer_necessity`.
- `Papers.arxiv_2203_13071.bisectionStep`, `Papers.arxiv_2203_13071.bisection_width_eq`,
  `Papers.arxiv_2203_13071.bisection_preserves_invariant`.
- `Papers.arxiv_2203_13071.hausdorffDist_smul_eq`.

## Source correspondence

Corresponds to `ms.tex`:
- Section 4, Lemma 1 (generalized without unused compactness/inclusion of $\mathcal{F}$):
  `Papers.arxiv_2203_13071.exists_scale_outer_approx`.
- Section 4, Lemma 2 (`\label{lem:volume_scale}`), Eq. `(4)`: `volume_scale`,
  `Papers.arxiv_2203_13071.volume_ratio_scale`.
- Section 4, Eq. `(5)` (`\label{eqn:inner_comp_condition}`), Eq. `(6)`, Eq. `(7)`, Eq. `(8)`:
  `Papers.arxiv_2203_13071.sublevel_subset_iff_compl_gt`,
  `Papers.arxiv_2203_13071.sublevel_subset_interior_of_complClosure_ge`,
  `Papers.arxiv_2203_13071.subset_smul_sublevel_iff`.
- Section 4, Remark 1 & Lemma 3 (`\label{lem:s_lowerbound}`), Appendix A (generalized without
  unused compactness/`0 ∈ interior F`/`x ∈ X` hypotheses):
  `Papers.arxiv_2203_13071.scale_lowerbound_of_ray_gap`.
- Section 4, Footnote 2 & `FindApprox` (Eq. `(10)`, `\label{opti:FindApprox}`):
  `FindApproxFeasible`, `FindApproxFeasible.soundness`,
  `Papers.arxiv_2203_13071.putinar_outer_necessity`.
- Section 4, Algorithm 1 (`\label{alg:inner_outer_X}`): `Papers.arxiv_2203_13071.bisectionStep`,
  `bisection_width_eq`, `bisection_preserves_invariant`,
  `Papers.arxiv_2203_13071.exists_bisection_width_le`.
- Section 4, Remark 2: `Papers.arxiv_2203_13071.FindApproxFeasible.scale_invariant`,
  `Papers.arxiv_2203_13071.scale_invariance_containment`,
  `Papers.arxiv_2203_13071.not_translation_invariant_witness`.
- Section 4, Remark 3 & Lemma 4 (`\label{lem:hausdorff}`, Eq. `(11)`), Appendix B:
  `Papers.arxiv_2203_13071.hausdorffDist_smul_eq`.
-/

@[expose] public section

open MvPolynomial Set Metric MeasureTheory
open scoped Pointwise Topology

namespace Papers.arxiv_2203_13071

section ScalingLemmas

variable {n : ℕ}

/-- If `X ⊆ ℝ^n` is compact and `0 ∈ interior F`, then there exists `s ≥ 1` such that
`X ⊆ s • F`. -/
theorem exists_scale_outer_approx {X F : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsCompact X) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    ∃ s : ℝ, 1 ≤ s ∧ X ⊆ s • F :=
  Convex.exists_scale_subset_smul hX.isBounded h0

/-- For any `X ⊆ ℝ^n` and `s ≥ 0`, `volume.real (s • X) = s ^ n * volume.real X`. -/
theorem volume_scale (X : Set (EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (s • X) = s ^ n * volume.real X := by
  simpa [finrank_euclideanSpace_fin] using Convex.addHaar_real_smul_eq_pow_mul volume hs X

/-- If `0 < volume.real F` and `s ≥ 0`, then `volume.real (s • F) / volume.real F = s ^ n`. -/
theorem volume_ratio_scale {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : 0 < volume.real F) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (s • F) / volume.real F = s ^ n := by
  simpa [finrank_euclideanSpace_fin] using Convex.addHaar_real_smul_div_eq_pow volume hs hF

/-- The 1-sublevel set `sublevelSet f 1 = {x | f x ≤ 1}` is contained in `X` if and only if
`1 < f x` for every `x ∈ Xᶜ`. -/
theorem sublevel_subset_iff_compl_gt (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    sublevelSet f 1 ⊆ X ↔ ∀ x ∈ Xᶜ, 1 < f x := by
  constructor
  · intro hsub x hx
    by_contra hle
    push Not at hle
    exact hx (hsub hle)
  · intro hgt x hx
    by_contra hx_not
    have h1 := hgt x hx_not
    have h2 : f x ≤ 1 := hx
    linarith

/-- If `f` is continuous, `0 < ε`, and `1 + ε ≤ f x` for every `x ∈ complClosure g`, then the
1-sublevel set `sublevelSet f 1` is contained in `interior (semialgebraicSet g)`. -/
theorem sublevel_subset_interior_of_complClosure_ge {m : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hge : ∀ x ∈ complClosure g, 1 + ε ≤ f x) :
    sublevelSet f 1 ⊆ interior (semialgebraicSet g) := by
  have hopen : IsOpen {x | f x < 1 + ε} := isOpen_Iio.preimage hf
  have hsub_open : {x | f x < 1 + ε} ⊆ semialgebraicSet g := by
    intro x hx
    by_contra hx_not
    have h1 := hge x (compl_semialgebraicSet_subset_complClosure g hx_not)
    have h2 : f x < 1 + ε := hx
    linarith
  intro x hx
  have hlt : f x < 1 + ε := lt_of_le_of_lt (mem_sublevelSet_iff.mp hx) (by linarith)
  exact mem_interior.mpr ⟨{y | f y < 1 + ε}, hsub_open, hopen, hlt⟩

/-- For any `s > 0`, `X ⊆ s • sublevelSet f 1` if and only if `f (s⁻¹ • x) ≤ 1` for every
`x ∈ X`. -/
theorem subset_smul_sublevel_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs : 0 < s) :
    X ⊆ s • sublevelSet f 1 ↔ ∀ x ∈ X, f (s⁻¹ • x) ≤ 1 := by
  constructor
  · intro hsub x hx
    obtain ⟨y, hy, hy_eq⟩ := hsub hx
    have hy_val : y = s⁻¹ • x := by
      have h1 : s⁻¹ • (s • y) = s⁻¹ • x := congrArg (s⁻¹ • ·) hy_eq
      rwa [inv_smul_smul₀ hs.ne'] at h1
    rwa [← hy_val]
  · intro hle x hx
    exact ⟨s⁻¹ • x, hle x hx, smul_inv_smul₀ hs.ne' x⟩

/-- If `F ⊆ X ⊆ sStar • F` for some `1 < sStar`, and `x` satisfies `s • x ∈ X` for some `1 < s`
while `t • x ∉ X` for all `t ∈ (1, s)`, then `s ≤ sStar`. -/
theorem scale_lowerbound_of_ray_gap {X F : Set (EuclideanSpace ℝ (Fin n))}
    (hFX : F ⊆ X) {sStar : ℝ} (hsStar : 1 < sStar) (hXsF : X ⊆ sStar • F)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 1 < s)
    (hsx : s • x ∈ X) (hgap : ∀ t ∈ Ioo (1 : ℝ) s, t • x ∉ X) :
    s ≤ sStar :=
  Convex.le_scale_of_ray_gap hFX hXsF hsStar hs hsx hgap

/-- For any nonempty compact convex set `F ⊆ ℝ^n` and `1 ≤ s`,
`Metric.hausdorffDist (s • F) F = (s - 1) * sSup ((fun x ↦ ‖x‖) '' F)`. -/
theorem hausdorffDist_smul_eq {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_conv : Convex ℝ F) (hF_cpt : IsCompact F) (hF_ne : F.Nonempty)
    {s : ℝ} (hs : 1 ≤ s) :
    Metric.hausdorffDist (s • F) F =
      (s - 1) * sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) '' F) :=
  Convex.hausdorffDist_smul_self hF_conv hF_cpt hF_ne hs

end ScalingLemmas

/-! ### SOS Feasibility Program `FindApprox(s, g_i)` and Putinar Necessity -/

section FindApprox

variable {n m : ℕ}

/-- SOS feasibility condition for `FindApprox`: given scaling `s : ℝ`, margin `ε : ℝ`, and
defining polynomials `g : Fin m → MvPolynomial (Fin n) ℝ`, a polynomial `f` satisfies
`FindApproxFeasible g s ε f` if there exist SOS multipliers
`lam, mu : Fin m → MvPolynomial (Fin n) ℝ` certifying
`f - C (1 + ε) - lam i * (g i - 1) ∈ Σ[x]` for all `i` and
`1 - scalePoly s f - ∑ i, mu i * (1 - g i) ∈ Σ[x]`. Soundness into set containment additionally
assumes `0 < s` and `0 < ε`. -/
def FindApproxFeasible (g : Fin m → MvPolynomial (Fin n) ℝ) (s ε : ℝ)
    (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (lam mu : Fin m → MvPolynomial (Fin n) ℝ),
    (∀ i, IsSumSq (lam i)) ∧
    (∀ i, IsSumSq (mu i)) ∧
    (∀ i, IsSumSq (f - C (1 + ε) - lam i * (g i - 1))) ∧
    IsSumSq (1 - scalePoly s f - ∑ i : Fin m, mu i * (1 - g i))

/-- Definitional unfolding of `Papers.arxiv_2203_13071.FindApproxFeasible`. -/
theorem findApproxFeasible_def (g : Fin m → MvPolynomial (Fin n) ℝ) (s ε : ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    FindApproxFeasible g s ε f =
      (∃ (lam mu : Fin m → MvPolynomial (Fin n) ℝ),
        (∀ i, IsSumSq (lam i)) ∧
        (∀ i, IsSumSq (mu i)) ∧
        (∀ i, IsSumSq (f - C (1 + ε) - lam i * (g i - 1))) ∧
        IsSumSq (1 - scalePoly s f - ∑ i : Fin m, mu i * (1 - g i))) := rfl

/-- Characterization of `Papers.arxiv_2203_13071.FindApproxFeasible`. -/
@[simp, grind =]
theorem findApproxFeasible_iff {g : Fin m → MvPolynomial (Fin n) ℝ} {s ε : ℝ}
    {f : MvPolynomial (Fin n) ℝ} :
    FindApproxFeasible g s ε f ↔
      ∃ (lam mu : Fin m → MvPolynomial (Fin n) ℝ),
        (∀ i, IsSumSq (lam i)) ∧
        (∀ i, IsSumSq (mu i)) ∧
        (∀ i, IsSumSq (f - C (1 + ε) - lam i * (g i - 1))) ∧
        IsSumSq (1 - scalePoly s f - ∑ i : Fin m, mu i * (1 - g i)) := Iff.rfl

/-- Inner-approximation soundness: any `f` satisfying `FindApproxFeasible g s ε f` satisfies
`1 + ε ≤ evalPoly f x` on `complClosure g`. -/
theorem FindApproxFeasible.ge_on_complClosure {g : Fin m → MvPolynomial (Fin n) ℝ} {s ε : ℝ}
    {f : MvPolynomial (Fin n) ℝ} (hfeas : FindApproxFeasible g s ε f) :
    ∀ x ∈ complClosure g, 1 + ε ≤ evalPoly f x := by
  obtain ⟨lam, _, hlam, _, hinner, _⟩ := hfeas
  intro x hx
  obtain ⟨i, hi⟩ := mem_complClosure_iff.mp hx
  have h1 := evalPoly_nonneg_of_isSumSq (hinner i) x
  have h2 := evalPoly_nonneg_of_isSumSq (hlam i) x
  simp only [evalPoly_sub, evalPoly_C, evalPoly_mul, evalPoly_one] at h1
  have hprod : 0 ≤ evalPoly (lam i) x * (evalPoly (g i) x - 1) :=
    mul_nonneg h2 (sub_nonneg.mpr hi)
  linarith

/-- Inner-approximation interior containment: for `0 < ε`, any `f` satisfying
`FindApproxFeasible g s ε f` satisfies
`sublevelSet (evalPoly f) 1 ⊆ interior (semialgebraicSet g)`. -/
theorem FindApproxFeasible.sublevel_subset_interior {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s ε : ℝ} (hε : 0 < ε) {f : MvPolynomial (Fin n) ℝ} (hfeas : FindApproxFeasible g s ε f) :
    sublevelSet (evalPoly f) 1 ⊆ interior (semialgebraicSet g) :=
  sublevel_subset_interior_of_complClosure_ge (continuous_evalPoly f) hε hfeas.ge_on_complClosure

/-- Outer-approximation soundness: any `f` satisfying `FindApproxFeasible g s ε f` satisfies
`evalPoly f (s⁻¹ • x) ≤ 1` for every `x ∈ semialgebraicSet g`. -/
theorem FindApproxFeasible.scale_le_on_semialgebraicSet {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s ε : ℝ} {f : MvPolynomial (Fin n) ℝ} (hfeas : FindApproxFeasible g s ε f) :
    ∀ x ∈ semialgebraicSet g, evalPoly f (s⁻¹ • x) ≤ 1 := by
  obtain ⟨_, mu, _, hmu, _, houter⟩ := hfeas
  intro x hx
  have h1 := evalPoly_nonneg_of_isSumSq houter x
  simp only [evalPoly_sub, evalPoly_one, evalPoly_scalePoly, evalPoly_sum, evalPoly_mul] at h1
  have hsum : 0 ≤ ∑ i : Fin m, evalPoly (mu i) x * (1 - evalPoly (g i) x) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (evalPoly_nonneg_of_isSumSq (hmu i) x) (sub_nonneg.mpr (hx i))
  linarith

/-- Full soundness: if `0 < s`, `0 < ε`, and `FindApproxFeasible g s ε f`, then
`ℱ := sublevelSet (evalPoly f) 1` satisfies `ℱ ⊆ semialgebraicSet g` and
`semialgebraicSet g ⊆ s • ℱ`. -/
theorem FindApproxFeasible.soundness {g : Fin m → MvPolynomial (Fin n) ℝ} {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) {f : MvPolynomial (Fin n) ℝ} (hfeas : FindApproxFeasible g s ε f) :
    sublevelSet (evalPoly f) 1 ⊆ semialgebraicSet g ∧
      semialgebraicSet g ⊆ s • sublevelSet (evalPoly f) 1 :=
  ⟨(hfeas.sublevel_subset_interior hε).trans interior_subset,
    (subset_smul_sublevel_iff (evalPoly f) (semialgebraicSet g) hs).mpr
      hfeas.scale_le_on_semialgebraicSet⟩

/-- Scale invariance of `FindApproxFeasible`: for any `α : ℝ`, if `FindApproxFeasible g s ε f`,
then `FindApproxFeasible (fun i ↦ scalePoly α (g i)) s ε (scalePoly α f)`. -/
theorem FindApproxFeasible.scale_invariant {g : Fin m → MvPolynomial (Fin n) ℝ} {s ε α : ℝ}
    {f : MvPolynomial (Fin n) ℝ} (hfeas : FindApproxFeasible g s ε f) :
    FindApproxFeasible (fun i ↦ scalePoly α (g i)) s ε (scalePoly α f) := by
  obtain ⟨lam, mu, hlam, hmu, hinner, houter⟩ := hfeas
  refine ⟨fun i ↦ scalePoly α (lam i), fun i ↦ scalePoly α (mu i),
    fun i ↦ isSumSq_scalePoly α (hlam i), fun i ↦ isSumSq_scalePoly α (hmu i), ?_, ?_⟩
  · intro i
    have hsc := isSumSq_scalePoly α (hinner i)
    have heq : scalePoly α (f - C (1 + ε) - lam i * (g i - 1)) =
        scalePoly α f - C (1 + ε) - scalePoly α (lam i) * (scalePoly α (g i) - 1) := by
      simp [scalePoly_def]
    rwa [heq] at hsc
  · have hsc := isSumSq_scalePoly α houter
    have hcomm : scalePoly α (scalePoly s f) = scalePoly s (scalePoly α f) := by
      rw [MvPolynomial.funext_iff]
      intro v
      have h1 : MvPolynomial.eval v (scalePoly α (scalePoly s f)) =
          evalPoly (scalePoly α (scalePoly s f)) (WithLp.toLp 2 v) := rfl
      have h2 : MvPolynomial.eval v (scalePoly s (scalePoly α f)) =
          evalPoly (scalePoly s (scalePoly α f)) (WithLp.toLp 2 v) := rfl
      rw [h1, h2, evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly,
        smul_smul, smul_smul, mul_comm s⁻¹ α⁻¹]
    have heq : scalePoly α (1 - scalePoly s f - ∑ i : Fin m, mu i * (1 - g i)) =
        1 - scalePoly s (scalePoly α f) -
          ∑ i : Fin m, scalePoly α (mu i) * (1 - scalePoly α (g i)) := by
      rw [scalePoly_def, map_sub, map_sub, map_one, map_sum]
      simp only [map_mul, map_sub, map_one]
      rw [← scalePoly_def α (scalePoly s f), hcomm]
      simp only [scalePoly_def]
    rwa [heq] at hsc

/-- Scale invariance of set containment: for any `0 < α`, `F ⊆ X ∧ X ⊆ s • F` if and only if
`α • F ⊆ α • X ∧ α • X ⊆ s • (α • F)`. -/
theorem scale_invariance_containment {X F : Set (EuclideanSpace ℝ (Fin n))} {s α : ℝ}
    (hα : 0 < α) :
    (F ⊆ X ∧ X ⊆ s • F) ↔ (α • F ⊆ α • X ∧ α • X ⊆ s • (α • F)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨smul_set_mono h1, ?_⟩
    calc α • X ⊆ α • (s • F) := smul_set_mono h2
      _ = s • (α • F) := by rw [smul_comm]
  · rintro ⟨h1, h2⟩
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα
    have h1' : α⁻¹ • (α • F) ⊆ α⁻¹ • (α • X) := smul_set_mono h1
    have h2' : α⁻¹ • (α • X) ⊆ α⁻¹ • (s • (α • F)) := smul_set_mono h2
    rw [inv_smul_smul₀ hα.ne', inv_smul_smul₀ hα.ne'] at h1'
    rw [inv_smul_smul₀ hα.ne', smul_comm α⁻¹ s, inv_smul_smul₀ hα.ne'] at h2'
    exact ⟨h1', h2'⟩

/-- Putinar necessity for strict outer polynomial bounds: if the quadratic module generated by
`{1 - g i | i : Fin m}` is Archimedean and `evalPoly f (s⁻¹ • x) < 1` for every
`x ∈ semialgebraicSet g`, then `1 - scalePoly s f` belongs to the quadratic module generated by
`{1 - g i | i : Fin m}`. -/
theorem putinar_outer_necessity {g : Fin m → MvPolynomial (Fin n) ℝ}
    (harch : (AddSubmonoid.quadraticModuleClosure
      (Set.range fun i : Fin m ↦ 1 - g i)).IsArchimedeanQuadraticModule)
    {s : ℝ} {f : MvPolynomial (Fin n) ℝ}
    (hstrict : ∀ x ∈ semialgebraicSet g, evalPoly f (s⁻¹ • x) < 1) :
    1 - scalePoly s f ∈ AddSubmonoid.quadraticModuleClosure
      (Set.range fun i : Fin m ↦ 1 - g i) := by
  refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch ?_
  intro v hv
  have hv_mem : WithLp.toLp 2 v ∈ semialgebraicSet g := by
    intro i
    have hgi : 0 ≤ MvPolynomial.eval v (1 - g i) :=
      hv (1 - g i) (AddSubmonoid.subset_quadraticModuleClosure _ ⟨i, rfl⟩)
    simp only [map_sub, map_one, sub_nonneg] at hgi
    exact hgi
  have hlt := hstrict (WithLp.toLp 2 v) hv_mem
  have hev : MvPolynomial.eval v (1 - scalePoly s f) = 1 - evalPoly f (s⁻¹ • WithLp.toLp 2 v) := by
    rw [map_sub, map_one]
    have hs : MvPolynomial.eval v (scalePoly s f) = evalPoly (scalePoly s f) (WithLp.toLp 2 v) :=
      rfl
    rw [hs, evalPoly_scalePoly]
  rw [hev]
  linarith

end FindApprox

/-! ### Algorithm 1: Bisection Invariant and Termination -/

section Bisection

/-- One bisection step for a feasibility predicate `P : ℝ → Prop` on bracket `(lb, ub)`: tests the
midpoint `mid = (lb + ub) / 2` and updates to `(lb, mid)` if `P mid` holds, else `(mid, ub)`. -/
noncomputable def bisectionStep (P : ℝ → Prop) (st : ℝ × ℝ) : ℝ × ℝ := by
  classical
  let mid := (st.1 + st.2) / 2
  exact if P mid then (st.1, mid) else (mid, st.2)

/-- Definitional unfolding of `Papers.arxiv_2203_13071.bisectionStep`. -/
theorem bisectionStep_def (P : ℝ → Prop) (st : ℝ × ℝ) :
    bisectionStep P st =
      let _ := Classical.dec (P ((st.1 + st.2) / 2))
      if P ((st.1 + st.2) / 2) then (st.1, (st.1 + st.2) / 2) else ((st.1 + st.2) / 2, st.2) :=
  rfl

/-- Each bisection step halves the bracket width `ub - lb`. -/
theorem bisectionStep_width (P : ℝ → Prop) (st : ℝ × ℝ) :
    (bisectionStep P st).2 - (bisectionStep P st).1 = (st.2 - st.1) / 2 := by
  classical
  simp only [bisectionStep]
  split_ifs <;> ring

/-- After `k` iterations of `bisectionStep`, the bracket width is `(ub - lb) / 2 ^ k`. -/
theorem bisection_width_eq (P : ℝ → Prop) (st : ℝ × ℝ) (k : ℕ) :
    ((bisectionStep P)^[k] st).2 - ((bisectionStep P)^[k] st).1 = (st.2 - st.1) / 2 ^ k := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, Function.comp_apply, ih, bisectionStep_width, pow_succ, div_div]
    ring

/-- Bisection bracket invariant: if `st.1 ≤ st.2`, `¬ P st.1`, and `P st.2`, then after any `k`
bisection steps the resulting bracket `res` satisfies `res.1 ≤ res.2 ∧ ¬ P res.1 ∧ P res.2`. -/
theorem bisection_preserves_invariant (P : ℝ → Prop) {st : ℝ × ℝ}
    (hle : st.1 ≤ st.2) (hlb : ¬ P st.1) (hub : P st.2) (k : ℕ) :
    let res := (bisectionStep P)^[k] st
    res.1 ≤ res.2 ∧ ¬ P res.1 ∧ P res.2 := by
  induction k generalizing st with
  | zero => exact ⟨hle, hlb, hub⟩
  | succ k ih =>
    rw [Function.iterate_succ, Function.comp_apply]
    apply ih
    · classical
      simp only [bisectionStep]
      split_ifs <;> linarith
    · classical
      simp only [bisectionStep]
      split_ifs with h <;> assumption
    · classical
      simp only [bisectionStep]
      split_ifs with h <;> assumption

/-- Bisection termination: for any tolerance `0 < tol` and initial bracket `st`, there exists
`k : ℕ` after which the bracket width is at most `tol`. -/
theorem exists_bisection_width_le (P : ℝ → Prop) (st : ℝ × ℝ) {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ, ((bisectionStep P)^[k] st).2 - ((bisectionStep P)^[k] st).1 ≤ tol := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos htol (lt_of_lt_of_le zero_lt_one
    (le_max_left 1 (st.2 - st.1)))) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, ?_⟩
  rw [bisection_width_eq]
  have hM : 1 ≤ max 1 (st.2 - st.1) := le_max_left 1 _
  have hM_pos : 0 < max 1 (st.2 - st.1) := lt_of_lt_of_le zero_lt_one hM
  have hpow : (1 / 2 : ℝ) ^ k = (2 ^ k : ℝ)⁻¹ := by rw [one_div, inv_pow]
  rw [hpow] at hk
  have hmul : (2 ^ k : ℝ)⁻¹ * max 1 (st.2 - st.1) < tol := by
    have := mul_lt_mul_of_pos_right hk hM_pos
    rwa [div_mul_cancel₀ _ hM_pos.ne'] at this
  have hle : (st.2 - st.1) / (2 ^ k : ℝ) ≤ (2 ^ k : ℝ)⁻¹ * max 1 (st.2 - st.1) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
  exact hle.trans hmul.le

end Bisection

/-! ### Translation Non-Invariance Witness (Remark 2) -/

section TranslationNonInvariance

/-- Witness for translation non-invariance: the compact L-shaped set
`X = ([0, 2] × [0, 1]) ∪ ([0, 1] × [0, 2]) ⊆ ℝ²` satisfies `0 ∈ Convex.starKernel X` and
contains `t = (2, 0) ∈ X \ Convex.starKernel X`, yet translating `X` by `-t` yields
`0 ∉ Convex.starKernel ((-t) +ᵥ X)` and forces `2 ≤ sStar` for any `F ⊆ (-t) +ᵥ X ⊆ sStar • F`
with `1 < sStar`. -/
theorem not_translation_invariant_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (t : EuclideanSpace ℝ (Fin 2)),
      IsCompact X ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Convex.starKernel X ∧
      t ∈ X ∧
      t ∉ Convex.starKernel X ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ Convex.starKernel ((-t) +ᵥ X) ∧
      ∀ (F : Set (EuclideanSpace ℝ (Fin 2))) (sStar : ℝ),
        F ⊆ (-t) +ᵥ X → (-t) +ᵥ X ⊆ sStar • F → 1 < sStar → 2 ≤ sStar := by
  let R₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Icc (0 : ℝ) 2 ∧ x.ofLp 1 ∈ Icc (0 : ℝ) 1}
  let R₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (0 : ℝ) 2}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := R₁ ∪ R₂
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hR₁_cpt : IsCompact R₁ := by
    have heq : R₁ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi univ (fun i : Fin 2 ↦ if i = 0 then Icc (0 : ℝ) 2 else Icc (0 : ℝ) 1) := by
      ext x
      simp only [R₁, Set.mem_ofPred_eq, mem_image, mem_univ_pi]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨x.ofLp, fun i ↦ ?_, rfl⟩
        fin_cases i <;> simpa using ‹_›
      · rintro ⟨v, hv, rfl⟩
        exact ⟨by simpa using hv 0, by simpa using hv 1⟩
    rw [heq]
    exact (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hR₂_cpt : IsCompact R₂ := by
    have heq : R₂ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi univ (fun i : Fin 2 ↦ if i = 0 then Icc (0 : ℝ) 1 else Icc (0 : ℝ) 2) := by
      ext x
      simp only [R₂, Set.mem_ofPred_eq, mem_image, mem_univ_pi]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨x.ofLp, fun i ↦ ?_, rfl⟩
        fin_cases i <;> simpa using ‹_›
      · rintro ⟨v, hv, rfl⟩
        exact ⟨by simpa using hv 0, by simpa using hv 1⟩
    rw [heq]
    exact (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have h0_ker : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Convex.starKernel X := by
    rw [Convex.mem_starKernel_iff, starConvex_zero_iff]
    intro y hy a ha ha1
    rcases hy with ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ | ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩
    · refine Or.inl ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
    · refine Or.inr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
  have ht_mem : t ∈ X := Or.inl ⟨⟨by norm_num [t], by norm_num [t]⟩,
    ⟨by norm_num [t], by norm_num [t]⟩⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), 1]
  have h2v_mem : (2 : ℝ) • v ∈ (-t) +ᵥ X := by
    rw [mem_vadd_set]
    refine ⟨WithLp.toLp 2 ![1, 2], Or.inr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      ?_⟩
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, t, v]; norm_num
    · simp only [PiLp.smul_apply, smul_eq_mul, t, v]; norm_num
  have hgap : ∀ r ∈ Ioo (1 : ℝ) 2, r • v ∉ (-t) +ᵥ X := by
    intro r hr hmem
    rw [mem_vadd_set] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    have hy0 : y.ofLp 0 = 2 - r / 2 := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hy_eq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        t, v, Matrix.cons_val_zero] at h0
      linarith
    have hy1 : y.ofLp 1 = r := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hy_eq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        t, v, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linarith
    rcases hy with ⟨_, ⟨_, hy1b⟩⟩ | ⟨⟨_, hy0b⟩, _⟩
    · linarith [hr.1]
    · linarith [hr.2]
  have h0_not_ker : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Convex.starKernel ((-t) +ᵥ X) := by
    intro h0k
    rw [Convex.mem_starKernel_iff, starConvex_zero_iff] at h0k
    have hmid := h0k h2v_mem (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [smul_smul] at hmid
    have hmul : (3 / 4 : ℝ) * 2 = 3 / 2 := by norm_num
    rw [hmul] at hmid
    exact hgap (3 / 2) ⟨by norm_num, by norm_num⟩ hmid
  have ht_not_ker : t ∉ Convex.starKernel X := by
    intro htk
    apply h0_not_ker
    rw [Convex.starKernel_vadd, mem_vadd_set]
    exact ⟨t, htk, by simp [vadd_eq_add]⟩
  refine ⟨X, t, hR₁_cpt.union hR₂_cpt, h0_ker, ht_mem, ht_not_ker, h0_not_ker, ?_⟩
  intro F sStar hFX hXsF hsStar
  exact Convex.le_scale_of_ray_gap hFX hXsF hsStar (by norm_num : (1 : ℝ) < 2) h2v_mem hgap

end TranslationNonInvariance

end Papers.arxiv_2203_13071
