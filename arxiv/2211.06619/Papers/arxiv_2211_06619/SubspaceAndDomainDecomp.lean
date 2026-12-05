module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2211_06619.MetricsAndProximal
public import Papers.arxiv_2211_06619.SmoothTruncatedAGM
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Convex.Basic

/-!
# Subspace Methods, Overlapping Domain Decomposition, and Multigrid Equivalence

Formalization of Section 3.7 of Chang, Yang, and Marchesini (`arXiv:2211.06619v1`): nonlinear
conjugate gradient (Polak–Ribière weight, conjugate direction, and iterate update) with exact
degree-8 polynomial line search for the intensity-based Gaussian metric (IGM), two-subdomain
overlapping domain decomposition (nonblind and blind) with ST-AGM and Fourier probe support
constraints, and multigrid feasible-form Parseval equivalence.

## Main declarations

- **Nonlinear conjugate gradient and degree-8 IGM line search**: `polakRibiereBeta`,
  `polakRibiereBeta_def`, `polakRibiereBeta_eq_inner_sub`, `polakRibiereBeta_eq_zero_of_eq`,
  `nlcgDir`, `nlcgDir_def`, `nlcgStep`, `nlcgStep_def`,
  `exists_poly_deg_le_eight_igm_lineSearch`.
- **Two-subdomain overlapping domain decomposition**: `restrictSub`, `restrictSub_def`,
  `restrictSub_apply`, `overlapProjLeft`, `overlapProjLeft_def`, `overlapProjLeft_apply`,
  `overlapProjRight`, `overlapProjRight_def`, `overlapProjRight_apply`, `dd_glue_iff`,
  `dd_stAgm_eq_global`, `dd_blind_stAgm_eq_global`, `fourierSupportSet`, `fourierSupportSet_def`,
  `mem_fourierSupportSet_iff`, `fourierSupportSubmodule`, `fourierSupportSet_eq_carrier`,
  `isClosed_fourierSupportSet`, `convex_fourierSupportSet`.
- **Multigrid feasible-form equivalence and witness**: `mgFeasibleObj`, `mgFeasibleObj_def`,
  `mgFeasibleObj_eq_two_mul_agmObj`, `subspaceAndDomainDecomp_witness`.

## Source correspondence

Formalizes Section 3.7 (`main_arxiv.tex`, lines 1079–1233):
- `\label{NLCG}`, `\label{NLCG-ptycho}` (lines 1079–1121): `polakRibiereBeta`, `nlcgDir`,
  `nlcgStep`, `exists_poly_deg_le_eight_igm_lineSearch`.
- `\label{eq:Ad_def}`, `\label{eq:model-constraint}` and blind DD
  (lines 1127–1213): `restrictSub`, `overlapProjLeft`, `overlapProjRight`, `dd_glue_iff`,
  `dd_stAgm_eq_global`, `dd_blind_stAgm_eq_global`, `fourierSupportSet`, `fourierSupportSubmodule`.
- Multigrid feasible problem (lines 1222–1231): `mgFeasibleObj`, `mgFeasibleObj_eq_two_mul_agmObj`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06619

/-! ### Section 1: Nonlinear Conjugate Gradient and Degree-8 IGM Line Search -/

section NLCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Polak–Ribière conjugate-gradient weight `(‖gCurr‖ ^ 2 - Re⟪gCurr, gPrev⟫) / ‖gPrev‖ ^ 2`. -/
def polakRibiereBeta (gCurr gPrev : E) : ℝ :=
  (‖gCurr‖ ^ 2 - (inner ℂ gCurr gPrev).re) / ‖gPrev‖ ^ 2

/-- Defining formula for `polakRibiereBeta`. -/
theorem polakRibiereBeta_def (gCurr gPrev : E) :
    polakRibiereBeta gCurr gPrev =
      (‖gCurr‖ ^ 2 - (inner ℂ gCurr gPrev).re) / ‖gPrev‖ ^ 2 := (rfl)

/-- Equivalent inner-product difference formula for `polakRibiereBeta`:
`Re⟪gCurr, gCurr - gPrev⟫ / ‖gPrev‖ ^ 2`. -/
theorem polakRibiereBeta_eq_inner_sub (gCurr gPrev : E) :
    polakRibiereBeta gCurr gPrev = (inner ℂ gCurr (gCurr - gPrev)).re / ‖gPrev‖ ^ 2 := by
  rw [polakRibiereBeta_def, inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
  congr 2
  norm_cast

/-- Automatic restart property of Polak–Ribière: if `gCurr = gPrev`, then
`polakRibiereBeta gCurr gPrev = 0`. -/
@[simp, grind =]
theorem polakRibiereBeta_eq_zero_of_eq {gCurr gPrev : E} (h : gCurr = gPrev) :
    polakRibiereBeta gCurr gPrev = 0 := by
  rw [polakRibiereBeta_eq_inner_sub, h, sub_self, inner_zero_right, Complex.zero_re, zero_div]

/-- Nonlinear conjugate gradient search direction `-gCurr + β • dPrev`. -/
def nlcgDir (gCurr : E) (β : ℝ) (dPrev : E) : E :=
  -gCurr + (β : ℂ) • dPrev

/-- Defining formula for `nlcgDir`. -/
theorem nlcgDir_def (gCurr : E) (β : ℝ) (dPrev : E) :
    nlcgDir gCurr β dPrev = -gCurr + (β : ℂ) • dPrev := (rfl)

/-- Nonlinear conjugate gradient iterate update `x + α • d`. -/
def nlcgStep (x d : E) (α : ℝ) : E :=
  x + (α : ℂ) • d

/-- Defining formula for `nlcgStep`. -/
theorem nlcgStep_def (x d : E) (α : ℝ) : nlcgStep x d α = x + (α : ℂ) • d := (rfl)

end NLCG

section IGMLineSearch

/-- Along any joint search direction `(w + α Δw, u + α Δu)` of a `ℂ`-bilinear forward map `B`,
the one-dimensional IGM line-search objective `α ↦ igmObj f (B (w + α • Δw) (u + α • Δu))` is
represented **exactly** (not merely approximately) by a real polynomial of degree at most `8`. -/
theorem exists_poly_deg_le_eight_igm_lineSearch {α₀ β₀ ι : Type*} [Fintype ι]
    (B : EuclideanSpace ℂ α₀ →ₗ[ℂ] EuclideanSpace ℂ β₀ →ₗ[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (w Δw : EuclideanSpace ℂ α₀) (u Δu : EuclideanSpace ℂ β₀) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 8 ∧
      ∀ α : ℝ, igmObj f (B (w + (α : ℂ) • Δw) (u + (α : ℂ) • Δu)) = p.eval α := by
  let a₀ : ι → ℂ := fun t ↦ B w u t
  let a₁ : ι → ℂ := fun t ↦ B w Δu t + B Δw u t
  let a₂ : ι → ℂ := fun t ↦ B Δw Δu t
  let pRe : ι → Polynomial ℝ := fun t ↦
    Polynomial.C (a₀ t).re + Polynomial.C (a₁ t).re * Polynomial.X +
      Polynomial.C (a₂ t).re * Polynomial.X ^ 2
  let pIm : ι → Polynomial ℝ := fun t ↦
    Polynomial.C (a₀ t).im + Polynomial.C (a₁ t).im * Polynomial.X +
      Polynomial.C (a₂ t).im * Polynomial.X ^ 2
  let q : ι → Polynomial ℝ := fun t ↦ (pRe t ^ 2 + pIm t ^ 2 - Polynomial.C (f t)) ^ 2
  refine ⟨Polynomial.C (1 / 2 : ℝ) * ∑ t, q t, ?_, fun α ↦ ?_⟩
  · have hdeg2 : ∀ c₀ c₁ c₂ : ℝ,
        (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
          Polynomial.C c₂ * Polynomial.X ^ 2).natDegree ≤ 2 := fun c₀ c₁ c₂ ↦ by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]; exact Nat.zero_le 2
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_X_le.trans (by decide))
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_sum_le_of_forall_le Finset.univ q fun t _ ↦ ?_)
    have hdRe : (pRe t).natDegree ≤ 2 := hdeg2 _ _ _
    have hdIm : (pIm t).natDegree ≤ 2 := hdeg2 _ _ _
    have hd4 : (pRe t ^ 2 + pIm t ^ 2 - Polynomial.C (f t)).natDegree ≤ 4 := by
      rw [sub_eq_add_neg]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [sq]; exact Polynomial.natDegree_mul_le_of_le hdRe hdRe
        · rw [sq]; exact Polynomial.natDegree_mul_le_of_le hdIm hdIm
      · rw [← map_neg, Polynomial.natDegree_C]; exact Nat.zero_le 4
    dsimp only [q]; rw [sq]; exact Polynomial.natDegree_mul_le_of_le hd4 hd4
  · have heval_sum : (∑ t, q t).eval α = ∑ t, (q t).eval α := by
      simpa only [Polynomial.coe_evalRingHom] using
        map_sum (Polynomial.evalRingHom α) q Finset.univ
    rw [igmObj_eq_sum, Polynomial.eval_mul, Polynomial.eval_C, heval_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hexp : B (w + (α : ℂ) • Δw) (u + (α : ℂ) • Δu) t =
        a₀ t + (α : ℂ) * a₁ t + (α : ℂ) ^ 2 * a₂ t := by
      simp only [a₀, a₁, a₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hnsq : ‖B (w + (α : ℂ) • Δw) (u + (α : ℂ) • Δu) t‖ ^ 2 =
        (pRe t).eval α ^ 2 + (pIm t).eval α ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hexp]
      simp only [pRe, pIm, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← sq]
      have hα2 : ((α : ℂ) ^ 2).re = α ^ 2 ∧ ((α : ℂ) ^ 2).im = 0 := by
        rw [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by ring, by ring⟩
      rw [hα2.1, hα2.2]
      ring
    simp only [q, hnsq, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C]

end IGMLineSearch

/-! ### Section 2: Two-Subdomain Overlapping Domain Decomposition -/

section DomainDecomposition

variable {β : Type*}

/-- Restriction `R_S u = u|_S` of a function `u : β → ℂ` to a subset `S : Set β`. -/
def restrictSub (S : Set β) (u : β → ℂ) : S → ℂ := fun x ↦ u x.1

/-- Defining formula for `restrictSub`. -/
theorem restrictSub_def (S : Set β) (u : β → ℂ) : restrictSub S u = fun x ↦ u x.1 := (rfl)

/-- Pointwise evaluation of `restrictSub`. -/
@[simp, grind =]
theorem restrictSub_apply (S : Set β) (u : β → ℂ) (x : S) : restrictSub S u x = u x.1 := (rfl)

/-- Overlap projection `π_{1,2}` restricting `u₁ : Ω₁ → ℂ` to the overlap `Ω₁ ∩ Ω₂`. -/
def overlapProjLeft {Ω₁ Ω₂ : Set β} (u₁ : Ω₁ → ℂ) : (Ω₁ ∩ Ω₂ : Set β) → ℂ :=
  fun x ↦ u₁ ⟨x.1, x.2.1⟩

/-- Defining formula for `overlapProjLeft`. -/
theorem overlapProjLeft_def {Ω₁ Ω₂ : Set β} (u₁ : Ω₁ → ℂ) :
    overlapProjLeft u₁ = fun x : (Ω₁ ∩ Ω₂ : Set β) ↦ u₁ ⟨x.1, x.2.1⟩ := (rfl)

/-- Pointwise evaluation of `overlapProjLeft`. -/
@[simp, grind =]
theorem overlapProjLeft_apply {Ω₁ Ω₂ : Set β} (u₁ : Ω₁ → ℂ) (x : (Ω₁ ∩ Ω₂ : Set β)) :
    overlapProjLeft u₁ x = u₁ ⟨x.1, x.2.1⟩ := (rfl)

/-- Overlap projection `π_{2,1}` restricting `u₂ : Ω₂ → ℂ` to the overlap `Ω₁ ∩ Ω₂`. -/
def overlapProjRight {Ω₁ Ω₂ : Set β} (u₂ : Ω₂ → ℂ) : (Ω₁ ∩ Ω₂ : Set β) → ℂ :=
  fun x ↦ u₂ ⟨x.1, x.2.2⟩

/-- Defining formula for `overlapProjRight`. -/
theorem overlapProjRight_def {Ω₁ Ω₂ : Set β} (u₂ : Ω₂ → ℂ) :
    overlapProjRight u₂ = fun x : (Ω₁ ∩ Ω₂ : Set β) ↦ u₂ ⟨x.1, x.2.2⟩ := (rfl)

/-- Pointwise evaluation of `overlapProjRight`. -/
@[simp, grind =]
theorem overlapProjRight_apply {Ω₁ Ω₂ : Set β} (u₂ : Ω₂ → ℂ) (x : (Ω₁ ∩ Ω₂ : Set β)) :
    overlapProjRight u₂ x = u₂ ⟨x.1, x.2.2⟩ := (rfl)

/-- Exact two-subdomain overlapping gluing equivalence: when `Ω₁ ∪ Ω₂ = Set.univ`, the interface
synchronization constraints `π_{1,2} u₁ = v` and `π_{2,1} u₂ = v` hold if and only if there exists
a unique global field `u : β → ℂ` restricting to `u₁`, `u₂`, and `v`. -/
theorem dd_glue_iff {Ω₁ Ω₂ : Set β} (hcov : Ω₁ ∪ Ω₂ = Set.univ)
    (u₁ : Ω₁ → ℂ) (u₂ : Ω₂ → ℂ) (v : (Ω₁ ∩ Ω₂ : Set β) → ℂ) :
    (overlapProjLeft u₁ = v ∧ overlapProjRight u₂ = v) ↔
      ∃! u : β → ℂ, restrictSub Ω₁ u = u₁ ∧ restrictSub Ω₂ u = u₂ ∧
        restrictSub (Ω₁ ∩ Ω₂) u = v := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    have hmem : ∀ x : β, x ∈ Ω₁ ∨ x ∈ Ω₂ := fun x ↦ by
      have hx : x ∈ Ω₁ ∪ Ω₂ := hcov.symm ▸ Set.mem_univ x
      exact hx
    let u : β → ℂ := fun x ↦
      if hx₁ : x ∈ Ω₁ then u₁ ⟨x, hx₁⟩ else u₂ ⟨x, (hmem x).resolve_left hx₁⟩
    refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
    · ext ⟨x, hx₁⟩; simp [u, hx₁]
    · ext ⟨x, hx₂⟩
      simp only [restrictSub_apply, u]
      split_ifs with hx₁
      · have hover1 : u₁ ⟨x, hx₁⟩ = v ⟨x, ⟨hx₁, hx₂⟩⟩ := by
          simpa using congr_fun h1 ⟨x, ⟨hx₁, hx₂⟩⟩
        have hover2 : u₂ ⟨x, hx₂⟩ = v ⟨x, ⟨hx₁, hx₂⟩⟩ := by
          simpa using congr_fun h2 ⟨x, ⟨hx₁, hx₂⟩⟩
        exact hover1.trans hover2.symm
      · rfl
    · ext ⟨x, hx⟩
      simp only [restrictSub_apply, u, dite_eq_left hx.1]
      simpa using congr_fun h1 ⟨x, hx⟩
    · rintro u' ⟨hu'1, hu'2, _⟩
      ext x
      by_cases hx₁ : x ∈ Ω₁
      · have ha : u' x = u₁ ⟨x, hx₁⟩ := by simpa using congr_fun hu'1 ⟨x, hx₁⟩
        simp [u, hx₁, ha]
      · have hx₂ : x ∈ Ω₂ := (hmem x).resolve_left hx₁
        have hb : u' x = u₂ ⟨x, hx₂⟩ := by simpa using congr_fun hu'2 ⟨x, hx₂⟩
        simp [u, hx₁, hb]
  · rintro ⟨u, ⟨rfl, rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩

/-- Exact ST-AGM objective decomposition across two subdomains when the measurement index set
splits as `ι₁ ⊕ ι₂` and the subdomain forward operators `A₁, A₂` match the left and right blocks
of the global operator `A`. -/
theorem dd_stAgm_eq_global {Ω₁ Ω₂ : Set β} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ε : ℝ) (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ)
    (A : (β → ℂ) → EuclideanSpace ℂ (ι₁ ⊕ ι₂))
    (A₁ : (Ω₁ → ℂ) → EuclideanSpace ℂ ι₁)
    (A₂ : (Ω₂ → ℂ) → EuclideanSpace ℂ ι₂)
    (hA₁ : ∀ u t, A₁ (restrictSub Ω₁ u) t = A u (Sum.inl t))
    (hA₂ : ∀ u t, A₂ (restrictSub Ω₂ u) t = A u (Sum.inr t))
    {u : β → ℂ} {u₁ : Ω₁ → ℂ} {u₂ : Ω₂ → ℂ}
    (hu₁ : restrictSub Ω₁ u = u₁) (hu₂ : restrictSub Ω₂ u = u₂) :
    stAgmObj ε f₁ (A₁ u₁) + stAgmObj ε f₂ (A₂ u₂) =
      stAgmObj ε (Sum.elim f₁ f₂) (A u) := by
  subst hu₁; subst hu₂
  rw [stAgmObj_def, stAgmObj_def, stAgmObj_def, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [hA₁]; rfl
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [hA₂]; rfl

/-- Exact blind two-subdomain overlapping domain-decomposition equivalence (lines 1190–1212 of
`main_arxiv.tex`): given cover `Ω₁ ∪ Ω₂ = Set.univ`, consensus `w₁ = w = w₂`, auxiliary subdomain
splits `z₁ = A₁ w₁ u₁`, `z₂ = A₂ w₂ u₂`, and overlap synchronization `π_{1,2} u₁ = v = π_{2,1} u₂`,
there exists a unique global object `u : β → ℂ` gluing `u₁, u₂, v` whose global ST-AGM loss equals
`stAgmObj ε f₁ z₁ + stAgmObj ε f₂ z₂`. -/
theorem dd_blind_stAgm_eq_global {Ω₁ Ω₂ : Set β} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hcov : Ω₁ ∪ Ω₂ = Set.univ) (ε : ℝ) (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ) {α : Type*}
    (A : EuclideanSpace ℂ α → (β → ℂ) → EuclideanSpace ℂ (ι₁ ⊕ ι₂))
    (A₁ : EuclideanSpace ℂ α → (Ω₁ → ℂ) → EuclideanSpace ℂ ι₁)
    (A₂ : EuclideanSpace ℂ α → (Ω₂ → ℂ) → EuclideanSpace ℂ ι₂)
    (hA₁ : ∀ w u t, A₁ w (restrictSub Ω₁ u) t = A w u (Sum.inl t))
    (hA₂ : ∀ w u t, A₂ w (restrictSub Ω₂ u) t = A w u (Sum.inr t))
    {w w₁ w₂ : EuclideanSpace ℂ α} {u₁ : Ω₁ → ℂ} {u₂ : Ω₂ → ℂ}
    {v : (Ω₁ ∩ Ω₂ : Set β) → ℂ} {z₁ : EuclideanSpace ℂ ι₁} {z₂ : EuclideanSpace ℂ ι₂}
    (hw₁ : w₁ = w) (hw₂ : w₂ = w) (hz₁ : z₁ = A₁ w₁ u₁) (hz₂ : z₂ = A₂ w₂ u₂)
    (hglue₁ : overlapProjLeft u₁ = v) (hglue₂ : overlapProjRight u₂ = v) :
    ∃! u : β → ℂ, restrictSub Ω₁ u = u₁ ∧ restrictSub Ω₂ u = u₂ ∧
      restrictSub (Ω₁ ∩ Ω₂) u = v ∧
      stAgmObj ε f₁ z₁ + stAgmObj ε f₂ z₂ = stAgmObj ε (Sum.elim f₁ f₂) (A w u) := by
  obtain ⟨u, ⟨hu₁, hu₂, huv⟩, huniq⟩ := (dd_glue_iff hcov u₁ u₂ v).mp ⟨hglue₁, hglue₂⟩
  refine ⟨u, ⟨hu₁, hu₂, huv, ?_⟩, fun u' ⟨hu'1, hu'2, hu'v, _⟩ ↦ huniq u' ⟨hu'1, hu'2, hu'v⟩⟩
  rw [hz₁, hz₂, hw₁, hw₂]
  exact dd_stAgm_eq_global ε f₁ f₂ (A w) (A₁ w) (A₂ w) (hA₁ w) (hA₂ w) hu₁ hu₂

/-- Fourier-domain probe support constraint set `O = {w | ∀ j ∈ Jzero, (F w) j = 0}` used in
blind two-subdomain domain decomposition to eliminate grid-scan periodic ambiguities. -/
def fourierSupportSet {α : Type*} [Fintype α]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (Jzero : Set α) :
    Set (EuclideanSpace ℂ α) :=
  {w | ∀ j ∈ Jzero, F w j = 0}

/-- Defining formula for `fourierSupportSet`. -/
theorem fourierSupportSet_def {α : Type*} [Fintype α]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (Jzero : Set α) :
    fourierSupportSet F Jzero = {w | ∀ j ∈ Jzero, F w j = 0} := (rfl)

/-- Membership characterization of `fourierSupportSet`. -/
@[simp, grind =]
theorem mem_fourierSupportSet_iff {α : Type*} [Fintype α]
    {F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α} {Jzero : Set α}
    {w : EuclideanSpace ℂ α} :
    w ∈ fourierSupportSet F Jzero ↔ ∀ j ∈ Jzero, F w j = 0 := Iff.rfl

/-- Bundled `ℂ`-submodule structure on `fourierSupportSet F Jzero`. -/
def fourierSupportSubmodule {α : Type*} [Fintype α]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (Jzero : Set α) :
    Submodule ℂ (EuclideanSpace ℂ α) where
  carrier := fourierSupportSet F Jzero
  zero_mem' := by simp
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  smul_mem' c x hx j hj := by simp [hx j hj]

/-- Carrier of `fourierSupportSubmodule` equals `fourierSupportSet`. -/
@[simp, grind =]
theorem fourierSupportSet_eq_carrier {α : Type*} [Fintype α]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (Jzero : Set α) :
    (fourierSupportSubmodule F Jzero : Set (EuclideanSpace ℂ α)) = fourierSupportSet F Jzero :=
  (rfl)

/-- `fourierSupportSet F Jzero` is a closed subset of `EuclideanSpace ℂ α`. -/
theorem isClosed_fourierSupportSet {α : Type*} [Fintype α]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (Jzero : Set α) :
    IsClosed (fourierSupportSet F Jzero) :=
  (fourierSupportSubmodule F Jzero).isClosed_of_finiteDimensional

/-- `fourierSupportSet F Jzero` is convex over `ℝ`. -/
theorem convex_fourierSupportSet {α : Type*} [Fintype α]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (Jzero : Set α) :
    Convex ℝ (fourierSupportSet F Jzero) :=
  ((fourierSupportSubmodule F Jzero).restrictScalars ℝ).convex

end DomainDecomposition

/-! ### Section 3: Multigrid Feasible-Form Equivalence -/

section Multigrid

variable {α ιJ : Type*} [Fintype α] [Fintype ιJ]

/-- Multigrid feasible-form objective `∑ j, ‖F⁻¹ (√(f_j) ∘ unitPhase c (F x_j)) - x_j‖ ^ 2`
for unitary Fourier transform `F` and frame signals `x : ιJ → EuclideanSpace ℂ α`
(such as `x j = w ∘ S_j u`). -/
def mgFeasibleObj (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (f : ιJ → α → ℝ) (c : ℂ)
    (x : ιJ → EuclideanSpace ℂ α) : ℝ :=
  ∑ j, ‖F.symm (WithLp.toLp 2 fun t ↦ (Real.sqrt (f j t) : ℂ) * unitPhase c (F (x j) t)) -
    x j‖ ^ 2

/-- Defining formula for `mgFeasibleObj`. -/
theorem mgFeasibleObj_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (f : ιJ → α → ℝ) (c : ℂ) (x : ιJ → EuclideanSpace ℂ α) :
    mgFeasibleObj F f c x =
      ∑ j, ‖F.symm (WithLp.toLp 2 fun t ↦ (Real.sqrt (f j t) : ℂ) * unitPhase c (F (x j) t)) -
        x j‖ ^ 2 := (rfl)

/-- Parseval equivalence between the Fung–Di multigrid feasible-form objective and the AGM
objective: for any unitary `F` and `‖c‖ = 1`,
`mgFeasibleObj F f c x = 2 * ∑ j, agmObj (f j) (F (x j))`. -/
theorem mgFeasibleObj_eq_two_mul_agmObj
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (f : ιJ → α → ℝ) {c : ℂ}
    (hc : ‖c‖ = 1) (x : ιJ → EuclideanSpace ℂ α) :
    mgFeasibleObj F f c x = 2 * ∑ j, agmObj (f j) (F (x j)) := by
  rw [mgFeasibleObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set y : EuclideanSpace ℂ α :=
    WithLp.toLp 2 fun t ↦ (Real.sqrt (f j t) : ℂ) * unitPhase c (F (x j) t)
  have hiso : ‖F.symm y - x j‖ ^ 2 = ‖y - F (x j)‖ ^ 2 := by
    rw [← F.norm_map (F.symm y - x j), map_sub, F.apply_symm_apply]
  rw [hiso, EuclideanSpace.norm_sq_eq, agmObj_eq_sum]
  have hmul : (2 : ℝ) * ((1 / 2 : ℝ) * ∑ t, (‖F (x j) t‖ - Real.sqrt (f j t)) ^ 2) =
      ∑ t, (‖F (x j) t‖ - Real.sqrt (f j t)) ^ 2 := by ring
  rw [hmul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [PiLp.sub_apply, y]
  rw [norm_mul_unitPhase_sub_sq hc (Real.sqrt_nonneg (f j t)) (F (x j) t)]
  ring

/-- Non-degenerate finite witness verifying `polakRibiereBeta`,
`exists_poly_deg_le_eight_igm_lineSearch` on a nonzero `ℂ`-bilinear forward map, `dd_glue_iff` on
the overlapping cover `{0, 1} ∪ {1, 2} = Set.univ` of `Fin 3`, `dd_blind_stAgm_eq_global`, and
`mgFeasibleObj_eq_two_mul_agmObj`. -/
theorem subspaceAndDomainDecomp_witness :
    let gCurr : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![2]
    let gPrev : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let B : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin 1) :=
      LinearMap.mk₂ ℂ (fun w u ↦ WithLp.toLp 2 fun _ ↦ w 0 * u 0)
        (fun w₁ w₂ u ↦ by ext i; simp [add_mul])
        (fun c w u ↦ by ext i; simp [mul_assoc])
        (fun w u₁ u₂ ↦ by ext i; simp [mul_add])
        (fun c w u ↦ by ext i; simp [mul_left_comm])
    let Ω₁ : Set (Fin 3) := {0, 1}
    let Ω₂ : Set (Fin 3) := {1, 2}
    let u₁ : Ω₁ → ℂ := fun _ ↦ 1
    let u₂ : Ω₂ → ℂ := fun _ ↦ 1
    let v : (Ω₁ ∩ Ω₂ : Set (Fin 3)) → ℂ := fun _ ↦ 1
    let w : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let f₁ : Unit → ℝ := fun _ ↦ 1
    let f₂ : Unit → ℝ := fun _ ↦ 1
    let A : EuclideanSpace ℂ (Fin 1) → (Fin 3 → ℂ) → EuclideanSpace ℂ (Unit ⊕ Unit) :=
      fun w' u ↦ WithLp.toLp 2 fun s : Unit ⊕ Unit ↦
        match s with | Sum.inl _ => w' 0 * u 0 | Sum.inr _ => w' 0 * u 2
    let A₁ : EuclideanSpace ℂ (Fin 1) → (Ω₁ → ℂ) → EuclideanSpace ℂ Unit :=
      fun w' u₁' ↦ WithLp.toLp 2 fun _ : Unit ↦ w' 0 * u₁' ⟨0, by simp [Ω₁]⟩
    let A₂ : EuclideanSpace ℂ (Fin 1) → (Ω₂ → ℂ) → EuclideanSpace ℂ Unit :=
      fun w' u₂' ↦ WithLp.toLp 2 fun _ : Unit ↦ w' 0 * u₂' ⟨2, by simp [Ω₂]⟩
    let F : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) :=
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1))
    let fMG : Unit → Fin 1 → ℝ := fun _ _ ↦ 4
    let xMG : Unit → EuclideanSpace ℂ (Fin 1) := fun _ ↦ w
    polakRibiereBeta gCurr gPrev = 2 ∧
      B ≠ 0 ∧
      (∃ p : Polynomial ℝ, p.natDegree ≤ 8 ∧
        ∀ α : ℝ, igmObj (fun _ : Fin 1 ↦ 1) (B (w + (α : ℂ) • w) (w + (α : ℂ) • w)) =
          p.eval α) ∧
      (Ω₁ ∩ Ω₂).Nonempty ∧
      (∃! u : Fin 3 → ℂ, restrictSub Ω₁ u = u₁ ∧ restrictSub Ω₂ u = u₂ ∧
        restrictSub (Ω₁ ∩ Ω₂) u = v) ∧
      (∃! u : Fin 3 → ℂ, restrictSub Ω₁ u = u₁ ∧ restrictSub Ω₂ u = u₂ ∧
        restrictSub (Ω₁ ∩ Ω₂) u = v ∧
        stAgmObj (1 / 2) f₁ (A₁ w u₁) + stAgmObj (1 / 2) f₂ (A₂ w u₂) =
          stAgmObj (1 / 2) (Sum.elim f₁ f₂) (A w u)) ∧
      mgFeasibleObj F fMG 1 xMG = 2 * ∑ j : Unit, agmObj (fMG j) (F (xMG j)) := by
  intro gCurr gPrev B Ω₁ Ω₂ u₁ u₂ v w f₁ f₂ A A₁ A₂ F fMG xMG
  have hbeta : polakRibiereBeta gCurr gPrev = 2 := by
    rw [polakRibiereBeta_def, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [gCurr, gPrev]
    norm_num
  have hB : B ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun M ↦ M w w 0) hzero
    simp [B, w] at h0
  have hcov : Ω₁ ∪ Ω₂ = Set.univ := by
    ext x
    fin_cases x <;> simp [Ω₁, Ω₂]
  have hinter : (Ω₁ ∩ Ω₂).Nonempty := ⟨1, by simp [Ω₁, Ω₂]⟩
  refine ⟨hbeta, hB,
    exists_poly_deg_le_eight_igm_lineSearch B (fun _ : Fin 1 ↦ 1) w w w w,
    hinter,
    (dd_glue_iff hcov u₁ u₂ v).mp ⟨rfl, rfl⟩,
    dd_blind_stAgm_eq_global hcov (1 / 2) f₁ f₂ A A₁ A₂
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rfl rfl rfl rfl rfl rfl,
    mgFeasibleObj_eq_two_mul_agmObj F fMG norm_one xMG⟩

end Multigrid

end Papers.arxiv_2211_06619
