module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2212_02682.ShallowWaterMHDFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Governing PDEs and Augmented Formulation for 2D Shallow Water MHD

Formalization of the two-dimensional Godunov–Powell, conservative flat-bottom, and 7-component
augmented vector shallow water magnetohydrodynamics (SWMHD) PDE systems from Chertock, Kurganov,
Redle, and Wu
(`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `IsClassicalGodunovPowellSWMHD`, `IsClassicalConservativeSWMHD`, `IsClassicalVectorSWMHD`,
  `swmhdAugmentedField`.
- `isClassicalGodunovPowellSWMHD_iff_conservative_of_divFree`, `augmentedDivEqA_of_induction`,
  `augmentedDivEqB_of_induction`, `div_continuity_of_induction`,
  `isClassicalVectorSWMHD_iff_godunovPowell_and_augmented`,
  `isClassicalVectorSWMHD_iff_godunovPowell`.
- `exists_nontrivial_swmhd_solution`, `exists_godunovPowell_not_conservative_swmhd`,
  `exists_not_godunovPowell_swmhd`.

## Source correspondence

- `main.tex` lines 865–929 (`arXiv:2212.02682v1`): `\label{sec31}`, `\label{3.8}`.

## Formalization Notes

- In `\label{3.1}` (`main.tex` lines 872–873, `arXiv:2212.02682v1`), the induction fluxes are
  printed with reversed signs $(hbu - hav)_y$ and $(hav - hbu)_x$ relative to `\label{3.8}`, and
  `\label{2.10}`; `IsClassicalGodunovPowellSWMHD` uses the
  consistent induction fluxes $(hav - hbu)_y$ and $(hbu - hav)_x$.
-/


@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open scoped Matrix

section ContinuousPDEs

private lemma partial_comm {f : (ℝ × ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (p v w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q v) p w = fderiv ℝ (fun q ↦ fderiv ℝ f q w) p v := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hD (differentiableAt_const v),
    fderiv_clm_apply hD (differentiableAt_const w)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w v

private lemma partial_differentiable {f : (ℝ × ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (v : ℝ × ℝ × ℝ) : Differentiable ℝ (fun q ↦ fderiv ℝ f q v) :=
  ((hf.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero

private lemma diff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q + g q) p := hf.add hg
private lemma diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q - g q) p := hf.sub hg
private lemma diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q * g q) p := hf.mul hg
private lemma diff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q ↦ c * f q) p := hf.const_mul c

private lemma fd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q + g q) p v = fderiv ℝ f p v + fderiv ℝ g p v := by
  rw [fderiv_fun_add hf hg]; rfl

private lemma fd_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q - g q) p v = fderiv ℝ f p v - fderiv ℝ g p v := by
  rw [fderiv_fun_sub hf hg]; rfl

private lemma fd_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q * g q) p v = fderiv ℝ f p v * g p + f p * fderiv ℝ g p v := by
  rw [fderiv_fun_mul hf hg]; simp [add_comm, mul_comm]

private lemma fd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p v : E} (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun q ↦ c * f q) p v = c * fderiv ℝ f p v := by
  rw [(hf.hasFDerivAt.const_mul c).fderiv]; rfl

private lemma fd_const_expr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (c : ℝ) (hfc : ∀ q, f q = c) (p v : E) : fderiv ℝ f p v = 0 := by
  have : f = fun _ ↦ c := funext hfc; rw [this]; simp

private lemma fd_t_zero {f : (ℝ × ℝ × ℝ) → ℝ} (p : ℝ × ℝ × ℝ)
    (hf : ∀ q : ℝ × ℝ × ℝ, f q = f (0, q.2.1, q.2.2)) : fderiv ℝ f p (1, 0, 0) = 0 := by
  by_cases hfd : DifferentiableAt ℝ f p
  · have hpath : HasDerivAt (fun s : ℝ ↦ (s, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hd := hfd.hasFDerivAt.comp_hasDerivAt p.1 hpath
    rw [show (f ∘ fun s : ℝ ↦ (s, p.2.1, p.2.2)) = fun _ ↦ f (0, p.2.1, p.2.2) from
      funext fun s ↦ hf (s, p.2.1, p.2.2)] at hd
    exact hd.unique (hasDerivAt_const _ _)
  · simp [fderiv_zero_of_not_differentiableAt hfd]

private lemma fd_y_zero {f : (ℝ × ℝ × ℝ) → ℝ} (p : ℝ × ℝ × ℝ)
    (hf : ∀ q : ℝ × ℝ × ℝ, f q = f (q.1, q.2.1, 0)) : fderiv ℝ f p (0, 0, 1) = 0 := by
  by_cases hfd : DifferentiableAt ℝ f p
  · have hpath : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hd := hfd.hasFDerivAt.comp_hasDerivAt p.2.2 hpath
    rw [show (f ∘ fun s : ℝ ↦ (p.1, p.2.1, s)) = fun _ ↦ f (p.1, p.2.1, 0) from
      funext fun s ↦ hf (p.1, p.2.1, s)] at hd
    exact hd.unique (hasDerivAt_const _ _)
  · simp [fderiv_zero_of_not_differentiableAt hfd]

private lemma fd_coord_t (p w : ℝ × ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) p w = w.1 := by
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fderiv]; rfl

private lemma fd_coord_x (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p w = w.2.1 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  rw [h.fderiv]; rfl

private lemma fd_pi {Φ : (ℝ × ℝ × ℝ) → (Fin 7 → ℝ)} (hΦ : Differentiable ℝ Φ)
    (p v : ℝ × ℝ × ℝ) (i : Fin 7) :
    fderiv ℝ Φ p v i = fderiv ℝ (fun q ↦ Φ q i) p v := by rw [fderiv_apply (hΦ p) i]; rfl

/-- Classical Godunov–Powell 2-D shallow water MHD system on $(t, x, y) \in \mathbb{R}^3$ for
gravity `g` and differentiable fields `(h, u, v, a, b)`. -/
def IsClassicalGodunovPowellSWMHD (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
    Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
      let divB := fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)
      fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
          fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
        fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = -a p * divB ∧
        fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p (0, 0, 1) =
          -b p * divB ∧
        fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 0, 1) = -u p * divB ∧
        fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 1, 0) = -v p * divB

theorem isClassicalGodunovPowellSWMHD_def (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) :
    IsClassicalGodunovPowellSWMHD g h u v a b =
      (Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
          let divB := fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)
          fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = -a p * divB ∧
            fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p (0, 0, 1) =
              -b p * divB ∧
            fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 0, 1) = -u p * divB ∧
            fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 1, 0) =
              -v p * divB) := rfl

@[simp, grind =]
theorem isClassicalGodunovPowellSWMHD_iff (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) :
    IsClassicalGodunovPowellSWMHD g h u v a b ↔
      Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
          let divB := fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)
          fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) =
              -a p * divB ∧
            fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p (0, 0, 1) =
              -b p * divB ∧
            fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 0, 1) = -u p * divB ∧
            fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 1, 0) =
              -v p * divB := Iff.rfl

/-- Classical conservative flat-bottom 2-D shallow water MHD system (RHS = 0). -/
def IsClassicalConservativeSWMHD (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
    Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
          fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
        fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = 0 ∧
        fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p (0, 0, 1) = 0 ∧
        fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 0, 1) = 0 ∧
        fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 1, 0) = 0

theorem isClassicalConservativeSWMHD_def (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) :
    IsClassicalConservativeSWMHD g h u v a b =
      (Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
          fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p
                  (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 1, 0) = 0) := rfl

@[simp, grind =]
theorem isClassicalConservativeSWMHD_iff (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) :
    IsClassicalConservativeSWMHD g h u v a b ↔
      Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
          fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p
                  (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 1, 0) = 0 := Iff.rfl

/-- Equivalence between Godunov–Powell SWMHD and conservative flat-bottom SWMHD whenever
`(ha)_x + (hb)_y = 0`. -/
theorem isClassicalGodunovPowellSWMHD_iff_conservative_of_divFree
    {g : ℝ} {h u v a b : (ℝ × ℝ × ℝ) → ℝ}
    (hdiv : ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1) = 0) :
    IsClassicalGodunovPowellSWMHD g h u v a b ↔ IsClassicalConservativeSWMHD g h u v a b := by
  simp only [isClassicalGodunovPowellSWMHD_iff, isClassicalConservativeSWMHD_iff, hdiv, mul_zero]

/-- Exact $C^2$ derivation of `\label{3.3}` (first equation): for $C^2$ fields `u, v, ha, hb`
satisfying the $h a$-induction equation, $A := (h a)_x$ satisfies
$A_t + (u A - h b \cdot u_y)_x + (v A + h a \cdot v_x)_y = 0$. -/
theorem augmentedDivEqA_of_induction {u v ha hb : (ℝ × ℝ × ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hha : ContDiff ℝ 2 ha) (hhb : ContDiff ℝ 2 hb)
    (hindA : ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ ha p (1, 0, 0) + fderiv ℝ (fun q ↦ ha q * v q - hb q * u q) p (0, 0, 1) =
        -u p * (fderiv ℝ ha p (0, 1, 0) + fderiv ℝ hb p (0, 0, 1))) :
    let A : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ ha q (0, 1, 0)
    let uy : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ u q (0, 0, 1)
    let vx : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ v q (0, 1, 0)
    ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ A p (1, 0, 0) + fderiv ℝ (fun q ↦ u q * A q - hb q * uy q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ v q * A q + ha q * vx q) p (0, 0, 1) = 0 := by
  intro A uy vx p
  have hud := hu.differentiable (by norm_num); have hvd := hv.differentiable (by norm_num)
  have hhad := hha.differentiable (by norm_num); have hhbd := hhb.differentiable (by norm_num)
  have hAd := partial_differentiable hha (0, 1, 0); have huyd := partial_differentiable hu (0, 0, 1)
  have hvxd := partial_differentiable hv (0, 1, 0); have hvyd := partial_differentiable hv (0, 0, 1)
  have hhayd := partial_differentiable hha (0, 0, 1)
  have hhatd := partial_differentiable hha (1, 0, 0)
  let G : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ ha q (1, 0, 0) + u q * A q +
    fderiv ℝ ha q (0, 0, 1) * v q + ha q * fderiv ℝ v q (0, 0, 1) - hb q * uy q
  have hG_zero : G = 0 := by
    ext q; have hq := hindA q
    rw [fd_sub (diff_mul (hhad q) (hvd q)) (diff_mul (hhbd q) (hud q)),
      fd_mul (hhad q) (hvd q), fd_mul (hhbd q) (hud q)] at hq
    dsimp [G, A, uy]; linarith
  have hG_deriv : fderiv ℝ G p (0, 1, 0) = 0 := by rw [hG_zero]; simp
  have ht1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ ha q (1, 0, 0) + u q * A q) p :=
    diff_add (hhatd p) (diff_mul (hud p) (hAd p))
  have ht2 : DifferentiableAt ℝ
      (fun q ↦ fderiv ℝ ha q (1, 0, 0) + u q * A q + fderiv ℝ ha q (0, 0, 1) * v q) p :=
    diff_add ht1 (diff_mul (hhayd p) (hvd p))
  dsimp only [G] at hG_deriv
  rw [fd_sub (diff_add ht2 (diff_mul (hhad p) (hvyd p))) (diff_mul (hhbd p) (huyd p)),
    fd_add ht2 (diff_mul (hhad p) (hvyd p)), fd_add ht1 (diff_mul (hhayd p) (hvd p)),
    fd_add (hhatd p) (diff_mul (hud p) (hAd p)), partial_comm hha p (1, 0, 0) (0, 1, 0),
    fd_mul (hhayd p) (hvd p), partial_comm hha p (0, 0, 1) (0, 1, 0), fd_mul (hhad p) (hvyd p),
    partial_comm hv p (0, 0, 1) (0, 1, 0)] at hG_deriv
  rw [fd_sub (diff_mul (hud p) (hAd p)) (diff_mul (hhbd p) (huyd p)),
    fd_add (diff_mul (hvd p) (hAd p)) (diff_mul (hhad p) (hvxd p)),
    fd_mul (hvd p) (hAd p), fd_mul (hhad p) (hvxd p)]
  dsimp [A, vx] at hG_deriv ⊢; linarith

/-- Exact $C^2$ derivation of `\label{3.3}` (second equation): for $C^2$ fields `u, v, ha, hb`
satisfying the $h b$-induction equation, $B := (h b)_y$ satisfies
$B_t + (u B + h b \cdot u_y)_x + (v B - h a \cdot v_x)_y = 0$. -/
theorem augmentedDivEqB_of_induction {u v ha hb : (ℝ × ℝ × ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hha : ContDiff ℝ 2 ha) (hhb : ContDiff ℝ 2 hb)
    (hindB : ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ hb p (1, 0, 0) + fderiv ℝ (fun q ↦ hb q * u q - ha q * v q) p (0, 1, 0) =
        -v p * (fderiv ℝ ha p (0, 1, 0) + fderiv ℝ hb p (0, 0, 1))) :
    let B : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ hb q (0, 0, 1)
    let uy : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ u q (0, 0, 1)
    let vx : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ v q (0, 1, 0)
    ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ B p (1, 0, 0) + fderiv ℝ (fun q ↦ u q * B q + hb q * uy q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ v q * B q - ha q * vx q) p (0, 0, 1) = 0 := by
  intro B uy vx p
  have hud := hu.differentiable (by norm_num); have hvd := hv.differentiable (by norm_num)
  have hhad := hha.differentiable (by norm_num); have hhbd := hhb.differentiable (by norm_num)
  have hBd := partial_differentiable hhb (0, 0, 1); have huyd := partial_differentiable hu (0, 0, 1)
  have hvxd := partial_differentiable hv (0, 1, 0); have huxd := partial_differentiable hu (0, 1, 0)
  have hhbxd := partial_differentiable hhb (0, 1, 0)
  have hhbtd := partial_differentiable hhb (1, 0, 0)
  let G : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ hb q (1, 0, 0) + v q * B q +
    fderiv ℝ hb q (0, 1, 0) * u q + hb q * fderiv ℝ u q (0, 1, 0) - ha q * vx q
  have hG_zero : G = 0 := by
    ext q; have hq := hindB q
    rw [fd_sub (diff_mul (hhbd q) (hud q)) (diff_mul (hhad q) (hvd q)),
      fd_mul (hhbd q) (hud q), fd_mul (hhad q) (hvd q)] at hq
    dsimp [G, B, vx]; linarith
  have hG_deriv : fderiv ℝ G p (0, 0, 1) = 0 := by rw [hG_zero]; simp
  have ht1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ hb q (1, 0, 0) + v q * B q) p :=
    diff_add (hhbtd p) (diff_mul (hvd p) (hBd p))
  have ht2 : DifferentiableAt ℝ
      (fun q ↦ fderiv ℝ hb q (1, 0, 0) + v q * B q + fderiv ℝ hb q (0, 1, 0) * u q) p :=
    diff_add ht1 (diff_mul (hhbxd p) (hud p))
  dsimp only [G] at hG_deriv
  rw [fd_sub (diff_add ht2 (diff_mul (hhbd p) (huxd p))) (diff_mul (hhad p) (hvxd p)),
    fd_add ht2 (diff_mul (hhbd p) (huxd p)), fd_add ht1 (diff_mul (hhbxd p) (hud p)),
    fd_add (hhbtd p) (diff_mul (hvd p) (hBd p)), partial_comm hhb p (1, 0, 0) (0, 0, 1),
    fd_mul (hhbxd p) (hud p), partial_comm hhb p (0, 1, 0) (0, 0, 1), fd_mul (hhbd p) (huxd p),
    partial_comm hu p (0, 1, 0) (0, 0, 1)] at hG_deriv
  rw [fd_add (diff_mul (hud p) (hBd p)) (diff_mul (hhbd p) (huyd p)),
    fd_sub (diff_mul (hvd p) (hBd p)) (diff_mul (hhad p) (hvxd p)),
    fd_mul (hud p) (hBd p), fd_mul (hhbd p) (huyd p)]
  dsimp [B, uy] at hG_deriv ⊢; linarith

/-- Continuity equation for total magnetic divergence $D := (h a)_x + (h b)_y$: under the $C^2$
induction equations, $D_t + (u D)_x + (v D)_y = 0$ identically. -/
theorem div_continuity_of_induction {u v ha hb : (ℝ × ℝ × ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hha : ContDiff ℝ 2 ha) (hhb : ContDiff ℝ 2 hb)
    (hindA : ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ ha p (1, 0, 0) + fderiv ℝ (fun q ↦ ha q * v q - hb q * u q) p (0, 0, 1) =
        -u p * (fderiv ℝ ha p (0, 1, 0) + fderiv ℝ hb p (0, 0, 1)))
    (hindB : ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ hb p (1, 0, 0) + fderiv ℝ (fun q ↦ hb q * u q - ha q * v q) p (0, 1, 0) =
        -v p * (fderiv ℝ ha p (0, 1, 0) + fderiv ℝ hb p (0, 0, 1))) :
    let D : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ ha q (0, 1, 0) + fderiv ℝ hb q (0, 0, 1)
    ∀ p : ℝ × ℝ × ℝ,
      fderiv ℝ D p (1, 0, 0) + fderiv ℝ (fun q ↦ u q * D q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ v q * D q) p (0, 0, 1) = 0 := by
  intro D p
  have hA := augmentedDivEqA_of_induction hu hv hha hhb hindA p
  have hB := augmentedDivEqB_of_induction hu hv hha hhb hindB p
  have hud := hu.differentiable (by norm_num); have hvd := hv.differentiable (by norm_num)
  have hhad := hha.differentiable (by norm_num); have hhbd := hhb.differentiable (by norm_num)
  have hAd := partial_differentiable hha (0, 1, 0); have hBd := partial_differentiable hhb (0, 0, 1)
  have huyd := partial_differentiable hu (0, 0, 1); have hvxd := partial_differentiable hv (0, 1, 0)
  have ht : fderiv ℝ D p (1, 0, 0) = fderiv ℝ (fun q ↦ fderiv ℝ ha q (0, 1, 0)) p (1, 0, 0) +
      fderiv ℝ (fun q ↦ fderiv ℝ hb q (0, 0, 1)) p (1, 0, 0) := fd_add (hAd p) (hBd p)
  have hx_eq : (fun q ↦ u q * D q) = fun q ↦
      (u q * fderiv ℝ ha q (0, 1, 0) - hb q * fderiv ℝ u q (0, 0, 1)) +
        (u q * fderiv ℝ hb q (0, 0, 1) + hb q * fderiv ℝ u q (0, 0, 1)) := by
    ext q; dsimp [D]; ring
  have hy_eq : (fun q ↦ v q * D q) = fun q ↦
      (v q * fderiv ℝ ha q (0, 1, 0) + ha q * fderiv ℝ v q (0, 1, 0)) +
        (v q * fderiv ℝ hb q (0, 0, 1) - ha q * fderiv ℝ v q (0, 1, 0)) := by
    ext q; dsimp [D]; ring
  have hx := congrArg (fun f ↦ fderiv ℝ f p (0, 1, 0)) hx_eq
  rw [fd_add (diff_sub (diff_mul (hud p) (hAd p)) (diff_mul (hhbd p) (huyd p)))
    (diff_add (diff_mul (hud p) (hBd p)) (diff_mul (hhbd p) (huyd p)))] at hx
  have hy := congrArg (fun f ↦ fderiv ℝ f p (0, 0, 1)) hy_eq
  rw [fd_add (diff_add (diff_mul (hvd p) (hAd p)) (diff_mul (hhad p) (hvxd p)))
    (diff_sub (diff_mul (hvd p) (hBd p)) (diff_mul (hhad p) (hvxd p)))] at hy
  rw [ht, hx, hy]; linarith

/-- 7-component augmented vector PDE `\label{3.8}`:
$\bm U_t + \partial_x\bm F + \partial_y\bm G = Q(\bm U)\bm U_x + R(\bm U)\bm U_y$,
guarded by `U p 0 ≠ 0`. -/
def IsClassicalVectorSWMHD (g : ℝ) (U : (ℝ × ℝ × ℝ) → (Fin 7 → ℝ)) : Prop :=
  (∀ p : ℝ × ℝ × ℝ, U p 0 ≠ 0) ∧ Differentiable ℝ U ∧
    Differentiable ℝ (fun q ↦ fderiv ℝ (fun r ↦ swmhdVelU (U r)) q (0, 0, 1)) ∧
    Differentiable ℝ (fun q ↦ fderiv ℝ (fun r ↦ swmhdVelV (U r)) q (0, 1, 0)) ∧
    ∀ p : ℝ × ℝ × ℝ, fderiv ℝ U p (1, 0, 0) +
        fderiv ℝ (fun q ↦ swmhdFluxX g
          (fderiv ℝ (fun r ↦ swmhdVelU (U r)) q (0, 0, 1)) (U q)) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ swmhdFluxY g
          (fderiv ℝ (fun r ↦ swmhdVelV (U r)) q (0, 1, 0)) (U q)) p (0, 0, 1) =
      swmhdNonconsQ (U p) *ᵥ fderiv ℝ U p (0, 1, 0) +
        swmhdNonconsR (U p) *ᵥ fderiv ℝ U p (0, 0, 1)

theorem isClassicalVectorSWMHD_def (g : ℝ) (U : (ℝ × ℝ × ℝ) → (Fin 7 → ℝ)) :
    IsClassicalVectorSWMHD g U = ((∀ p : ℝ × ℝ × ℝ, U p 0 ≠ 0) ∧ Differentiable ℝ U ∧
      Differentiable ℝ (fun q ↦ fderiv ℝ (fun r ↦ swmhdVelU (U r)) q (0, 0, 1)) ∧
      Differentiable ℝ (fun q ↦ fderiv ℝ (fun r ↦ swmhdVelV (U r)) q (0, 1, 0)) ∧
      ∀ p : ℝ × ℝ × ℝ, fderiv ℝ U p (1, 0, 0) +
          fderiv ℝ (fun q ↦ swmhdFluxX g
            (fderiv ℝ (fun r ↦ swmhdVelU (U r)) q (0, 0, 1)) (U q)) p (0, 1, 0) +
          fderiv ℝ (fun q ↦ swmhdFluxY g
            (fderiv ℝ (fun r ↦ swmhdVelV (U r)) q (0, 1, 0)) (U q)) p (0, 0, 1) =
        swmhdNonconsQ (U p) *ᵥ fderiv ℝ U p (0, 1, 0) +
          swmhdNonconsR (U p) *ᵥ fderiv ℝ U p (0, 0, 1)) := rfl

@[simp, grind =]
theorem isClassicalVectorSWMHD_iff (g : ℝ) (U : (ℝ × ℝ × ℝ) → (Fin 7 → ℝ)) :
    IsClassicalVectorSWMHD g U ↔ (∀ p : ℝ × ℝ × ℝ, U p 0 ≠ 0) ∧ Differentiable ℝ U ∧
      Differentiable ℝ (fun q ↦ fderiv ℝ (fun r ↦ swmhdVelU (U r)) q (0, 0, 1)) ∧
      Differentiable ℝ (fun q ↦ fderiv ℝ (fun r ↦ swmhdVelV (U r)) q (0, 1, 0)) ∧
      ∀ p : ℝ × ℝ × ℝ, fderiv ℝ U p (1, 0, 0) +
          fderiv ℝ (fun q ↦ swmhdFluxX g
            (fderiv ℝ (fun r ↦ swmhdVelU (U r)) q (0, 0, 1)) (U q)) p (0, 1, 0) +
          fderiv ℝ (fun q ↦ swmhdFluxY g
            (fderiv ℝ (fun r ↦ swmhdVelV (U r)) q (0, 1, 0)) (U q)) p (0, 0, 1) =
        swmhdNonconsQ (U p) *ᵥ fderiv ℝ U p (0, 1, 0) +
          swmhdNonconsR (U p) *ᵥ fderiv ℝ U p (0, 0, 1) := Iff.rfl

/-- Canonical 7-component augmented conservative field
$\bm U = (h, h u, h v, h a, h b, (h a)_x, (h b)_y)$. -/
def swmhdAugmentedField (h u v a b : (ℝ × ℝ × ℝ) → ℝ) : (ℝ × ℝ × ℝ) → (Fin 7 → ℝ) := fun p ↦
  ![h p, h p * u p, h p * v p, h p * a p, h p * b p,
    fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0), fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)]

theorem swmhdAugmentedField_def (h u v a b : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    swmhdAugmentedField h u v a b p =
      ![h p, h p * u p, h p * v p, h p * a p, h p * b p,
        fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0), fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)] := rfl

@[simp, grind =] theorem swmhdAugmentedField_zero (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : swmhdAugmentedField h u v a b p 0 = h p := rfl
@[simp, grind =] theorem swmhdAugmentedField_one (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : swmhdAugmentedField h u v a b p 1 = h p * u p := rfl
@[simp, grind =] theorem swmhdAugmentedField_two (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : swmhdAugmentedField h u v a b p 2 = h p * v p := rfl
@[simp, grind =] theorem swmhdAugmentedField_three (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : swmhdAugmentedField h u v a b p 3 = h p * a p := rfl
@[simp, grind =] theorem swmhdAugmentedField_four (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : swmhdAugmentedField h u v a b p 4 = h p * b p := rfl
@[simp, grind =] theorem swmhdAugmentedField_five (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) :
    swmhdAugmentedField h u v a b p 5 = fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) := rfl
@[simp, grind =] theorem swmhdAugmentedField_six (h u v a b : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) :
    swmhdAugmentedField h u v a b p 6 = fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1) := rfl

/-- Exact equivalence between the 7-component vector PDE `\label{3.8}` and the combined scalar
system `\label{3.1}` + `\label{3.3}` for $C^2$ fields with $h > 0$. -/
theorem isClassicalVectorSWMHD_iff_godunovPowell_and_augmented {g : ℝ}
    {h u v a b : (ℝ × ℝ × ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hh_pos : ∀ p, 0 < h p) :
    IsClassicalVectorSWMHD g (swmhdAugmentedField h u v a b) ↔
      IsClassicalGodunovPowellSWMHD g h u v a b ∧
        ∀ p : ℝ × ℝ × ℝ,
          let A : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ (fun r ↦ h r * a r) q (0, 1, 0)
          let B : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ (fun r ↦ h r * b r) q (0, 0, 1)
          fderiv ℝ A p (1, 0, 0) +
              fderiv ℝ (fun q ↦ u q * A q - (h q * b q) * fderiv ℝ u q (0, 0, 1)) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ v q * A q + (h q * a q) * fderiv ℝ v q (0, 1, 0)) p (0, 0, 1) = 0 ∧
            fderiv ℝ B p (1, 0, 0) +
              fderiv ℝ (fun q ↦ u q * B q + (h q * b q) * fderiv ℝ u q (0, 0, 1)) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ v q * B q - (h q * a q) * fderiv ℝ v q (0, 1, 0)) p (0, 0, 1) =
                0 := by
  have hhd := hh.differentiable (by norm_num); have hud := hu.differentiable (by norm_num)
  have hvd := hv.differentiable (by norm_num); have had := ha.differentiable (by norm_num)
  have hbd := hb.differentiable (by norm_num)
  have hAd := partial_differentiable (hh.mul ha) (0, 1, 0)
  have hBd := partial_differentiable (hh.mul hb) (0, 0, 1)
  have huyd := partial_differentiable hu (0, 0, 1); have hvxd := partial_differentiable hv (0, 1, 0)
  have hU_diff : Differentiable ℝ (swmhdAugmentedField h u v a b) := fun p ↦
    differentiableAt_pi.2 fun i ↦ by
      fin_cases i <;> [exact hhd p; exact (hhd p).mul (hud p); exact (hhd p).mul (hvd p);
        exact (hhd p).mul (had p); exact (hhd p).mul (hbd p); exact hAd p; exact hBd p]
  have hvelU : (fun r ↦ swmhdVelU (swmhdAugmentedField h u v a b r)) = u := by
    ext r; simp [swmhdVelU_def, (hh_pos r).ne']
  have hvelV : (fun r ↦ swmhdVelV (swmhdAugmentedField h u v a b r)) = v := by
    ext r; simp [swmhdVelV_def, (hh_pos r).ne']
  have hFX_eq : (fun q ↦ swmhdFluxX g
      (fderiv ℝ (fun r ↦ swmhdVelU (swmhdAugmentedField h u v a b r)) q (0, 0, 1))
      (swmhdAugmentedField h u v a b q)) = fun q ↦
      ![h q * u q, h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2,
        h q * u q * v q - h q * a q * b q, 0, h q * b q * u q - h q * a q * v q,
        u q * swmhdAugmentedField h u v a b q 5 - (h q * b q) * fderiv ℝ u q (0, 0, 1),
        u q * swmhdAugmentedField h u v a b q 6 + (h q * b q) * fderiv ℝ u q (0, 0, 1)] := by
    ext q i; rw [hvelU]; fin_cases i <;> simp [(hh_pos q).ne']
  have hFY_eq : (fun q ↦ swmhdFluxY g
      (fderiv ℝ (fun r ↦ swmhdVelV (swmhdAugmentedField h u v a b r)) q (0, 1, 0))
      (swmhdAugmentedField h u v a b q)) = fun q ↦
      ![h q * v q, h q * u q * v q - h q * a q * b q,
        h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2, h q * a q * v q - h q * b q * u q, 0,
        v q * swmhdAugmentedField h u v a b q 5 + (h q * a q) * fderiv ℝ v q (0, 1, 0),
        v q * swmhdAugmentedField h u v a b q 6 - (h q * a q) * fderiv ℝ v q (0, 1, 0)] := by
    ext q i; rw [hvelV]; fin_cases i <;> simp [(hh_pos q).ne']
  have hFX_diff : Differentiable ℝ (fun q ↦ swmhdFluxX g
      (fderiv ℝ (fun r ↦ swmhdVelU (swmhdAugmentedField h u v a b r)) q (0, 0, 1))
      (swmhdAugmentedField h u v a b q)) := by
    rw [hFX_eq]; intro q; refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i <;> [exact (hhd q).mul (hud q);
      exact (((hhd q).mul ((hud q).pow 2)).add ((differentiableAt_const _).mul ((hhd q).pow 2))).sub
        ((hhd q).mul ((had q).pow 2));
      exact (((hhd q).mul (hud q)).mul (hvd q)).sub (((hhd q).mul (had q)).mul (hbd q));
      exact differentiableAt_const 0;
      exact (((hhd q).mul (hbd q)).mul (hud q)).sub (((hhd q).mul (had q)).mul (hvd q));
      exact ((hud q).mul (hAd q)).sub (((hhd q).mul (hbd q)).mul (huyd q));
      exact ((hud q).mul (hBd q)).add (((hhd q).mul (hbd q)).mul (huyd q))]
  have hFY_diff : Differentiable ℝ (fun q ↦ swmhdFluxY g
      (fderiv ℝ (fun r ↦ swmhdVelV (swmhdAugmentedField h u v a b r)) q (0, 1, 0))
      (swmhdAugmentedField h u v a b q)) := by
    rw [hFY_eq]; intro q; refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i <;> [exact (hhd q).mul (hvd q);
      exact (((hhd q).mul (hud q)).mul (hvd q)).sub (((hhd q).mul (had q)).mul (hbd q));
      exact (((hhd q).mul ((hvd q).pow 2)).add ((differentiableAt_const _).mul ((hhd q).pow 2))).sub
        ((hhd q).mul ((hbd q).pow 2));
      exact (((hhd q).mul (had q)).mul (hvd q)).sub (((hhd q).mul (hbd q)).mul (hud q));
      exact differentiableAt_const 0;
      exact ((hvd q).mul (hAd q)).add (((hhd q).mul (had q)).mul (hvxd q));
      exact ((hvd q).mul (hBd q)).sub (((hhd q).mul (had q)).mul (hvxd q))]
  have hFX_i : ∀ i, (fun q ↦ swmhdFluxX g
      (fderiv ℝ (fun r ↦ swmhdVelU (swmhdAugmentedField h u v a b r)) q (0, 0, 1))
      (swmhdAugmentedField h u v a b q) i) = fun q ↦
      ![h q * u q, h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2,
        h q * u q * v q - h q * a q * b q, 0, h q * b q * u q - h q * a q * v q,
        u q * swmhdAugmentedField h u v a b q 5 - (h q * b q) * fderiv ℝ u q (0, 0, 1),
        u q * swmhdAugmentedField h u v a b q 6 + (h q * b q) * fderiv ℝ u q (0, 0, 1)] i :=
    fun i ↦ by ext q; exact congr_fun (congr_fun hFX_eq q) i
  have hFY_i : ∀ i, (fun q ↦ swmhdFluxY g
      (fderiv ℝ (fun r ↦ swmhdVelV (swmhdAugmentedField h u v a b r)) q (0, 1, 0))
      (swmhdAugmentedField h u v a b q) i) = fun q ↦
      ![h q * v q, h q * u q * v q - h q * a q * b q,
        h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2, h q * a q * v q - h q * b q * u q, 0,
        v q * swmhdAugmentedField h u v a b q 5 + (h q * a q) * fderiv ℝ v q (0, 1, 0),
        v q * swmhdAugmentedField h u v a b q 6 - (h q * a q) * fderiv ℝ v q (0, 1, 0)] i :=
    fun i ↦ by ext q; exact congr_fun (congr_fun hFY_eq q) i
  rw [isClassicalVectorSWMHD_iff, isClassicalGodunovPowellSWMHD_iff]
  constructor
  · rintro ⟨_, _, _, _, hvec⟩
    refine ⟨⟨hhd, hud, hvd, had, hbd, fun p ↦ ?_⟩, fun p ↦ ?_⟩
    · have hp := hvec p
      have h0 := congr_fun hp 0; have h1 := congr_fun hp 1; have h2 := congr_fun hp 2
      have h3 := congr_fun hp 3; have h4 := congr_fun hp 4
      simp only [Pi.add_apply, fd_pi hU_diff, fd_pi hFX_diff, fd_pi hFY_diff] at h0 h1 h2 h3 h4
      rw [hFX_i, hFY_i] at h0 h1 h2 h3 h4
      have hp_ne : h p ≠ 0 := (hh_pos p).ne'
      simp only [swmhdNonconsQ_mulVec_zero, swmhdNonconsR_mulVec_zero, swmhdNonconsQ_mulVec_one,
        swmhdNonconsR_mulVec_one, swmhdNonconsQ_mulVec_two, swmhdNonconsR_mulVec_two,
        swmhdNonconsQ_mulVec_three, swmhdNonconsR_mulVec_three, swmhdNonconsQ_mulVec_four,
        swmhdNonconsR_mulVec_four, fd_pi hU_diff, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, swmhdAugmentedField_zero, swmhdAugmentedField_one,
        swmhdAugmentedField_two, swmhdAugmentedField_three, swmhdAugmentedField_four,
        mul_div_cancel_left₀ _ hp_ne] at h0 h1 h2 h3 h4
      refine ⟨h0, by simpa [mul_add] using h1, by simpa [mul_add] using h2, ?_, ?_⟩
      · rw [fderiv_const_apply (0 : ℝ)] at h3; simpa [mul_add] using h3
      · rw [fderiv_const_apply (0 : ℝ)] at h4; simpa [mul_add] using h4
    · have hp := hvec p; have h5 := congr_fun hp 5; have h6 := congr_fun hp 6
      simp only [Pi.add_apply, fd_pi hU_diff, fd_pi hFX_diff, fd_pi hFY_diff] at h5 h6
      rw [hFX_i, hFY_i] at h5 h6
      simp only [swmhdNonconsQ_mulVec_five, swmhdNonconsR_mulVec_five, swmhdNonconsQ_mulVec_six,
        swmhdNonconsR_mulVec_six, add_zero, Matrix.cons_val] at h5 h6
      exact ⟨by simpa using h5, by simpa using h6⟩
  · rintro ⟨⟨_, _, _, _, _, hgp⟩, haug⟩
    refine ⟨fun p ↦ (hh_pos p).ne', hU_diff, by simpa [hvelU] using huyd,
      by simpa [hvelV] using hvxd, fun p ↦ ?_⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := hgp p; obtain ⟨h5, h6⟩ := haug p
    ext i; simp only [Pi.add_apply, fd_pi hU_diff, fd_pi hFX_diff, fd_pi hFY_diff]
    rw [hFX_i, hFY_i]; have hp_ne : h p ≠ 0 := (hh_pos p).ne'
    fin_cases i
    · simpa using h0
    · simpa [fd_pi hU_diff, hp_ne, mul_add] using h1
    · simpa [fd_pi hU_diff, hp_ne, mul_add] using h2
    · simpa [fd_pi hU_diff, hp_ne, mul_add] using h3
    · simpa [fd_pi hU_diff, hp_ne, mul_add] using h4
    · simpa using h5
    · simpa using h6

/-- For $C^2$ fields with $h > 0$, the 7-component vector PDE `\label{3.8}` for
`swmhdAugmentedField h u v a b` is equivalent to `IsClassicalGodunovPowellSWMHD` alone. -/
theorem isClassicalVectorSWMHD_iff_godunovPowell {g : ℝ}
    {h u v a b : (ℝ × ℝ × ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hh_pos : ∀ p, 0 < h p) :
    IsClassicalVectorSWMHD g (swmhdAugmentedField h u v a b) ↔
      IsClassicalGodunovPowellSWMHD g h u v a b := by
  rw [isClassicalVectorSWMHD_iff_godunovPowell_and_augmented hh hu hv ha hb hh_pos]
  refine ⟨fun hgp ↦ hgp.1, fun hgp ↦ ⟨hgp, ?_⟩⟩
  have hindA : ∀ p, fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
      fderiv ℝ (fun q ↦ (h q * a q) * v q - (h q * b q) * u q) p (0, 0, 1) =
      -u p * (fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)) := fun p ↦ by
    simpa [mul_assoc] using (hgp.2.2.2.2.2 p).2.2.2.1
  have hindB : ∀ p, fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
      fderiv ℝ (fun q ↦ (h q * b q) * u q - (h q * a q) * v q) p (0, 1, 0) =
      -v p * (fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)) := fun p ↦ by
    simpa [mul_assoc] using (hgp.2.2.2.2.2 p).2.2.2.2
  have hA := augmentedDivEqA_of_induction hu hv (hh.mul ha) (hh.mul hb) hindA
  have hB := augmentedDivEqB_of_induction hu hv (hh.mul ha) (hh.mul hb) hindB
  exact fun p ↦ ⟨hA p, hB p⟩

/-- Nontrivial smooth traveling Alfvén-wave witness with $g = 1 > 0$, $h = 2 > 0$, and
everywhere-nonzero $(u, v, a, b)$ satisfying `IsClassicalGodunovPowellSWMHD`,
`IsClassicalConservativeSWMHD`, and `IsClassicalVectorSWMHD`. -/
theorem exists_nontrivial_swmhd_solution :
    ∃ (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ),
      0 < g ∧ (∀ p, 0 < h p) ∧
      (∀ p, u p ≠ 0 ∧ v p ≠ 0 ∧ a p ≠ 0 ∧ b p ≠ 0) ∧
      IsClassicalGodunovPowellSWMHD g h u v a b ∧
      IsClassicalConservativeSWMHD g h u v a b ∧
      IsClassicalVectorSWMHD g (swmhdAugmentedField h u v a b) := by
  let h : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 2; let u : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let v : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ 1 + (p.2.1 - 2 * p.1) ^ 2
  let a : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let b : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ -(1 + (p.2.1 - 2 * p.1) ^ 2)
  have hv_cd : ContDiff ℝ 2 v := by fun_prop
  have hv_fd : ∀ p w : ℝ × ℝ × ℝ,
      fderiv ℝ v p w = 2 * (p.2.1 - 2 * p.1) * (w.2.1 - 2 * w.1) := fun p w ↦ by
    have hx : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := by fun_prop
    have ht : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ 2 * q.1) p := by fun_prop
    have hlin : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1 - 2 * q.1) p := hx.sub ht
    have heq : v = fun q ↦ 1 + (q.2.1 - 2 * q.1) * (q.2.1 - 2 * q.1) := by ext q; dsimp [v]; ring
    rw [heq, fd_add (differentiableAt_const _) (diff_mul hlin hlin), fd_mul hlin hlin,
      fd_sub hx ht, fd_smul 2 (by fun_prop), fd_coord_x, fd_coord_t, fderiv_const_apply, zero_apply]
    ring
  have hdiv : ∀ p, fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
      fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1) = 0 := fun p ↦ by
    rw [fd_const_expr (fun q ↦ h q * a q) 2 (fun _ ↦ by dsimp [h, a]; ring),
      fd_y_zero p (fun _ ↦ rfl), add_zero]
  have hcons : IsClassicalConservativeSWMHD 1 h u v a b := by
    refine ⟨differentiable_const _, differentiable_const _, hv_cd.differentiable (by norm_num),
      differentiable_const _, hv_cd.neg.differentiable (by norm_num), fun p ↦ ?_⟩
    have hvd := hv_cd.differentiable (by norm_num) p
    have hvt : fderiv ℝ v p (1, 0, 0) = -4 * (p.2.1 - 2 * p.1) := by rw [hv_fd]; ring
    have hvx : fderiv ℝ v p (0, 1, 0) = 2 * (p.2.1 - 2 * p.1) := by rw [hv_fd]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fd_const_expr h 2 (fun _ ↦ rfl), fd_const_expr (fun q ↦ h q * u q) 2
        (fun _ ↦ by dsimp [h, u]; ring), fd_y_zero p (fun _ ↦ rfl)]; ring
    · rw [fd_const_expr (fun q ↦ h q * u q) 2 (fun _ ↦ by dsimp [h, u]; ring),
        fd_const_expr (fun q ↦ h q * u q ^ 2 + (1 / 2 : ℝ) * h q ^ 2 - h q * a q ^ 2) 2
          (fun _ ↦ by dsimp [h, u, a]; ring), fd_y_zero p (fun _ ↦ rfl)]; ring
    · have hs1 : (fun q ↦ h q * v q) = fun q ↦ 2 * v q := rfl
      have hs2 : (fun q ↦ h q * u q * v q - h q * a q * b q) = fun q ↦ 4 * v q := by
        ext q; dsimp [h, u, a, b, v]; ring
      rw [hs1, hs2, fd_smul 2 hvd, fd_smul 4 hvd, fd_y_zero p (fun _ ↦ rfl), hvt, hvx]; ring
    · rw [fd_const_expr (fun q ↦ h q * a q) 2 (fun _ ↦ by dsimp [h, a]; ring),
        fd_y_zero p (fun _ ↦ rfl)]; ring
    · have hs1 : (fun q ↦ h q * b q) = fun q ↦ (-2 : ℝ) * v q := by ext q; dsimp [h, b, v]; ring
      have hs2 : (fun q ↦ h q * b q * u q - h q * a q * v q) = fun q ↦ (-4 : ℝ) * v q := by
        ext q; dsimp [h, b, u, a, v]; ring
      rw [hs1, hs2, fd_smul (-2) hvd, fd_smul (-4) hvd, hvt, hvx]; ring
  have hgp := (isClassicalGodunovPowellSWMHD_iff_conservative_of_divFree hdiv).mpr hcons
  have hvec := (isClassicalVectorSWMHD_iff_godunovPowell contDiff_const contDiff_const hv_cd
    contDiff_const hv_cd.neg (fun _ ↦ zero_lt_two)).mpr hgp
  refine ⟨1, h, u, v, a, b, zero_lt_one, fun _ ↦ zero_lt_two, ?_, hgp, hcons, hvec⟩
  intro p; have hpos : 0 < 1 + (p.2.1 - 2 * p.1) ^ 2 := by positivity
  exact ⟨one_ne_zero, hpos.ne', one_ne_zero, (neg_lt_zero.mpr hpos).ne⟩

/-- Non-divergence-free witness separating `IsClassicalGodunovPowellSWMHD` from
`IsClassicalConservativeSWMHD`: $(h, u, v, a, b) = (1 + x^2/2, 0, 0, x, 0)$ with $g = 1$. -/
theorem exists_godunovPowell_not_conservative_swmhd :
    ∃ (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ),
      0 < g ∧ (∀ p, 0 < h p) ∧
      IsClassicalGodunovPowellSWMHD g h u v a b ∧
      ¬ IsClassicalConservativeSWMHD g h u v a b := by
  let h : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ 1 + p.2.1 ^ 2 / 2
  let u : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0; let v : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
  let a : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ p.2.1; let b : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
  have hh_cd : ContDiff ℝ 2 h := by fun_prop
  have ha_cd : ContDiff ℝ 2 a := by fun_prop
  have hh_fd : ∀ p w : ℝ × ℝ × ℝ, fderiv ℝ h p w = p.2.1 * w.2.1 := fun p w ↦ by
    have had := ha_cd.differentiable (by norm_num) p
    have heq : h = fun q ↦ 1 + (1 / 2 : ℝ) * (a q * a q) := by ext q; dsimp [h, a]; ring
    rw [heq, fd_add (differentiableAt_const _) (diff_smul (1 / 2) (diff_mul had had)),
      fd_smul (1 / 2) (diff_mul had had), fd_mul had had, fd_coord_x]; simp; ring
  have hflux_x : ∀ p, fderiv ℝ (fun q ↦ h q * u q ^ 2 + (1 / 2 : ℝ) * h q ^ 2 - h q * a q ^ 2)
      p (0, 1, 0) = -p.2.1 * (1 + 3 * p.2.1 ^ 2 / 2) := fun p ↦ by
    have hhd := hh_cd.differentiable (by norm_num) p
    have had := ha_cd.differentiable (by norm_num) p
    have heq : (fun q ↦ h q * u q ^ 2 + (1 / 2 : ℝ) * h q ^ 2 - h q * a q ^ 2) =
        fun q ↦ (1 / 2 : ℝ) * (h q * h q) - h q * (a q * a q) := by ext q; dsimp [u]; ring
    rw [heq, fd_sub (diff_smul (1 / 2) (diff_mul hhd hhd)) (diff_mul hhd (diff_mul had had)),
      fd_smul (1 / 2) (diff_mul hhd hhd), fd_mul hhd hhd, fd_mul hhd (diff_mul had had),
      fd_mul had had, hh_fd, fd_coord_x]; dsimp [h, a]; ring
  refine ⟨1, h, u, v, a, b, zero_lt_one, fun p ↦ by dsimp [h]; positivity, ?_, ?_⟩
  · refine ⟨hh_cd.differentiable (by norm_num), differentiable_const _, differentiable_const _,
      ha_cd.differentiable (by norm_num), differentiable_const _, fun p ↦ ?_⟩
    have hha_x : fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) = 1 + 3 * p.2.1 ^ 2 / 2 := by
      rw [fd_mul (hh_cd.differentiable (by norm_num) p) (ha_cd.differentiable (by norm_num) p),
        hh_fd, fd_coord_x]; dsimp [h, a]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fd_t_zero p (fun _ ↦ rfl), fd_const_expr (fun q ↦ h q * u q) 0
        (fun _ ↦ by dsimp [u]; ring), fd_const_expr (fun q ↦ h q * v q) 0
        (fun _ ↦ by dsimp [v]; ring)]; ring
    · rw [fd_const_expr (fun q ↦ h q * u q) 0 (fun _ ↦ by dsimp [u]; ring),
        fd_const_expr (fun q ↦ h q * u q * v q - h q * a q * b q) 0
          (fun _ ↦ by dsimp [u, b]; ring), fd_y_zero p (fun _ ↦ rfl), hflux_x, hha_x]
      dsimp [a]; ring
    · rw [fd_const_expr (fun q ↦ h q * v q) 0 (fun _ ↦ by dsimp [v]; ring),
        fd_const_expr (fun q ↦ h q * u q * v q - h q * a q * b q) 0
          (fun _ ↦ by dsimp [u, b]; ring), fd_y_zero p (fun _ ↦ rfl), fd_y_zero p (fun _ ↦ rfl)]
      dsimp [b]; ring
    · rw [fd_t_zero p (fun _ ↦ rfl), fd_const_expr (fun q ↦ h q * a q * v q - h q * b q * u q) 0
        (fun _ ↦ by dsimp [v, b]; ring)]; dsimp [u]; ring
    · rw [fd_const_expr (fun q ↦ h q * b q) 0 (fun _ ↦ by dsimp [b]; ring),
        fd_const_expr (fun q ↦ h q * b q * u q - h q * a q * v q) 0
          (fun _ ↦ by dsimp [v, b]; ring)]; dsimp [v]; ring
  · intro hcons; have hp := (hcons.2.2.2.2.2 (0, 1, 0)).2.1
    rw [fd_const_expr (fun q ↦ h q * u q) 0 (fun _ ↦ by dsimp [u]; ring),
      fd_const_expr (fun q ↦ h q * u q * v q - h q * a q * b q) 0
        (fun _ ↦ by dsimp [u, b]; ring), hflux_x] at hp
    norm_num at hp

/-- Negative witness: a smooth strictly positive state `(h, u, v, a, b) = (1 + t^2, 0, 0, 0, 0)`
failing `IsClassicalGodunovPowellSWMHD`, `IsClassicalConservativeSWMHD`, and
`IsClassicalVectorSWMHD`. -/
theorem exists_not_godunovPowell_swmhd :
    ∃ (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ),
      0 < g ∧ (∀ p, 0 < h p) ∧
      ¬ IsClassicalGodunovPowellSWMHD g h u v a b ∧
      ¬ IsClassicalConservativeSWMHD g h u v a b ∧
      ¬ IsClassicalVectorSWMHD g (swmhdAugmentedField h u v a b) := by
  let h : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ 1 + p.1 ^ 2
  have hh_cd : ContDiff ℝ 2 h := by fun_prop
  have hh_fd : ∀ p w : ℝ × ℝ × ℝ, fderiv ℝ h p w = 2 * p.1 * w.1 := fun p w ↦ by
    have hft := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).differentiableAt
    have heq : h = fun q ↦ 1 + q.1 * q.1 := by ext q; dsimp [h]; ring
    rw [heq, fd_add (differentiableAt_const _) (diff_mul hft hft), fd_mul hft hft, fd_coord_t]
    simp; ring
  have hnot_gp : ¬ IsClassicalGodunovPowellSWMHD 1 h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) := by intro hgp; have hp := (hgp.2.2.2.2.2 (1, 0, 0)).1; simp [hh_fd] at hp
  have hnot_cons : ¬ IsClassicalConservativeSWMHD 1 h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) := by intro hcons; have hp := (hcons.2.2.2.2.2 (1, 0, 0)).1; simp [hh_fd] at hp
  have hnot_vec : ¬ IsClassicalVectorSWMHD 1
      (swmhdAugmentedField h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) := by
    rw [isClassicalVectorSWMHD_iff_godunovPowell hh_cd contDiff_const contDiff_const contDiff_const
      contDiff_const (fun p ↦ by dsimp [h]; positivity)]; exact hnot_gp
  exact ⟨1, h, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, zero_lt_one,
    fun p ↦ by dsimp [h]; positivity, hnot_gp, hnot_cons, hnot_vec⟩

end ContinuousPDEs

end Papers.arxiv_2212_02682
