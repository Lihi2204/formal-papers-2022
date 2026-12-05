module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, "A monotonicity version of
   a concavity theorem of Lieb", arXiv:2203.02789, https://arxiv.org/abs/2203.02789, DOI:
   https://doi.org/10.1007/s00013-022-01774-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef

/-!
# Gibbs Variational Principles and Rockafellar's Partial Extremization Lemma

This module formalizes the variational preliminaries and duality remarks of Eric A. Carlen,
*A monotonicity version of a concavity theorem of Lieb* (`arXiv:2203.02789`, *Archiv der
Mathematik*, 2022):

- The trace-exponential Gibbs variational principle (`\eqref{gibbs2}`), expressing
  `\log \mathrm{Tr}[e^K]` as the supremum of `\mathrm{Tr}[X K] - \mathrm{Tr}[X \log X]` over
  positive definite density matrices `X` (and over all density matrices).
- The relative-entropy Gibbs variational principle (`\eqref{gibbs4}`), expressing
  `\log \mathrm{Tr}[e^{K + \log W}]` for positive definite `W` as the supremum of
  `\mathrm{Tr}[X K] - D(X \Vert W)` over positive definite density matrices `X` (and over all
  density matrices).
- Rockafellar's partial extremization lemma (`Lemma 1.3`): partial infima of
  jointly convex functions are convex and partial suprema of jointly concave functions are concave,
  for both general convex domains and product domains.
- Carlen's duality remark following `\label{rock}`: log-concavity of
  `W \mapsto \mathrm{Tr}[\exp(K + \log W)]` deduced via Lemma 1.3 from `\eqref{gibbs4}` and joint
  convexity of relative entropy, the `C^2` log-concavity comparison identity
  `(\log f)'' = -(f'/f)^2 + f''/f`, non-equivalence of concavity of `f` vs `\log f`, and the
  equivalence of monotonicity for `f` and `\log f`.

## Main declarations

- `Papers.arxiv_2203_02789.gibbsVariational_le`,
  `Papers.arxiv_2203_02789.gibbsVariational_eq_sSup_posDef`,
  `Papers.arxiv_2203_02789.gibbsVariational_eq_sSup`.
- `Papers.arxiv_2203_02789.relativeEntropy_eq_toReal_of_posDef`,
  `Papers.arxiv_2203_02789.gibbsVariational_add_log_le`,
  `Papers.arxiv_2203_02789.gibbsVariational_add_log_eq_sSup_posDef`,
  `Papers.arxiv_2203_02789.gibbsVariational_add_log_eq_sSup`.
- `Papers.arxiv_2203_02789.concaveOn_sSup_of_jointly_concave`,
  `Papers.arxiv_2203_02789.concaveOn_sSup_prod`,
  `Papers.arxiv_2203_02789.convexOn_sInf_of_jointly_convex`,
  `Papers.arxiv_2203_02789.convexOn_sInf_prod`.
- `Papers.arxiv_2203_02789.concaveOn_log_re_trace_exp_add_cfc_log`,
  `Papers.arxiv_2203_02789.concaveOn_log_comp_of_concaveOn`,
  `Papers.arxiv_2203_02789.second_deriv_log_comp`,
  `Papers.arxiv_2203_02789.log_exp_concave_not_concave_exp`,
  `Papers.arxiv_2203_02789.log_monotone_iff`.

## Source correspondence

`main.tex` (`arXiv:2203.02789`):
- `\eqref{gibbs2}` (`L182-184`): `gibbsVariational_le`, `gibbsVariational_eq_sSup_posDef`,
  `gibbsVariational_eq_sSup`.
- `\eqref{gibbs4}` (`L188-192`): `gibbsVariational_add_log_le`,
  `gibbsVariational_add_log_eq_sSup_posDef`, `gibbsVariational_add_log_eq_sSup` (unifying the minor
  dimension-index typo `M_m^{++}(\mathbb{C})` at `L189` to `M_n^{++}(\mathbb{C})`).
- Lemma 1.3 `\label{rock}` (`L223-225`): `concaveOn_sSup_of_jointly_concave`,
  `concaveOn_sSup_prod`, `convexOn_sInf_of_jointly_convex`, `convexOn_sInf_prod`.
- Remark (`L227-234`): `concaveOn_log_re_trace_exp_add_cfc_log`,
  `concaveOn_log_comp_of_concaveOn`, `second_deriv_log_comp`, `log_exp_concave_not_concave_exp`,
  `log_monotone_iff`.

## Formalization Notes

None in this module (the `M_m^{++}(\mathbb{C})` dimension-index typo for `W` at `L189` is quietly
unified to `M_n^{++}(\mathbb{C})`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_02789

open Matrix
open scoped ComplexOrder

/-! ### Section 1: Gibbs Variational Principles (`\eqref{gibbs2}` and `\eqref{gibbs4}`) -/

section GibbsVariational

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gibbs variational upper bound (`\eqref{gibbs2}`)**: for any Hermitian matrix `K` and any
density matrix `X`, `re Tr(X * K) - re Tr(X * log X) ≤ log (re Tr(exp K))`. -/
theorem gibbsVariational_le {K X : Matrix n n ℂ} (hK : K.IsHermitian)
    (hX : X.IsDensityMatrix) :
    RCLike.re (X * K).trace - RCLike.re (X * cfc Real.log X).trace ≤
      Real.log (RCLike.re (NormedSpace.exp K).trace) := by
  have hle := hK.neg.gibbsFreeEnergy_le zero_lt_one hX
  rw [gibbsFreeEnergy_def, inv_one, one_smul, neg_neg, one_mul, neg_mul, one_mul, neg_mul,
    trace_neg, map_neg, trace_mul_comm K X] at hle
  rw [hX.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log] at hle
  linarith

/-- **Gibbs variational principle (`\eqref{gibbs2}`, positive definite domain)**: for any
Hermitian matrix `K` on a nonempty index type `n`, `log (re Tr(exp K))` equals the supremum of
`re Tr(X * K) - re Tr(X * log X)` over positive definite density matrices `X`. -/
theorem gibbsVariational_eq_sSup_posDef [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    Real.log (RCLike.re (NormedSpace.exp K).trace) =
      sSup {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧ X.PosDef ∧
        v = RCLike.re (X * K).trace - RCLike.re (X * cfc Real.log X).trace} := by
  let S : Set ℝ := {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧ X.PosDef ∧
    v = RCLike.re (X * K).trace - RCLike.re (X * cfc Real.log X).trace}
  let ρ : Matrix n n ℂ := gibbsDensity (-K) 1
  have hρ_dm : ρ.IsDensityMatrix := hK.neg.isDensityMatrix_gibbsDensity 1
  have hρ_pd : ρ.PosDef := hK.neg.posDef_gibbsDensity 1
  have hρ_eq : RCLike.re (ρ * K).trace - RCLike.re (ρ * cfc Real.log ρ).trace =
      Real.log (RCLike.re (NormedSpace.exp K).trace) := by
    have heq := hK.neg.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy zero_lt_one
    simp only [gibbsFreeEnergy_def, inv_one, one_smul, neg_neg, one_mul, neg_mul,
      trace_neg, map_neg] at heq
    rw [trace_mul_comm K ρ, hρ_dm.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log] at heq
    linarith
  refine le_antisymm ?_ (csSup_le ⟨_, ⟨ρ, hρ_dm, hρ_pd, rfl⟩⟩ ?_)
  · refine le_csSup ⟨Real.log (RCLike.re (NormedSpace.exp K).trace), ?_⟩
      ⟨ρ, hρ_dm, hρ_pd, hρ_eq.symm⟩
    rintro v ⟨X, hX, _, rfl⟩
    exact gibbsVariational_le hK hX
  · rintro v ⟨X, hX, _, rfl⟩
    exact gibbsVariational_le hK hX

/-- **Gibbs variational principle (`\eqref{gibbs2}`, full density-matrix domain)**: for any
Hermitian matrix `K` on a nonempty index type `n`, `log (re Tr(exp K))` equals the supremum of
`re Tr(X * K) - re Tr(X * log X)` over all density matrices `X`. -/
theorem gibbsVariational_eq_sSup [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    Real.log (RCLike.re (NormedSpace.exp K).trace) =
      sSup {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧
        v = RCLike.re (X * K).trace - RCLike.re (X * cfc Real.log X).trace} := by
  let S_all : Set ℝ := {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧
    v = RCLike.re (X * K).trace - RCLike.re (X * cfc Real.log X).trace}
  let ρ : Matrix n n ℂ := gibbsDensity (-K) 1
  have hρ_dm : ρ.IsDensityMatrix := hK.neg.isDensityMatrix_gibbsDensity 1
  have hρ_pd : ρ.PosDef := hK.neg.posDef_gibbsDensity 1
  have hsub : {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧ X.PosDef ∧
      v = RCLike.re (X * K).trace - RCLike.re (X * cfc Real.log X).trace} ⊆ S_all := by
    rintro v ⟨X, hX, _, hv⟩
    exact ⟨X, hX, hv⟩
  refine le_antisymm ?_ (csSup_le ⟨_, ⟨ρ, hρ_dm, rfl⟩⟩ ?_)
  · rw [gibbsVariational_eq_sSup_posDef hK]
    refine csSup_le_csSup ⟨Real.log (RCLike.re (NormedSpace.exp K).trace), ?_⟩
      ⟨_, ⟨ρ, hρ_dm, hρ_pd, rfl⟩⟩ hsub
    rintro v ⟨X, hX, rfl⟩
    exact gibbsVariational_le hK hX
  · rintro v ⟨X, hX, rfl⟩
    exact gibbsVariational_le hK hX

/-- When `W` is positive definite, `relativeEntropy X W` is finite and equals its `.toReal`
projection in `EReal`. -/
theorem relativeEntropy_eq_toReal_of_posDef {W : Matrix n n ℂ} (hW : W.PosDef)
    (X : Matrix n n ℂ) :
    relativeEntropy X W = ((relativeEntropy X W).toReal : EReal) := by
  rw [relativeEntropy_of_posDef hW, EReal.toReal_coe]

/-- Explicit real-valued relative entropy formula for positive definite `W`:
`(relativeEntropy X W).toReal = re Tr(X * log X) - re Tr(X * log W)`. -/
theorem relativeEntropy_toReal_of_posDef (X : Matrix n n ℂ) {W : Matrix n n ℂ} (hW : W.PosDef) :
    (relativeEntropy X W).toReal =
      RCLike.re (X * cfc Real.log X).trace - RCLike.re (X * cfc Real.log W).trace := by
  rw [relativeEntropy_of_posDef hW, EReal.toReal_coe, mul_sub, trace_sub, map_sub]

/-- **Relative-entropy Gibbs variational inequality (`\eqref{gibbs4}`)**: for any Hermitian matrix
`K`, positive definite `W`, and density matrix `X`,
`re Tr(X * K) - D(X \Vert W) ≤ log (re Tr(exp (K + log W)))`. -/
theorem gibbsVariational_add_log_le {K W X : Matrix n n ℂ} (hK : K.IsHermitian) (hW : W.PosDef)
    (hX : X.IsDensityMatrix) :
    RCLike.re (X * K).trace - (relativeEntropy X W).toReal ≤
      Real.log (RCLike.re (NormedSpace.exp (K + cfc Real.log W)).trace) := by
  have hKlog : (K + cfc Real.log W).IsHermitian :=
    hK.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log W))
  have hle := gibbsVariational_le hKlog hX
  rw [mul_add, trace_add, map_add] at hle
  rw [relativeEntropy_toReal_of_posDef X hW]
  linarith

/-- **Relative-entropy Gibbs variational principle (`\eqref{gibbs4}`, positive definite domain)**:
for any Hermitian matrix `K` and positive definite `W` on a nonempty index type `n`,
`log (re Tr(exp (K + log W)))` equals the supremum of `re Tr(X * K) - D(X \Vert W)` over
positive definite density matrices `X`. -/
theorem gibbsVariational_add_log_eq_sSup_posDef [Nonempty n] {K W : Matrix n n ℂ}
    (hK : K.IsHermitian) (hW : W.PosDef) :
    Real.log (RCLike.re (NormedSpace.exp (K + cfc Real.log W)).trace) =
      sSup {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧ X.PosDef ∧
        v = RCLike.re (X * K).trace - (relativeEntropy X W).toReal} := by
  have hKlog : (K + cfc Real.log W).IsHermitian :=
    hK.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log W))
  have hset :
      {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧ X.PosDef ∧
        v = RCLike.re (X * K).trace - (relativeEntropy X W).toReal} =
      {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧ X.PosDef ∧
        v = RCLike.re (X * (K + cfc Real.log W)).trace -
          RCLike.re (X * cfc Real.log X).trace} := by
    ext v
    refine exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [relativeEntropy_toReal_of_posDef X hW, mul_add, trace_add, map_add]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact gibbsVariational_eq_sSup_posDef hKlog

/-- **Relative-entropy Gibbs variational principle (`\eqref{gibbs4}`, full density-matrix domain)**:
for any Hermitian matrix `K` and positive definite `W` on a nonempty index type `n`,
`log (re Tr(exp (K + log W)))` equals the supremum of `re Tr(X * K) - D(X \Vert W)` over all
density matrices `X`. -/
theorem gibbsVariational_add_log_eq_sSup [Nonempty n] {K W : Matrix n n ℂ}
    (hK : K.IsHermitian) (hW : W.PosDef) :
    Real.log (RCLike.re (NormedSpace.exp (K + cfc Real.log W)).trace) =
      sSup {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧
        v = RCLike.re (X * K).trace - (relativeEntropy X W).toReal} := by
  have hKlog : (K + cfc Real.log W).IsHermitian :=
    hK.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log W))
  have hset :
      {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧
        v = RCLike.re (X * K).trace - (relativeEntropy X W).toReal} =
      {v : ℝ | ∃ X : Matrix n n ℂ, X.IsDensityMatrix ∧
        v = RCLike.re (X * (K + cfc Real.log W)).trace -
          RCLike.re (X * cfc Real.log X).trace} := by
    ext v
    refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
    rw [relativeEntropy_toReal_of_posDef X hW, mul_add, trace_add, map_add]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact gibbsVariational_eq_sSup hKlog

end GibbsVariational

/-! ### Section 2: Lemma 1.3 and Duality Remark -/

section RockafellarExtremization

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- **Lemma 1.3 (`\label{rock}`, partial supremum of a jointly concave function on a general
convex domain)**: if `f : E → F → ℝ` is jointly concave on a convex set `D ⊆ E × F` and the fiber
supremum is bounded above at each `x ∈ Prod.fst '' D`, then `x ↦ sSup {f x y | (x, y) ∈ D}` is
concave on `Prod.fst '' D`. -/
theorem concaveOn_sSup_of_jointly_concave {D : Set (E × F)} {f : E → F → ℝ}
    (hf : ConcaveOn ℝ D (fun p : E × F ↦ f p.1 p.2))
    (hbdd : ∀ x ∈ Prod.fst '' D, BddAbove {v : ℝ | ∃ y : F, (x, y) ∈ D ∧ f x y = v}) :
    ConcaveOn ℝ (Prod.fst '' D)
      (fun x ↦ sSup {v : ℝ | ∃ y : F, (x, y) ∈ D ∧ f x y = v}) := by
  let S : Set E := Prod.fst '' D
  let g : E → ℝ := fun x ↦ sSup {v : ℝ | ∃ y : F, (x, y) ∈ D ∧ f x y = v}
  refine ⟨hf.1.linear_image (LinearMap.fst ℝ E F), fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hT₁_ne : {v : ℝ | ∃ y : F, (x₁, y) ∈ D ∧ f x₁ y = v}.Nonempty := by
    obtain ⟨p₁, hp₁, hfst₁⟩ := hx₁
    exact ⟨f x₁ p₁.2, p₁.2, by rwa [← hfst₁, Prod.mk.eta], rfl⟩
  have hT₂_ne : {v : ℝ | ∃ y : F, (x₂, y) ∈ D ∧ f x₂ y = v}.Nonempty := by
    obtain ⟨p₂, hp₂, hfst₂⟩ := hx₂
    exact ⟨f x₂ p₂.2, p₂.2, by rwa [← hfst₂, Prod.mk.eta], rfl⟩
  have hx_mem : a • x₁ + b • x₂ ∈ S :=
    hf.1.linear_image (LinearMap.fst ℝ E F) hx₁ hx₂ ha hb hab
  have hxy (y₁ y₂ : F) (hy₁ : (x₁, y₁) ∈ D) (hy₂ : (x₂, y₂) ∈ D) :
      a * f x₁ y₁ + b * f x₂ y₂ ≤ g (a • x₁ + b • x₂) := by
    have hcomb : (a • x₁ + b • x₂, a • y₁ + b • y₂) ∈ D := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk] using hf.1 hy₁ hy₂ ha hb hab
    have hconc := hf.2 hy₁ hy₂ ha hb hab
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at hconc
    exact hconc.trans (le_csSup (hbdd _ hx_mem) ⟨a • y₁ + b • y₂, hcomb, rfl⟩)
  have hstep1 (y₂ : F) (hy₂ : (x₂, y₂) ∈ D) :
      a * g x₁ + b * f x₂ y₂ ≤ g (a • x₁ + b • x₂) := by
    have hle : g x₁ ≤ (g (a • x₁ + b • x₂) - b * f x₂ y₂) / a := by
      refine csSup_le hT₁_ne ?_
      rintro v ⟨y₁, hy₁, rfl⟩
      exact (le_div_iff₀ ha_pos).mpr (by linarith [hxy y₁ y₂ hy₁ hy₂])
    have hmul := (le_div_iff₀ ha_pos).mp hle
    linarith
  have hle2 : g x₂ ≤ (g (a • x₁ + b • x₂) - a * g x₁) / b := by
    refine csSup_le hT₂_ne ?_
    rintro v ⟨y₂, hy₂, rfl⟩
    exact (le_div_iff₀ hb_pos).mpr (by linarith [hstep1 y₂ hy₂])
  have hmul2 := (le_div_iff₀ hb_pos).mp hle2
  change a * g x₁ + b * g x₂ ≤ g (a • x₁ + b • x₂)
  linarith

/-- **Lemma 1.3 (`\label{rock}`, partial supremum over a product domain)**: if `f : E → F → ℝ` is
jointly concave on `S ×ˢ T` with `T.Nonempty` and `BddAbove (f x '' T)` for all `x ∈ S`, then
`x ↦ sSup (f x '' T)` is concave on `S`. -/
theorem concaveOn_sSup_prod {S : Set E} {T : Set F} {f : E → F → ℝ}
    (hf : ConcaveOn ℝ (S ×ˢ T) (fun p : E × F ↦ f p.1 p.2)) (hT : T.Nonempty)
    (hbdd : ∀ x ∈ S, BddAbove (f x '' T)) :
    ConcaveOn ℝ S (fun x ↦ sSup (f x '' T)) := by
  have hfst : Prod.fst '' (S ×ˢ T) = S := Set.fst_image_prod S hT
  have hbdd' : ∀ x ∈ Prod.fst '' (S ×ˢ T),
      BddAbove {v : ℝ | ∃ y : F, (x, y) ∈ S ×ˢ T ∧ f x y = v} := by
    intro x hx
    rw [hfst] at hx
    refine (hbdd x hx).mono ?_
    rintro v ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, rfl⟩
  have hconc := concaveOn_sSup_of_jointly_concave hf hbdd'
  rw [hfst] at hconc
  refine hconc.congr fun x hx ↦ ?_
  dsimp only
  congr 1
  ext v
  simp [hx]

/-- **Lemma 1.3 (`\label{rock}`, partial infimum of a jointly convex function on a general convex
domain)**: if `f : E → F → ℝ` is jointly convex on a convex set `D ⊆ E × F` and the fiber infimum
is bounded below at each `x ∈ Prod.fst '' D`, then `x ↦ sInf {f x y | (x, y) ∈ D}` is convex on
`Prod.fst '' D`. -/
theorem convexOn_sInf_of_jointly_convex {D : Set (E × F)} {f : E → F → ℝ}
    (hf : ConvexOn ℝ D (fun p : E × F ↦ f p.1 p.2))
    (hbdd : ∀ x ∈ Prod.fst '' D, BddBelow {v : ℝ | ∃ y : F, (x, y) ∈ D ∧ f x y = v}) :
    ConvexOn ℝ (Prod.fst '' D)
      (fun x ↦ sInf {v : ℝ | ∃ y : F, (x, y) ∈ D ∧ f x y = v}) := by
  let S : Set E := Prod.fst '' D
  let g : E → ℝ := fun x ↦ sInf {v : ℝ | ∃ y : F, (x, y) ∈ D ∧ f x y = v}
  refine ⟨hf.1.linear_image (LinearMap.fst ℝ E F), fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hT₁_ne : {v : ℝ | ∃ y : F, (x₁, y) ∈ D ∧ f x₁ y = v}.Nonempty := by
    obtain ⟨p₁, hp₁, hfst₁⟩ := hx₁
    exact ⟨f x₁ p₁.2, p₁.2, by rwa [← hfst₁, Prod.mk.eta], rfl⟩
  have hT₂_ne : {v : ℝ | ∃ y : F, (x₂, y) ∈ D ∧ f x₂ y = v}.Nonempty := by
    obtain ⟨p₂, hp₂, hfst₂⟩ := hx₂
    exact ⟨f x₂ p₂.2, p₂.2, by rwa [← hfst₂, Prod.mk.eta], rfl⟩
  have hx_mem : a • x₁ + b • x₂ ∈ S :=
    hf.1.linear_image (LinearMap.fst ℝ E F) hx₁ hx₂ ha hb hab
  have hxy (y₁ y₂ : F) (hy₁ : (x₁, y₁) ∈ D) (hy₂ : (x₂, y₂) ∈ D) :
      g (a • x₁ + b • x₂) ≤ a * f x₁ y₁ + b * f x₂ y₂ := by
    have hcomb : (a • x₁ + b • x₂, a • y₁ + b • y₂) ∈ D := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk] using hf.1 hy₁ hy₂ ha hb hab
    have hconv := hf.2 hy₁ hy₂ ha hb hab
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at hconv
    exact (csInf_le (hbdd _ hx_mem) ⟨a • y₁ + b • y₂, hcomb, rfl⟩).trans hconv
  have hstep1 (y₂ : F) (hy₂ : (x₂, y₂) ∈ D) :
      g (a • x₁ + b • x₂) ≤ a * g x₁ + b * f x₂ y₂ := by
    have hle : (g (a • x₁ + b • x₂) - b * f x₂ y₂) / a ≤ g x₁ := by
      refine le_csInf hT₁_ne ?_
      rintro v ⟨y₁, hy₁, rfl⟩
      exact (div_le_iff₀ ha_pos).mpr (by linarith [hxy y₁ y₂ hy₁ hy₂])
    have hmul := (div_le_iff₀ ha_pos).mp hle
    linarith
  have hle2 : (g (a • x₁ + b • x₂) - a * g x₁) / b ≤ g x₂ := by
    refine le_csInf hT₂_ne ?_
    rintro v ⟨y₂, hy₂, rfl⟩
    exact (div_le_iff₀ hb_pos).mpr (by linarith [hstep1 y₂ hy₂])
  have hmul2 := (div_le_iff₀ hb_pos).mp hle2
  change g (a • x₁ + b • x₂) ≤ a * g x₁ + b * g x₂
  linarith

/-- **Lemma 1.3 (`\label{rock}`, partial infimum over a product domain)**: if `f : E → F → ℝ` is
jointly convex on `S ×ˢ T` with `T.Nonempty` and `BddBelow (f x '' T)` for all `x ∈ S`, then
`x ↦ sInf (f x '' T)` is convex on `S`. -/
theorem convexOn_sInf_prod {S : Set E} {T : Set F} {f : E → F → ℝ}
    (hf : ConvexOn ℝ (S ×ˢ T) (fun p : E × F ↦ f p.1 p.2)) (hT : T.Nonempty)
    (hbdd : ∀ x ∈ S, BddBelow (f x '' T)) :
    ConvexOn ℝ S (fun x ↦ sInf (f x '' T)) := by
  have hfst : Prod.fst '' (S ×ˢ T) = S := Set.fst_image_prod S hT
  have hbdd' : ∀ x ∈ Prod.fst '' (S ×ˢ T),
      BddBelow {v : ℝ | ∃ y : F, (x, y) ∈ S ×ˢ T ∧ f x y = v} := by
    intro x hx
    rw [hfst] at hx
    refine (hbdd x hx).mono ?_
    rintro v ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, rfl⟩
  have hconv := convexOn_sInf_of_jointly_convex hf hbdd'
  rw [hfst] at hconv
  refine hconv.congr fun x hx ↦ ?_
  dsimp only
  congr 1
  ext v
  simp [hx]

end RockafellarExtremization

section DualityRemark

/-- **Carlen's Remark following Lemma 1.3 (`main.tex` L227–229)**: for every Hermitian matrix `K`,
`W ↦ log (re Tr(exp (K + log W)))` is concave on positive definite matrices `W`, deduced directly
from `\eqref{gibbs4}`, joint convexity of relative entropy, and Lemma 1.3. -/
theorem concaveOn_log_re_trace_exp_add_cfc_log {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ConcaveOn ℝ {W : Matrix n n ℂ | W.PosDef}
      (fun W ↦ Real.log (RCLike.re (NormedSpace.exp (K + cfc Real.log W)).trace)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨TauCeti.convex_setOfPred_posDef, fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
    simp
  let S : Set (Matrix n n ℂ) := {W : Matrix n n ℂ | W.PosDef}
  let T : Set (Matrix n n ℂ) := {X : Matrix n n ℂ | X.IsDensityMatrix ∧ X.PosDef}
  let f : Matrix n n ℂ → Matrix n n ℂ → ℝ :=
    fun W X ↦ RCLike.re (X * K).trace - (relativeEntropy X W).toReal
  have hS : Convex ℝ S := TauCeti.convex_setOfPred_posDef
  have hT : Convex ℝ T := convex_setOf_isDensityMatrix.inter TauCeti.convex_setOfPred_posDef
  have hT_ne : T.Nonempty := ⟨(Fintype.card n : ℝ)⁻¹ • 1,
    isDensityMatrix_inv_card_smul_one, posDef_inv_card_smul_one⟩
  have hf_conc : ConcaveOn ℝ (S ×ˢ T) (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ f p.1 p.2) := by
    refine ⟨hS.prod hT, fun ⟨W₁, X₁⟩ ⟨hW₁, hX₁⟩ ⟨W₂, X₂⟩ ⟨hW₂, hX₂⟩ a b ha hb hab ↦ ?_⟩
    have hW₁_pd : W₁.PosDef := hW₁
    have hW₂_pd : W₂.PosDef := hW₂
    have hX₁_pd : X₁.PosDef := hX₁.2
    have hX₂_pd : X₂.PosDef := hX₂.2
    have hjc := jointConvex_re_relativeEntropy_posDef hX₁_pd hX₂_pd hW₁_pd hW₂_pd ha hb hab
    have hW_comb : (a • W₁ + b • W₂).PosDef := hS hW₁ hW₂ ha hb hab
    have hrel (X W : Matrix n n ℂ) (hX_pd : X.PosDef) (hW_pd : W.PosDef) :
        (relativeEntropy X W).toReal = RCLike.re (X * (cfc Real.log X - cfc Real.log W)).trace :=
      by rw [relativeEntropy_of_posDef hW_pd, EReal.toReal_coe]
    have htr_lin :
        RCLike.re ((a • X₁ + b • X₂) * K).trace =
          a * RCLike.re (X₁ * K).trace + b * RCLike.re (X₂ * K).trace := by
      simp only [add_mul, smul_mul_assoc, trace_add, trace_smul, map_add,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, f] at *
    have hX_comb : (a • X₁ + b • X₂).PosDef :=
      TauCeti.convex_setOfPred_posDef hX₁_pd hX₂_pd ha hb hab
    rw [hrel (a • X₁ + b • X₂) (a • W₁ + b • W₂) hX_comb hW_comb,
      hrel X₁ W₁ hX₁_pd hW₁_pd, hrel X₂ W₂ hX₂_pd hW₂_pd, htr_lin]
    linarith
  have hbdd : ∀ W ∈ S, BddAbove (f W '' T) := by
    intro W hW
    refine ⟨Real.log (RCLike.re (NormedSpace.exp (K + cfc Real.log W)).trace), ?_⟩
    rintro v ⟨X, hX, rfl⟩
    exact gibbsVariational_add_log_le hK hW hX.1
  have hconc := concaveOn_sSup_prod hf_conc hT_ne hbdd
  refine hconc.congr fun W hW ↦ ?_
  have hsup := gibbsVariational_add_log_eq_sSup_posDef hK hW
  dsimp only [f, T]
  rw [hsup]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨X, ⟨hX₁, hX₂⟩, rfl⟩; exact ⟨X, hX₁, hX₂, rfl⟩
  · rintro ⟨X, hX₁, hX₂, rfl⟩; exact ⟨X, ⟨hX₁, hX₂⟩, rfl⟩

/-- **Carlen's Remark (`main.tex` L230–232)**: if `f : E → ℝ` is strictly positive and concave on
a convex set `s`, then `Real.log ∘ f` is also concave on `s`. -/
theorem concaveOn_log_comp_of_concaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf_conc : ConcaveOn ℝ s f) (hf_pos : ∀ x ∈ s, 0 < f x) :
    ConcaveOn ℝ s (fun x ↦ Real.log (f x)) := by
  refine ⟨hf_conc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlog_conc :=
    strictConcaveOn_log_Ioi.concaveOn.2 (hf_pos x hx) (hf_pos y hy) ha hb hab
  have hpos_comb : 0 < a * f x + b * f y := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hf_pos y hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hf_pos x hx))
        (mul_nonneg hb (hf_pos y hy).le)
  exact hlog_conc.trans (Real.log_le_log hpos_comb (hf_conc.2 hx hy ha hb hab))

/-- **Second derivative identity (`main.tex` L231)**: for a positive, twice-differentiable scalar
function `f : ℝ → ℝ` at `x`, `(Real.log ∘ f)''(x) = -(f'(x)/f(x))^2 + f''(x)/f(x)`. -/
theorem second_deriv_log_comp {f : ℝ → ℝ} {x : ℝ} (hpos : 0 < f x)
    (hcont : ContinuousAt f x) (hf1 : ∀ᶠ y in nhds x, HasDerivAt f (deriv f y) y)
    (hf2 : HasDerivAt (deriv f) (deriv (deriv f) x) x) :
    HasDerivAt (deriv (Real.log ∘ f))
      (-(deriv f x / f x) ^ 2 + deriv (deriv f) x / f x) x := by
  have hne : ∀ᶠ y in nhds x, f y ≠ 0 := hcont.eventually_ne hpos.ne'
  have h_eq : deriv (Real.log ∘ f) =ᶠ[nhds x] fun y ↦ deriv f y / f y := by
    filter_upwards [hf1, hne] with y hy hyne
    rw [Real.deriv_log_comp_eq_logDeriv hy.differentiableAt hyne, logDeriv_apply]
  have hf_at : HasDerivAt f (deriv f x) x := hf1.self_of_nhds
  have hdiv := hf2.div hf_at hpos.ne'
  refine hdiv.congr_of_eventuallyEq h_eq |>.congr_deriv ?_
  have hfx : f x ≠ 0 := hpos.ne'
  field_simp [hfx]
  ring

/-- **Carlen's Remark (`main.tex` L232)**: `Real.log ∘ Real.exp` is concave on `ℝ`, whereas
`Real.exp` is not concave on `ℝ`; thus log-concavity is strictly weaker than concavity. -/
theorem log_exp_concave_not_concave_exp :
    ConcaveOn ℝ Set.univ (Real.log ∘ Real.exp) ∧ ¬ ConcaveOn ℝ Set.univ Real.exp := by
  refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩, fun hconc ↦ ?_⟩
  · simp [Real.log_exp]
  · have hineq := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    have hlt := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    linarith

/-- **Carlen's Remark (`main.tex` L232)**: for positive quantities, monotonicity of `f` is
equivalent to monotonicity of `log ∘ f`. -/
theorem log_monotone_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b ↔ a ≤ b :=
  Real.log_le_log_iff ha hb

end DualityRemark

end Papers.arxiv_2203_02789
