module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Boosting as Frank-Wolfe", arXiv:2209.10831 (v1), https://arxiv.org/abs/2209.10831.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.AlgebraicCore
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Papers.arxiv_2209_10831.SimplexEntropy
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Compact

/-!
# Fenchel Duality, Edge Minimization Duality, and Restricted-Subset Duality

This module formalizes Lemma 1, Theorem 1 (via the Borwein–Lewis algebraic-core qualification
condition), Lemma 4, Corollary 2, and restricted-subset (`J : Finset (Fin n)`) primal-dual
strong duality from Section 2, Section 4.1, and Appendix A.1 of Mitsuboshi, Hatano, and Takimoto,
*Boosting as Frank-Wolfe* (`arXiv:2209.10831v1`).

## Main declarations

- `fenchelConj_sub_le_and_le_of_le_add`: Lemma `lem:fenchel_conjugate_functions` bounding
  `f⋆(μ) - c ≤ f̃⋆(μ) ≤ f⋆(μ)` when `f ≤ f̃ ≤ f + c`.
- `transposeMulVecCLM`, `transpose_mulVec_dotProduct_eq`, `fenchelConjugate_neg_dotDual_comp_eq`,
  `fenchelConjugate_dotDual_eq`: matrix transpose continuous linear map and adjoint conjugate
  identities.
- `effDom`, `fenchel_weak_duality`, `fenchel_strong_duality_of_zero_mem_algebraicCore`,
  `exists_fenchelDual_attainment_of_zero_mem_algebraicCore`,
  `fenchel_strong_duality_of_hasFenchelQualification`,
  `fenchel_optimality_iff_subdifferential`, and `fenchel_isOptimal_iff_subdifferential`:
  Theorem `thm:strong_duality` on `(Fin m → ℝ, Fin n → ℝ)`.
- `maxCoord`, `maxCoordEReal`, `indicatorProbSimplex`, `fenchelConj_maxCoordEReal`,
  `neg_fenchelConj_indicatorCappedSimplex`, `edge_minimization_strong_duality`, and
  `regularized_edge_minimization_strong_duality`: Lemma `lem:dual_problem` and Corollary
  `lem:smoothed_dual_problem`.
- `maxSubsetCoord`, `maxSubsetCoordEReal`, `indicatorConvexHullActiveBasis`,
  `mem_convexHull_activeBasisSet_iff`, `fenchelConj_maxSubsetCoordEReal`,
  `restricted_edge_minimization_strong_duality`, and
  `restricted_regularized_edge_minimization_strong_duality`: restricted-subset primal-dual strong
  duality over `conv(ℰ_t)` (`contribution.tex:75-96`).

## Source correspondence

- `preliminary.tex:83-97` & `appendix/technical_lemma.tex:135-156`
  (`\label{lem:fenchel_conjugate_functions}`): `fenchelConj_sub_le_and_le_of_le_add`.
- `preliminary.tex:99-137` (`\label{thm:strong_duality}`): `fenchel_weak_duality`,
  `fenchel_strong_duality_of_zero_mem_algebraicCore`, `fenchel_optimality_iff_subdifferential`,
  `fenchel_isOptimal_iff_subdifferential`.
- `appendix/technical_lemma.tex:43-133` (`\label{lem:dual_problem}`,
  `\label{lem:smoothed_dual_problem}`): `edge_minimization_strong_duality`,
  `regularized_edge_minimization_strong_duality`.
- `contribution.tex:75-96`: `restricted_edge_minimization_strong_duality`,
  `restricted_regularized_edge_minimization_strong_duality`.
-/

public section

namespace Papers.arxiv_2209_10831

open Finset
open scoped Pointwise

/-! ### Perturbation bound for Fenchel conjugates (`lem:fenchel_conjugate_functions`) -/

/-- **Lemma `lem:fenchel_conjugate_functions` (`preliminary.tex:83-97`,
`appendix/technical_lemma.tex:135-156`)**:
If `f, f̃ : (Fin m → ℝ) → (-∞, +∞]` satisfy `∀ d, f d ≤ f̃ d ≤ f d + c`, then
`f⋆(μ) - c ≤ f̃⋆(μ) ≤ f⋆(μ)` for all `μ`. -/
theorem fenchelConj_sub_le_and_le_of_le_add {m : ℕ} {f fTilde : (Fin m → ℝ) → EReal} {c : ℝ}
    (h_bounds : ∀ d : Fin m → ℝ, f d ≤ fTilde d ∧ fTilde d ≤ f d + (c : EReal))
    (μ : Fin m → ℝ) :
    fenchelConj f μ - (c : EReal) ≤ fenchelConj fTilde μ ∧
      fenchelConj fTilde μ ≤ fenchelConj f μ := by
  refine ⟨?_, ?_⟩
  · have h_anti : TauCeti.fenchelConjugate (dotBilinear m) (fun d ↦ f d + (c : EReal)) μ ≤
        TauCeti.fenchelConjugate (dotBilinear m) fTilde μ :=
      TauCeti.fenchelConjugate_antitone (dotBilinear m) (fun d ↦ (h_bounds d).2) μ
    rwa [TauCeti.fenchelConjugate_add_const (dotBilinear m) f c μ] at h_anti
  · exact TauCeti.fenchelConjugate_antitone (dotBilinear m) (fun d ↦ (h_bounds d).1) μ

/-! ### Matrix transpose continuous linear map and adjoint conjugate identities -/

/-- Continuous linear map `d ↦ Aᵀ *ᵥ d` from `Fin m → ℝ` to `Fin n → ℝ`. -/
@[expose] noncomputable def transposeMulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.mulVecLin A.transpose).toContinuousLinearMap

@[simp]
theorem transposeMulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) :
    transposeMulVecCLM A d = A.transpose.mulVec d :=
  Matrix.mulVecLin_apply A.transpose d

/-- Adjoint pairing identity: `((Aᵀ *ᵥ d) ⬝ᵥ w) = d ⬝ᵥ (A *ᵥ w)`. -/
theorem transpose_mulVec_dotProduct_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (w : Fin n → ℝ) :
    (A.transpose.mulVec d) ⬝ᵥ w = d ⬝ᵥ (A.mulVec w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem fenchelConjugate_neg_dotDual_comp_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin m → ℝ) → EReal) (w : Fin n → ℝ) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing f
        (-(dotDual w).comp (transposeMulVecCLM A)) =
      fenchelConj f (-(A.mulVec w)) := by
  rw [TauCeti.fenchelConjugate_apply, fenchelConj_apply]
  congr 1; ext d
  rw [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
    transposeMulVecCLM_apply, dotDual_apply, transpose_mulVec_dotProduct_eq, dotProduct_neg]

theorem fenchelConjugate_dotDual_eq {n : ℕ} (g : (Fin n → ℝ) → EReal) (w : Fin n → ℝ) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing g (dotDual w) = fenchelConj g w := by
  rw [TauCeti.fenchelConjugate_apply, fenchelConj_apply]
  congr 1; ext x
  rw [TauCeti.strongDualPairing_apply, dotDual_apply]

/-! ### Fenchel duality via algebraic core (`thm:strong_duality`) -/

/-- Effective domain `dom f = { x | f x ≠ ⊤ }` (`preliminary.tex:122-128`). -/
@[expose] def effDom {m : ℕ} (f : (Fin m → ℝ) → EReal) : Set (Fin m → ℝ) :=
  { x | f x ≠ ⊤ }

theorem effDom_def {m : ℕ} (f : (Fin m → ℝ) → EReal) :
    effDom f = { x | f x ≠ ⊤ } :=
  rfl

@[simp]
theorem mem_effDom_iff {m : ℕ} {f : (Fin m → ℝ) → EReal} {x : Fin m → ℝ} :
    x ∈ effDom f ↔ f x ≠ ⊤ :=
  Iff.rfl

/-- **Theorem `thm:strong_duality` (Weak duality, `preliminary.tex:99-111`)**:
`sup_w (-f⋆(-A w) - g⋆(w)) ≤ inf_d (f(d) + g(Aᵀ d))`. -/
theorem fenchel_weak_duality {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf : ∀ d, f d ≠ ⊥) (hg : ∀ θ, g θ ≠ ⊥) :
    (⨆ w : Fin n → ℝ, -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)) ≤
      ⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d)) := by
  have h := TauCeti.fenchelDualVal_le_fenchelPrimalVal (A := transposeMulVecCLM A) hf hg
  rw [TauCeti.fenchelPrimalVal_def] at h
  simp only [transposeMulVecCLM_apply] at h
  refine le_trans ?_ h
  refine iSup_le fun w ↦ ?_
  calc -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)
      = -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f
            (-(dotDual w).comp (transposeMulVecCLM A)) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g (dotDual w)) := by
          rw [fenchelConjugate_neg_dotDual_comp_eq, fenchelConjugate_dotDual_eq]
    _ ≤ TauCeti.fenchelDualVal f g (transposeMulVecCLM A) :=
          TauCeti.le_fenchelDualVal f g (transposeMulVecCLM A) (dotDual w)

private def fenchelCoreEpiSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin m → ℝ) → EReal) (g : (Fin n → ℝ) → EReal) : Set ((Fin n → ℝ) × ℝ) :=
  { p | ∃ d θ, p.1 = θ - A.transpose.mulVec d ∧ f d + g θ ≤ (p.2 : EReal) }

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = (r : EReal) :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma convex_fenchelCoreEpiSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ θ, g θ ≠ ⊥)
    (hf : Convex ℝ {p : (Fin m → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (fenchelCoreEpiSet A f g) := by
  rintro ⟨u₁, r₁⟩ ⟨d₁, θ₁, hu₁, hle₁⟩ ⟨u₂, r₂⟩ ⟨d₂, θ₂, hu₂, hle₂⟩ a b ha hb hab
  have h1_top : f d₁ + g θ₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₁) hle₁
  have h2_top : f d₂ + g θ₂ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₂) hle₂
  have fd₁_top : f d₁ ≠ ⊤ := fun h ↦ h1_top (by rw [h, EReal.top_add_of_ne_bot (hg_bot _)])
  have gθ₁_top : g θ₁ ≠ ⊤ := fun h ↦ h1_top (by rw [h, EReal.add_top_of_ne_bot (hf_bot _)])
  have fd₂_top : f d₂ ≠ ⊤ := fun h ↦ h2_top (by rw [h, EReal.top_add_of_ne_bot (hg_bot _)])
  have gθ₂_top : g θ₂ ≠ ⊤ := fun h ↦ h2_top (by rw [h, EReal.add_top_of_ne_bot (hf_bot _)])
  obtain ⟨rx₁, hrx₁⟩ := eq_coe_of_ne_top_ne_bot fd₁_top (hf_bot d₁)
  obtain ⟨ry₁, hry₁⟩ := eq_coe_of_ne_top_ne_bot gθ₁_top (hg_bot θ₁)
  obtain ⟨rx₂, hrx₂⟩ := eq_coe_of_ne_top_ne_bot fd₂_top (hf_bot d₂)
  obtain ⟨ry₂, hry₂⟩ := eq_coe_of_ne_top_ne_bot gθ₂_top (hg_bot θ₂)
  rw [hrx₁, hry₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle₁
  rw [hrx₂, hry₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle₂
  have hf_comb := hf (x := (d₁, rx₁)) (by simp [hrx₁]) (y := (d₂, rx₂)) (by simp [hrx₂]) ha hb hab
  have hg_comb := hg (x := (θ₁, ry₁)) (by simp [hry₁]) (y := (θ₂, ry₂)) (by simp [hry₂]) ha hb hab
  simp only [Set.mem_ofPred_eq] at hf_comb hg_comb
  refine ⟨a • d₁ + b • d₂, a • θ₁ + b • θ₂, ?_, ?_⟩
  · dsimp at hu₁ hu₂ ⊢
    rw [hu₁, hu₂, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    module
  · have hsum := add_le_add hf_comb hg_comb
    refine hsum.trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp
    nlinarith

private lemma zero_add_one_mem_algebraicCore_fenchelCoreEpiSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ θ, g θ ≠ ⊥)
    (hf : Convex ℝ {p : (Fin m → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hq : (0 : Fin n → ℝ) ∈ Set.algebraicCore (effDom g - A.transpose.mulVec '' effDom f))
    {p : ℝ} (hp : (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) = (p : EReal)) :
    ((0 : Fin n → ℝ), p + 1) ∈ Set.algebraicCore (fenchelCoreEpiSet A f g) := by
  have hS₁ := convex_fenchelCoreEpiSet A hf_bot hg_bot hf hg
  have hlt : (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) < ((p + 1 : ℝ) : EReal) := by
    rw [hp, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨d₀, hd₀⟩ := iInf_lt_iff.mp hlt
  have hd₀_top : f d₀ + g (A.transpose.mulVec d₀) ≠ ⊤ :=
    ne_top_of_lt hd₀
  have hd₀_bot : f d₀ + g (A.transpose.mulVec d₀) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hf_bot d₀, hg_bot _⟩
  obtain ⟨M₀, hM₀⟩ := eq_coe_of_ne_top_ne_bot hd₀_top hd₀_bot
  have hM₀_lt : M₀ < p + 1 := EReal.coe_lt_coe_iff.mp (hM₀ ▸ hd₀)
  have hq₀ : ((0 : Fin n → ℝ), M₀) ∈ fenchelCoreEpiSet A f g :=
    ⟨d₀, A.transpose.mulVec d₀, by simp, by simp [hM₀]⟩
  rintro ⟨v, s⟩
  obtain ⟨t₁, ht₁, hv⟩ := hq v
  obtain ⟨u, hu, w, ⟨d₁, hd₁_dom, rfl⟩, huw⟩ := hv t₁ ht₁.le le_rfl
  obtain ⟨rx₁, hrx₁⟩ := eq_coe_of_ne_top_ne_bot hd₁_dom (hf_bot d₁)
  obtain ⟨ry₁, hry₁⟩ := eq_coe_of_ne_top_ne_bot hu (hg_bot u)
  have hq₁ : (t₁ • v, rx₁ + ry₁) ∈ fenchelCoreEpiSet A f g :=
    ⟨d₁, u, by simpa using huw.symm, by simp [hrx₁, hry₁, ← EReal.coe_add]⟩
  let δ : ℝ := (p + 1) - M₀
  have hδ : 0 < δ := sub_pos.mpr hM₀_lt
  let C : ℝ := |(rx₁ + ry₁) - M₀ - t₁ * s| + 1
  have hC : 0 < C := by positivity
  let lam₀ : ℝ := min 1 (δ / C)
  have hlam₀_pos : 0 < lam₀ := lt_min zero_lt_one (div_pos hδ hC)
  refine ⟨lam₀ * t₁, mul_pos hlam₀_pos ht₁, fun τ hτ0 hτ ↦ ?_⟩
  let lam : ℝ := τ / t₁
  have hlam0 : 0 ≤ lam := div_nonneg hτ0 ht₁.le
  have hlam_le : lam ≤ lam₀ := (div_le_iff₀ ht₁).mpr hτ
  have hlam1 : lam ≤ 1 := hlam_le.trans (min_le_left _ _)
  have hlam_bd : lam ≤ δ / C := hlam_le.trans (min_le_right _ _)
  have hcomb := hS₁ hq₀ hq₁ (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
  rcases hcomb with ⟨d_lam, θ_lam, h_eq, h_le⟩
  refine ⟨d_lam, θ_lam, ?_, ?_⟩
  · dsimp at h_eq ⊢
    rw [← h_eq, smul_zero, zero_add, zero_add, smul_smul, div_mul_cancel₀ _ ht₁.ne']
  · refine h_le.trans (EReal.coe_le_coe_iff.mpr ?_)
    dsimp
    have hmul1 : lam * ((rx₁ + ry₁) - M₀ - t₁ * s) ≤ lam * C := by
      refine mul_le_mul_of_nonneg_left ?_ hlam0
      exact (le_abs_self _).trans (by dsimp [C]; linarith)
    have hmul2 : lam * C ≤ δ :=
      (mul_le_mul_of_nonneg_right hlam_bd hC.le).trans_eq (div_mul_cancel₀ _ hC.ne')
    have hτ_eq : τ * s = lam * (t₁ * s) := by
      dsimp [lam]; rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ ht₁.ne']
    dsimp [δ] at hmul2
    linarith

private lemma exists_fenchelDual_attainment_of_eq_coe_core {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ θ, g θ ≠ ⊥)
    (hf : Convex ℝ {p : (Fin m → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hq : (0 : Fin n → ℝ) ∈ Set.algebraicCore (effDom g - A.transpose.mulVec '' effDom f))
    {p : ℝ} (hp : (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) = (p : EReal)) :
    ∃ wBar : Fin n → ℝ,
      (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) =
        -(fenchelConj f (-(A.mulVec wBar)) + fenchelConj g wBar) := by
  let S₁ := fenchelCoreEpiSet A f g
  let S₂ : Set ((Fin n → ℝ) × ℝ) := { q | q.1 = 0 ∧ q.2 < p }
  have hS₁_conv : Convex ℝ S₁ := convex_fenchelCoreEpiSet A hf_bot hg_bot hf hg
  have hS₂_conv : Convex ℝ S₂ := by
    have h_eq : S₂ = ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Iio p := by
      ext q; simp [S₂]
    rw [h_eq]; exact (convex_singleton 0).prod (convex_Iio p)
  have hS₁_core : (Set.algebraicCore S₁).Nonempty :=
    ⟨((0 : Fin n → ℝ), p + 1),
      zero_add_one_mem_algebraicCore_fenchelCoreEpiSet A hf_bot hg_bot hf hg hq hp⟩
  have hS₂_ne : S₂.Nonempty := ⟨(0, p - 1), rfl, by linarith⟩
  have hdisj : Disjoint S₂ (Set.algebraicCore S₁) := Set.disjoint_left.mpr fun q hq₂ hq₁ ↦ by
    obtain ⟨d, θ, h1, h2⟩ := Set.algebraicCore_subset S₁ hq₁
    have hθ : θ = A.transpose.mulVec d := sub_eq_zero.mp (hq₂.1 ▸ h1).symm
    have hle : (p : EReal) ≤ f d + g (A.transpose.mulVec d) := hp ▸ iInf_le _ d
    rw [← hθ] at hle
    exact not_lt_of_ge (hle.trans h2) (EReal.coe_lt_coe_iff.mpr hq₂.2)
  obtain ⟨Φ, α, hΦ_ne, hΦ₁, hΦ₂⟩ :=
    Convex.exists_ne_zero_separating_of_disjoint_algebraicCore
      hS₁_conv hS₂_conv hS₁_core hS₂_ne hdisj
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ := Φ.comp (LinearMap.inl ℝ (Fin n → ℝ) ℝ)
  let c : ℝ := Φ (0, 1)
  have hΦ_decomp (u : Fin n → ℝ) (r : ℝ) : Φ (u, r) = ℓ u + c * r := by
    rw [show ((u, r) : (Fin n → ℝ) × ℝ) = (u, 0) + r • ((0 : Fin n → ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, LinearMap.comp_apply, LinearMap.inl_apply]; ring
  have hc_le : c ≤ 0 := by
    by_contra! hc_pos
    let r : ℝ := min (p - 1) ((α - 1) / c)
    have hr_lt : r < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h2 := hΦ₂ (0, r) ⟨rfl, hr_lt⟩
    rw [hΦ_decomp, map_zero, zero_add] at h2
    have hmul : c * r ≤ α - 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le).trans_eq
        (mul_div_cancel₀ _ hc_pos.ne')
    linarith
  have hα_le : α ≤ c * p := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h2 := hΦ₂ (0, p - ε / (-c + 1)) ⟨rfl, by
      have : 0 < ε / (-c + 1) := div_pos hε (by linarith)
      linarith⟩
    rw [hΦ_decomp, map_zero, zero_add] at h2
    have hmul : c * (p - ε / (-c + 1)) ≤ c * p + ε := by
      have h1 : (-c) * (ε / (-c + 1)) ≤ (-c + 1) * (ε / (-c + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
      rw [mul_div_cancel₀ _ (by linarith)] at h1
      linarith
    linarith
  obtain ⟨u₀, hu₀, _, ⟨d₀, hd₀_dom, rfl⟩, hu₀d₀⟩ := Set.algebraicCore_subset _ hq
  have hc_lt : c < 0 := lt_of_le_of_ne hc_le fun hc0 ↦ by
    have hℓ_ne : ℓ ≠ 0 := fun hℓ0 ↦ hΦ_ne <| LinearMap.ext fun ⟨u, r⟩ ↦ by
      rw [hΦ_decomp, hℓ0, hc0]; simp
    obtain ⟨v, hv_ne⟩ : ∃ v : Fin n → ℝ, ℓ v ≠ 0 := by
      by_contra! hall; exact hℓ_ne (LinearMap.ext hall)
    let v' : Fin n → ℝ := if 0 < ℓ v then v else -v
    have hv'_pos : 0 < ℓ v' := by
      dsimp [v']; split_ifs with hv
      · exact hv
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hv) hv_ne)
    obtain ⟨t, ht, hv'⟩ := hq v'
    obtain ⟨u, hu, _, ⟨d, hd_dom, rfl⟩, hud⟩ := hv' t ht.le le_rfl
    obtain ⟨rx, hrx⟩ := eq_coe_of_ne_top_ne_bot hd_dom (hf_bot d)
    obtain ⟨ry, hry⟩ := eq_coe_of_ne_top_ne_bot hu (hg_bot u)
    have h1 := hΦ₁ (t • v', rx + ry)
      ⟨d, u, by simpa using hud.symm, by simp [hrx, hry, ← EReal.coe_add]⟩
    have h2 := hΦ₂ (0, p - 1) ⟨rfl, by linarith⟩
    rw [hΦ_decomp, map_smul, smul_eq_mul, hc0, zero_mul, add_zero] at h1
    rw [hΦ_decomp, map_zero, zero_add, hc0, zero_mul] at h2
    linarith [mul_pos ht hv'_pos]
  have hnegc_pos : 0 < -c := neg_pos.mpr hc_lt
  let wBar : Fin n → ℝ := fun j ↦ ℓ (stdBasis n j) / (-c)
  have hℓ_eq (u : Fin n → ℝ) : ℓ u / (-c) = u ⬝ᵥ wBar := by
    conv_lhs => rw [← sum_smul_stdBasis_eq u]
    rw [map_sum, Finset.sum_div]
    simp only [map_smul, smul_eq_mul, dotProduct, wBar, mul_div_assoc]
  have h_sum_le : fenchelConj f (-(A.mulVec wBar)) + fenchelConj g wBar ≤ ((-p : ℝ) : EReal) := by
    have hf_bot' : fenchelConj f (-(A.mulVec wBar)) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (dotBilinear m) hd₀_dom _
    have hg_bot' : fenchelConj g wBar ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (dotBilinear n) hu₀ _
    by_contra! hgt
    have h_exists_coe : ∃ sf sg : ℝ,
        (sf : EReal) < fenchelConj f (-(A.mulVec wBar)) ∧
        (sg : EReal) < fenchelConj g wBar ∧ -p < sf + sg := by
      generalize hz₁ : fenchelConj f (-(A.mulVec wBar)) = z₁ at hf_bot' hgt
      generalize hz₂ : fenchelConj g wBar = z₂ at hg_bot' hgt
      cases z₁ using EReal.rec with
      | bot => exact (hf_bot' rfl).elim
      | top =>
        cases z₂ using EReal.rec with
        | bot => exact (hg_bot' rfl).elim
        | top =>
          refine ⟨|p| + 1, |p| + 1, EReal.coe_lt_top _, EReal.coe_lt_top _, ?_⟩
          have := neg_le_abs p
          have := abs_nonneg p
          linarith
        | coe r₂ =>
          refine ⟨-p - r₂ + 2, r₂ - 1, EReal.coe_lt_top _,
            EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
      | coe r₁ =>
        cases z₂ using EReal.rec with
        | bot => exact (hg_bot' rfl).elim
        | top =>
          refine ⟨r₁ - 1, -p - r₁ + 2, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_top _, by linarith⟩
        | coe r₂ =>
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hgt
          let ε : ℝ := (r₁ + r₂ - (-p)) / 3
          have hε : 0 < ε := by dsimp [ε]; linarith
          refine ⟨r₁ - ε, r₂ - ε, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_coe_iff.mpr (by linarith), by dsimp [ε]; linarith⟩
    obtain ⟨sf, sg, hsf_lt, hsg_lt, h_sfg⟩ := h_exists_coe
    rw [fenchelConj_apply, lt_iSup_iff] at hsf_lt hsg_lt
    obtain ⟨d, hd_lt⟩ := hsf_lt
    obtain ⟨θ, hθ_lt⟩ := hsg_lt
    have fd_top : f d ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.sub_top] at hd_lt; exact not_lt_of_ge bot_le hd_lt
    have gθ_top : g θ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.sub_top] at hθ_lt; exact not_lt_of_ge bot_le hθ_lt
    obtain ⟨rx, hrx⟩ := eq_coe_of_ne_top_ne_bot fd_top (hf_bot d)
    obtain ⟨ry, hry⟩ := eq_coe_of_ne_top_ne_bot gθ_top (hg_bot θ)
    rw [hrx, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hd_lt
    rw [hry, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hθ_lt
    have h1 := hΦ₁ (θ - A.transpose.mulVec d, rx + ry)
      ⟨d, θ, rfl, by simp [hrx, hry, ← EReal.coe_add]⟩
    rw [hΦ_decomp, map_sub] at h1
    have hdiv : (ℓ θ - ℓ (A.transpose.mulVec d) + c * (rx + ry)) / (-c) ≤ -p := by
      have h1' : ℓ θ - ℓ (A.transpose.mulVec d) + c * (rx + ry) ≤ (-c) * (-p) := by linarith
      exact (div_le_iff₀ hnegc_pos).mpr (by linarith)
    have hid : (ℓ θ - ℓ (A.transpose.mulVec d) + c * (rx + ry)) / (-c) =
        (d ⬝ᵥ (-(A.mulVec wBar)) - rx) + (θ ⬝ᵥ wBar - ry) := by
      rw [add_div, sub_div, hℓ_eq θ, hℓ_eq (A.transpose.mulVec d),
        transpose_mulVec_dotProduct_eq, dotProduct_neg,
        show c * (rx + ry) = -((-c) * (rx + ry)) by ring, neg_div,
        mul_div_cancel_left₀ _ hnegc_pos.ne']
      ring
    linarith
  refine ⟨wBar, le_antisymm ?_
    ((le_iSup (fun w ↦ -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)) wBar).trans
      (fenchel_weak_duality A hf_bot hg_bot))⟩
  rw [hp]
  have hneg := EReal.neg_le_neg_iff.mpr h_sum_le
  rwa [← EReal.coe_neg, neg_neg] at hneg

/-- **Theorem `thm:strong_duality` (Dual attainment under algebraic-core qualification,
`preliminary.tex:112-130`)**:
When `f` and `g` have convex epigraphs and `0 ∈ core(dom g - Aᵀ dom f)`, there exists `wBar`
attaining the common primal-dual optimal value. -/
theorem exists_fenchelDual_attainment_of_zero_mem_algebraicCore {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ θ, g θ ≠ ⊥)
    (hf : Convex ℝ {p : (Fin m → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hq : (0 : Fin n → ℝ) ∈ Set.algebraicCore (effDom g - A.transpose.mulVec '' effDom f)) :
    ∃ wBar : Fin n → ℝ,
      (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) =
        -(fenchelConj f (-(A.mulVec wBar)) + fenchelConj g wBar) := by
  obtain ⟨θ₀, hθ₀, _, ⟨d₀, hd₀, rfl⟩, h0⟩ := Set.algebraicCore_subset _ hq
  have hθ₀_eq : A.transpose.mulVec d₀ = θ₀ := (sub_eq_zero.mp h0).symm
  have hp_lt_top : (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) < ⊤ := by
    refine lt_of_le_of_lt (iInf_le _ d₀) ?_
    rw [lt_top_iff_ne_top, hθ₀_eq]
    exact EReal.add_ne_top hd₀ hθ₀
  rcases eq_or_ne (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) ⊥ with hp_bot | hp_bot
  · refine ⟨0, ?_⟩
    have hweak := fenchel_weak_duality A hf_bot hg_bot
    rw [hp_bot] at hweak
    have hle0 : -(fenchelConj f (-(A.mulVec 0)) + fenchelConj g 0) ≤ ⊥ :=
      (le_iSup (fun w ↦ -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)) (0 : Fin n → ℝ)).trans
        hweak
    exact hp_bot.trans (le_antisymm bot_le hle0)
  · obtain ⟨p, hp⟩ := eq_coe_of_ne_top_ne_bot hp_lt_top.ne hp_bot
    exact exists_fenchelDual_attainment_of_eq_coe_core A hf_bot hg_bot hf hg hq hp

/-- **Theorem `thm:strong_duality` (Strong duality under algebraic-core qualification,
`preliminary.tex:112-130`)**:
When `f` and `g` have convex epigraphs and `0 ∈ core(dom g - Aᵀ dom f)`,
`inf_d (f(d) + g(Aᵀ d)) = sup_w (-f⋆(-A w) - g⋆(w))`. -/
theorem fenchel_strong_duality_of_zero_mem_algebraicCore {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ θ, g θ ≠ ⊥)
    (hf : Convex ℝ {p : (Fin m → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hq : (0 : Fin n → ℝ) ∈ Set.algebraicCore (effDom g - A.transpose.mulVec '' effDom f)) :
    (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) =
      ⨆ w : Fin n → ℝ, -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w) := by
  obtain ⟨wBar, hwBar⟩ :=
    exists_fenchelDual_attainment_of_zero_mem_algebraicCore A hf_bot hg_bot hf hg hq
  refine le_antisymm ?_ (fenchel_weak_duality A hf_bot hg_bot)
  rw [hwBar]
  exact le_iSup (fun w ↦ -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)) wBar

/-- **Theorem `thm:strong_duality` (Strong duality under Rockafellar continuity qualification)**:
Corollary of `TauCeti.fenchelPrimalVal_eq_fenchelDualVal`. -/
theorem fenchel_strong_duality_of_hasFenchelQualification {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf : Convex ℝ {p : (Fin m → ℝ) × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ p.2})
    (hq : TauCeti.HasFenchelQualification f g (transposeMulVecCLM A)) :
    (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) =
      ⨆ w : Fin n → ℝ, -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w) := by
  have h_eq := TauCeti.fenchelPrimalVal_eq_fenchelDualVal hf hg hq
  have hp_eq : TauCeti.fenchelPrimalVal f g (transposeMulVecCLM A) =
      ⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d)) := by
    rw [TauCeti.fenchelPrimalVal_def]
    simp only [transposeMulVecCLM_apply]
  have hd_eq : TauCeti.fenchelDualVal f g (transposeMulVecCLM A) =
      ⨆ w : Fin n → ℝ, -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w) := by
    rw [TauCeti.fenchelDualVal_def]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun yStar ↦ ?_
      let w : Fin n → ℝ := fun j ↦ yStar (stdBasis n j)
      have hy : yStar = dotDual w := eq_dotDual_of_strongDual yStar
      rw [hy, fenchelConjugate_neg_dotDual_comp_eq, fenchelConjugate_dotDual_eq]
      exact le_iSup (fun u ↦ -(fenchelConj f (-(A.mulVec u)) + fenchelConj g u)) w
    · refine iSup_le fun w ↦ ?_
      rw [← fenchelConjugate_neg_dotDual_comp_eq A f w, ← fenchelConjugate_dotDual_eq g w]
      exact le_iSup (fun yStar : StrongDual ℝ (Fin n → ℝ) ↦
        -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f
            (-yStar.comp (transposeMulVecCLM A)) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar)) (dotDual w)
  rw [← hp_eq, h_eq, hd_eq]

/-- **Theorem `thm:strong_duality` (Subdifferential zero-duality-gap equivalence,
`preliminary.tex:131-136`)**:
Points `dBar` and `wBar` satisfy `-A wBar ∈ ∂f(dBar)` and `wBar ∈ ∂g(Aᵀ dBar)` iff
`f dBar ≠ ⊤`, `g (Aᵀ dBar) ≠ ⊤`, and `f dBar + g (Aᵀ dBar) = -f⋆(-A wBar) - g⋆(wBar)`. -/
theorem fenchel_optimality_iff_subdifferential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (dBar : Fin m → ℝ) (wBar : Fin n → ℝ) :
    -(dotDual wBar).comp (transposeMulVecCLM A) ∈
        TauCeti.subdifferential TauCeti.strongDualPairing f dBar ∧
      dotDual wBar ∈ TauCeti.subdifferential TauCeti.strongDualPairing g (A.transpose.mulVec dBar) ↔
      f dBar ≠ ⊤ ∧ g (A.transpose.mulVec dBar) ≠ ⊤ ∧
        f dBar + g (A.transpose.mulVec dBar) =
          -(fenchelConj f (-(A.mulVec wBar)) + fenchelConj g wBar) := by
  have h := TauCeti.mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq
    (A := transposeMulVecCLM A) hf hg dBar (dotDual wBar)
  rwa [fenchelConjugate_neg_dotDual_comp_eq, fenchelConjugate_dotDual_eq,
    transposeMulVecCLM_apply] at h

/-- **Theorem `thm:strong_duality` (Primal-dual global optimality equivalence,
`preliminary.tex:131-136`)**:
Under strong duality with finite optimal value, `(dBar, wBar)` is a primal-dual optimal pair
iff `-A wBar ∈ ∂f(dBar)` and `wBar ∈ ∂g(Aᵀ dBar)`. -/
theorem fenchel_isOptimal_iff_subdifferential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (h_sd : (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) =
      ⨆ w : Fin n → ℝ, -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w))
    (hp_top : (⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d))) ≠ ⊤)
    (dBar : Fin m → ℝ) (wBar : Fin n → ℝ) :
    (IsMinOn (fun d ↦ f d + g (A.transpose.mulVec d)) Set.univ dBar ∧
      IsMaxOn (fun w ↦ -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)) Set.univ wBar) ↔
      -(dotDual wBar).comp (transposeMulVecCLM A) ∈
          TauCeti.subdifferential TauCeti.strongDualPairing f dBar ∧
        dotDual wBar ∈
          TauCeti.subdifferential TauCeti.strongDualPairing g (A.transpose.mulVec dBar) := by
  rw [fenchel_optimality_iff_subdifferential A hf hg dBar wBar]
  constructor
  · rintro ⟨hd_min, hw_max⟩
    have hp_eq : f dBar + g (A.transpose.mulVec dBar) =
        ⨅ d : Fin m → ℝ, (f d + g (A.transpose.mulVec d)) :=
      le_antisymm (le_iInf fun d ↦ hd_min (Set.mem_univ d)) (iInf_le _ dBar)
    have hd_eq : -(fenchelConj f (-(A.mulVec wBar)) + fenchelConj g wBar) =
        ⨆ w : Fin n → ℝ, -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w) :=
      le_antisymm
        (le_iSup (fun w ↦ -(fenchelConj f (-(A.mulVec w)) + fenchelConj g w)) wBar)
        (iSup_le fun w ↦ hw_max (Set.mem_univ w))
    have hsum_top : f dBar + g (A.transpose.mulVec dBar) ≠ ⊤ := hp_eq ▸ hp_top
    refine ⟨fun htop ↦ hsum_top (by rw [htop, EReal.top_add_of_ne_bot (hg.ne_bot _)]),
      fun htop ↦ hsum_top (by rw [htop, EReal.add_top_of_ne_bot (hf.ne_bot _)]), ?_⟩
    rw [hp_eq, hd_eq, h_sd]
  · rintro ⟨_, _, heq⟩
    refine ⟨fun d _ ↦ ?_, fun w _ ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [heq]
      exact (le_iSup _ wBar).trans
        ((fenchel_weak_duality A hf.ne_bot hg.ne_bot).trans (iInf_le _ d))
    · simp only [Set.mem_ofPred_eq]
      rw [← heq]
      exact (le_iSup _ w).trans
        ((fenchel_weak_duality A hf.ne_bot hg.ne_bot).trans (iInf_le _ dBar))

/-! ### Edge minimization, soft-margin duality, and restricted-subset duality -/

/-- Maximum coordinate `max_{j : Fin n} θ j` (`preliminary.tex:147`,
`appendix/technical_lemma.tex:56`). -/
@[expose] def maxCoord {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) θ

/-- Extended-real version of `maxCoord`. -/
@[expose] noncomputable def maxCoordEReal {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) : EReal :=
  (maxCoord hn θ : EReal)

/-- Indicator of the probability simplex `𝒫^n`. -/
@[expose] noncomputable def indicatorProbSimplex (n : ℕ) (w : Fin n → ℝ) : EReal :=
  by classical exact if w ∈ probSimplex n then (0 : EReal) else ⊤

/-- The Fenchel conjugate of `g(θ) = max_{j ∈ [n]} θ_j` is the indicator of `𝒫^n`
(`appendix/technical_lemma.tex:75-81`). -/
theorem fenchelConj_maxCoordEReal {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    fenchelConj (maxCoordEReal hn) w = indicatorProbSimplex n w := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  simp only [fenchelConj_apply, maxCoordEReal, indicatorProbSimplex]
  split_ifs with hw
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun θ ↦ ?_
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have h_le : θ ⬝ᵥ w ≤ maxCoord hn θ := by
        calc θ ⬝ᵥ w = ∑ j, θ j * w j := rfl
          _ ≤ ∑ j, maxCoord hn θ * w j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (Finset.le_sup' θ (Finset.mem_univ j)) (hw.1 j)
          _ = maxCoord hn θ * ∑ j, w j := by rw [← Finset.mul_sum]
          _ = maxCoord hn θ := by rw [hw.2, mul_one]
      linarith
    · refine le_iSup_of_le (0 : Fin n → ℝ) ?_
      have hmax0 : maxCoord hn (0 : Fin n → ℝ) = 0 :=
        le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
          (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) le_rfl)
      simp [hmax0]
  · simp only [mem_probSimplex_iff, not_and_or, not_forall, not_le] at hw
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    cases c using EReal.rec with
    | bot =>
      exact lt_of_lt_of_le (EReal.bot_lt_coe (0 : ℝ))
        (le_iSup_of_le (0 : Fin n → ℝ) (by
          have h0 : maxCoord hn (0 : Fin n → ℝ) = 0 :=
            le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
              (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) le_rfl)
          simp [h0]))
    | top => exact (lt_irrefl ⊤ hc).elim
    | coe r =>
      rcases hw with ⟨j₀, hj₀⟩ | hsum
      · let t : ℝ := max 1 ((r + 1) / (-w j₀))
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        let θ : Fin n → ℝ := Pi.single j₀ (-t)
        have hmax : maxCoord hn θ ≤ 0 := by
          rw [maxCoord, Finset.sup'_le_iff]
          intro j _
          by_cases hj : j = j₀
          · subst hj; simp [θ]; linarith
          · simp [θ, Pi.single_eq_of_ne hj]
        have hdot : θ ⬝ᵥ w = (-t) * w j₀ := by simp [θ, dotProduct, Pi.single_apply]
        have h_gt : r < θ ⬝ᵥ w - maxCoord hn θ := by
          have h2 : r + 1 ≤ t * (-w j₀) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
          linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h_gt)
          (le_iSup_of_le θ (by rw [← EReal.coe_sub]))
      · let s : ℝ := (∑ j, w j) - 1
        have hs_ne : s ≠ 0 := sub_ne_zero.mpr hsum
        let α : ℝ := (r + 1) / s
        let θ : Fin n → ℝ := fun _ ↦ α
        have hmax : maxCoord hn θ = α :=
          le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
            (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) le_rfl)
        have hdot : θ ⬝ᵥ w = α * ∑ j, w j := by simp [θ, dotProduct, Finset.mul_sum]
        have h_gt : r < θ ⬝ᵥ w - maxCoord hn θ := by
          have hsub : θ ⬝ᵥ w - maxCoord hn θ = α * s := by rw [hdot, hmax]; dsimp [s]; ring
          rw [hsub, show α * s = r + 1 from div_mul_cancel₀ _ hs_ne]
          linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h_gt)
          (le_iSup_of_le θ (by rw [← EReal.coe_sub]))

private lemma convex_epigraph_indicatorCappedSimplex (m : ℕ) (ν : ℝ) :
    Convex ℝ {p : (Fin m → ℝ) × ℝ | indicatorCappedSimplex m ν p.1 ≤ (p.2 : EReal)} := by
  classical
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, indicatorCappedSimplex_def] at hp₁ hp₂ ⊢
  split_ifs at hp₁ hp₂ with hd₁ hd₂
  · split_ifs
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
      dsimp [Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      nlinarith
    · rename_i hnot
      exact absurd (convex_cappedSimplex m ν hd₁ hd₂ ha hb hab) hnot
  · exact absurd hp₂ (not_le_of_gt (EReal.coe_lt_top _))
  · exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))
  · exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))

private lemma convex_epigraph_regularizedSimplexObj (m : ℕ) (ν : ℝ) {η : ℝ} (hη : 0 < η) :
    Convex ℝ {p : (Fin m → ℝ) × ℝ | regularizedSimplexObj m ν η p.1 ≤ (p.2 : EReal)} := by
  classical
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, regularizedSimplexObj_def] at hp₁ hp₂ ⊢
  split_ifs at hp₁ hp₂ with hd₁ hd₂
  · split_ifs
    · rw [EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
      have hsc := (TauCeti.isStronglyConvexWrt_iff.mp
        (scaled_uniformRelEntropy_isStronglyConvexWrt_l1 m ν hη)).2
        hd₁ hd₂ ha hb hab
      have h_quad_nonneg : 0 ≤ a * b * ((1 / η) / 2 * l1Norm (p₁.1 - p₂.1) ^ 2) := by
        have : 0 ≤ l1Norm (p₁.1 - p₂.1) ^ 2 := sq_nonneg _
        have : 0 ≤ 1 / η := one_div_nonneg.mpr hη.le
        positivity
      have ha_mul := mul_le_mul_of_nonneg_left hp₁ ha
      have hb_mul := mul_le_mul_of_nonneg_left hp₂ hb
      dsimp [Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      linarith
    · rename_i hnot
      exact absurd (convex_cappedSimplex m ν hd₁ hd₂ ha hb hab) hnot
  · exact absurd hp₂ (not_le_of_gt (EReal.coe_lt_top _))
  · exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))
  · exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))

private lemma convex_epigraph_maxCoordEReal {n : ℕ} (hn : 1 ≤ n) :
    Convex ℝ {p : (Fin n → ℝ) × ℝ | maxCoordEReal hn p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, maxCoordEReal, EReal.coe_le_coe_iff, maxCoord,
    Finset.sup'_le_iff] at hp₁ hp₂ ⊢
  intro j hj
  dsimp [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have h1 := hp₁ j hj
  have h2 := hp₂ j hj
  nlinarith

private lemma zero_mem_algebraicCore_effDom_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin m → ℝ) → EReal} {g : (Fin n → ℝ) → EReal}
    (hg_univ : ∀ θ, g θ ≠ ⊤) {d₀ : Fin m → ℝ} (hd₀ : f d₀ ≠ ⊤) :
    (0 : Fin n → ℝ) ∈ Set.algebraicCore (effDom g - A.transpose.mulVec '' effDom f) := by
  intro v
  refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
  refine ⟨t • v + A.transpose.mulVec d₀, hg_univ _, A.transpose.mulVec d₀, ⟨d₀, hd₀, rfl⟩, ?_⟩
  simp

/-- Explicit formula for `-f⋆(-A w)` where `f` is the indicator of `𝒫^m_ν`
(`preliminary.tex:166-168`, `appendix/technical_lemma.tex:104-108`). -/
theorem neg_fenchelConj_indicatorCappedSimplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : ℝ) (w : Fin n → ℝ) :
    -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) =
      ⨅ d ∈ cappedSimplex m ν, ((d ⬝ᵥ (A.mulVec w) : ℝ) : EReal) := by
  classical
  simp only [fenchelConj_apply, indicatorCappedSimplex_def, dotProduct_neg]
  let φ : (Fin m → ℝ) → EReal := fun d ↦
    ((-(d ⬝ᵥ A.mulVec w) : ℝ) : EReal) - if d ∈ cappedSimplex m ν then (0 : EReal) else ⊤
  have h_neg : -(⨆ d, φ d) = ⨅ d, -φ d := by
    refine le_antisymm (le_iInf fun d ↦ EReal.neg_le_neg_iff.mpr (le_iSup φ d)) ?_
    rw [← neg_neg (⨅ d, -φ d), EReal.neg_le_neg_iff]
    refine iSup_le fun d ↦ ?_
    rw [← neg_neg (φ d), EReal.neg_le_neg_iff]
    exact iInf_le (fun u ↦ -φ u) d
  change -(⨆ d, φ d) = _
  rw [h_neg]
  congr 1; ext d
  dsimp [φ]
  by_cases hd : d ∈ cappedSimplex m ν <;> simp [hd, iInf_pos]

/-- **Lemma `lem:dual_problem` (`appendix/technical_lemma.tex:43-101`)**:
Strong duality between edge minimization over `𝒫^m_ν` and soft-margin maximization over `𝒫^n`. -/
theorem edge_minimization_strong_duality {m n : ℕ} (hn : 1 ≤ n)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⨅ d : Fin m → ℝ,
        (indicatorCappedSimplex m ν d + maxCoordEReal hn (A.transpose.mulVec d))) =
      ⨆ w ∈ probSimplex n, -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) := by
  classical
  let d₀ := uniformDist m
  have hd₀_mem : d₀ ∈ cappedSimplex m ν := uniformDist_mem_cappedSimplex hν_pos hν_le
  have hf_bot : ∀ d, indicatorCappedSimplex m ν d ≠ ⊥ := fun d ↦ by
    simp only [indicatorCappedSimplex_def]; split_ifs <;> simp
  have hg_bot : ∀ θ, maxCoordEReal hn θ ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hd₀_top : indicatorCappedSimplex m ν d₀ ≠ ⊤ := by
    simp only [indicatorCappedSimplex_def, hd₀_mem, ↓reduceIte]; exact EReal.coe_ne_top 0
  have hq := zero_mem_algebraicCore_effDom_sub A (g := maxCoordEReal hn)
    (fun _ ↦ EReal.coe_ne_top _) hd₀_top
  rw [fenchel_strong_duality_of_zero_mem_algebraicCore A hf_bot hg_bot
    (convex_epigraph_indicatorCappedSimplex m ν) (convex_epigraph_maxCoordEReal hn) hq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w ↦ ?_
    rw [fenchelConj_maxCoordEReal hn w]
    by_cases hw : w ∈ probSimplex n
    · simp only [indicatorProbSimplex, hw, ↓reduceIte, add_zero]
      exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    · simp only [indicatorProbSimplex, hw, ↓reduceIte]
      have hf_ne_bot : fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (dotBilinear m) hd₀_top _
      rw [EReal.add_top_of_ne_bot hf_ne_bot, EReal.neg_top]
      exact bot_le
  · refine iSup₂_le fun w hw ↦ ?_
    refine le_iSup_of_le w ?_
    rw [fenchelConj_maxCoordEReal hn w]
    simp [indicatorProbSimplex, hw]

/-- **Corollary `lem:smoothed_dual_problem` (`appendix/technical_lemma.tex:120-133`)**:
Strong duality between entropy-regularized edge minimization and smoothed soft-margin
maximization `sup_{w ∈ 𝒫^n} -f̃⋆(-A w)`. -/
theorem regularized_edge_minimization_strong_duality {m n : ℕ} (hn : 1 ≤ n)
    {ν η : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⨅ d : Fin m → ℝ,
        (regularizedSimplexObj m ν η d + maxCoordEReal hn (A.transpose.mulVec d))) =
      ⨆ w ∈ probSimplex n,
        -fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec w)) := by
  classical
  let d₀ := uniformDist m
  have hd₀_mem : d₀ ∈ cappedSimplex m ν := uniformDist_mem_cappedSimplex hν_pos hν_le
  have hf_bot : ∀ d, regularizedSimplexObj m ν η d ≠ ⊥ := fun d ↦ by
    simp only [regularizedSimplexObj_def]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hg_bot : ∀ θ, maxCoordEReal hn θ ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hd₀_top : regularizedSimplexObj m ν η d₀ ≠ ⊤ := by
    simp only [regularizedSimplexObj_def, hd₀_mem, ↓reduceIte]; exact EReal.coe_ne_top _
  have hq := zero_mem_algebraicCore_effDom_sub A (g := maxCoordEReal hn)
    (fun _ ↦ EReal.coe_ne_top _) hd₀_top
  rw [fenchel_strong_duality_of_zero_mem_algebraicCore A hf_bot hg_bot
    (convex_epigraph_regularizedSimplexObj m ν hη) (convex_epigraph_maxCoordEReal hn) hq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w ↦ ?_
    rw [fenchelConj_maxCoordEReal hn w]
    by_cases hw : w ∈ probSimplex n
    · simp only [indicatorProbSimplex, hw, ↓reduceIte, add_zero]
      exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    · simp only [indicatorProbSimplex, hw, ↓reduceIte]
      have hf_ne_bot : fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec w)) ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (dotBilinear m) hd₀_top _
      rw [EReal.add_top_of_ne_bot hf_ne_bot, EReal.neg_top]
      exact bot_le
  · refine iSup₂_le fun w hw ↦ ?_
    refine le_iSup_of_le w ?_
    rw [fenchelConj_maxCoordEReal hn w]
    simp [indicatorProbSimplex, hw]

/-! ### Restricted-subset (`J : Finset (Fin n)`) strong duality (`contribution.tex:75-96`) -/

/-- Maximum coordinate over an active hypothesis subset `J : Finset (Fin n)`. -/
@[expose] def maxSubsetCoord {n : ℕ} (J : Finset (Fin n)) (hJ : J.Nonempty)
    (θ : Fin n → ℝ) : ℝ :=
  J.sup' hJ θ

/-- Extended-real version of `maxSubsetCoord`. -/
@[expose] noncomputable def maxSubsetCoordEReal {n : ℕ} (J : Finset (Fin n)) (hJ : J.Nonempty)
    (θ : Fin n → ℝ) : EReal :=
  (maxSubsetCoord J hJ θ : EReal)

/-- Indicator of `conv(ℰ_J)` where `ℰ_J = { e_j | j ∈ J }`. -/
@[expose] noncomputable def indicatorConvexHullActiveBasis {n : ℕ} (J : Finset (Fin n))
    (w : Fin n → ℝ) : EReal :=
  by classical exact if w ∈ convexHull ℝ (activeBasisSet J) then (0 : EReal) else ⊤

/-- Membership characterization for `conv(ℰ_J)`: `w ∈ conv(ℰ_J)` iff `w ∈ 𝒫^n` and `w_j = 0` for
all `j ∉ J`. -/
theorem mem_convexHull_activeBasisSet_iff {n : ℕ} (J : Finset (Fin n)) (w : Fin n → ℝ) :
    w ∈ convexHull ℝ (activeBasisSet J) ↔ w ∈ probSimplex n ∧ ∀ j ∉ J, w j = 0 := by
  constructor
  · intro hw
    refine ⟨convexHull_activeBasisSet_subset_probSimplex J hw, ?_⟩
    let S : Set (Fin n → ℝ) := { u | ∀ j ∉ J, u j = 0 }
    have hS_conv : Convex ℝ S := fun u₁ hu₁ u₂ hu₂ a b _ _ _ j hj ↦ by
      simp [hu₁ j hj, hu₂ j hj]
    have h_sub : activeBasisSet J ⊆ S := by
      rintro _ ⟨k, hk, rfl⟩ j hj
      exact stdBasis_apply_of_ne n (fun hjk ↦ hj (hjk ▸ hk))
    exact convexHull_min h_sub hS_conv hw
  · rintro ⟨hw, hzero⟩
    have hw_sum : ∑ j ∈ J, w j • stdBasis n j = w := by
      rw [Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hzero j hj]]
      exact sum_smul_stdBasis_eq w
    have hsum1 : ∑ j ∈ J, w j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ hzero j hj]
      exact hw.2
    rw [← hw_sum]
    exact (convex_convexHull ℝ (activeBasisSet J)).sum_mem
      (fun j _ ↦ hw.1 j) hsum1
      (fun j hj ↦ subset_convexHull ℝ (activeBasisSet J) ⟨j, hj, rfl⟩)

/-- The Fenchel conjugate of `g_J(θ) = max_{j ∈ J} θ_j` is the indicator of `conv(ℰ_J)`. -/
theorem fenchelConj_maxSubsetCoordEReal {n : ℕ} (J : Finset (Fin n)) (hJ : J.Nonempty)
    (w : Fin n → ℝ) :
    fenchelConj (maxSubsetCoordEReal J hJ) w = indicatorConvexHullActiveBasis J w := by
  classical
  simp only [fenchelConj_apply, maxSubsetCoordEReal, indicatorConvexHullActiveBasis]
  split_ifs with hw
  · obtain ⟨hw_simp, hw_zero⟩ := (mem_convexHull_activeBasisSet_iff J w).mp hw
    refine le_antisymm ?_ ?_
    · refine iSup_le fun θ ↦ ?_
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have h_le : θ ⬝ᵥ w ≤ maxSubsetCoord J hJ θ := by
        have hsum_J : θ ⬝ᵥ w = ∑ j ∈ J, θ j * w j := by
          change ∑ j : Fin n, θ j * w j = ∑ j ∈ J, θ j * w j
          symm
          exact Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hw_zero j hj]
        have hw_J : ∑ j ∈ J, w j = 1 :=
          (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ hw_zero j hj).trans hw_simp.2
        calc θ ⬝ᵥ w = ∑ j ∈ J, θ j * w j := hsum_J
          _ ≤ ∑ j ∈ J, maxSubsetCoord J hJ θ * w j :=
              Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_right (Finset.le_sup' θ hj) (hw_simp.1 j)
          _ = maxSubsetCoord J hJ θ * ∑ j ∈ J, w j := by rw [← Finset.mul_sum]
          _ = maxSubsetCoord J hJ θ := by rw [hw_J, mul_one]
      linarith
    · refine le_iSup_of_le (0 : Fin n → ℝ) ?_
      have ⟨j₀, hj₀⟩ := hJ
      have hmax0 : maxSubsetCoord J hJ (0 : Fin n → ℝ) = 0 :=
        le_antisymm (Finset.sup'_le hJ _ fun _ _ ↦ le_rfl)
          (Finset.le_sup'_of_le _ hj₀ le_rfl)
      simp [hmax0]
  · rw [mem_convexHull_activeBasisSet_iff, mem_probSimplex_iff] at hw
    push Not at hw
    have ⟨j₀, hj₀⟩ := hJ
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    cases c using EReal.rec with
    | bot =>
      exact lt_of_lt_of_le (EReal.bot_lt_coe (0 : ℝ))
        (le_iSup_of_le (0 : Fin n → ℝ) (by
          have h0 : maxSubsetCoord J hJ (0 : Fin n → ℝ) = 0 :=
            le_antisymm (Finset.sup'_le hJ _ fun _ _ ↦ le_rfl)
              (Finset.le_sup'_of_le _ hj₀ le_rfl)
          simp [h0]))
    | top => exact (lt_irrefl ⊤ hc).elim
    | coe r =>
      by_cases hw_simp : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
      · obtain ⟨k₀, hk₀_notJ, hk₀_ne⟩ := hw hw_simp
        let α : ℝ := (r + 1) / w k₀
        let θ : Fin n → ℝ := Pi.single k₀ α
        have hmax : maxSubsetCoord J hJ θ = 0 := by
          refine le_antisymm (Finset.sup'_le hJ _ fun j hj ↦ ?_) ?_
          · have hjk : j ≠ k₀ := fun h ↦ hk₀_notJ (h ▸ hj)
            simp [θ, Pi.single_eq_of_ne hjk]
          · have hj₀k : j₀ ≠ k₀ := fun h ↦ hk₀_notJ (h ▸ hj₀)
            exact Finset.le_sup'_of_le _ hj₀ (by simp [θ, Pi.single_eq_of_ne hj₀k])
        have hdot : θ ⬝ᵥ w = α * w k₀ := by simp [θ, dotProduct, Pi.single_apply]
        have h_gt : r < θ ⬝ᵥ w - maxSubsetCoord J hJ θ := by
          rw [hdot, hmax, sub_zero, show α * w k₀ = r + 1 from div_mul_cancel₀ _ hk₀_ne]
          linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h_gt)
          (le_iSup_of_le θ (by rw [← EReal.coe_sub]))
      · simp only [not_and_or, not_forall, not_le] at hw_simp
        rcases hw_simp with ⟨k₀, hk₀⟩ | hsum
        · let t : ℝ := max 1 ((r + 1) / (-w k₀))
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          let θ : Fin n → ℝ := Pi.single k₀ (-t)
          have hmax : maxSubsetCoord J hJ θ ≤ 0 := by
            refine Finset.sup'_le hJ _ fun j _ ↦ ?_
            by_cases hj : j = k₀
            · subst hj; simp [θ]; linarith
            · simp [θ, Pi.single_eq_of_ne hj]
          have hdot : θ ⬝ᵥ w = (-t) * w k₀ := by simp [θ, dotProduct, Pi.single_apply]
          have h_gt : r < θ ⬝ᵥ w - maxSubsetCoord J hJ θ := by
            have h2 : r + 1 ≤ t * (-w k₀) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
            linarith
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h_gt)
            (le_iSup_of_le θ (by rw [← EReal.coe_sub]))
        · let s : ℝ := (∑ j, w j) - 1
          have hs_ne : s ≠ 0 := sub_ne_zero.mpr hsum
          let α : ℝ := (r + 1) / s
          let θ : Fin n → ℝ := fun _ ↦ α
          have hmax : maxSubsetCoord J hJ θ = α :=
            le_antisymm (Finset.sup'_le hJ _ fun _ _ ↦ le_rfl)
              (Finset.le_sup'_of_le _ hj₀ le_rfl)
          have hdot : θ ⬝ᵥ w = α * ∑ j, w j := by simp [θ, dotProduct, Finset.mul_sum]
          have h_gt : r < θ ⬝ᵥ w - maxSubsetCoord J hJ θ := by
            have hsub : θ ⬝ᵥ w - maxSubsetCoord J hJ θ = α * s := by
              rw [hdot, hmax]; dsimp [s]; ring
            rw [hsub, show α * s = r + 1 from div_mul_cancel₀ _ hs_ne]
            linarith
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h_gt)
            (le_iSup_of_le θ (by rw [← EReal.coe_sub]))

private lemma convex_epigraph_maxSubsetCoordEReal {n : ℕ} (J : Finset (Fin n)) (hJ : J.Nonempty) :
    Convex ℝ {p : (Fin n → ℝ) × ℝ | maxSubsetCoordEReal J hJ p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, maxSubsetCoordEReal, EReal.coe_le_coe_iff, maxSubsetCoord,
    Finset.sup'_le_iff] at hp₁ hp₂ ⊢
  intro j hj
  dsimp [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have h1 := hp₁ j hj
  have h2 := hp₂ j hj
  nlinarith

/-- Restricted-subset strong duality for LPBoost (`contribution.tex:75-88`):
strong duality between edge minimization over `J` and soft-margin maximization over `conv(ℰ_J)`. -/
theorem restricted_edge_minimization_strong_duality {m n : ℕ}
    (J : Finset (Fin n)) (hJ : J.Nonempty)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⨅ d : Fin m → ℝ,
        (indicatorCappedSimplex m ν d + maxSubsetCoordEReal J hJ (A.transpose.mulVec d))) =
      ⨆ w ∈ convexHull ℝ (activeBasisSet J),
        -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) := by
  classical
  let d₀ := uniformDist m
  have hd₀_mem : d₀ ∈ cappedSimplex m ν := uniformDist_mem_cappedSimplex hν_pos hν_le
  have hf_bot : ∀ d, indicatorCappedSimplex m ν d ≠ ⊥ := fun d ↦ by
    simp only [indicatorCappedSimplex_def]; split_ifs <;> simp
  have hg_bot : ∀ θ, maxSubsetCoordEReal J hJ θ ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hd₀_top : indicatorCappedSimplex m ν d₀ ≠ ⊤ := by
    simp only [indicatorCappedSimplex_def, hd₀_mem, ↓reduceIte]; exact EReal.coe_ne_top 0
  have hq := zero_mem_algebraicCore_effDom_sub A (g := maxSubsetCoordEReal J hJ)
    (fun _ ↦ EReal.coe_ne_top _) hd₀_top
  rw [fenchel_strong_duality_of_zero_mem_algebraicCore A hf_bot hg_bot
    (convex_epigraph_indicatorCappedSimplex m ν) (convex_epigraph_maxSubsetCoordEReal J hJ) hq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w ↦ ?_
    rw [fenchelConj_maxSubsetCoordEReal J hJ w]
    by_cases hw : w ∈ convexHull ℝ (activeBasisSet J)
    · simp only [indicatorConvexHullActiveBasis, hw, ↓reduceIte, add_zero]
      exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    · simp only [indicatorConvexHullActiveBasis, hw, ↓reduceIte]
      have hf_ne_bot : fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (dotBilinear m) hd₀_top _
      rw [EReal.add_top_of_ne_bot hf_ne_bot, EReal.neg_top]
      exact bot_le
  · refine iSup₂_le fun w hw ↦ ?_
    refine le_iSup_of_le w ?_
    rw [fenchelConj_maxSubsetCoordEReal J hJ w]
    simp [indicatorConvexHullActiveBasis, hw]

/-- Restricted-subset strong duality for ERLPBoost (`contribution.tex:75-93`):
strong duality between entropy-regularized edge minimization over `J` and smoothed soft-margin
maximization over `conv(ℰ_J)`. -/
theorem restricted_regularized_edge_minimization_strong_duality {m n : ℕ}
    (J : Finset (Fin n)) (hJ : J.Nonempty)
    {ν η : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⨅ d : Fin m → ℝ,
        (regularizedSimplexObj m ν η d +
          maxSubsetCoordEReal J hJ (A.transpose.mulVec d))) =
      ⨆ w ∈ convexHull ℝ (activeBasisSet J),
        -fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec w)) := by
  classical
  let d₀ := uniformDist m
  have hd₀_mem : d₀ ∈ cappedSimplex m ν := uniformDist_mem_cappedSimplex hν_pos hν_le
  have hf_bot : ∀ d, regularizedSimplexObj m ν η d ≠ ⊥ := fun d ↦ by
    simp only [regularizedSimplexObj_def]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hg_bot : ∀ θ, maxSubsetCoordEReal J hJ θ ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hd₀_top : regularizedSimplexObj m ν η d₀ ≠ ⊤ := by
    simp only [regularizedSimplexObj_def, hd₀_mem, ↓reduceIte]; exact EReal.coe_ne_top _
  have hq := zero_mem_algebraicCore_effDom_sub A (g := maxSubsetCoordEReal J hJ)
    (fun _ ↦ EReal.coe_ne_top _) hd₀_top
  rw [fenchel_strong_duality_of_zero_mem_algebraicCore A hf_bot hg_bot
    (convex_epigraph_regularizedSimplexObj m ν hη) (convex_epigraph_maxSubsetCoordEReal J hJ) hq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w ↦ ?_
    rw [fenchelConj_maxSubsetCoordEReal J hJ w]
    by_cases hw : w ∈ convexHull ℝ (activeBasisSet J)
    · simp only [indicatorConvexHullActiveBasis, hw, ↓reduceIte, add_zero]
      exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    · simp only [indicatorConvexHullActiveBasis, hw, ↓reduceIte]
      have hf_ne_bot : fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec w)) ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (dotBilinear m) hd₀_top _
      rw [EReal.add_top_of_ne_bot hf_ne_bot, EReal.neg_top]
      exact bot_le
  · refine iSup₂_le fun w hw ↦ ?_
    refine le_iSup_of_le w ?_
    rw [fenchelConj_maxSubsetCoordEReal J hJ w]
    simp [indicatorConvexHullActiveBasis, hw]

end Papers.arxiv_2209_10831
