module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Prasad, S. Verma, "Fractal
   Interpolation Function On Products of the Sierpi\'nski Gaskets", arXiv:2206.01920,
   https://arxiv.org/abs/2206.01920, DOI: https://doi.org/10.1016/j.chaos.2022.112988. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
/-!
# Sierpiński Gasket IFS, Product Gasket, and Stage-$N$ Vertices

This module formalizes the geometric and symbolic foundations for fractal interpolation on the
product of two Sierpiński gaskets ($SG' \times SG''$) in $\mathbb{R}^2 \times \mathbb{R}^2$:
1. **Canonical Euclidean carriers**: `Papers.arxiv_2206_01920.Plane`,
   `Papers.arxiv_2206_01920.PlaneProd`, and `Papers.arxiv_2206_01920.AmbientSpace`, with exact
   $\ell^2$ distance identities and coordinate Lipschitz bounds.
2. **Equilateral triangles**: `Papers.arxiv_2206_01920.IsEquilateralTriangle` and the concrete
   standard triangle `Papers.arxiv_2206_01920.stdEquilateral` of side length $\ell > 0$.
3. **Sierpiński gasket IFS, affine word expansions, and stage-$N$ vertices**: length-$N$ ternary
   words `Papers.arxiv_2206_01920.WordN`, the contracting similarity IFS
   `Papers.arxiv_2206_01920.gasketMap`, the attractor
   `Papers.arxiv_2206_01920.sierpinskiGasket`, word maps
   `Papers.arxiv_2206_01920.wordGasketMap` with explicit affine expansion
   `Papers.arxiv_2206_01920.wordTranslation` and inverse
   `Papers.arxiv_2206_01920.wordGasketInv`, symbolic cells
   `Papers.arxiv_2206_01920.gasketCell`, product gasket
   `Papers.arxiv_2206_01920.sierpinskiProd`, product word maps and cells
   `Papers.arxiv_2206_01920.prodWordMap` and `Papers.arxiv_2206_01920.prodCell`, and stage-$N$
   vertex sets `Papers.arxiv_2206_01920.stageVertices` and
   `Papers.arxiv_2206_01920.allStageVertices`.

## Main declarations

- `Papers.arxiv_2206_01920.Plane`, `Papers.arxiv_2206_01920.PlaneProd`,
  `Papers.arxiv_2206_01920.AmbientSpace`, `Papers.arxiv_2206_01920.mkPlaneProd`,
  `Papers.arxiv_2206_01920.mkAmbient`, `Papers.arxiv_2206_01920.dist_planeProd_sq`,
  `Papers.arxiv_2206_01920.dist_ambientSpace_sq`
- `Papers.arxiv_2206_01920.IsEquilateralTriangle`, `Papers.arxiv_2206_01920.stdEquilateral`,
  `Papers.arxiv_2206_01920.isEquilateralTriangle_stdEquilateral`
- `Papers.arxiv_2206_01920.WordN`, `Papers.arxiv_2206_01920.card_wordN`,
  `Papers.arxiv_2206_01920.gasketMap`, `Papers.arxiv_2206_01920.sierpinskiCompacts`,
  `Papers.arxiv_2206_01920.sierpinskiGasket`, `Papers.arxiv_2206_01920.wordGasketMap`,
  `Papers.arxiv_2206_01920.wordTranslation`, `Papers.arxiv_2206_01920.wordGasketMap_eq_affine`,
  `Papers.arxiv_2206_01920.wordGasketInv`, `Papers.arxiv_2206_01920.gasketCell`,
  `Papers.arxiv_2206_01920.sierpinskiProd`, `Papers.arxiv_2206_01920.prodWordMap`,
  `Papers.arxiv_2206_01920.prodWordInv`, `Papers.arxiv_2206_01920.prodCell`,
  `Papers.arxiv_2206_01920.stageVertices`, `Papers.arxiv_2206_01920.allStageVertices`

## Source correspondence

Formalizes the geometric preliminaries from `arXiv:2206.01920`
(`main.tex`):
- Section `sec:constr` (lines 128–135): `gasketMap`, `sierpinskiGasket`, `wordGasketMap`,
  `gasketCell`, `sierpinskiProd`, `prodWordMap`, `prodCell`, `stageVertices`, `allStageVertices`.
- Section `sec:sm` (line 210): `wordTranslation`, `wordGasketMap_eq_affine`, `wordGasketInv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section EuclideanCarriers

open scoped NNReal

/-- The Euclidean plane $\mathbb{R}^2$ equipped with the standard $\ell^2$ metric and inner
product. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The product $\mathbb{R}^2 \times \mathbb{R}^2$ equipped with the $\ell^2$ Euclidean product
metric. -/
abbrev PlaneProd : Type := WithLp 2 (Plane × Plane)

/-- The ambient graph space $\mathbb{R}^2 \times \mathbb{R}^2 \times \mathbb{R}$ equipped with
the $\ell^2$ Euclidean metric. -/
abbrev AmbientSpace : Type := WithLp 2 (PlaneProd × ℝ)

/-- Constructor for `Papers.arxiv_2206_01920.PlaneProd` from planar coordinates $(t, s)$. -/
def mkPlaneProd (t s : Plane) : PlaneProd := WithLp.toLp 2 (t, s)
lemma mkPlaneProd_def (t s : Plane) : mkPlaneProd t s = WithLp.toLp 2 (t, s) := rfl
@[simp, grind =] lemma mkPlaneProd_fst (t s : Plane) : (mkPlaneProd t s).fst = t := rfl
@[simp, grind =] lemma mkPlaneProd_snd (t s : Plane) : (mkPlaneProd t s).snd = s := rfl
@[simp, grind =] lemma mkPlaneProd_eta (u : PlaneProd) : mkPlaneProd u.fst u.snd = u := rfl
@[simp, grind =] lemma mkPlaneProd_inj {t₁ t₂ s₁ s₂ : Plane} :
    mkPlaneProd t₁ s₁ = mkPlaneProd t₂ s₂ ↔ t₁ = t₂ ∧ s₁ = s₂ := by
  rw [mkPlaneProd_def, mkPlaneProd_def, (WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq]

/-- Squared Euclidean distance formula on `Papers.arxiv_2206_01920.PlaneProd`. -/
theorem dist_planeProd_sq (u v : PlaneProd) :
    dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := by
  simp only [dist_eq_norm]
  simpa [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (u - v)

/-- Euclidean distance square-root formula on `Papers.arxiv_2206_01920.PlaneProd`. -/
theorem dist_planeProd_eq_sqrt (u v : PlaneProd) :
    dist u v = Real.sqrt (dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2) :=
  WithLp.prod_dist_eq_of_L2 u v

/-- First-coordinate projection on `Papers.arxiv_2206_01920.PlaneProd` is $1$-Lipschitz. -/
theorem dist_fst_le_dist_planeProd (u v : PlaneProd) : dist u.fst v.fst ≤ dist u v :=
  WithLp.dist_fst_le u v

/-- Second-coordinate projection on `Papers.arxiv_2206_01920.PlaneProd` is $1$-Lipschitz. -/
theorem dist_snd_le_dist_planeProd (u v : PlaneProd) : dist u.snd v.snd ≤ dist u v :=
  WithLp.dist_snd_le u v

/-- The canonical embedding `WithLp.toLp 2 : Plane × Plane → PlaneProd` is
$\sqrt{2}$-Lipschitz. -/
theorem lipschitzWith_toLp_planeProd :
    LipschitzWith (NNReal.sqrt 2) (WithLp.toLp 2 : Plane × Plane → PlaneProd) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.coe_sqrt, NNReal.coe_ofNat, dist_planeProd_eq_sqrt]
  have h1 : dist (WithLp.toLp 2 a).fst (WithLp.toLp 2 b).fst ≤ dist a b := le_max_left _ _
  have h2 : dist (WithLp.toLp 2 a).snd (WithLp.toLp 2 b).snd ≤ dist a b := le_max_right _ _
  have hsq : dist (WithLp.toLp 2 a).fst (WithLp.toLp 2 b).fst ^ 2 +
      dist (WithLp.toLp 2 a).snd (WithLp.toLp 2 b).snd ^ 2 ≤ 2 * dist a b ^ 2 := by
    nlinarith [pow_le_pow_left₀ dist_nonneg h1 2, pow_le_pow_left₀ dist_nonneg h2 2]
  calc Real.sqrt (dist (WithLp.toLp 2 a).fst (WithLp.toLp 2 b).fst ^ 2 +
          dist (WithLp.toLp 2 a).snd (WithLp.toLp 2 b).snd ^ 2)
      ≤ Real.sqrt (2 * dist a b ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * dist a b := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg]

/-- The canonical projection `WithLp.ofLp : PlaneProd → Plane × Plane` is $1$-Lipschitz. -/
theorem lipschitzWith_ofLp_planeProd :
    LipschitzWith 1 (WithLp.ofLp : PlaneProd → Plane × Plane) :=
  WithLp.prod_lipschitzWith_ofLp 2 Plane Plane

/-- Constructor for `Papers.arxiv_2206_01920.AmbientSpace` from $(u, x)$. -/
def mkAmbient (u : PlaneProd) (x : ℝ) : AmbientSpace := WithLp.toLp 2 (u, x)
lemma mkAmbient_def (u : PlaneProd) (x : ℝ) : mkAmbient u x = WithLp.toLp 2 (u, x) := rfl
@[simp, grind =] lemma mkAmbient_fst (u : PlaneProd) (x : ℝ) : (mkAmbient u x).fst = u := rfl
@[simp, grind =] lemma mkAmbient_snd (u : PlaneProd) (x : ℝ) : (mkAmbient u x).snd = x := rfl
@[simp, grind =] lemma mkAmbient_eta (w : AmbientSpace) : mkAmbient w.fst w.snd = w := rfl
@[simp, grind =] lemma mkAmbient_inj {u₁ u₂ : PlaneProd} {x₁ x₂ : ℝ} :
    mkAmbient u₁ x₁ = mkAmbient u₂ x₂ ↔ u₁ = u₂ ∧ x₁ = x₂ := by
  rw [mkAmbient_def, mkAmbient_def, (WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq]

/-- Squared Euclidean distance formula on `Papers.arxiv_2206_01920.AmbientSpace`. -/
theorem dist_ambientSpace_sq (w₁ w₂ : AmbientSpace) :
    dist w₁ w₂ ^ 2 = dist w₁.fst w₂.fst ^ 2 + dist w₁.snd w₂.snd ^ 2 := by
  simp only [dist_eq_norm]
  simpa [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (w₁ - w₂)

/-- Euclidean distance square-root formula on `Papers.arxiv_2206_01920.AmbientSpace`. -/
theorem dist_ambientSpace_eq_sqrt (w₁ w₂ : AmbientSpace) :
    dist w₁ w₂ = Real.sqrt (dist w₁.fst w₂.fst ^ 2 + dist w₁.snd w₂.snd ^ 2) :=
  WithLp.prod_dist_eq_of_L2 w₁ w₂

/-- Base projection `w ↦ w.fst` on `Papers.arxiv_2206_01920.AmbientSpace` is $1$-Lipschitz. -/
theorem lipschitzWith_ambientFst : LipschitzWith 1 (fun w : AmbientSpace ↦ w.fst) :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by simpa using WithLp.dist_fst_le w₁ w₂

end EuclideanCarriers

section EquilateralTriangles

/-- A triple $p : \mathrm{Fin}\,3 \to \mathrm{Plane}$ forms an equilateral triangle of side length
$\ell$ if $\ell > 0$ and $\mathrm{dist}(p_i, p_j) = \ell$ for all distinct $i \ne j$. -/
def IsEquilateralTriangle (p : Fin 3 → Plane) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = ℓ
lemma isEquilateralTriangle_def (p : Fin 3 → Plane) (ℓ : ℝ) :
    IsEquilateralTriangle p ℓ = (0 < ℓ ∧ ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = ℓ) := rfl
@[simp, grind =] lemma isEquilateralTriangle_iff {p : Fin 3 → Plane} {ℓ : ℝ} :
    IsEquilateralTriangle p ℓ ↔ 0 < ℓ ∧ ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = ℓ := Iff.rfl
lemma IsEquilateralTriangle.pos {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) : 0 < ℓ := hp.1
lemma IsEquilateralTriangle.dist_eq {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {i j : Fin 3} (hij : i ≠ j) : dist (p i) (p j) = ℓ :=
  hp.2 i j hij

/-- Distinct indices label distinct vertices in an equilateral triangle. -/
lemma IsEquilateralTriangle.injective {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) : Function.Injective p := by
  intro i j hij
  by_contra hne
  have hdist := hp.dist_eq hne
  rw [hij, dist_self] at hdist
  linarith [hp.pos]

/-- Standard equilateral triangle in `Plane` of side length $\ell$, with vertices $(0, 0)$,
$(\ell, 0)$, and $(\ell / 2, \frac{\sqrt{3}}{2}\ell)$. -/
noncomputable def stdEquilateral (ℓ : ℝ) : Fin 3 → Plane :=
  ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ, 0],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ / 2, Real.sqrt 3 / 2 * ℓ]]
lemma stdEquilateral_def (ℓ : ℝ) :
    stdEquilateral ℓ =
      ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ, 0],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ / 2, Real.sqrt 3 / 2 * ℓ]] := rfl
@[simp, grind =] lemma stdEquilateral_zero (ℓ : ℝ) :
    stdEquilateral ℓ 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] := rfl
@[simp, grind =] lemma stdEquilateral_one (ℓ : ℝ) :
    stdEquilateral ℓ 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ, 0] := rfl
@[simp, grind =] lemma stdEquilateral_two (ℓ : ℝ) :
    stdEquilateral ℓ 2 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ / 2, Real.sqrt 3 / 2 * ℓ] := rfl

private lemma dist_stdEquilateral_02_or_12 {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : a = 0 ∨ a = ℓ) :
    dist ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![ℓ / 2, Real.sqrt 3 / 2 * ℓ]) = ℓ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, zero_sub, abs_neg, sq_abs]
  have hsq : (a - ℓ / 2) ^ 2 + (Real.sqrt 3 / 2 * ℓ) ^ 2 = ℓ ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases ha with rfl | rfl <;> nlinarith
  rw [hsq, Real.sqrt_sq hℓ.le]

/-- For every $\ell > 0$, `Papers.arxiv_2206_01920.stdEquilateral ℓ` is an equilateral triangle
of side length $\ell$. -/
theorem isEquilateralTriangle_stdEquilateral {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsEquilateralTriangle (stdEquilateral ℓ) ℓ := by
  have h01 : dist (stdEquilateral ℓ 0) (stdEquilateral ℓ 1) = ℓ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, Real.sqrt_sq hℓ.le]
  have h02 : dist (stdEquilateral ℓ 0) (stdEquilateral ℓ 2) = ℓ :=
    dist_stdEquilateral_02_or_12 hℓ (Or.inl rfl)
  have h12 : dist (stdEquilateral ℓ 1) (stdEquilateral ℓ 2) = ℓ :=
    dist_stdEquilateral_02_or_12 hℓ (Or.inr rfl)
  refine ⟨hℓ, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · rw [dist_comm]; exact h01
  · exact (hij rfl).elim
  · exact h12
  · rw [dist_comm]; exact h02
  · rw [dist_comm]; exact h12
  · exact (hij rfl).elim

end EquilateralTriangles

section SierpinskiGasketIFS

open Set TopologicalSpace
open scoped NNReal

/-- Ternary words of exact length $N$ over $\{0, 1, 2\}$. -/
abbrev WordN (N : ℕ) : Type := {ω : Dynamics.Word (Fin 3) // ω.length = N}

/-- Canonical `Fintype` instance on `Papers.arxiv_2206_01920.WordN N` induced by
`Dynamics.wordsOfLengthFinset (Fin 3) N`. -/
scoped instance instFintypeWordN (N : ℕ) : Fintype (WordN N) :=
  Fintype.subtype (Dynamics.wordsOfLengthFinset (Fin 3) N) fun _ ↦
    Dynamics.mem_wordsOfLengthFinset_iff

/-- Exact cardinality of `Papers.arxiv_2206_01920.WordN N`: $|\{0, 1, 2\}^N| = 3^N$. -/
theorem card_wordN (N : ℕ) : Fintype.card (WordN N) = 3 ^ N := by
  rw [Fintype.card_of_subtype (Dynamics.wordsOfLengthFinset (Fin 3) N)
      fun _ ↦ Dynamics.mem_wordsOfLengthFinset_iff,
    Dynamics.card_wordsOfLengthFinset, Fintype.card_fin]

/-- Canonical nonemptiness of `Papers.arxiv_2206_01920.WordN N` via the constant zero word. -/
scoped instance instNonemptyWordN (N : ℕ) : Nonempty (WordN N) :=
  ⟨⟨List.replicate N 0, List.length_replicate⟩⟩

/-- Contraction map $L_i(t) = \frac{1}{2}(t + p_i)$ generating the Sierpiński gasket for vertices
$p : \mathrm{Fin}\,3 \to \mathrm{Plane}$. -/
noncomputable def gasketMap (p : Fin 3 → Plane) (i : Fin 3) (t : Plane) : Plane :=
  (1 / 2 : ℝ) • (t + p i)
lemma gasketMap_def (p : Fin 3 → Plane) (i : Fin 3) :
    gasketMap p i = fun t ↦ (1 / 2 : ℝ) • (t + p i) := rfl
@[simp, grind =] lemma gasketMap_apply (p : Fin 3 → Plane) (i : Fin 3) (t : Plane) :
    gasketMap p i t = (1 / 2 : ℝ) • (t + p i) := rfl
@[continuity, fun_prop] lemma continuous_gasketMap (p : Fin 3 → Plane) (i : Fin 3) :
    Continuous (gasketMap p i) := by rw [gasketMap_def]; fun_prop
/-- Each vertex $p_i$ is fixed by `Papers.arxiv_2206_01920.gasketMap p i`. -/
@[grind =] lemma gasketMap_self (p : Fin 3 → Plane) (i : Fin 3) :
    gasketMap p i (p i) = p i := by
  rw [gasketMap_apply, ← two_smul ℝ (p i), smul_smul]; norm_num

/-- Exact distance scaling of `Papers.arxiv_2206_01920.gasketMap p i` with factor $1/2$. -/
theorem dist_gasketMap (p : Fin 3 → Plane) (i : Fin 3) (t₁ t₂ : Plane) :
    dist (gasketMap p i t₁) (gasketMap p i t₂) = (1 / 2 : ℝ) * dist t₁ t₂ := by
  simp only [gasketMap_apply, dist_eq_norm]
  rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Injectivity of each branch `Papers.arxiv_2206_01920.gasketMap p i`. -/
lemma gasketMap_injective (p : Fin 3 → Plane) (i : Fin 3) : Function.Injective (gasketMap p i) :=
  fun t₁ t₂ h ↦ by
    have hd := congr_arg (dist · (gasketMap p i t₂)) h
    rw [dist_self, dist_gasketMap] at hd
    exact dist_eq_zero.mp (by linarith)

/-- Each `Papers.arxiv_2206_01920.gasketMap p i` is a contracting similarity of ratio $1/2$. -/
theorem isContractingSimilarity_gasketMap (p : Fin 3 → Plane) (i : Fin 3) :
    Dynamics.IsContractingSimilarity (1 / 2) (gasketMap p i) :=
  ⟨by norm_num, by norm_num, dist_gasketMap p i⟩

/-- The IFS `Papers.arxiv_2206_01920.gasketMap p` is hyperbolic with contraction factor
$1/2$. -/
theorem isHyperbolicIFSWith_gasketMap (p : Fin 3 → Plane) :
    Dynamics.IsHyperbolicIFSWith (1 / 2) (gasketMap p) :=
  ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [dist_gasketMap]; push_cast; exact le_rfl⟩

/-- The IFS `Papers.arxiv_2206_01920.gasketMap p` is hyperbolic. -/
theorem isHyperbolicIFS_gasketMap (p : Fin 3 → Plane) :
    Dynamics.IsHyperbolicIFS (gasketMap p) :=
  (isHyperbolicIFSWith_gasketMap p).isHyperbolicIFS

/-- The Sierpiński gasket associated with $p$ as a nonempty compact subset of `Plane`. -/
noncomputable def sierpinskiCompacts (p : Fin 3 → Plane) : NonemptyCompacts Plane :=
  (isHyperbolicIFS_gasketMap p).attractor
lemma sierpinskiCompacts_def (p : Fin 3 → Plane) :
    sierpinskiCompacts p = (isHyperbolicIFS_gasketMap p).attractor := rfl

/-- The Sierpiński gasket $SG(p) \subseteq \mathrm{Plane}$ associated with vertices $p$. -/
noncomputable def sierpinskiGasket (p : Fin 3 → Plane) : Set Plane :=
  (sierpinskiCompacts p : Set Plane)
lemma sierpinskiGasket_def (p : Fin 3 → Plane) :
    sierpinskiGasket p = (sierpinskiCompacts p : Set Plane) := rfl
/-- The Sierpiński gasket is nonempty. -/
theorem sierpinskiGasket_nonempty (p : Fin 3 → Plane) : (sierpinskiGasket p).Nonempty :=
  (sierpinskiCompacts p).nonempty
/-- The Sierpiński gasket is compact. -/
theorem isCompact_sierpinskiGasket (p : Fin 3 → Plane) : IsCompact (sierpinskiGasket p) :=
  (sierpinskiCompacts p).isCompact
/-- The Sierpiński gasket is closed. -/
theorem isClosed_sierpinskiGasket (p : Fin 3 → Plane) : IsClosed (sierpinskiGasket p) :=
  (isCompact_sierpinskiGasket p).isClosed

/-- Self-similarity equation $SG(p) = \bigcup_{i \in \mathrm{Fin}\,3} L_i(SG(p))$. -/
theorem sierpinskiGasket_eq_iUnion (p : Fin 3 → Plane) :
    sierpinskiGasket p = ⋃ i : Fin 3, gasketMap p i '' sierpinskiGasket p := by
  rw [sierpinskiGasket_def, sierpinskiCompacts_def]
  exact (Dynamics.iUnion_image_attractor (isHyperbolicIFS_gasketMap p)).symm

/-- Every branch `Papers.arxiv_2206_01920.gasketMap p i` maps `sierpinskiGasket p` into
itself. -/
theorem gasketMap_mem_sierpinskiGasket (p : Fin 3 → Plane) (i : Fin 3) {t : Plane}
    (ht : t ∈ sierpinskiGasket p) : gasketMap p i t ∈ sierpinskiGasket p :=
  Dynamics.image_attractor_subset (isHyperbolicIFS_gasketMap p) i ⟨t, ht, rfl⟩

/-- Every triangle vertex $p_i$ belongs to `Papers.arxiv_2206_01920.sierpinskiGasket p`. -/
theorem vertex_mem_sierpinskiGasket (p : Fin 3 → Plane) (i : Fin 3) :
    p i ∈ sierpinskiGasket p := by
  have hc : ContractingWith (1 / 2 : ℝ≥0) (gasketMap p i) :=
    ⟨by norm_num, (isHyperbolicIFSWith_gasketMap p).lipschitzWith i⟩
  obtain ⟨t₀, ht₀⟩ := sierpinskiGasket_nonempty p
  have hmem : ∀ n : ℕ, (gasketMap p i)^[n] t₀ ∈ sierpinskiGasket p := fun n ↦ by
    induction n with
    | zero => exact ht₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact gasketMap_mem_sierpinskiGasket p i ih
  have htend :
      Filter.Tendsto (fun n ↦ (gasketMap p i)^[n] t₀) Filter.atTop (nhds (p i)) := by
    have hfix : ContractingWith.fixedPoint (gasketMap p i) hc = p i :=
      (ContractingWith.fixedPoint_unique hc (gasketMap_self p i)).symm
    rw [← hfix]
    exact hc.tendsto_iterate_fixedPoint t₀
  exact (isClosed_sierpinskiGasket p).mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Composite word contraction $L_{\boldsymbol{\omega}} = L_{\omega_1} \circ \cdots \circ
L_{\omega_N}$ on `Plane`. -/
noncomputable def wordGasketMap (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    Plane → Plane :=
  Dynamics.wordMap (gasketMap p) ω
lemma wordGasketMap_def (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    wordGasketMap p ω = Dynamics.wordMap (gasketMap p) ω := rfl
@[simp, grind =] lemma wordGasketMap_nil (p : Fin 3 → Plane) : wordGasketMap p [] = id := rfl
@[simp, grind =] lemma wordGasketMap_cons (p : Fin 3 → Plane) (i : Fin 3)
    (ω : Dynamics.Word (Fin 3)) :
    wordGasketMap p (i :: ω) = gasketMap p i ∘ wordGasketMap p ω := rfl
lemma wordGasketMap_append (p : Fin 3 → Plane) (ω₁ ω₂ : Dynamics.Word (Fin 3)) :
    wordGasketMap p (ω₁ ++ ω₂) = wordGasketMap p ω₁ ∘ wordGasketMap p ω₂ :=
  Dynamics.wordMap_append (gasketMap p) ω₁ ω₂
@[continuity, fun_prop] lemma continuous_wordGasketMap (p : Fin 3 → Plane)
    (ω : Dynamics.Word (Fin 3)) : Continuous (wordGasketMap p ω) :=
  Dynamics.continuous_wordMap (continuous_gasketMap p) ω

/-- Exact distance scaling of `Papers.arxiv_2206_01920.wordGasketMap p ω` with factor
$(1/2)^{|\boldsymbol{\omega}|}$. -/
theorem dist_wordGasketMap (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) (t₁ t₂ : Plane) :
    dist (wordGasketMap p ω t₁) (wordGasketMap p ω t₂) = (1 / 2 : ℝ) ^ ω.length * dist t₁ t₂ := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [wordGasketMap_cons, Function.comp_apply, dist_gasketMap, ih, List.length_cons,
      pow_succ']
    ring

/-- Injectivity of `Papers.arxiv_2206_01920.wordGasketMap p ω`. -/
theorem wordGasketMap_injective (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    Function.Injective (wordGasketMap p ω) :=
  Dynamics.injective_wordMap (gasketMap_injective p) ω

/-- `Papers.arxiv_2206_01920.wordGasketMap p ω` maps `sierpinskiGasket p` into itself. -/
theorem wordGasketMap_mem_sierpinskiGasket (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3))
    {t : Plane} (ht : t ∈ sierpinskiGasket p) : wordGasketMap p ω t ∈ sierpinskiGasket p := by
  induction ω with
  | nil => simpa using ht
  | cons i ω ih => exact gasketMap_mem_sierpinskiGasket p i ih

/-- Explicit affine translation vector $a_{\boldsymbol{\omega}} = \sum_{k=1}^{|\boldsymbol{\omega}|}
\frac{1}{2^k} p_{\omega_k}$. -/
noncomputable def wordTranslation (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) : Plane :=
  ∑ k : Fin ω.length, ((1 / 2 : ℝ) ^ (k.1 + 1)) • p (ω.get k)
lemma wordTranslation_def (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    wordTranslation p ω = ∑ k : Fin ω.length, ((1 / 2 : ℝ) ^ (k.1 + 1)) • p (ω.get k) := rfl
@[simp, grind =] lemma wordTranslation_nil (p : Fin 3 → Plane) : wordTranslation p [] = 0 := by
  simp [wordTranslation_def]
@[simp, grind =] lemma wordTranslation_cons (p : Fin 3 → Plane) (i : Fin 3)
    (ω : Dynamics.Word (Fin 3)) :
    wordTranslation p (i :: ω) = (1 / 2 : ℝ) • (wordTranslation p ω + p i) := by
  rw [wordTranslation_def]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  have hhead : ((1 / 2 : ℝ) ^ ((0 : Fin (ω.length + 1)).1 + 1)) •
      p ((i :: ω).get 0) = (1 / 2 : ℝ) • p i := by simp
  have htail :
      (∑ k : Fin ω.length, ((1 / 2 : ℝ) ^ (k.succ.1 + 1)) • p ((i :: ω).get k.succ)) =
        (1 / 2 : ℝ) • wordTranslation p ω := by
    rw [wordTranslation_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_succ, pow_succ', smul_smul]; rfl
  rw [hhead, htail, smul_add, add_comm]

/-- Exact affine expansion $L_{\boldsymbol{\omega}}(t) = 2^{-|\boldsymbol{\omega}|} t +
a_{\boldsymbol{\omega}}$. -/
theorem wordGasketMap_eq_affine (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) (t : Plane) :
    wordGasketMap p ω t = ((1 / 2 : ℝ) ^ ω.length) • t + wordTranslation p ω := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [wordGasketMap_cons, Function.comp_apply, ih, gasketMap_apply, wordTranslation_cons,
      List.length_cons, pow_succ']
    simp only [smul_add, smul_smul, add_assoc]

/-- Explicit inverse $L_{\boldsymbol{\omega}}^{-1}(t) = 2^{|\boldsymbol{\omega}|}
(t - a_{\boldsymbol{\omega}})$ of `Papers.arxiv_2206_01920.wordGasketMap p ω`. -/
noncomputable def wordGasketInv (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3))
    (t : Plane) : Plane :=
  ((2 : ℝ) ^ ω.length) • (t - wordTranslation p ω)
lemma wordGasketInv_def (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    wordGasketInv p ω = fun t ↦ ((2 : ℝ) ^ ω.length) • (t - wordTranslation p ω) := rfl
lemma wordGasketInv_apply (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) (t : Plane) :
    wordGasketInv p ω t = ((2 : ℝ) ^ ω.length) • (t - wordTranslation p ω) := rfl
@[continuity, fun_prop] lemma continuous_wordGasketInv (p : Fin 3 → Plane)
    (ω : Dynamics.Word (Fin 3)) : Continuous (wordGasketInv p ω) := by
  rw [wordGasketInv_def]; fun_prop

/-- Left inverse identity $L_{\boldsymbol{\omega}}^{-1}(L_{\boldsymbol{\omega}}(t)) = t$. -/
@[simp, grind =] theorem wordGasketInv_wordGasketMap (p : Fin 3 → Plane)
    (ω : Dynamics.Word (Fin 3)) (t : Plane) :
    wordGasketInv p ω (wordGasketMap p ω t) = t := by
  rw [wordGasketInv_apply, wordGasketMap_eq_affine, add_sub_cancel_right, smul_smul]
  have hmul : (2 : ℝ) ^ ω.length * (1 / 2 : ℝ) ^ ω.length = 1 := by rw [← mul_pow]; norm_num
  rw [hmul, one_smul]

/-- Right inverse identity $L_{\boldsymbol{\omega}}(L_{\boldsymbol{\omega}}^{-1}(t)) = t$. -/
@[simp, grind =] theorem wordGasketMap_wordGasketInv (p : Fin 3 → Plane)
    (ω : Dynamics.Word (Fin 3)) (t : Plane) :
    wordGasketMap p ω (wordGasketInv p ω t) = t := by
  rw [wordGasketMap_eq_affine, wordGasketInv_apply, smul_smul]
  have hmul : (1 / 2 : ℝ) ^ ω.length * (2 : ℝ) ^ ω.length = 1 := by rw [← mul_pow]; norm_num
  rw [hmul, one_smul, sub_add_cancel]

/-- Exact distance scaling of `Papers.arxiv_2206_01920.wordGasketInv p ω` with factor
$2^{|\boldsymbol{\omega}|}$. -/
theorem dist_wordGasketInv (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) (t₁ t₂ : Plane) :
    dist (wordGasketInv p ω t₁) (wordGasketInv p ω t₂) = (2 : ℝ) ^ ω.length * dist t₁ t₂ := by
  simp only [wordGasketInv_apply, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ω.length)]

/-- Symbolic cell $L_{\boldsymbol{\omega}}(SG(p)) \subseteq \mathrm{Plane}$. -/
noncomputable def gasketCell (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) : Set Plane :=
  wordGasketMap p ω '' sierpinskiGasket p
lemma gasketCell_def (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    gasketCell p ω = wordGasketMap p ω '' sierpinskiGasket p := rfl
@[simp, grind =] lemma mem_gasketCell_iff {p : Fin 3 → Plane} {ω : Dynamics.Word (Fin 3)}
    {t : Plane} : t ∈ gasketCell p ω ↔ ∃ u ∈ sierpinskiGasket p, wordGasketMap p ω u = t :=
  Iff.rfl

/-- Every symbolic cell is contained in the Sierpiński gasket. -/
theorem gasketCell_subset_sierpinskiGasket (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    gasketCell p ω ⊆ sierpinskiGasket p := by
  rintro _ ⟨u, hu, rfl⟩; exact wordGasketMap_mem_sierpinskiGasket p ω hu

/-- Decomposition of $SG(p)$ into level-$n$ cells over `Dynamics.wordsOfLength (Fin 3) n`. -/
theorem sierpinskiGasket_eq_biUnion_gasketCell (p : Fin 3 → Plane) (n : ℕ) :
    sierpinskiGasket p = ⋃ ω ∈ Dynamics.wordsOfLength (Fin 3) n, gasketCell p ω :=
  Dynamics.attractor_eq_iUnion_ifsCell (sierpinskiGasket_eq_iUnion p) n

/-- Decomposition of $SG(p)$ into level-$N$ cells indexed by
`Papers.arxiv_2206_01920.WordN N`. -/
theorem sierpinskiGasket_eq_iUnion_wordN (p : Fin 3 → Plane) (N : ℕ) :
    sierpinskiGasket p = ⋃ ω : WordN N, gasketCell p ω.1 := by
  rw [sierpinskiGasket_eq_biUnion_gasketCell p N]; ext t; simp

/-- Every symbolic cell `Papers.arxiv_2206_01920.gasketCell p ω` is compact. -/
theorem isCompact_gasketCell (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    IsCompact (gasketCell p ω) :=
  (isCompact_sierpinskiGasket p).image (continuous_wordGasketMap p ω)
/-- Every symbolic cell `Papers.arxiv_2206_01920.gasketCell p ω` is closed. -/
theorem isClosed_gasketCell (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    IsClosed (gasketCell p ω) := (isCompact_gasketCell p ω).isClosed
/-- Every symbolic cell `Papers.arxiv_2206_01920.gasketCell p ω` is nonempty. -/
theorem gasketCell_nonempty (p : Fin 3 → Plane) (ω : Dynamics.Word (Fin 3)) :
    (gasketCell p ω).Nonempty := (sierpinskiGasket_nonempty p).image (wordGasketMap p ω)

/-- Any point $t \in L_{\boldsymbol{\omega}}(SG(p))$ pulls back via $L_{\boldsymbol{\omega}}^{-1}$
into $SG(p)$. -/
theorem wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell {p : Fin 3 → Plane}
    {ω : Dynamics.Word (Fin 3)} {t : Plane} (ht : t ∈ gasketCell p ω) :
    wordGasketInv p ω t ∈ sierpinskiGasket p := by
  rcases mem_gasketCell_iff.mp ht with ⟨u, hu, rfl⟩; simpa using hu

/-- Repeating branch $i$ fixes vertex $p_i$. -/
theorem wordGasketMap_replicate_self (p : Fin 3 → Plane) (n : ℕ) (i : Fin 3) :
    wordGasketMap p (List.replicate n i) (p i) = p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wordGasketMap_cons, Function.comp_apply, ih, gasketMap_self]

/-- Product Sierpiński gasket $SG(p) \times SG(q) \subseteq \mathrm{PlaneProd}$. -/
noncomputable def sierpinskiProd (p q : Fin 3 → Plane) : Set PlaneProd :=
  {u | u.fst ∈ sierpinskiGasket p ∧ u.snd ∈ sierpinskiGasket q}
lemma sierpinskiProd_def (p q : Fin 3 → Plane) :
    sierpinskiProd p q = {u | u.fst ∈ sierpinskiGasket p ∧ u.snd ∈ sierpinskiGasket q} := rfl
@[simp, grind =] lemma mem_sierpinskiProd_iff {p q : Fin 3 → Plane} {u : PlaneProd} :
    u ∈ sierpinskiProd p q ↔ u.fst ∈ sierpinskiGasket p ∧ u.snd ∈ sierpinskiGasket q := Iff.rfl

/-- Image representation of `Papers.arxiv_2206_01920.sierpinskiProd`. -/
theorem sierpinskiProd_eq_image_prod (p q : Fin 3 → Plane) :
    sierpinskiProd p q = WithLp.toLp 2 '' (sierpinskiGasket p ×ˢ sierpinskiGasket q) := by
  ext u
  exact ⟨fun hu ↦ ⟨(u.fst, u.snd), hu, mkPlaneProd_eta u⟩,
    fun ⟨⟨t, s⟩, ⟨ht, hs⟩, h⟩ ↦ h ▸ ⟨ht, hs⟩⟩

/-- The product Sierpiński gasket is compact. -/
theorem isCompact_sierpinskiProd (p q : Fin 3 → Plane) : IsCompact (sierpinskiProd p q) := by
  rw [sierpinskiProd_eq_image_prod]
  exact ((isCompact_sierpinskiGasket p).prod (isCompact_sierpinskiGasket q)).image
    (WithLp.prod_continuous_toLp 2 Plane Plane)
/-- The product Sierpiński gasket is closed. -/
theorem isClosed_sierpinskiProd (p q : Fin 3 → Plane) : IsClosed (sierpinskiProd p q) :=
  (isCompact_sierpinskiProd p q).isClosed
/-- The product Sierpiński gasket is nonempty. -/
theorem sierpinskiProd_nonempty (p q : Fin 3 → Plane) : (sierpinskiProd p q).Nonempty := by
  obtain ⟨t, ht⟩ := sierpinskiGasket_nonempty p
  obtain ⟨s, hs⟩ := sierpinskiGasket_nonempty q
  exact ⟨mkPlaneProd t s, ht, hs⟩

/-- Product word contraction $(t, s) \mapsto (L_{\boldsymbol{\omega}}(t), K_{\boldsymbol{\eta}}(s))$
on `PlaneProd`. -/
noncomputable def prodWordMap (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (u : PlaneProd) : PlaneProd :=
  mkPlaneProd (wordGasketMap p ω u.fst) (wordGasketMap q η u.snd)
lemma prodWordMap_def (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    prodWordMap p q ω η =
      fun u ↦ mkPlaneProd (wordGasketMap p ω u.fst) (wordGasketMap q η u.snd) := rfl
lemma prodWordMap_apply (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) (u : PlaneProd) :
    prodWordMap p q ω η u = mkPlaneProd (wordGasketMap p ω u.fst) (wordGasketMap q η u.snd) := rfl
@[simp, grind =] lemma prodWordMap_fst (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (u : PlaneProd) : (prodWordMap p q ω η u).fst = wordGasketMap p ω u.fst := rfl
@[simp, grind =] lemma prodWordMap_snd (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (u : PlaneProd) : (prodWordMap p q ω η u).snd = wordGasketMap q η u.snd := rfl
@[continuity, fun_prop] lemma continuous_prodWordMap (p q : Fin 3 → Plane)
    (ω η : Dynamics.Word (Fin 3)) : Continuous (prodWordMap p q ω η) := by
  rw [prodWordMap_def]
  exact (WithLp.prod_continuous_toLp 2 Plane Plane).comp
    (((continuous_wordGasketMap p ω).comp (WithLp.continuous_fst 2 Plane Plane)).prodMk
      ((continuous_wordGasketMap q η).comp (WithLp.continuous_snd 2 Plane Plane)))

/-- Explicit inverse $(t, s) \mapsto (L_{\boldsymbol{\omega}}^{-1}(t),
K_{\boldsymbol{\eta}}^{-1}(s))$ of `Papers.arxiv_2206_01920.prodWordMap`. -/
noncomputable def prodWordInv (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (u : PlaneProd) : PlaneProd :=
  mkPlaneProd (wordGasketInv p ω u.fst) (wordGasketInv q η u.snd)
lemma prodWordInv_def (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    prodWordInv p q ω η =
      fun u ↦ mkPlaneProd (wordGasketInv p ω u.fst) (wordGasketInv q η u.snd) := rfl
lemma prodWordInv_apply (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) (u : PlaneProd) :
    prodWordInv p q ω η u = mkPlaneProd (wordGasketInv p ω u.fst) (wordGasketInv q η u.snd) := rfl
@[simp, grind =] lemma prodWordInv_fst (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (u : PlaneProd) : (prodWordInv p q ω η u).fst = wordGasketInv p ω u.fst := rfl
@[simp, grind =] lemma prodWordInv_snd (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (u : PlaneProd) : (prodWordInv p q ω η u).snd = wordGasketInv q η u.snd := rfl
@[continuity, fun_prop] lemma continuous_prodWordInv (p q : Fin 3 → Plane)
    (ω η : Dynamics.Word (Fin 3)) : Continuous (prodWordInv p q ω η) := by
  rw [prodWordInv_def]
  exact (WithLp.prod_continuous_toLp 2 Plane Plane).comp
    (((continuous_wordGasketInv p ω).comp (WithLp.continuous_fst 2 Plane Plane)).prodMk
      ((continuous_wordGasketInv q η).comp (WithLp.continuous_snd 2 Plane Plane)))

/-- Left inverse identity for `Papers.arxiv_2206_01920.prodWordMap` and `prodWordInv`. -/
@[simp, grind =] theorem prodWordInv_prodWordMap (p q : Fin 3 → Plane)
    (ω η : Dynamics.Word (Fin 3)) (u : PlaneProd) :
    prodWordInv p q ω η (prodWordMap p q ω η u) = u := by
  rw [prodWordInv_apply, prodWordMap_fst, prodWordMap_snd, wordGasketInv_wordGasketMap,
    wordGasketInv_wordGasketMap, mkPlaneProd_eta]

/-- Right inverse identity for `Papers.arxiv_2206_01920.prodWordMap` and `prodWordInv`. -/
@[simp, grind =] theorem prodWordMap_prodWordInv (p q : Fin 3 → Plane)
    (ω η : Dynamics.Word (Fin 3)) (u : PlaneProd) :
    prodWordMap p q ω η (prodWordInv p q ω η u) = u := by
  rw [prodWordMap_apply, prodWordInv_fst, prodWordInv_snd, wordGasketMap_wordGasketInv,
    wordGasketMap_wordGasketInv, mkPlaneProd_eta]

/-- Exact distance scaling of `Papers.arxiv_2206_01920.prodWordMap` for equal-length words. -/
theorem dist_prodWordMap_same_length {p q : Fin 3 → Plane} {n : ℕ}
    {ω η : Dynamics.Word (Fin 3)} (hω : ω.length = n) (hη : η.length = n)
    (u v : PlaneProd) :
    dist (prodWordMap p q ω η u) (prodWordMap p q ω η v) = (1 / 2 : ℝ) ^ n * dist u v := by
  rw [dist_planeProd_eq_sqrt, prodWordMap_fst, prodWordMap_fst, prodWordMap_snd, prodWordMap_snd,
    dist_wordGasketMap, dist_wordGasketMap, hω, hη]
  have hsq :
      ((1 / 2 : ℝ) ^ n * dist u.fst v.fst) ^ 2 + ((1 / 2 : ℝ) ^ n * dist u.snd v.snd) ^ 2 =
        ((1 / 2 : ℝ) ^ n) ^ 2 * (dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), dist_planeProd_eq_sqrt]

/-- Product symbolic cell $L_{\boldsymbol{\omega}}(SG(p)) \times K_{\boldsymbol{\eta}}(SG(q))
\subseteq \mathrm{PlaneProd}$. -/
noncomputable def prodCell (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    Set PlaneProd :=
  {u | u.fst ∈ gasketCell p ω ∧ u.snd ∈ gasketCell q η}
lemma prodCell_def (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    prodCell p q ω η = {u | u.fst ∈ gasketCell p ω ∧ u.snd ∈ gasketCell q η} := rfl
@[simp, grind =] lemma mem_prodCell_iff {p q : Fin 3 → Plane} {ω η : Dynamics.Word (Fin 3)}
    {u : PlaneProd} : u ∈ prodCell p q ω η ↔ u.fst ∈ gasketCell p ω ∧ u.snd ∈ gasketCell q η :=
  Iff.rfl

/-- Image representation of `Papers.arxiv_2206_01920.prodCell` under `prodWordMap`. -/
theorem prodCell_eq_image_prodWordMap (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    prodCell p q ω η = prodWordMap p q ω η '' sierpinskiProd p q := by
  ext u
  constructor
  · rintro ⟨⟨t, ht, hft⟩, ⟨s, hs, hfs⟩⟩
    exact ⟨mkPlaneProd t s, ⟨ht, hs⟩, by
      rw [prodWordMap_apply, mkPlaneProd_fst, mkPlaneProd_snd, hft, hfs, mkPlaneProd_eta]⟩
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    exact ⟨⟨v.fst, hv1, rfl⟩, ⟨v.snd, hv2, rfl⟩⟩

/-- Every product cell is contained in `Papers.arxiv_2206_01920.sierpinskiProd p q`. -/
theorem prodCell_subset_sierpinskiProd (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    prodCell p q ω η ⊆ sierpinskiProd p q := fun _ hu ↦
  ⟨gasketCell_subset_sierpinskiGasket p ω hu.1, gasketCell_subset_sierpinskiGasket q η hu.2⟩

/-- Decomposition of `Papers.arxiv_2206_01920.sierpinskiProd p q` into level-$N$ product
cells. -/
theorem sierpinskiProd_eq_iUnion_prodCell (p q : Fin 3 → Plane) (N : ℕ) :
    sierpinskiProd p q = ⋃ (ω : WordN N) (η : WordN N), prodCell p q ω.1 η.1 := by
  ext u
  simp only [mem_sierpinskiProd_iff, mem_iUnion, mem_prodCell_iff]
  constructor
  · rintro ⟨hu1, hu2⟩
    rw [sierpinskiGasket_eq_iUnion_wordN p N] at hu1
    rw [sierpinskiGasket_eq_iUnion_wordN q N] at hu2
    rcases mem_iUnion.mp hu1 with ⟨ω, hω⟩
    rcases mem_iUnion.mp hu2 with ⟨η, hη⟩
    exact ⟨ω, η, hω, hη⟩
  · rintro ⟨ω, η, hω, hη⟩
    exact ⟨gasketCell_subset_sierpinskiGasket p ω.1 hω,
      gasketCell_subset_sierpinskiGasket q η.1 hη⟩

/-- Every product cell `Papers.arxiv_2206_01920.prodCell p q ω η` is compact. -/
theorem isCompact_prodCell (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    IsCompact (prodCell p q ω η) := by
  rw [prodCell_eq_image_prodWordMap]
  exact (isCompact_sierpinskiProd p q).image (continuous_prodWordMap p q ω η)
/-- Every product cell `Papers.arxiv_2206_01920.prodCell p q ω η` is closed. -/
theorem isClosed_prodCell (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    IsClosed (prodCell p q ω η) := (isCompact_prodCell p q ω η).isClosed
/-- Every product cell `Papers.arxiv_2206_01920.prodCell p q ω η` is nonempty. -/
theorem prodCell_nonempty (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3)) :
    (prodCell p q ω η).Nonempty := by
  rw [prodCell_eq_image_prodWordMap]
  exact (sierpinskiProd_nonempty p q).image (prodWordMap p q ω η)

/-- Stage-$N$ vertex set $V_N = \{(L_{\boldsymbol{\omega}}(p_i), K_{\boldsymbol{\eta}}(q_j)) :
\boldsymbol{\omega}, \boldsymbol{\eta} \in \{0, 1, 2\}^N,\, i, j \in \{0, 1, 2\}\}$. -/
noncomputable def stageVertices (p q : Fin 3 → Plane) (N : ℕ) : Set PlaneProd :=
  {u | ∃ (ω η : WordN N) (i j : Fin 3),
    u = mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j))}
lemma stageVertices_def (p q : Fin 3 → Plane) (N : ℕ) :
    stageVertices p q N = {u | ∃ (ω η : WordN N) (i j : Fin 3),
      u = mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j))} := rfl
@[simp, grind =] lemma mem_stageVertices_iff {p q : Fin 3 → Plane} {N : ℕ} {u : PlaneProd} :
    u ∈ stageVertices p q N ↔ ∃ (ω η : WordN N) (i j : Fin 3),
      u = mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j)) := Iff.rfl

/-- Stage-$0$ vertex set equals $U_0 \times W_0 = \{(p_i, q_j) : i, j \in \mathrm{Fin}\,3\}$. -/
theorem stageVertices_zero_eq (p q : Fin 3 → Plane) :
    stageVertices p q 0 = {u | ∃ i j : Fin 3, u = mkPlaneProd (p i) (q j)} := by
  ext u
  simp only [mem_stageVertices_iff, mem_ofPred_eq]
  refine ⟨?_, fun ⟨i, j, h⟩ ↦ ⟨⟨[], rfl⟩, ⟨[], rfl⟩, i, j, by simpa using h⟩⟩
  rintro ⟨ω, η, i, j, rfl⟩
  exact ⟨i, j, by simp [List.length_eq_zero_iff.mp ω.2, List.length_eq_zero_iff.mp η.2]⟩

/-- Every stage-$N$ vertex belongs to `Papers.arxiv_2206_01920.sierpinskiProd p q`. -/
theorem stageVertices_subset_sierpinskiProd (p q : Fin 3 → Plane) (N : ℕ) :
    stageVertices p q N ⊆ sierpinskiProd p q := by
  rintro u hu
  rcases mem_stageVertices_iff.mp hu with ⟨ω, η, i, j, rfl⟩
  exact ⟨wordGasketMap_mem_sierpinskiGasket p ω.1 (vertex_mem_sierpinskiGasket p i),
    wordGasketMap_mem_sierpinskiGasket q η.1 (vertex_mem_sierpinskiGasket q j)⟩

/-- Every stage-$N$ vertex set `Papers.arxiv_2206_01920.stageVertices p q N` is finite. -/
theorem stageVertices_finite (p q : Fin 3 → Plane) (N : ℕ) :
    (stageVertices p q N).Finite := by
  let f : WordN N × WordN N × Fin 3 × Fin 3 → PlaneProd :=
    fun x ↦ mkPlaneProd (wordGasketMap p x.1.1 (p x.2.2.1))
      (wordGasketMap q x.2.1.1 (q x.2.2.2))
  refine (Set.finite_range f).subset fun u hu ↦ ?_
  rcases mem_stageVertices_iff.mp hu with ⟨ω, η, i, j, rfl⟩
  exact ⟨(ω, η, i, j), rfl⟩

/-- Every stage-$N$ vertex set `Papers.arxiv_2206_01920.stageVertices p q N` is closed. -/
theorem isClosed_stageVertices (p q : Fin 3 → Plane) (N : ℕ) :
    IsClosed (stageVertices p q N) := (stageVertices_finite p q N).isClosed

/-- Union $V_* = \bigcup_{N \ge 1} V_N$ of all positive-stage vertices of $SG(p) \times SG(q)$. -/
noncomputable def allStageVertices (p q : Fin 3 → Plane) : Set PlaneProd :=
  ⋃ N ≥ 1, stageVertices p q N
lemma allStageVertices_def (p q : Fin 3 → Plane) :
    allStageVertices p q = ⋃ N ≥ 1, stageVertices p q N := rfl
@[simp, grind =] lemma mem_allStageVertices_iff {p q : Fin 3 → Plane} {u : PlaneProd} :
    u ∈ allStageVertices p q ↔ ∃ N ≥ 1, u ∈ stageVertices p q N := by simp [allStageVertices_def]

/-- All positive-stage vertices belong to `Papers.arxiv_2206_01920.sierpinskiProd p q`. -/
theorem allStageVertices_subset_sierpinskiProd (p q : Fin 3 → Plane) :
    allStageVertices p q ⊆ sierpinskiProd p q :=
  iUnion₂_subset fun N _ ↦ stageVertices_subset_sierpinskiProd p q N

end SierpinskiGasketIFS

end Papers.arxiv_2206_01920
