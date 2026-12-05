module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.FitzpatrickMin

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Projections, Subdifferentials of Fitzpatrick Functions, and Forward Sets

Formalization of:
1. **Projection characterizations (`\eqref{eq:7}`, `\eqref{eq:29}`)**:
   $P_G(y) = \{x \in G \mid Sx \in \partial \psi_G(y)\} =
   \{x \in G \mid y \in \partial \psi_G^*(Sx)\}$ and $P_G^{-1}(x) = \partial \psi_G^*(Sx)$
   for $x \in G$.
2. **Subdifferential structure of $\psi_G$
   (`subdifferential_fitzpatrickS_eq_closure_convexHull_add_normalCone`, Theorem 14)**:
   for $S \in \mathcal{S}^d_m$ and $G \in \mathfrak{M}(S)$,
   $\partial \psi_G(y) = \mathrm{clconv}(S P_G(y)) + N_{\overline{D}}(y)$ on
   $D = \mathrm{dom} \partial \psi_G = \mathrm{dom} P_G$, and
   $\partial \psi_G(y) = \mathrm{conv}(S P_G(y))$ on
   $\mathrm{int} D = \mathrm{int} \mathrm{dom} \psi_G$.
3. **Relative-interior kernels and barycenter localization (Lemmas 6–7, $Q_G(x)$)**:
   $Q_G(x) = B_{P_G^{-1}(x)}(x)$ is closed, convex, and the greatest convex subset of
   $P_G^{-1}(x)$ containing $x$ in its relative interior; any probability measure
   $\mu \in \mathcal{P}_1(\mathbb{R}^d)$ supported in closed convex $C$ satisfies $\mu(x) \in C$
   and $\mathrm{supp}(\mu) \subseteq B_C(\mu(x))$.

## Main declarations

- `Papers.«arxiv-2209.04664».sProj_eq_setOf_mem_subdiff`,
  `Papers.«arxiv-2209.04664».sProjPreimage_eq_subdiff_fenchelConj`
- `Papers.«arxiv-2209.04664».subdifferential_fitzpatrickS_eq_closure_convexHull_add_normalCone`,
  `Papers.«arxiv-2209.04664».subdifferential_fitzpatrickS_eq_convexHull_of_mem_interior`
- `Papers.«arxiv-2209.04664».sForwardSet_eq_intrinsicInteriorSubset`,
  `Papers.«arxiv-2209.04664».mem_sForwardSet_iff_exists_openSegment`,
  `Papers.«arxiv-2209.04664».integral_mem_and_support_subset_intrinsicInteriorSubset`

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664`), Section 2
(equations `\eqref{eq:7}`, Lemmas 6–7) and Appendix A (`Theorem 14`, equations
`\eqref{eq:29}`–`\eqref{eq:32}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Projection and inverse projection characterizations (`\eqref{eq:7}`, `\eqref{eq:29}`) -/

section ProjectionSubdiff

variable {d : ℕ}

private lemma lowerSemicontinuous_add_real_coe {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hg : LowerSemicontinuous g) (hbot : ∀ x, g x ≠ ⊥)
    {φ : E → ℝ} (hφ : Continuous φ) :
    LowerSemicontinuous fun x ↦ g x + (φ x : EReal) := by
  intro x₀ a ha
  dsimp only at ha
  have hlt : a - (φ x₀ : EReal) < g x₀ := by
    induction a with
    | bot =>
      rw [EReal.bot_sub]
      exact Ne.bot_lt (hbot x₀)
    | top =>
      exact absurd ha not_top_lt
    | coe r =>
      rw [← EReal.coe_sub]
      induction hg0 : g x₀ with
      | bot => exact absurd hg0 (hbot x₀)
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [hg0] at ha
        change ((r : ℝ) : EReal) < ((s : ℝ) : EReal) + ((φ x₀ : ℝ) : EReal) at ha
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
  have h1 : ∀ᶠ x in 𝓝 x₀, (s : EReal) < g x := hg x₀ (s : EReal) hs2
  have h2 : ∀ᶠ x in 𝓝 x₀, a < (s : EReal) + (φ x : EReal) := by
    induction a with
    | bot =>
      refine Eventually.of_forall fun x ↦ ?_
      rw [← EReal.coe_add]
      exact EReal.bot_lt_coe _
    | top =>
      rw [EReal.top_sub_coe] at hs1
      exact absurd hs1 not_top_lt
    | coe r =>
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hs1
      have hopen : IsOpen {x : E | r < s + φ x} :=
        isOpen_lt continuous_const (continuous_const.add hφ)
      filter_upwards [hopen.mem_nhds (by linarith : r < s + φ x₀)] with x hx
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hx
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx2.trans_le (add_le_add_left hx1.le _)

/-- Identity `\eqref{eq:7}`: for $x, y \in \mathbb{R}^d$, $S(x, y) - \frac{1}{2} S(x, x) =
\frac{1}{2} S(y, y) - \frac{1}{2} S(x - y, x - y)$. -/
theorem pseudoInner_sub_half_pseudoSq_eq_half_sub {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x =
      (1 / 2 : ℝ) * pseudoSq S y - (1 / 2 : ℝ) * pseudoSq S (x - y) := by
  rw [pseudoInner_sub_half_sq_eq hS x y]

/-- Characterization of $P_G(y)$ as the $S$-closest points of $G$ to $y$ when $\psi_G(y) < \top$. -/
theorem mem_sProj_iff_forall_pseudoSq_le {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G : Set (EuclideanSpace ℝ (Fin d))} {y x : EuclideanSpace ℝ (Fin d)}
    (hy : fitzpatrickS S G y ≠ ⊤) :
    x ∈ sProj S G y ↔ x ∈ G ∧ ∀ z ∈ G, pseudoSq S (y - x) ≤ pseudoSq S (y - z) := by
  rw [mem_sProj_iff, and_congr_right_iff]
  intro hxG
  have hbot : fitzpatrickS S G y ≠ ⊥ := fitzpatrickS_ne_bot ⟨x, hxG⟩ y
  have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
    (EReal.coe_toReal hy hbot).symm
  rw [hreal, EReal.coe_eq_coe_iff]
  constructor
  · intro heq z hzG
    have hle := @le_fitzpatrickS d S G z hzG y
    rw [hreal, EReal.coe_le_coe_iff, heq, pseudoInner_symm hS z y] at hle
    have h1 := pseudoInner_sub_half_pseudoSq_eq_half_sub hS x y
    have h2 := pseudoInner_sub_half_pseudoSq_eq_half_sub hS z y
    have hsx : pseudoSq S (x - y) = pseudoSq S (y - x) := by
      rw [show x - y = -(y - x) by abel, pseudoSq_neg]
    have hsz : pseudoSq S (z - y) = pseudoSq S (y - z) := by
      rw [show z - y = -(y - z) by abel, pseudoSq_neg]
    rw [hsx, pseudoInner_symm hS x y] at h1
    rw [hsz, pseudoInner_symm hS z y] at h2
    linarith
  · intro hmin
    refine le_antisymm ?_ ?_
    · have hle_top : fitzpatrickS S G y ≤
          (((pseudoInner S y x - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) := by
        refine fitzpatrickS_le_iff.mpr fun z hzG ↦ EReal.coe_le_coe_iff.mpr ?_
        have h1 := pseudoInner_sub_half_pseudoSq_eq_half_sub hS x y
        have h2 := pseudoInner_sub_half_pseudoSq_eq_half_sub hS z y
        have hsx : pseudoSq S (x - y) = pseudoSq S (y - x) := by
          rw [show x - y = -(y - x) by abel, pseudoSq_neg]
        have hsz : pseudoSq S (z - y) = pseudoSq S (y - z) := by
          rw [show z - y = -(y - z) by abel, pseudoSq_neg]
        rw [hsx, pseudoInner_symm hS x y] at h1
        rw [hsz, pseudoInner_symm hS z y] at h2
        have := hmin z hzG
        have hzy := pseudoInner_symm hS z y
        linarith
      rw [hreal, EReal.coe_le_coe_iff] at hle_top
      exact hle_top
    · have hle := @le_fitzpatrickS d S G x hxG y
      rw [hreal, EReal.coe_le_coe_iff, pseudoInner_symm hS x y] at hle
      exact hle

/-- **Equation `\eqref{eq:29}`**: For $S \in \mathcal{S}^d_m$ and $G \in \mathfrak{M}(S)$,
$P_G(y) = \{x \in G \mid Sx \in \partial \psi_G(y)\} =
\{x \in G \mid y \in \partial \psi_G^*(Sx)\}$. -/
theorem sProj_eq_setOf_mem_subdiff {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) (y : EuclideanSpace ℝ (Fin d)) :
    sProj S G y = {x ∈ G | S.toEuclideanLin x ∈ subdiff (fitzpatrickS S G) y} ∧
      sProj S G y =
        {x ∈ G | y ∈ subdiff (fenchelConj (fitzpatrickS S G)) (S.toEuclideanLin x)} := by
  obtain ⟨⟨hconv, hlsc, hbot, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  have h1 : sProj S G y = {x ∈ G | S.toEuclideanLin x ∈ subdiff (fitzpatrickS S G) y} := by
    ext x
    simp only [mem_sProj_iff, mem_ofPred_eq, and_congr_right_iff]
    intro hxG
    have hx_conj : fenchelConj (fitzpatrickS S G) (S.toEuclideanLin x) =
        (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) :=
      ((mem_iff_subdifferential_fitzpatrickS hS hG x).out 1 5).mp hxG
    have hiff := TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin d))) (f := fitzpatrickS S G) (x := y) (y := S.toEuclideanLin x)
    simp only [innerₗ_apply_apply] at hiff
    rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm y x, ← fenchelConj_def]
      at hiff
    rw [subdiff_def, hiff, hx_conj]
    constructor
    · intro heq
      rw [heq, ← EReal.coe_add]
      congr 1
      have hxy := pseudoInner_symm hS.isSymm y x
      linarith
    · intro hadd
      have hy_ne_top : fitzpatrickS S G y ≠ ⊤ := by
        intro htop
        rw [htop, EReal.top_add_coe] at hadd
        exact EReal.top_ne_coe _ hadd
      have hy_real : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
        (EReal.coe_toReal hy_ne_top (hbot y)).symm
      rw [hy_real, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hadd
      rw [hy_real, EReal.coe_eq_coe_iff]
      have hxy := pseudoInner_symm hS.isSymm y x
      linarith
  have h2 : sProj S G y =
      {x ∈ G | y ∈ subdiff (fenchelConj (fitzpatrickS S G)) (S.toEuclideanLin x)} := by
    rw [h1]
    ext x
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    have hbiconj : fenchelConj (fenchelConj (fitzpatrickS S G)) = fitzpatrickS S G :=
      TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
    have hsub_y := TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin d))) (f := fitzpatrickS S G) (x := y)
      (y := S.toEuclideanLin x)
    have hsub_x := TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin d))) (f := fenchelConj (fitzpatrickS S G))
      (x := S.toEuclideanLin x) (y := y)
    simp only [innerₗ_apply_apply, real_inner_comm] at hsub_y hsub_x
    rw [← fenchelConj_def] at hsub_y
    rw [← fenchelConj_def, hbiconj] at hsub_x
    rw [subdiff_def, subdiff_def, hsub_y, hsub_x, add_comm]
  exact ⟨h1, h2⟩

/-- Inverse projection identity: for $x \in G$, $P_G^{-1}(x) = \partial \psi_G^*(Sx)$. -/
theorem sProjPreimage_eq_subdiff_fenchelConj {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    sProjPreimage S G x = subdiff (fenchelConj (fitzpatrickS S G)) (S.toEuclideanLin x) := by
  ext y
  rw [mem_sProjPreimage_iff, (sProj_eq_setOf_mem_subdiff hS hG y).2]
  simp [hx]

/-- For $x \in G$, $P_G^{-1}(x)$ is closed and convex. -/
theorem isClosed_and_convex_sProjPreimage {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    IsClosed (sProjPreimage S G x) ∧ Convex ℝ (sProjPreimage S G x) := by
  rw [sProjPreimage_eq_subdiff_fenchelConj hS hG hx, subdiff_def]
  exact ⟨TauCeti.isClosed_subdifferential (innerₗ _)
      (fun _ ↦ continuous_const.inner continuous_id) _ _,
    TauCeti.convex_subdifferential (innerₗ _) _ _⟩

/-- $P_G(y)$ and $S P_G(y)$ are closed for every $y \in \mathbb{R}^d$. -/
theorem isClosed_sProj_and_image {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) (y : EuclideanSpace ℝ (Fin d)) :
    IsClosed (sProj S G y) ∧ IsClosed (S.toEuclideanLin '' sProj S G y) := by
  have h1 : IsClosed (sProj S G y) :=
    (isClosed_sProj_graph hS.isSymm hG.isClosed).preimage (continuous_id.prodMk continuous_const)
  let eS := pseudoLinearEquiv S hS.isUnit_det
  have h2 : S.toEuclideanLin '' sProj S G y = eS.toHomeomorph '' sProj S G y := by
    ext z
    simp [eS, pseudoLinearEquiv_apply]
  refine ⟨h1, ?_⟩
  rw [h2]
  exact eS.toHomeomorph.isClosed_image.mpr h1

end ProjectionSubdiff

/-! ### 2. Gradient cluster inclusion and Theorem 14 (`\label{th:14}`) -/

section Theorem14

variable {d : ℕ}

/-- **Claim `\eqref{eq:32}`**: At any point $y \in \mathrm{int}(\mathrm{dom} \psi_G)$
where $z \mapsto (\psi_G(z)).\text{toReal}$ is differentiable, $S^{-1} \nabla \psi_G(y) \in G$. -/
theorem inv_toEuclideanLin_gradient_mem_of_differentiableAt {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) {y : EuclideanSpace ℝ (Fin d)}
    (hy_int : y ∈ interior {z | fitzpatrickS S G z ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun z ↦ (fitzpatrickS S G z).toReal) y) :
    (pseudoLinearEquiv S hS.isUnit_det).symm
        (gradient (fun z ↦ (fitzpatrickS S G z).toReal) y) ∈ G := by
  obtain ⟨⟨hconv, _, hbot, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  set ψ := fitzpatrickS S G
  have hy : ψ y ≠ ⊤ := interior_subset hy_int
  have hdom_nhds : ∀ᶠ z in 𝓝 y, ψ z ≠ ⊤ := mem_interior_iff_mem_nhds.mp hy_int
  set g := gradient (fun z ↦ (ψ z).toReal) y
  set eS := pseudoLinearEquiv S hS.isUnit_det
  set x₀ := eS.symm g
  have hSx₀ : S.toEuclideanLin x₀ = g := by
    simpa [eS, x₀, pseudoLinearEquiv_apply] using eS.apply_symm_apply g
  have hg_sub : g ∈ subdiff ψ y :=
    TauCeti.gradient_toReal_mem_subdifferential hconv hbot hy hdiff
  have hconj_eq : ψ y + fenchelConj ψ (S.toEuclideanLin x₀) = (pseudoInner S x₀ y : EReal) := by
    have h1 := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin d))) (f := ψ) (x := y) (y := g)).mp hg_sub
    simp only [innerₗ_apply_apply] at h1
    rw [← hSx₀, ← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm y x₀,
      ← fenchelConj_def] at h1
    exact h1
  by_contra hx₀G
  obtain ⟨w₀, hw₀G⟩ := hG.nonempty
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨x₀, w₀, fun h ↦ hx₀G (h ▸ hw₀G)⟩⟩
  obtain ⟨ε, hε, hdisj⟩ := Metric.isOpen_iff.mp hG.isClosed.isOpen_compl x₀ hx₀G
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦
    fenchelConj ψ (S.toEuclideanLin x) + ((-pseudoInner S x y : ℝ) : EReal)
  have hfy_real : ψ y = ((ψ y).toReal : EReal) := (EReal.coe_toReal hy (hbot y)).symm
  have hconj_lower : ∀ x, ((pseudoInner S x y - (ψ y).toReal : ℝ) : EReal) ≤
      fenchelConj ψ (S.toEuclideanLin x) := by
    intro x
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) ψ
      y (S.toEuclideanLin x)
    simp only [innerₗ_apply_apply] at hle
    rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm y x,
      ← fenchelConj_def, hfy_real, ← EReal.coe_sub] at hle
    exact hle
  have hconj_bot : ∀ x, fenchelConj ψ (S.toEuclideanLin x) ≠ ⊥ := fun x hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ hconj_lower x))
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hconj_bot x, EReal.coe_ne_bot _⟩
  have hf_lsc : LowerSemicontinuous f :=
    lowerSemicontinuous_add_real_coe
      ((TauCeti.lowerSemicontinuous_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun _ ↦ continuous_const.inner continuous_id) ψ).comp
        S.toEuclideanLin.continuous_of_finiteDimensional)
      hconj_bot
      ((continuous_pseudoInner S).comp (continuous_id.prodMk continuous_const)).neg
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, f] at hr₁ hr₂ ⊢
    have hc := TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) ψ
    have h1 : (S.toEuclideanLin x₁, r₁ + pseudoInner S x₁ y) ∈
        {p : EuclideanSpace ℝ (Fin d) × ℝ | fenchelConj ψ p.1 ≤ (p.2 : EReal)} := by
      simp only [mem_ofPred_eq, EReal.coe_add]
      have hadd := add_le_add_left hr₁ (pseudoInner S x₁ y : EReal)
      rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
    have h2 : (S.toEuclideanLin x₂, r₂ + pseudoInner S x₂ y) ∈
        {p : EuclideanSpace ℝ (Fin d) × ℝ | fenchelConj ψ p.1 ≤ (p.2 : EReal)} := by
      simp only [mem_ofPred_eq, EReal.coe_add]
      have hadd := add_le_add_left hr₂ (pseudoInner S x₂ y : EReal)
      rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
    have hcomb := hc h1 h2 ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, ← map_smul, ← map_add,
      smul_eq_mul] at hcomb
    have hadd := add_le_add_left hcomb ((-pseudoInner S (a • x₁ + b • x₂) y : ℝ) : EReal)
    rw [← EReal.coe_add] at hadd
    refine hadd.trans_eq (EReal.coe_eq_coe_iff.mpr ?_)
    rw [pseudoInner_add_left, pseudoInner_smul_left, pseudoInner_smul_left]
    ring
  have hfx₀ : f x₀ = ((-(ψ y).toReal : ℝ) : EReal) := by
    have hconj_x₀ : fenchelConj ψ (S.toEuclideanLin x₀) =
        ((pseudoInner S x₀ y - (ψ y).toReal : ℝ) : EReal) := by
      rw [hfy_real] at hconj_eq
      rw [EReal.coe_sub, ← hconj_eq, EReal.add_sub_cancel_left]
    change fenchelConj ψ (S.toEuclideanLin x₀) + ((-pseudoInner S x₀ y : ℝ) : EReal) = _
    rw [hconj_x₀, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  have hfx_ge : ∀ x, f x₀ ≤ f x := by
    intro x
    rw [hfx₀]
    have hadd := add_le_add_left (hconj_lower x) ((-pseudoInner S x y : ℝ) : EReal)
    rw [← EReal.coe_add] at hadd
    exact (EReal.coe_eq_coe_iff.mpr (by ring)).trans_le hadd
  have hstrict : ∀ x, x ≠ x₀ → f x₀ < f x := by
    intro x hxne
    refine lt_of_le_of_ne (hfx_ge x) fun heq ↦ hxne ?_
    rw [hfx₀] at heq
    have hconj_x : fenchelConj ψ (S.toEuclideanLin x) =
        ((pseudoInner S x y - (ψ y).toReal : ℝ) : EReal) := by
      have h1 : fenchelConj ψ (S.toEuclideanLin x) + ((-pseudoInner S x y : ℝ) : EReal) =
          ((-(ψ y).toReal : ℝ) : EReal) := heq.symm
      have h2 : fenchelConj ψ (S.toEuclideanLin x) + ((-pseudoInner S x y : ℝ) : EReal) +
          (pseudoInner S x y : EReal) =
          ((-(ψ y).toReal : ℝ) : EReal) + (pseudoInner S x y : EReal) :=
        congrArg (· + (pseudoInner S x y : EReal)) h1
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
        ← EReal.coe_add] at h2
      rw [h2, EReal.coe_eq_coe_iff]
      ring
    have hsub_x : S.toEuclideanLin x ∈ subdiff ψ y := by
      have hiff := TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
        (innerₗ (EuclideanSpace ℝ (Fin d))) (f := ψ) (x := y) (y := S.toEuclideanLin x)
      simp only [innerₗ_apply_apply] at hiff
      rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm y x,
        ← fenchelConj_def] at hiff
      refine hiff.mpr ?_
      rw [hfy_real, hconj_x, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
    have heq_g : g = S.toEuclideanLin x :=
      TauCeti.gradient_toReal_eq_of_mem_subdifferential hsub_x hdom_nhds hdiff
    rw [← hSx₀] at heq_g
    exact (eS.injective heq_g).symm
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere x₀ (ε / 2)
  have hK_ne : K.Nonempty := NormedSpace.sphere_nonempty.mpr (by linarith)
  obtain ⟨x₁, hx₁K, hmin⟩ := (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn hK_ne
    (isCompact_sphere x₀ (ε / 2))
  have hx₁_ne : x₁ ≠ x₀ := by
    intro heq
    have : dist x₁ x₀ = ε / 2 := hx₁K
    rw [heq, dist_self] at this
    linarith
  have hfx₁_gt : f x₀ < f x₁ := hstrict x₁ hx₁_ne
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := EReal.exists_between_coe_real hfx₁_gt
  have hfar : ∀ x, ε ≤ dist x x₀ → (r₁ : EReal) ≤ f x := by
    intro x hx_dist
    set t : ℝ := (ε / 2) / dist x x₀
    have hdist_pos : 0 < dist x x₀ := lt_of_lt_of_le hε hx_dist
    have ht_pos : 0 < t := div_pos (half_pos hε) hdist_pos
    have ht_lt : t < 1 := by
      rw [div_lt_one hdist_pos]
      linarith
    set z : EuclideanSpace ℝ (Fin d) := (1 - t) • x₀ + t • x
    have hzK : z ∈ K := by
      simp only [K, Metric.mem_sphere, dist_eq_norm, z]
      have hz_sub : (1 - t) • x₀ + t • x - x₀ = t • (x - x₀) := by module
      rw [hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm,
        div_mul_cancel₀ _ hdist_pos.ne']
    rcases eq_or_ne (f x) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    have hfx_real : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hntop (hf_bot x)).symm
    have hcomb := hf_conv
      (show (x₀, -(ψ y).toReal) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ (p.2 : EReal)} from
        le_of_eq hfx₀)
      (show (x, (f x).toReal) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ (p.2 : EReal)} from
        le_of_eq hfx_real)
      (sub_nonneg.mpr ht_lt.le) ht_pos.le (by ring)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hfz_ge : (r₁ : EReal) ≤ f z := hr₁_lt.le.trans (hmin hzK)
    have hle_comb : (r₁ : EReal) ≤
        (((1 - t) * -(ψ y).toReal + t * (f x).toReal : ℝ) : EReal) :=
      hfz_ge.trans hcomb
    rw [EReal.coe_le_coe_iff] at hle_comb
    rw [hfx₀, EReal.coe_lt_coe_iff] at hr₁_gt
    rw [hfx_real, EReal.coe_le_coe_iff]
    nlinarith
  have hcontra : ψ y ≤ ((-r₁ : ℝ) : EReal) := by
    refine fitzpatrickS_le_iff.mpr fun x hxG ↦ ?_
    have hx_not_ball : x ∉ Metric.ball x₀ ε := fun hmem ↦ hdisj hmem hxG
    rw [Metric.mem_ball, not_lt] at hx_not_ball
    have hfx_r₁ : (r₁ : EReal) ≤ f x := hfar x hx_not_ball
    have hx_conj : fenchelConj ψ (S.toEuclideanLin x) =
        (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) :=
      ((mem_iff_subdifferential_fitzpatrickS hS hG x).out 1 5).mp hxG
    have hfx_val : f x = (((1 / 2 : ℝ) * pseudoSq S x + -pseudoInner S x y : ℝ) : EReal) := by
      change fenchelConj ψ (S.toEuclideanLin x) + ((-pseudoInner S x y : ℝ) : EReal) = _
      rw [hx_conj, ← EReal.coe_add]
    rw [hfx_val, EReal.coe_le_coe_iff] at hfx_r₁
    apply EReal.coe_le_coe_iff.mpr
    linarith
  rw [hfy_real, EReal.coe_le_coe_iff] at hcontra
  rw [hfx₀, EReal.coe_lt_coe_iff] at hr₁_gt
  linarith

/-- Gradient cluster inclusion: $\mathrm{gradClusterSet}(\psi_G, y) \subseteq S P_G(y)$. -/
theorem gradClusterSet_fitzpatrickS_subset {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) (y : EuclideanSpace ℝ (Fin d)) :
    ConvexAnalysis.gradClusterSet (fitzpatrickS S G) y ⊆ S.toEuclideanLin '' sProj S G y := by
  intro g hg
  obtain ⟨u, hu_lim, hu_diff, hg_lim⟩ := ConvexAnalysis.mem_gradClusterSet_iff.mp hg
  obtain ⟨⟨hconv, _, hbot, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  set eS := pseudoLinearEquiv S hS.isUnit_det
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    eS.symm (gradient (fun z ↦ (fitzpatrickS S G z).toReal) (u n))
  have hx_mem : ∀ n, (x n, u n) ∈
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ sProj S G p.2} := by
    intro n
    have hxG : x n ∈ G :=
      inv_toEuclideanLin_gradient_mem_of_differentiableAt hS hG (hu_diff n).1 (hu_diff n).2
    have hSx : S.toEuclideanLin (x n) = gradient (fun z ↦ (fitzpatrickS S G z).toReal) (u n) := by
      simpa [x, eS, pseudoLinearEquiv_apply] using eS.apply_symm_apply _
    have hsub : S.toEuclideanLin (x n) ∈ subdiff (fitzpatrickS S G) (u n) := by
      rw [hSx]
      exact TauCeti.gradient_toReal_mem_subdifferential hconv hbot
        (interior_subset (hu_diff n).1) (hu_diff n).2
    rw [mem_ofPred_eq, (sProj_eq_setOf_mem_subdiff hS hG (u n)).1]
    exact ⟨hxG, hsub⟩
  have hx_lim : Tendsto x atTop (𝓝 (eS.symm g)) :=
    eS.symm.continuous.continuousAt.tendsto.comp hg_lim
  have hcl := isClosed_sProj_graph hS.isSymm hG.isClosed
  have hpair : (eS.symm g, y) ∈
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ sProj S G p.2} :=
    hcl.mem_of_tendsto (hx_lim.prodMk_nhds hu_lim) (Eventually.of_forall hx_mem)
  refine ⟨eS.symm g, hpair, ?_⟩
  simpa [eS, pseudoLinearEquiv_apply] using eS.apply_symm_apply g

/-- For $S \in \mathcal{S}^d_m$ and $G \in \mathfrak{M}(S)$,
$\overline{\mathrm{dom} \partial \psi_G} = \overline{\mathrm{dom} \psi_G}$. -/
theorem closure_dom_subdiff_eq_closure_dom_fitzpatrickS {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) :
    closure {y | (subdiff (fitzpatrickS S G) y).Nonempty} =
      closure {y | fitzpatrickS S G y ≠ ⊤} := by
  obtain ⟨⟨hconv, _, hbot, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  set ψ := fitzpatrickS S G
  set D₀ : Set (EuclideanSpace ℝ (Fin d)) := {y | ψ y ≠ ⊤}
  have hD₀_conv : Convex ℝ D₀ := TauCeti.convex_setOf_ne_top hconv
  have hD₀_ne : D₀.Nonempty := by
    obtain ⟨x₀, hx₀G⟩ := hG.nonempty
    refine ⟨x₀, ?_⟩
    have hval := ((mem_iff_subdifferential_fitzpatrickS hS hG x₀).out 1 4).mp hx₀G
    change ψ x₀ ≠ ⊤
    rw [show ψ = fitzpatrickS S G from rfl, hval]
    exact EReal.coe_ne_top _
  have hsub_D₀ : {y | (subdiff ψ y).Nonempty} ⊆ D₀ := by
    rintro y ⟨w, hw⟩
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hw
  have hint_sub : intrinsicInterior ℝ D₀ ⊆ {y | (subdiff ψ y).Nonempty} := by
    intro y hy_ri
    have hyD₀ : y ∈ D₀ := intrinsicInterior_subset hy_ri
    let F : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := vectorSpan ℝ D₀
    let emb : F → EuclideanSpace ℝ (Fin d) := fun v ↦ y + (v : EuclideanSpace ℝ (Fin d))
    have hemb_cont : Continuous emb := continuous_const.add continuous_subtype_val
    have hemb_aff : ∀ v : F, emb v ∈ affineSpan ℝ D₀ := by
      intro v
      have hmem : emb v - y ∈ (affineSpan ℝ D₀).direction := by
        rw [direction_affineSpan]
        simp [emb]
      have h := AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ D₀ hyD₀)
      simpa [vadd_eq_add, add_comm] using h
    let U : Set F := emb ⁻¹' (intrinsicInterior ℝ D₀)
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro v₀ hv₀_ri
      have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hv₀_ri).2
      obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hev
      have hpre_open : IsOpen (emb ⁻¹' Metric.ball (emb v₀) r) :=
        Metric.isOpen_ball.preimage hemb_cont
      refine Filter.mem_of_superset
        (hpre_open.mem_nhds (by simp [Metric.mem_ball, hr])) fun v hvB ↦ ?_
      have hv_ev : ∀ᶠ z in 𝓝 (emb v), z ∈ affineSpan ℝ D₀ → z ∈ D₀ :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hvB) fun z hzB ↦ hball_sub hzB
      exact TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hemb_aff v, hv_ev⟩
    have h0U : (0 : F) ∈ U := by simpa [U, emb] using hy_ri
    have hU_sub : ∀ v ∈ U, emb v ∈ D₀ := fun v hv ↦ intrinsicInterior_subset hv
    have hU_conv : Convex ℝ U := by
      intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      have heq : emb (a • v₁ + b • v₂) = a • emb v₁ + b • emb v₂ := by
        simp only [emb, Submodule.coe_add, Submodule.coe_smul_of_tower]
        calc y + (a • (v₁ : EuclideanSpace ℝ (Fin d)) + b • (v₂ : EuclideanSpace ℝ (Fin d)))
            = (a + b) • y + (a • (v₁ : EuclideanSpace ℝ (Fin d)) +
                b • (v₂ : EuclideanSpace ℝ (Fin d))) := by rw [hab, one_smul]
          _ = a • (y + (v₁ : EuclideanSpace ℝ (Fin d))) +
                b • (y + (v₂ : EuclideanSpace ℝ (Fin d))) := by module
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        subst hab
        simpa using hv₂
      · have hev1 := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hv₁).2
        obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hev1
        refine TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hemb_aff _, ?_⟩
        let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun z ↦ a⁻¹ • (z - b • emb v₂)
        have hT_cont : Continuous T :=
          ((continuous_id.sub continuous_const).const_smul a⁻¹)
        have hT_apply : T (emb (a • v₁ + b • v₂)) = emb v₁ := by
          dsimp [T]
          rw [heq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
        have hopen_T : IsOpen (T ⁻¹' Metric.ball (emb v₁) r) :=
          Metric.isOpen_ball.preimage hT_cont
        refine Filter.mem_of_superset
          (hopen_T.mem_nhds (by simp [hT_apply, Metric.mem_ball, hr])) fun z hzT hz_aff ↦ ?_
        have hTz_aff : T z ∈ affineSpan ℝ D₀ := by
          have hz_sub : T z - y = a⁻¹ • ((z - y) - b • (emb v₂ - y)) := by
            dsimp [T]
            have ha0 : a ≠ 0 := ha_pos.ne'
            have hmain : a • (a⁻¹ • (z - b • emb v₂) - y) = (z - y) - b • (emb v₂ - y) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ ha0, one_smul]
              calc z - b • emb v₂ - a • y
                  = z - (a + b) • y - b • (emb v₂ - y) := by module
                _ = (z - y) - b • (emb v₂ - y) := by rw [hab, one_smul]
            rw [← hmain, smul_smul, inv_mul_cancel₀ ha0, one_smul]
          have hzF : z - y ∈ F := by
            dsimp [F]
            rw [← direction_affineSpan]
            exact AffineSubspace.vsub_mem_direction hz_aff (subset_affineSpan ℝ D₀ hyD₀)
          have hv2F : emb v₂ - y ∈ F := by
            dsimp [F]
            rw [← direction_affineSpan]
            exact AffineSubspace.vsub_mem_direction (hemb_aff v₂) (subset_affineSpan ℝ D₀ hyD₀)
          have hmemF : T z - y ∈ (affineSpan ℝ D₀).direction := by
            rw [direction_affineSpan, hz_sub]
            exact F.smul_mem _ (F.sub_mem hzF (F.smul_mem _ hv2F))
          have h := AffineSubspace.vadd_mem_of_mem_direction hmemF (subset_affineSpan ℝ D₀ hyD₀)
          simpa [vadd_eq_add, add_comm] using h
        have hTz_D₀ : T z ∈ D₀ := hball_sub hzT hTz_aff
        have hz_eq : z = a • T z + b • emb v₂ := by
          dsimp [T]
          rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, sub_add_cancel]
        rw [hz_eq]
        exact hD₀_conv hTz_D₀ (hU_sub v₂ hv₂) ha_pos.le hb hab
    let g : F → ℝ := fun v ↦ (ψ (emb v)).toReal
    have hg_conv : ConvexOn ℝ U g := by
      refine ⟨hU_conv, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
      have heq : emb (a • v₁ + b • v₂) = a • emb v₁ + b • emb v₂ := by
        simp only [emb, Submodule.coe_add, Submodule.coe_smul_of_tower]
        calc y + (a • (v₁ : EuclideanSpace ℝ (Fin d)) + b • (v₂ : EuclideanSpace ℝ (Fin d)))
            = (a + b) • y + (a • (v₁ : EuclideanSpace ℝ (Fin d)) +
                b • (v₂ : EuclideanSpace ℝ (Fin d))) := by rw [hab, one_smul]
          _ = a • (y + (v₁ : EuclideanSpace ℝ (Fin d))) +
                b • (y + (v₂ : EuclideanSpace ℝ (Fin d))) := by module
      have h1 : ψ (emb v₁) = ((g v₁ : ℝ) : EReal) :=
        (EReal.coe_toReal (hU_sub v₁ hv₁) (hbot _)).symm
      have h2 : ψ (emb v₂) = ((g v₂ : ℝ) : EReal) :=
        (EReal.coe_toReal (hU_sub v₂ hv₂) (hbot _)).symm
      have hcomb := hconv (show (emb v₁, g v₁) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ |
          ψ p.1 ≤ (p.2 : EReal)} from le_of_eq h1)
        (show (emb v₂, g v₂) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ |
          ψ p.1 ≤ (p.2 : EReal)} from le_of_eq h2) ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← heq] at hcomb
      have h3 : ψ (emb (a • v₁ + b • v₂)) = ((g (a • v₁ + b • v₂) : ℝ) : EReal) :=
        (EReal.coe_toReal (hU_sub _ (hU_conv hv₁ hv₂ ha hb hab)) (hbot _)).symm
      rw [h3, EReal.coe_le_coe_iff] at hcomb
      exact hcomb
    have hg_cont : ContinuousOn g U := hg_conv.continuousOn hU_open
    let Eopen : Set (F × ℝ) := {p | p.1 ∈ U ∧ g p.1 < p.2}
    have hEopen_open : IsOpen Eopen := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨v₀, r₀⟩ ⟨hv₀U, hr₀⟩
      have hcont_at : ContinuousAt g v₀ := hg_cont.continuousAt (hU_open.mem_nhds hv₀U)
      have hlt_nhds : ∀ᶠ p : F × ℝ in 𝓝 (v₀, r₀), (g ∘ Prod.fst) p < Prod.snd p :=
        (hcont_at.comp continuous_fst.continuousAt).eventually_lt
          continuous_snd.continuousAt hr₀
      have hU_nhds : ∀ᶠ p : F × ℝ in 𝓝 (v₀, r₀), p.1 ∈ U :=
        continuous_fst.continuousAt.eventually (hU_open.mem_nhds hv₀U)
      exact hU_nhds.and hlt_nhds
    have hEopen_conv : Convex ℝ Eopen := by
      rintro ⟨v₁, r₁⟩ ⟨hv₁, hr₁⟩ ⟨v₂, r₂⟩ ⟨hv₂, hr₂⟩ a b ha hb hab
      refine ⟨hU_conv hv₁ hv₂ ha hb hab, ?_⟩
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      have hg_le := hg_conv.2 hv₁ hv₂ ha hb hab
      simp only [smul_eq_mul] at hg_le
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        subst hab
        simpa using hr₂
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rw [add_zero] at hab
          subst hab
          simpa using hr₁
        · nlinarith
    have h0_not : ((0 : F), g 0) ∉ Eopen := fun h ↦ lt_irrefl _ h.2
    obtain ⟨Λ, hΛ⟩ :=
      geometric_hahn_banach_point_open hEopen_conv hEopen_open h0_not
    set c : ℝ := Λ (0, g 0)
    have hΛ_snd_pos : 0 < Λ (0, 1) := by
      by_contra hle
      push Not at hle
      have hlt1 := hΛ ((0 : F), g 0 + 1) ⟨h0U, by linarith⟩
      have hsplit : Λ (0, g 0 + 1) = Λ (0, g 0) + Λ (0, 1) := by
        rw [← map_add]; congr 1; ext <;> simp
      linarith
    let α : ℝ := Λ (0, 1)
    let ℓ : F →L[ℝ] ℝ := -(α⁻¹ • (Λ.comp (ContinuousLinearMap.inl ℝ F ℝ)))
    let zF : F := (InnerProductSpace.toDual ℝ F).symm ℓ
    let w : EuclideanSpace ℝ (Fin d) := (zF : EuclideanSpace ℝ (Fin d))
    refine ⟨w, ?_⟩
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin d))) hbot hyD₀).mpr fun x' hx'D₀ ↦ ?_
    simp only [innerₗ_apply_apply]
    have hv_mem : x' - y ∈ F := vsub_mem_vectorSpan ℝ hx'D₀ hyD₀
    set v : F := ⟨x' - y, hv_mem⟩
    have hinner_eq : ⟪x' - y, w⟫_ℝ = ℓ v := by
      have h1 : ⟪x' - y, w⟫_ℝ = ⟪v, zF⟫_ℝ := rfl
      rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hlocal : ∀ u ∈ U, g 0 + ℓ u ≤ g u := by
      intro u huU
      have hε_gt : ∀ δ : ℝ, 0 < δ → c < Λ (u, g u + δ) := fun δ hδ ↦
        hΛ (u, g u + δ) ⟨huU, by linarith⟩
      have hlim : c ≤ Λ (u, g u) := by
        by_contra hlt
        push Not at hlt
        set δ : ℝ := (c - Λ (u, g u)) / (2 * α)
        have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (mul_pos two_pos hΛ_snd_pos)
        have h1 := hε_gt δ hδ
        have hsplit : Λ (u, g u + δ) = Λ (u, g u) + δ * α := by
          have : ((u, g u + δ) : F × ℝ) = (u, g u) + δ • ((0 : F), (1 : ℝ)) := by
            ext <;> simp
          rw [this, map_add, map_smul, smul_eq_mul]
        have hδα : δ * α = (c - Λ (u, g u)) / 2 := by
          dsimp [δ, α]
          field_simp [hΛ_snd_pos.ne']
        linarith
      have hsplit_u : Λ (u, g u) = Λ (u, 0) + g u * α := by
        have : ((u, g u) : F × ℝ) = (u, 0) + g u • ((0 : F), (1 : ℝ)) := by
          ext <;> simp
        rw [this, map_add, map_smul, smul_eq_mul]
      have hsplit_0 : c = g 0 * α := by
        dsimp [c]
        have : ((0 : F), g 0) = g 0 • ((0 : F), (1 : ℝ)) := by ext <;> simp
        rw [this, map_smul, smul_eq_mul]
      have hℓu : ℓ u = -(α⁻¹ * Λ (u, 0)) := by simp [ℓ]
      rw [hℓu]
      have hmul := mul_le_mul_of_nonneg_left (show g 0 * α ≤ Λ (u, 0) + g u * α by linarith)
        (inv_nonneg.mpr hΛ_snd_pos.le)
      have hcancel : ∀ r : ℝ, α⁻¹ * (r * α) = r := fun r ↦ by
        dsimp [α]; field_simp [hΛ_snd_pos.ne']
      linarith [hcancel (g 0), hcancel (g u)]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds h0U)
    set t : ℝ := min (1 / 2) (r / (2 * (‖v‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htv_U : t • v ∈ U := by
      refine hball ?_
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hle : t ≤ r / (2 * (‖v‖ + 1)) := min_le_right _ _
      calc t * ‖v‖ ≤ (r / (2 * (‖v‖ + 1))) * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
        _ < r := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg v]
    have hloc_tv := hlocal (t • v) htv_U
    rw [map_smul, smul_eq_mul] at hloc_tv
    have hemb_tv : emb (t • v) = (1 - t) • y + t • x' := by
      simp only [emb, Submodule.coe_smul_of_tower, v]
      module
    have hψ_y : ψ y = ((g 0 : ℝ) : EReal) := by
      simpa [g, emb] using (EReal.coe_toReal hyD₀ (hbot y)).symm
    have hψ_x' : ψ x' = (((ψ x').toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hx'D₀ (hbot x')).symm
    have hcomb := hconv
      (show (y, g 0) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | ψ p.1 ≤ (p.2 : EReal)} from
        le_of_eq hψ_y)
      (show (x', (ψ x').toReal) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | ψ p.1 ≤ (p.2 : EReal)} from
        le_of_eq hψ_x')
      (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (by ring)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← hemb_tv] at hcomb
    have hψ_tv : ψ (emb (t • v)) = ((g (t • v) : ℝ) : EReal) :=
      (EReal.coe_toReal (hU_sub (t • v) htv_U) (hbot _)).symm
    rw [hψ_tv, EReal.coe_le_coe_iff] at hcomb
    have hg0 : g 0 = (ψ y).toReal := by simp [g, emb]
    rw [hinner_eq]
    nlinarith
  refine Subset.antisymm (closure_mono hsub_D₀) ?_
  refine closure_minimal (fun w hwD₀ ↦ ?_) isClosed_closure
  obtain ⟨z₀, hz₀_ri⟩ := hD₀_ne.intrinsicInterior hD₀_conv
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  by_cases hwz₀ : dist w z₀ = 0
  · rw [dist_eq_zero] at hwz₀
    subst hwz₀
    exact ⟨w, hint_sub hz₀_ri, by simpa using hε⟩
  have hdist_pos : 0 < dist w z₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hwz₀)
  set t : ℝ := min (1 / 2) (ε / (2 * dist w z₀))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hdist_pos))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set w' : EuclideanSpace ℝ (Fin d) := (1 - t) • w + t • z₀
  have hw'_ri : w' ∈ intrinsicInterior ℝ D₀ := by
    have hseg := Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hD₀_conv hz₀_ri (subset_intrinsicClosure hwD₀)
    have hmem_seg : w' ∈ openSegment ℝ z₀ w := ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt, by ring,
      by dsimp [w']; abel⟩
    exact hseg hmem_seg
  refine ⟨w', hint_sub hw'_ri, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsub : w' - w = t • (z₀ - w) := by dsimp [w']; module
  rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, dist_comm]
  have hle : t ≤ ε / (2 * dist w z₀) := min_le_right _ _
  calc t * dist w z₀ ≤ (ε / (2 * dist w z₀)) * dist w z₀ :=
        mul_le_mul_of_nonneg_right hle hdist_pos.le
    _ = ε / 2 := by field_simp [hdist_pos.ne']
    _ < ε := half_lt_self hε

/-- **Theorem 14 (`\label{th:14}`, nonempty-interior case)**: When
$\mathrm{int}(\mathrm{dom} \psi_G) \neq \emptyset$,
$\partial \psi_G(y) = \mathrm{clconv}(S P_G(y)) + N_{\overline{D}}(y)$ on $D$, and
$\partial \psi_G(y) = \mathrm{conv}(S P_G(y))$ on
$\mathrm{int} D = \mathrm{int}(\mathrm{dom} \psi_G)$. -/
theorem subdifferential_fitzpatrickS_of_nonempty_interior {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G)
    (hne : (interior {y | fitzpatrickS S G y ≠ ⊤}).Nonempty) :
    (∀ y, (subdiff (fitzpatrickS S G) y).Nonempty →
      subdiff (fitzpatrickS S G) y =
        closure (convexHull ℝ (S.toEuclideanLin '' sProj S G y)) +
          Optimization.normalCone
            (closure {z | (subdiff (fitzpatrickS S G) z).Nonempty}) y) ∧
    (∀ y ∈ interior {z | fitzpatrickS S G z ≠ ⊤},
      subdiff (fitzpatrickS S G) y = convexHull ℝ (S.toEuclideanLin '' sProj S G y)) := by
  obtain ⟨⟨hconv, hlsc, hbot, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  set ψ := fitzpatrickS S G
  have hcl_eq := closure_dom_subdiff_eq_closure_dom_fitzpatrickS hS hG
  refine ⟨fun y hy_sub ↦ ?_, fun y hy_int ↦ ?_⟩
  · have hrock := ConvexAnalysis.subdifferential_eq_closure_convexHull_gradClusterSet_add_normalCone
      hconv hlsc hbot hne hy_sub
    rw [← subdiff_def] at hrock
    refine Subset.antisymm ?_ ?_
    · rw [hrock, hcl_eq]
      exact add_subset_add_right
        (closure_mono (convexHull_mono (gradClusterSet_fitzpatrickS_subset hS hG y)))
    · rintro _ ⟨u, huK, v, hvN, rfl⟩
      have hSP_sub : S.toEuclideanLin '' sProj S G y ⊆ subdiff ψ y := by
        rintro _ ⟨x, hxP, rfl⟩
        rw [(sProj_eq_setOf_mem_subdiff hS hG y).1] at hxP
        exact hxP.2
      have hsub_cl : IsClosed (subdiff ψ y) :=
        TauCeti.isClosed_subdifferential (innerₗ _)
          (fun _ ↦ continuous_const.inner continuous_id) _ _
      have hK_sub : closure (convexHull ℝ (S.toEuclideanLin '' sProj S G y)) ⊆ subdiff ψ y :=
        closure_minimal (convexHull_min hSP_sub (TauCeti.convex_subdifferential (innerₗ _) _ _))
          hsub_cl
      have hu_sub := hK_sub huK
      have hy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hu_sub
      refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
        (innerₗ (EuclideanSpace ℝ (Fin d))) hbot hy_top).mpr fun x' hx' ↦ ?_
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hu_sub hx'
      rw [hcl_eq] at hvN
      have h2 := (Optimization.mem_normalCone_iff.mp hvN).2 x' (subset_closure hx')
      simp only [innerₗ_apply_apply] at h1 ⊢
      rw [inner_add_right, real_inner_comm v (x' - y)]
      linarith
  · have hrock := ConvexAnalysis.subdifferential_eq_convexHull_gradClusterSet_of_mem_interior
      hconv hbot hy_int
    rw [← subdiff_def] at hrock
    refine Subset.antisymm ?_ ?_
    · rw [hrock]
      exact convexHull_mono (gradClusterSet_fitzpatrickS_subset hS hG y)
    · have hSP_sub : S.toEuclideanLin '' sProj S G y ⊆ subdiff ψ y := by
        rintro _ ⟨x, hxP, rfl⟩
        rw [(sProj_eq_setOf_mem_subdiff hS hG y).1] at hxP
        exact hxP.2
      exact convexHull_min hSP_sub (TauCeti.convex_subdifferential (innerₗ _) _ _)

end Theorem14

/-! ### 3. Relative-interior kernels and barycenter localization (Lemmas 6–7, $Q_G(x)$) -/

section ForwardSetAndBarycenter

variable {d : ℕ}

/-- Identification of $Q_G(x)$ with the relative-interior kernel $B_{P_G^{-1}(x)}(x)$
(`ConvexAnalysis.intrinsicInteriorSubset`). -/
theorem sForwardSet_eq_intrinsicInteriorSubset {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsSMonotone S G)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    sForwardSet S G x = ConvexAnalysis.intrinsicInteriorSubset (sProjPreimage S G x) x := by
  have hx_mem : x ∈ sProjPreimage S G x := by
    rw [mem_sProjPreimage_iff, mem_sProj_iff]
    refine ⟨hx, le_antisymm ?_ ?_⟩
    · refine fitzpatrickS_le_iff.mpr fun z hzG ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [pseudoInner_sub_half_sq_eq hS z x]
      have hnonneg : 0 ≤ pseudoSq S (z - x) := hG z hzG x hx
      have hxx : pseudoInner S x x = pseudoSq S x := pseudoSq_def S x
      linarith
    · have h1 : pseudoInner S x x - (1 / 2 : ℝ) * pseudoSq S x = (1 / 2 : ℝ) * pseudoSq S x := by
        rw [pseudoSq_def]; ring
      rw [h1]
      exact half_pseudoSq_le_fitzpatrickS_of_mem hx
  have hconv : Convex ℝ (sProjPreimage S G x) := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rw [mem_sProjPreimage_iff, mem_sProj_iff] at hy₁ hy₂ ⊢
    refine ⟨hx, le_antisymm ?_ ?_⟩
    · refine fitzpatrickS_le_iff.mpr fun z hzG ↦ EReal.coe_le_coe_iff.mpr ?_
      have h1 := EReal.coe_le_coe_iff.mp (hy₁.2 ▸ le_fitzpatrickS hzG y₁)
      have h2 := EReal.coe_le_coe_iff.mp (hy₂.2 ▸ le_fitzpatrickS hzG y₂)
      rw [pseudoInner_add_right, pseudoInner_smul_right, pseudoInner_smul_right,
        pseudoInner_add_left, pseudoInner_smul_left, pseudoInner_smul_left]
      have hsqz : (1 / 2 : ℝ) * pseudoSq S z = (a + b) * ((1 / 2 : ℝ) * pseudoSq S z) := by
        rw [hab, one_mul]
      have hsqx : (1 / 2 : ℝ) * pseudoSq S x = (a + b) * ((1 / 2 : ℝ) * pseudoSq S x) := by
        rw [hab, one_mul]
      nlinarith
    · rw [pseudoInner_symm hS (a • y₁ + b • y₂) x]
      exact le_fitzpatrickS hx (a • y₁ + b • y₂)
  ext y
  simp only [sForwardSet_def, mem_iUnion, sForwardSetEps_def, mem_ofPred_eq,
    ConvexAnalysis.mem_intrinsicInteriorSubset_iff]
  constructor
  · rintro ⟨n, hyP, hy_eps⟩
    exact ⟨hyP, 1 / ((n : ℝ) + 1), by positivity, hy_eps⟩
  · rintro ⟨hyP, ε, hε, hy_eps⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, hyP, ?_⟩
    set t : ℝ := (1 / ((n : ℝ) + 1)) / ε
    have ht_pos : 0 < t := div_pos (by positivity) hε
    have ht_le : t ≤ 1 := (div_le_one hε).mpr hn.le
    have hcombo : (1 - t) • x + t • (x + ε • (x - y)) =
        x + (1 / ((n : ℝ) + 1)) • (x - y) := by
      dsimp [t]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hε.ne', sub_smul, one_smul]
      abel
    rw [← hcombo]
    exact hconv hx_mem hy_eps (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel _ _)

/-- Segment characterization of $Q_G(x)$: for $x \in G$, $y \in Q_G(x)$ if and only if there
exist $z \in \mathbb{R}^d$ and $t \in (0, 1)$ such that $x = ty + (1 - t)z$ and
$x \in P_G(y) \cap P_G(z)$. -/
theorem mem_sForwardSet_iff_exists_openSegment {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsSMonotone S G)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    y ∈ sForwardSet S G x ↔
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ t ∈ Ioo (0 : ℝ) 1,
        x = t • y + (1 - t) • z ∧ x ∈ sProj S G y ∧ x ∈ sProj S G z := by
  rw [sForwardSet_eq_intrinsicInteriorSubset hS hG hx,
    ConvexAnalysis.mem_intrinsicInteriorSubset_iff,
    mem_sProjPreimage_iff]
  constructor
  · rintro ⟨hyP, ε, hε, hzP⟩
    rw [mem_sProjPreimage_iff] at hzP
    refine ⟨x + ε • (x - y), ε / (1 + ε), ⟨by positivity, ?_⟩, ?_, hyP, hzP⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · have h1 : (1 + ε) ≠ 0 := by linarith
      have hcoef : 1 - ε / (1 + ε) = 1 / (1 + ε) := by
        field_simp [h1]
        ring
      have hmul : (1 / (1 + ε)) * ε = ε / (1 + ε) := by ring
      have hsum : ε / (1 + ε) + 1 / (1 + ε) = 1 := by
        field_simp [h1]
        ring
      rw [hcoef]
      symm
      calc (ε / (1 + ε)) • y + (1 / (1 + ε)) • (x + ε • (x - y))
          = (ε / (1 + ε)) • y + ((1 / (1 + ε)) • x +
              ((1 / (1 + ε)) * ε) • (x - y)) := by rw [smul_add, smul_smul]
        _ = (ε / (1 + ε) + 1 / (1 + ε)) • x := by rw [hmul]; module
        _ = x := by rw [hsum, one_smul]
  · rintro ⟨z, t, ⟨ht0, ht1⟩, hxeq, hyP, hzP⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨hyP, t / (1 - t), div_pos ht0 h1t, ?_⟩
    rw [mem_sProjPreimage_iff]
    have hzeq : x + (t / (1 - t)) • (x - y) = z := by
      have h1 : x - y = (1 - t) • (z - y) := by
        rw [hxeq]
        module
      rw [h1, smul_smul, div_mul_cancel₀ _ h1t.ne', hxeq]
      module
    rwa [hzeq]

/-- **Lemma 6 (`\label{lem:6}`)**: For $S \in \mathcal{S}^d_m$, $G \in \mathfrak{M}(S)$, and
$x \in G$, $Q_G(x)$ is closed, convex, contains $x$ in its relative interior, and is the
greatest convex subset of $P_G^{-1}(x)$ whose relative interior contains $x$. -/
theorem sForwardSet_isGreatest_convex_intrinsicInterior {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    IsClosed (sForwardSet S G x) ∧
      Convex ℝ (sForwardSet S G x) ∧
      x ∈ intrinsicInterior ℝ (sForwardSet S G x) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)),
        Convex ℝ A → A ⊆ sProjPreimage S G x → x ∈ intrinsicInterior ℝ A →
          A ⊆ sForwardSet S G x := by
  rw [sForwardSet_eq_intrinsicInteriorSubset hS.isSymm hG.isSMonotone hx]
  obtain ⟨hP_cl, hP_conv⟩ := isClosed_and_convex_sProjPreimage hS hG hx
  have hxP : x ∈ sProjPreimage S G x := by
    rw [mem_sProjPreimage_iff, mem_sProj_iff]
    refine ⟨hx, ?_⟩
    have hval := ((mem_iff_subdifferential_fitzpatrickS hS hG x).out 1 4).mp hx
    rw [hval, EReal.coe_eq_coe_iff, pseudoSq_def]
    ring
  exact ⟨ConvexAnalysis.isClosed_intrinsicInteriorSubset hP_conv hP_cl x,
    ConvexAnalysis.convex_intrinsicInteriorSubset hP_conv x,
    ConvexAnalysis.mem_intrinsicInterior_intrinsicInteriorSubset hP_conv hxP,
    fun A hA hAP hxA ↦
      ConvexAnalysis.subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior hA hAP hxA⟩

/-- **Lemma 7 (`\label{lem:7}`)**: If $C \subseteq \mathbb{R}^d$ is closed and convex and
$\mu \in \mathcal{P}_1(\mathbb{R}^d)$ satisfies $\mathrm{supp}(\mu) \subseteq C$, then
$v = \int x\, d\mu \in C$ and $\mathrm{supp}(\mu) \subseteq B_C(v)$. -/
theorem integral_mem_and_support_subset_intrinsicInteriorSubset
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_conv : Convex ℝ C) (hC_cl : IsClosed C)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ProbabilityTheory.HasFiniteFirstMoment μ) (hsupp : μ.support ⊆ C) :
    (∫ x, x ∂μ) ∈ C ∧
      μ.support ⊆ ConvexAnalysis.intrinsicInteriorSubset C (∫ x, x ∂μ) :=
  ⟨ConvexAnalysis.integral_mem_of_support_subset_isClosed_convex hC_conv hC_cl hμ hsupp,
   ConvexAnalysis.support_subset_intrinsicInteriorSubset_integral hC_conv hC_cl hμ hsupp⟩

end ForwardSetAndBarycenter

end Papers.arxiv_2209_04664
