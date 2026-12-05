module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04126.ExistenceAndScaling
public import Papers.arxiv_2208_04126.BoxDimEquivalence

/-!
# Affine Normalization and Functional Recursion for Generalized Affine FIFs

Establishes Lemma  reducing a generalized affine FIF $f$ on $[x_0, x_N]$ to a
normalized generalized affine FIF $f^*(t) = f(g(t)) - b(g(t))$ on $[0, 1]$ with
$y^*_0 = y^*_N = 0$, proves bi-Lipschitz invariance of upper and lower box dimension between
$\Gamma f^*$ and $\Gamma f$, verifies preservation of `(A4)`–`(A6)` and vertical contractivity,
and proves the normalized functional equation .

## Main declarations

- `Papers.arxiv_2208_04126.normNodes`, `Papers.arxiv_2208_04126.normScale`,
  `Papers.arxiv_2208_04126.normValues`, `Papers.arxiv_2208_04126.normFunc`,
  `Papers.arxiv_2208_04126.isGeneralizedAffineFIF_normFunc`,
  `Papers.arxiv_2208_04126.normNodes_eq_uniformGrid`,
  `Papers.arxiv_2208_04126.isLipschitzOnIcc_normScale`,
  `Papers.arxiv_2208_04126.isPositiveOnIcc_normScale`,
  `Papers.arxiv_2208_04126.isVerticallyContractiveOnIcc_normScale`,
  `Papers.arxiv_2208_04126.coordLowerBoxDim_graphOn_normFunc`,
  `Papers.arxiv_2208_04126.coordUpperBoxDim_graphOn_normFunc`,
  `Papers.arxiv_2208_04126.isGeneralizedAffineFIF_eq_on_Icc_of_normalized`.

## Source correspondence

- `FIF-JR.tex` (Section 2.2, lines 309–378):
  Lemma , lines 361–368, and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Normalization and Functional Recursion -/

section NormalizationAndRecursion

variable {N : ℕ}

/-- Normalized grid nodes $t_k = (x_k - x_0) / (x_N - x_0) \in [0, 1]$ ($0 \le k \le N$). -/
@[expose] noncomputable def normNodes (x : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  (x k - x 0) / (x (Fin.last N) - x 0)

/-- Definitional unfolding of `normNodes`. -/
theorem normNodes_def (x : Fin (N + 1) → ℝ) :
    normNodes x = fun k : Fin (N + 1) ↦ (x k - x 0) / (x (Fin.last N) - x 0) :=
  rfl

/-- Pointwise evaluation of `normNodes`. -/
@[simp, grind =]
theorem normNodes_apply (x : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    normNodes x k = (x k - x 0) / (x (Fin.last N) - x 0) :=
  rfl

/-- Normalized vertical scaling function $S^*(t) = S(x_0 + t (x_N - x_0))$ on $[0, 1]$. -/
@[expose] noncomputable def normScale (x : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  S (x 0 + t * (x (Fin.last N) - x 0))

/-- Definitional unfolding of `normScale`. -/
theorem normScale_def (x : Fin (N + 1) → ℝ) (S : ℝ → ℝ) :
    normScale x S = fun t : ℝ ↦ S (x 0 + t * (x (Fin.last N) - x 0)) :=
  rfl

/-- Pointwise evaluation of `normScale`. -/
@[simp, grind =]
theorem normScale_apply (x : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (t : ℝ) :
    normScale x S t = S (x 0 + t * (x (Fin.last N) - x 0)) :=
  rfl

/-- Normalized interpolation values $y^*_k = y_k - b(x_k)$ ($0 \le k \le N$), which vanish at
$k = 0$ and $k = N$. -/
@[expose] noncomputable def normValues (x y : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  y k - Dynamics.fifBoundaryInterp x y (x k)

/-- Definitional unfolding of `normValues`. -/
theorem normValues_def (x y : Fin (N + 1) → ℝ) :
    normValues x y = fun k : Fin (N + 1) ↦ y k - Dynamics.fifBoundaryInterp x y (x k) :=
  rfl

/-- Pointwise evaluation of `normValues`. -/
@[simp, grind =]
theorem normValues_apply (x y : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    normValues x y k = y k - Dynamics.fifBoundaryInterp x y (x k) :=
  rfl

/-- The initial normalized interpolation value vanishes: `normValues x y 0 = 0`. -/
theorem normValues_zero (x y : Fin (N + 1) → ℝ) : normValues x y 0 = 0 := by
  simp [normValues_apply]

/-- The terminal normalized interpolation value vanishes: `normValues x y (Fin.last N) = 0`. -/
theorem normValues_last [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) : normValues x y (Fin.last N) = 0 := by
  simp [normValues_apply, Dynamics.fifBoundaryInterp_last hx]

/-- Normalized function $f^*(t) = f(g(t)) - b(g(t))$ on $[0, 1]$, where
$g(t) = x_0 + t (x_N - x_0)$. -/
@[expose] noncomputable def normFunc (x y : Fin (N + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (x 0 + t * (x (Fin.last N) - x 0)) -
    Dynamics.fifBoundaryInterp x y (x 0 + t * (x (Fin.last N) - x 0))

/-- Definitional unfolding of `normFunc`. -/
theorem normFunc_def (x y : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    normFunc x y f = fun t : ℝ ↦
      f (x 0 + t * (x (Fin.last N) - x 0)) -
        Dynamics.fifBoundaryInterp x y (x 0 + t * (x (Fin.last N) - x 0)) :=
  rfl

/-- Pointwise evaluation of `normFunc`. -/
@[simp, grind =]
theorem normFunc_apply (x y : Fin (N + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    normFunc x y f t =
      f (x 0 + t * (x (Fin.last N) - x 0)) -
        Dynamics.fifBoundaryInterp x y (x 0 + t * (x (Fin.last N) - x 0)) :=
  rfl

private lemma normNodes_zero (x : Fin (N + 1) → ℝ) : normNodes x 0 = 0 := by
  simp [normNodes_apply]

private lemma normNodes_last [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    normNodes x (Fin.last N) = 1 := by
  have hne : x (Fin.last N) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  simp [normNodes_apply, div_self hne]

private lemma strictMono_normNodes [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    StrictMono (normNodes x) := by
  intro a b hab
  have hpos : 0 < x (Fin.last N) - x 0 := sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))
  exact div_lt_div_of_pos_right (sub_lt_sub_right (hx hab) _) hpos

private lemma fifBoundaryInterp_normValues [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (t : ℝ) :
    Dynamics.fifBoundaryInterp (normNodes x) (normValues x y) t = 0 := by
  rw [Dynamics.fifBoundaryInterp_apply, normValues_zero, normValues_last hx]
  ring

private lemma affineMap_fifSubMap_normNodes [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin N) (u : ℝ) :
    x 0 + Dynamics.fifSubMap (normNodes x) i u * (x (Fin.last N) - x 0) =
      Dynamics.fifSubMap x i (x 0 + u * (x (Fin.last N) - x 0)) := by
  have hne : x (Fin.last N) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  rw [Dynamics.fifSubMap_apply, Dynamics.fifShiftCoeff_apply, Dynamics.fifScaleCoeff_apply,
    Dynamics.fifSubMap_apply, Dynamics.fifShiftCoeff_apply, Dynamics.fifScaleCoeff_apply,
    normNodes_zero, normNodes_last hx, normNodes_apply, normNodes_apply]
  field_simp [hne]
  ring

private lemma piecewiseLinearInterp_normNodes_normValues [NeZero N] {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    piecewiseLinearInterp (normNodes x) (normValues x y) t =
      piecewiseLinearInterp x y (x 0 + t * (x (Fin.last N) - x 0)) -
        Dynamics.fifBoundaryInterp x y (x 0 + t * (x (Fin.last N) - x 0)) := by
  have hpos : 0 < x (Fin.last N) - x 0 :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))
  have hne : x (Fin.last N) - x 0 ≠ 0 := hpos.ne'
  have hsn : StrictMono (normNodes x) := strictMono_normNodes hx
  have ht_dom : t ∈ ⋃ i : Fin N, Icc (normNodes x i.castSucc) (normNodes x i.succ) := by
    rw [Dynamics.iUnion_Icc_eq_Icc hsn.monotone, normNodes_zero, normNodes_last hx]
    exact ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht_dom
  have hgi : x 0 + t * (x (Fin.last N) - x 0) ∈ Icc (x i.castSucc) (x i.succ) := by
    rw [normNodes_apply, normNodes_apply, mem_Icc] at hi
    exact ⟨by have := (div_le_iff₀ hpos).mp hi.1; linarith,
      by have := (le_div_iff₀ hpos).mp hi.2; linarith⟩
  have hsub_ne : x i.succ - x i.castSucc ≠ 0 := (sub_pos.mpr (hx i.castSucc_lt_succ)).ne'
  have hb_at : Dynamics.fifBoundaryInterp x y (x 0 + t * (x (Fin.last N) - x 0)) =
      y 0 + t * (y (Fin.last N) - y 0) := by
    rw [Dynamics.fifBoundaryInterp_apply]; field_simp [hne]; ring
  have hseg1 : segmentInterp x y i (x 0 + t * (x (Fin.last N) - x 0)) =
      segmentInterp (normNodes x) y i t := by
    rw [segmentInterp_apply, segmentInterp_apply, normNodes_apply, normNodes_apply]
    field_simp [hne, hsub_ne]; ring
  have hseg2 : segmentInterp (normNodes x) (normValues x y) i t =
      segmentInterp (normNodes x) y i t - (y 0 + t * (y (Fin.last N) - y 0)) := by
    rw [segmentInterp_apply, segmentInterp_apply, normValues_apply, normValues_apply,
      normNodes_apply, normNodes_apply, Dynamics.fifBoundaryInterp_apply,
      Dynamics.fifBoundaryInterp_apply]
    field_simp [hne, hsub_ne]; ring
  rw [piecewiseLinearInterp_eq_segmentInterp hsn i hi,
    piecewiseLinearInterp_eq_segmentInterp hx i hgi, hseg1, hseg2, hb_at]

/-- Normalization lemma: if $f$ is a generalized affine FIF for data
$(x, y)$ and scaling function $S$, then $f^*(t) = f(g(t)) - b(g(t))$ is a generalized affine
FIF on $[0, 1]$ with nodes `normNodes x`, values `normValues x y`, and vertical scaling
`normScale x S`. -/
theorem isGeneralizedAffineFIF_normFunc [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S f : ℝ → ℝ} (hf : IsGeneralizedAffineFIF x y S f) :
    IsGeneralizedAffineFIF (normNodes x) (normValues x y) (normScale x S) (normFunc x y f) := by
  have hpos : 0 < x (Fin.last N) - x 0 :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))
  have hne : x (Fin.last N) - x 0 ≠ 0 := hpos.ne'
  let g : ℝ → ℝ := fun t ↦ x 0 + t * (x (Fin.last N) - x 0)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_maps : MapsTo g (Icc (0 : ℝ) 1) (Icc (x 0) (x (Fin.last N))) := by
    intro t ht
    exact ⟨by dsimp [g]; nlinarith [ht.1], by dsimp [g]; nlinarith [ht.2]⟩
  refine ⟨?_, fun k ↦ ?_, fun i u hu ↦ ?_⟩
  · rw [normNodes_zero, normNodes_last hx]
    have hcomp : ContinuousOn (fun t ↦ f (g t)) (Icc (0 : ℝ) 1) :=
      hf.1.comp hg_cont.continuousOn hg_maps
    have hb : ContinuousOn (fun t ↦ Dynamics.fifBoundaryInterp x y (g t)) (Icc (0 : ℝ) 1) :=
      ((Dynamics.continuous_fifBoundaryInterp x y).comp hg_cont).continuousOn
    exact hcomp.sub hb
  · have hgk : g (normNodes x k) = x k := by
      dsimp [g]; field_simp [hne]; ring
    rw [normFunc_apply]
    change f (g (normNodes x k)) - Dynamics.fifBoundaryInterp x y (g (normNodes x k)) =
      normValues x y k
    rw [hgk, hf.2.1 k, normValues_apply]
  · have hu01 : u ∈ Icc (0 : ℝ) 1 := by
      rwa [normNodes_zero, normNodes_last hx] at hu
    have hsub_mem : Dynamics.fifSubMap (normNodes x) i u ∈ Icc (0 : ℝ) 1 := by
      have hm := fifSubMap_mem_Icc_domain (strictMono_normNodes hx) i hu
      rwa [normNodes_zero, normNodes_last hx] at hm
    rw [normFunc_apply, generalizedAffineMap_apply, normScale_apply, normFunc_apply,
      fifBoundaryInterp_normValues hx y u, sub_zero,
      piecewiseLinearInterp_normNodes_normValues hx y hsub_mem]
    change f (g (Dynamics.fifSubMap (normNodes x) i u)) -
        Dynamics.fifBoundaryInterp x y (g (Dynamics.fifSubMap (normNodes x) i u)) =
      S (g (Dynamics.fifSubMap (normNodes x) i u)) *
          (f (g u) - Dynamics.fifBoundaryInterp x y (g u)) +
        (piecewiseLinearInterp x y (g (Dynamics.fifSubMap (normNodes x) i u)) -
          Dynamics.fifBoundaryInterp x y (g (Dynamics.fifSubMap (normNodes x) i u)))
    dsimp only [g]
    rw [affineMap_fifSubMap_normNodes hx i u, hf.2.2 i (g u) (hg_maps hu01),
      generalizedAffineMap_apply]
    ring

/-- Under condition `(A4)` (`IsUniformGrid x`), normalizing the nodes maps $x$ to the canonical
uniform grid `uniformGrid N` on $[0, 1]$. -/
theorem normNodes_eq_uniformGrid [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hunif : IsUniformGrid x) : normNodes x = uniformGrid N := by
  have hne : x (Fin.last N) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hstep : ∀ k : Fin (N + 1),
      x k - x 0 = (k : ℝ) * ((x (Fin.last N) - x 0) / (N : ℝ)) := by
    intro k
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hi := hunif i
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith
  ext k
  rw [normNodes_apply, uniformGrid_apply, hstep k]
  field_simp [hne, hNne]

/-- Condition `(A5)` is preserved under normalization: if $S$ is $\lambda$-Lipschitz on
$[x_0, x_N]$, then `normScale x S` is $\lambda (x_N - x_0)$-Lipschitz on $[0, 1]$. -/
theorem isLipschitzOnIcc_normScale {x : Fin (N + 1) → ℝ} (hx0 : x 0 < x (Fin.last N))
    {S : ℝ → ℝ} {lam : ℝ} (hS : IsLipschitzOnIcc S (x 0) (x (Fin.last N)) lam) :
    IsLipschitzOnIcc (normScale x S) 0 1 (lam * (x (Fin.last N) - x 0)) := by
  have hL : 0 < x (Fin.last N) - x 0 := sub_pos.mpr hx0
  refine ⟨mul_pos hS.1 hL, fun u hu v hv ↦ ?_⟩
  have hu' : x 0 + u * (x (Fin.last N) - x 0) ∈ Icc (x 0) (x (Fin.last N)) :=
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hv' : x 0 + v * (x (Fin.last N) - x 0) ∈ Icc (x 0) (x (Fin.last N)) :=
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  rw [normScale_apply, normScale_apply]
  refine (hS.2 _ hu' _ hv').trans_eq ?_
  have hdiff : (x 0 + u * (x (Fin.last N) - x 0)) - (x 0 + v * (x (Fin.last N) - x 0)) =
      (u - v) * (x (Fin.last N) - x 0) := by ring
  rw [hdiff, abs_mul, abs_of_pos hL]
  ring

/-- Condition `(A6)` is preserved under normalization: positivity of $S$ on $[x_0, x_N]$ implies
positivity of `normScale x S` on $[0, 1]$. -/
theorem isPositiveOnIcc_normScale {x : Fin (N + 1) → ℝ} (hx0 : x 0 ≤ x (Fin.last N))
    {S : ℝ → ℝ} (hS : IsPositiveOnIcc S (x 0) (x (Fin.last N))) :
    IsPositiveOnIcc (normScale x S) 0 1 := by
  have hL : 0 ≤ x (Fin.last N) - x 0 := sub_nonneg.mpr hx0
  intro u hu
  rw [normScale_apply]
  exact hS _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

/-- Vertical contractivity is preserved under normalization. -/
theorem isVerticallyContractiveOnIcc_normScale {x : Fin (N + 1) → ℝ} (hx0 : x 0 ≤ x (Fin.last N))
    {S : ℝ → ℝ} (hS : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) :
    IsVerticallyContractiveOnIcc (normScale x S) 0 1 := by
  have hL : 0 ≤ x (Fin.last N) - x 0 := sub_nonneg.mpr hx0
  intro u hu
  rw [normScale_apply]
  exact hS _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

private noncomputable def normGraphEquiv (x y : Fin (N + 1) → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (x 0 + p.1 * (x (Fin.last N) - x 0),
    p.2 + Dynamics.fifBoundaryInterp x y (x 0 + p.1 * (x (Fin.last N) - x 0)))

private noncomputable def normGraphEquivInv (x y : Fin (N + 1) → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 - x 0) / (x (Fin.last N) - x 0), q.2 - Dynamics.fifBoundaryInterp x y q.1)

private lemma normGraphEquiv_inv [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (p : ℝ × ℝ) :
    normGraphEquivInv x y (normGraphEquiv x y p) = p := by
  have hne : x (Fin.last N) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  ext
  · dsimp [normGraphEquiv, normGraphEquivInv]; field_simp [hne]; ring
  · dsimp [normGraphEquiv, normGraphEquivInv]; ring

private lemma normGraphEquiv_image_graphOn [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    normGraphEquiv x y '' graphOn 0 1 (normFunc x y f) =
      graphOn (x 0) (x (Fin.last N)) f := by
  have hpos : 0 < x (Fin.last N) - x 0 :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))
  have hne : x (Fin.last N) - x 0 ≠ 0 := hpos.ne'
  ext q
  simp only [mem_image, mem_graphOn_iff, normGraphEquiv]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨x 0 + t * (x (Fin.last N) - x 0),
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
    rw [normFunc_apply]
    ext <;> dsimp
    ring
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((u - x 0) / (x (Fin.last N) - x 0),
        normFunc x y f ((u - x 0) / (x (Fin.last N) - x 0))),
      ⟨(u - x 0) / (x (Fin.last N) - x 0),
        ⟨div_nonneg (sub_nonneg.mpr hu.1) hpos.le,
         (div_le_one hpos).mpr (by linarith [hu.2])⟩, rfl⟩, ?_⟩
    have hu_eq : x 0 + (u - x 0) / (x (Fin.last N) - x 0) * (x (Fin.last N) - x 0) = u := by
      field_simp [hne]; ring
    ext
    · exact hu_eq
    · dsimp; rw [hu_eq]; ring

private lemma biLipschitzWith_normGraphEquiv [NeZero N] {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) :
    ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ (normGraphEquiv x y) := by
  let L : ℝ := x (Fin.last N) - x 0
  have hL : 0 < L := sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))
  let M : ℝ := |y (Fin.last N) - y 0| / L
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) hL.le
  have hb_lip : ∀ u v : ℝ,
      |Dynamics.fifBoundaryInterp x y u - Dynamics.fifBoundaryInterp x y v| ≤ M * |u - v| := by
    intro u v
    rw [Dynamics.fifBoundaryInterp_apply, Dynamics.fifBoundaryInterp_apply]
    have hdiff : (y 0 + (y (Fin.last N) - y 0) / (x (Fin.last N) - x 0) * (u - x 0)) -
        (y 0 + (y (Fin.last N) - y 0) / (x (Fin.last N) - x 0) * (v - x 0)) =
        ((y (Fin.last N) - y 0) / L) * (u - v) := by dsimp [L]; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hL]
  refine ⟨Real.toNNReal (max L⁻¹ (1 + M)), Real.toNNReal (max L (1 + M * L)), ⟨fun p₁ p₂ ↦ ?_, ?_⟩⟩
  · have hK₁ : LipschitzWith (Real.toNNReal (max L⁻¹ (1 + M))) (normGraphEquivInv x y) := by
      refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
      rw [Real.coe_toNNReal _ (le_trans (inv_nonneg.mpr hL.le) (le_max_left _ _)),
        Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |q₁.1 - q₂.1| ≤ max |q₁.1 - q₂.1| |q₁.2 - q₂.2| := le_max_left _ _
      have h2 : |q₁.2 - q₂.2| ≤ max |q₁.1 - q₂.1| |q₁.2 - q₂.2| := le_max_right _ _
      refine max_le ?_ ?_
      · have hdiff : (normGraphEquivInv x y q₁).1 - (normGraphEquivInv x y q₂).1 =
            L⁻¹ * (q₁.1 - q₂.1) := by dsimp [normGraphEquivInv, L]; ring
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hL)]
        exact mul_le_mul (le_max_left _ _) h1 (abs_nonneg _) (by positivity)
      · have htri : |(normGraphEquivInv x y q₁).2 - (normGraphEquivInv x y q₂).2| ≤
            |q₁.2 - q₂.2| +
              |Dynamics.fifBoundaryInterp x y q₁.1 - Dynamics.fifBoundaryInterp x y q₂.1| := by
          dsimp [normGraphEquivInv]
          rw [abs_sub_comm (Dynamics.fifBoundaryInterp x y q₁.1)
            (Dynamics.fifBoundaryInterp x y q₂.1)]
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            abs_add_le (q₁.2 - q₂.2)
              (Dynamics.fifBoundaryInterp x y q₂.1 - Dynamics.fifBoundaryInterp x y q₁.1)
        calc |(normGraphEquivInv x y q₁).2 - (normGraphEquivInv x y q₂).2|
            ≤ max |q₁.1 - q₂.1| |q₁.2 - q₂.2| +
                M * max |q₁.1 - q₂.1| |q₁.2 - q₂.2| := by
              linarith [hb_lip q₁.1 q₂.1, mul_le_mul_of_nonneg_left h1 hM]
          _ = (1 + M) * max |q₁.1 - q₂.1| |q₁.2 - q₂.2| := by ring
          _ ≤ max L⁻¹ (1 + M) * max |q₁.1 - q₂.1| |q₁.2 - q₂.2| :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h1 := hK₁.edist_le_mul (normGraphEquiv x y p₁) (normGraphEquiv x y p₂)
    rwa [normGraphEquiv_inv hx y p₁, normGraphEquiv_inv hx y p₂] at h1
  · refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [Real.coe_toNNReal _ (le_trans hL.le (le_max_left _ _)), Prod.dist_eq, Prod.dist_eq,
      Real.dist_eq, Real.dist_eq]
    have h1 : |p₁.1 - p₂.1| ≤ max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := le_max_left _ _
    have h2 : |p₁.2 - p₂.2| ≤ max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := le_max_right _ _
    have hdiff1 : (normGraphEquiv x y p₁).1 - (normGraphEquiv x y p₂).1 = L * (p₁.1 - p₂.1) := by
      dsimp [normGraphEquiv, L]; ring
    refine max_le ?_ ?_
    · rw [hdiff1, abs_mul, abs_of_pos hL]
      exact mul_le_mul (le_max_left _ _) h1 (abs_nonneg _) (by positivity)
    · have htri : |(normGraphEquiv x y p₁).2 - (normGraphEquiv x y p₂).2| ≤
          |p₁.2 - p₂.2| +
            |Dynamics.fifBoundaryInterp x y (normGraphEquiv x y p₁).1 -
              Dynamics.fifBoundaryInterp x y (normGraphEquiv x y p₂).1| := by
        dsimp [normGraphEquiv]
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          abs_add_le (p₁.2 - p₂.2)
            (Dynamics.fifBoundaryInterp x y (x 0 + p₁.1 * (x (Fin.last N) - x 0)) -
              Dynamics.fifBoundaryInterp x y (x 0 + p₂.1 * (x (Fin.last N) - x 0)))
      have hb := hb_lip (normGraphEquiv x y p₁).1 (normGraphEquiv x y p₂).1
      rw [hdiff1, abs_mul, abs_of_pos hL] at hb
      calc |(normGraphEquiv x y p₁).2 - (normGraphEquiv x y p₂).2|
          ≤ max |p₁.1 - p₂.1| |p₁.2 - p₂.2| +
              M * (L * max |p₁.1 - p₂.1| |p₁.2 - p₂.2|) := by
            linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hL.le) hM]
        _ = (1 + M * L) * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := by ring
        _ ≤ max L (1 + M * L) * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma isBounded_graphOn_normFunc [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (x 0) (x (Fin.last N)))) :
    Bornology.IsBounded (graphOn 0 1 (normFunc x y f)) ∧
      Bornology.IsBounded (graphOn (x 0) (x (Fin.last N)) f) := by
  have hpos : 0 < x (Fin.last N) - x 0 :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos N)))
  let g : ℝ → ℝ := fun t ↦ x 0 + t * (x (Fin.last N) - x 0)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_maps : MapsTo g (Icc (0 : ℝ) 1) (Icc (x 0) (x (Fin.last N))) := fun t ht ↦
    ⟨by dsimp [g]; nlinarith [ht.1], by dsimp [g]; nlinarith [ht.2]⟩
  have hf_star_cont : ContinuousOn (normFunc x y f) (Icc (0 : ℝ) 1) :=
    (hf.comp hg_cont.continuousOn hg_maps).sub
      ((Dynamics.continuous_fifBoundaryInterp x y).comp hg_cont).continuousOn
  exact ⟨(isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf_star_cont)).isBounded,
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf)).isBounded⟩

/-- Bi-Lipschitz invariance of lower box dimension between $\Gamma f^*$ and $\Gamma f$
(lines 361–368). -/
theorem coordLowerBoxDim_graphOn_normFunc [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (x 0) (x (Fin.last N)))) :
    coordLowerBoxDim (graphOn 0 1 (normFunc x y f)) =
      coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) := by
  obtain ⟨hbdd1, hbdd2⟩ := isBounded_graphOn_normFunc (y := y) hx hf
  obtain ⟨_, _, hbi⟩ := biLipschitzWith_normGraphEquiv hx y
  have hmet : Metric.lowerBoxDim (graphOn 0 1 (normFunc x y f)) =
      Metric.lowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) := by
    rw [← normGraphEquiv_image_graphOn hx y f, hbi.biLipschitzOnWith.lowerBoxDim_image]
  have hofReal : ENNReal.ofReal (coordLowerBoxDim (graphOn 0 1 (normFunc x y f))) =
      ENNReal.ofReal (coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f)) := by
    rw [ofReal_coordLowerBoxDim_eq hbdd1, ofReal_coordLowerBoxDim_eq hbdd2, hmet]
  exact (ENNReal.ofReal_eq_ofReal_iff (coordLowerBoxDim_nonneg hbdd1)
    (coordLowerBoxDim_nonneg hbdd2)).mp hofReal

/-- Bi-Lipschitz invariance of upper box dimension between $\Gamma f^*$ and $\Gamma f$
(lines 361–368). -/
theorem coordUpperBoxDim_graphOn_normFunc [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (x 0) (x (Fin.last N)))) :
    coordUpperBoxDim (graphOn 0 1 (normFunc x y f)) =
      coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f) := by
  obtain ⟨hbdd1, hbdd2⟩ := isBounded_graphOn_normFunc (y := y) hx hf
  obtain ⟨_, _, hbi⟩ := biLipschitzWith_normGraphEquiv hx y
  have hmet : Metric.upperBoxDim (graphOn 0 1 (normFunc x y f)) =
      Metric.upperBoxDim (graphOn (x 0) (x (Fin.last N)) f) := by
    rw [← normGraphEquiv_image_graphOn hx y f, hbi.biLipschitzOnWith.upperBoxDim_image]
  have hofReal : ENNReal.ofReal (coordUpperBoxDim (graphOn 0 1 (normFunc x y f))) =
      ENNReal.ofReal (coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f)) := by
    rw [ofReal_coordUpperBoxDim_eq hbdd1, ofReal_coordUpperBoxDim_eq hbdd2, hmet]
  exact (ENNReal.ofReal_eq_ofReal_iff (coordUpperBoxDim_nonneg hbdd1)
    (coordUpperBoxDim_nonneg hbdd2)).mp hofReal

/-- Normalized functional recursion: when $x_k = k/N$ and $y_0 = y_N = 0$,
$f(u) = S(u) f(L_i^{-1}(u)) + h(u)$ for every $u \in I_i = [i/N, (i+1)/N]$. -/
theorem isGeneralizedAffineFIF_eq_on_Icc_of_normalized (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) (i : Fin N) {u : ℝ}
    (hu : u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ))) :
    f u = S u * f (Dynamics.fifSubInvMap (uniformGrid N) i u) +
      piecewiseLinearInterp (uniformGrid N) y u := by
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have hu' : u ∈ Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
    simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hu
  have hv : Dynamics.fifSubInvMap (uniformGrid N) i u ∈
      Icc (uniformGrid N 0) (uniformGrid N (Fin.last N)) :=
    fifSubInvMap_mem_Icc_domain hx i hu'
  have hrec := hf.2.2 i (Dynamics.fifSubInvMap (uniformGrid N) i u) hv
  rw [Dynamics.fifSubMap_fifSubInvMap hx i u, generalizedAffineMap_apply,
    Dynamics.fifSubMap_fifSubInvMap hx i u, Dynamics.fifBoundaryInterp_apply, hy0, hyN] at hrec
  simpa using hrec

end NormalizationAndRecursion

end Papers.arxiv_2208_04126
