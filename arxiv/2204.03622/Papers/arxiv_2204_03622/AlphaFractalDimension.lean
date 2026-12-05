module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_03622.AlphaFractal
public import Papers.arxiv_2204_03622.BiLipschitzIFS

/-!
# Hausdorff Dimension Bounds for Complex-Valued `α`-Fractal Functions

This module formalizes the Hausdorff dimension bounds for the graph `G(f^α)` of a complex-valued
`α`-fractal interpolation function on `J = [x₀, x_M]` under branchwise bi-Lipschitz estimates in the
`ℓ¹` product metric `D((t₁, z₁), (t₂, z₂)) = |t₁ - t₂| + ‖z₁ - z₂‖` on `J × ℂ`, together with the
Strong Open Set Condition verification on `WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)` and a
concrete non-degenerate complex-valued witness.

## Main declarations

- `Dynamics.alphaFractalLpOneMap`, `Dynamics.alphaFractalLpOneMap_def`,
  `Dynamics.alphaFractalLpOneMap_apply`, `Dynamics.iccProdComplexToLpOne_alphaFractalLpOneMap`,
  `Dynamics.bilipschitz_alphaFractalLpOneMap`: restricted `α`-fractal IFS on
  `WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)` and bi-Lipschitz transfer.
- `Dynamics.alphaFractalLpOneGraph`, `Dynamics.isCompact_alphaFractalLpOneGraph`,
  `Dynamics.nonempty_alphaFractalLpOneGraph`, `Dynamics.iUnion_alphaFractalLpOneMap_graph_eq`,
  `Dynamics.dimH_alphaFractalLpOneGraph_eq`: lifted compact graph and `dimH` equality.
- `Dynamics.satisfiesMetricSOSC_alphaFractalLpOneMap`: SOSC via `(x₀, x_M) × ℂ`.
- `Dynamics.alphaFractalLpOneGraph_eq_attractor`, `Dynamics.dimH_alphaFractalLpOneGraph_bounds`,
  `Dynamics.dimH_attractor_alphaFractalLpOneMap_bounds`,
  `Dynamics.dimH_graphOn_alphaFractal_bounds`:
  two-sided Hausdorff dimension bounds `ENNReal.ofReal r ≤ dimH G(f^α) ≤ ENNReal.ofReal R`.
- `Dynamics.exists_alphaFractal_biLipschitz_dimH_witness`: concrete complex `α`-fractal witness.

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, Section 3, lines 382–403):
- Restricted `ℓ¹` IFS, SOSC on `V = (x₁, x_N) × ℂ`, and two-sided Hausdorff dimension bounds for
  `G(f^α)` (lines 382–397): `Dynamics.alphaFractalLpOneMap`, `Dynamics.alphaFractalLpOneGraph`,
  `Dynamics.satisfiesMetricSOSC_alphaFractalLpOneMap`,
  `Dynamics.alphaFractalLpOneGraph_eq_attractor`, `Dynamics.dimH_alphaFractalLpOneGraph_bounds`,
  `Dynamics.dimH_attractor_alphaFractalLpOneMap_bounds`,
  `Dynamics.dimH_graphOn_alphaFractal_bounds`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

namespace Dynamics

open _root_.Dynamics

/-! ### 1. Restricted `α`-Fractal IFS on `WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)` & SOSC -/

section AlphaFractalLpOne

/-- Restricted `α`-fractal IFS self-map on `WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)`. -/
@[expose] noncomputable def alphaFractalLpOneMap {M : ℕ} {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) (f b : ℝ → ℂ) (α : Fin M → ℝ → ℂ) (k : Fin M)
    (p : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :
    WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ) :=
  WithLp.toLp 1 (⟨fifSubMap x k p.ofLp.1.1, (mapsTo_alphaFractalIFSMap hx f b α k
      (show (p.ofLp.1.1, p.ofLp.2) ∈ Icc (x 0) (x (Fin.last M)) ×ˢ univ
        from ⟨p.ofLp.1.2, trivial⟩)).1⟩,
    alphaFractalVertical x f b α k p.ofLp.1.1 p.ofLp.2)
/-- Definitional unfolding of `Dynamics.alphaFractalLpOneMap`. -/
theorem alphaFractalLpOneMap_def {M : ℕ} {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) (f b : ℝ → ℂ) (α : Fin M → ℝ → ℂ) (k : Fin M) :
    alphaFractalLpOneMap hx f b α k = fun p ↦ WithLp.toLp 1 (⟨fifSubMap x k p.ofLp.1.1,
        (mapsTo_alphaFractalIFSMap hx f b α k
          (show (p.ofLp.1.1, p.ofLp.2) ∈ Icc (x 0) (x (Fin.last M)) ×ˢ univ
            from ⟨p.ofLp.1.2, trivial⟩)).1⟩,
        alphaFractalVertical x f b α k p.ofLp.1.1 p.ofLp.2) := rfl
/-- Pointwise evaluation of `Dynamics.alphaFractalLpOneMap`. -/
@[simp, grind =] theorem alphaFractalLpOneMap_apply {M : ℕ} {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) (f b : ℝ → ℂ) (α : Fin M → ℝ → ℂ) (k : Fin M)
    (p : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :
    alphaFractalLpOneMap hx f b α k p = WithLp.toLp 1 (⟨fifSubMap x k p.ofLp.1.1,
        (mapsTo_alphaFractalIFSMap hx f b α k
          (show (p.ofLp.1.1, p.ofLp.2) ∈ Icc (x 0) (x (Fin.last M)) ×ˢ univ
            from ⟨p.ofLp.1.2, trivial⟩)).1⟩,
        alphaFractalVertical x f b α k p.ofLp.1.1 p.ofLp.2) := rfl
/-- Compatibility between `Dynamics.alphaFractalLpOneMap` and `Dynamics.alphaFractalIFSMap`. -/
theorem iccProdComplexToLpOne_alphaFractalLpOneMap {M : ℕ} {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) (f b : ℝ → ℂ) (α : Fin M → ℝ → ℂ) (k : Fin M)
    (p : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :
    iccProdComplexToLpOne (x 0) (x (Fin.last M)) (alphaFractalLpOneMap hx f b α k p) =
      WithLp.toLp 1 (alphaFractalIFSMap x f b α k ((p.ofLp.1 : ℝ), p.ofLp.2)) := rfl

/-- Branchwise `ℓ¹` bi-Lipschitz estimates on `J × ℂ` induce metric bi-Lipschitz estimates for
`Dynamics.alphaFractalLpOneMap` on `WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)`. -/
theorem bilipschitz_alphaFractalLpOneMap {M : ℕ} {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} {c C : Fin M → ℝ}
    (hbilip : ∀ (k : Fin M) (t₁ : ℝ), t₁ ∈ Icc (x 0) (x (Fin.last M)) →
      ∀ (t₂ : ℝ), t₂ ∈ Icc (x 0) (x (Fin.last M)) → ∀ z₁ z₂ : ℂ,
        c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
          |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ∧
        |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ≤
          C k * (|t₁ - t₂| + ‖z₁ - z₂‖))
    (k : Fin M) (p q : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :
    c k * dist p q ≤
        dist (alphaFractalLpOneMap hx f b α k p) (alphaFractalLpOneMap hx f b α k q) ∧
      dist (alphaFractalLpOneMap hx f b α k p) (alphaFractalLpOneMap hx f b α k q) ≤
        C k * dist p q := by
  have hmap : dist (alphaFractalLpOneMap hx f b α k p) (alphaFractalLpOneMap hx f b α k q) =
      |fifSubMap x k (p.ofLp.1 : ℝ) - fifSubMap x k (q.ofLp.1 : ℝ)| +
        ‖alphaFractalVertical x f b α k (p.ofLp.1 : ℝ) p.ofLp.2 -
          alphaFractalVertical x f b α k (q.ofLp.1 : ℝ) q.ofLp.2‖ := by
    rw [alphaFractalLpOneMap_apply, alphaFractalLpOneMap_apply, dist_toLp_one_Icc_prod_complex]
  have hdist : dist p q = |(p.ofLp.1 : ℝ) - (q.ofLp.1 : ℝ)| + ‖p.ofLp.2 - q.ofLp.2‖ := by
    simpa [WithLp.toLp_ofLp] using dist_toLp_one_Icc_prod_complex p.ofLp q.ofLp
  rw [hmap, hdist]
  exact hbilip k (p.ofLp.1 : ℝ) p.ofLp.1.2 (q.ofLp.1 : ℝ) q.ofLp.1.2 p.ofLp.2 q.ofLp.2

private lemma fifSubMap_mem_Ioo {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M)
    {t : ℝ} (ht : t ∈ Ioo (p 0) (p (Fin.last M))) :
    fifSubMap p i t ∈ Ioo (p i.castSucc) (p i.succ) := by
  have ha : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
  exact ⟨by rw [← fifSubMap_zero p i, fifSubMap_apply, fifSubMap_apply];
             linarith [mul_lt_mul_of_pos_left ht.1 ha],
    by rw [← fifSubMap_last hp i, fifSubMap_apply, fifSubMap_apply];
       linarith [mul_lt_mul_of_pos_left ht.2 ha]⟩

section LiftedGraphAndSOSC

variable {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ}
  (h : IsAlphaFractalData x f b α)

/-- Graph of `Dynamics.alphaFractal h` in `WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)`. -/
@[expose] noncomputable def alphaFractalLpOneGraph :
    Set (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :=
  range fun t : Icc (x 0) (x (Fin.last M)) ↦ WithLp.toLp 1 (t, alphaFractal h t.1)
/-- Definitional unfolding of `Dynamics.alphaFractalLpOneGraph`. -/
theorem alphaFractalLpOneGraph_def :
    alphaFractalLpOneGraph h =
      range fun t : Icc (x 0) (x (Fin.last M)) ↦ WithLp.toLp 1 (t, alphaFractal h t.1) := rfl
/-- Membership characterization for `Dynamics.alphaFractalLpOneGraph`. -/
@[simp, grind =] theorem mem_alphaFractalLpOneGraph_iff
    {p : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)} :
    p ∈ alphaFractalLpOneGraph h ↔ p.ofLp.2 = alphaFractal h p.ofLp.1.1 := by
  rw [alphaFractalLpOneGraph_def, mem_range]
  exact ⟨fun ⟨_, ht⟩ ↦ ht ▸ rfl,
    fun hp ↦ ⟨p.ofLp.1, WithLp.ofLp_injective 1 (Prod.ext rfl hp.symm)⟩⟩
/-- Compactness of `Dynamics.alphaFractalLpOneGraph`. -/
theorem isCompact_alphaFractalLpOneGraph : IsCompact (alphaFractalLpOneGraph h) := by
  have : CompactSpace (Icc (x 0) (x (Fin.last M))) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range <|
    (WithLp.prod_lipschitzWith_toLp 1 (Icc (x 0) (x (Fin.last M))) ℂ).continuous.comp
      (continuous_id.prodMk ((continuous_alphaFractal h).comp continuous_subtype_val))
/-- Nonemptiness of `Dynamics.alphaFractalLpOneGraph`. -/
theorem nonempty_alphaFractalLpOneGraph : (alphaFractalLpOneGraph h).Nonempty :=
  ⟨WithLp.toLp 1 (⟨x 0, left_mem_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))⟩,
    alphaFractal h (x 0)), by simp⟩

/-- Self-referential invariance `⋃ k, alphaFractalLpOneMap ... k '' G = G` on
`WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)`. -/
theorem iUnion_alphaFractalLpOneMap_graph_eq :
    (⋃ k : Fin M, alphaFractalLpOneMap h.strictMono f b α k '' alphaFractalLpOneGraph h) =
      alphaFractalLpOneGraph h := by
  refine Subset.antisymm (iUnion_subset fun k ↦ ?_) fun p hp ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_alphaFractalLpOneGraph_iff] at hp ⊢
    simp only [alphaFractalLpOneMap_apply, WithLp.ofLp_toLp]
    rw [hp, alphaFractalVertical_apply, alphaFractal_fifSubMap h k p.ofLp.1.2]; ring
  · rw [mem_alphaFractalLpOneGraph_iff] at hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp <| by
      rw [iUnion_Icc_eq_Icc h.strictMono.monotone]; exact p.ofLp.1.2
    let u := fifSubInvMap x k (p.ofLp.1 : ℝ)
    have huJ : u ∈ Icc (x 0) (x (Fin.last M)) := by
      rw [← image_fifSubMap_Icc h.strictMono k] at hk; rcases hk with ⟨t, ht, htp⟩
      have hut : u = t :=
        (congrArg (fifSubInvMap x k) htp.symm).trans (fifSubInvMap_fifSubMap h.strictMono k t)
      rwa [hut]
    refine mem_iUnion.mpr ⟨k, WithLp.toLp 1 (⟨u, huJ⟩, alphaFractal h u),
      (mem_alphaFractalLpOneGraph_iff h).mpr rfl, WithLp.ofLp_injective 1 ?_⟩
    ext1
    · ext1; simp only [alphaFractalLpOneMap_apply, WithLp.ofLp_toLp]
      exact fifSubMap_fifSubInvMap h.strictMono k (p.ofLp.1 : ℝ)
    · simp only [alphaFractalLpOneMap_apply, WithLp.ofLp_toLp]
      rw [hp, alphaFractal_eq_on_subinterval h k hk, alphaFractalVertical_apply,
        fifSubMap_fifSubInvMap h.strictMono k]; dsimp [u]; ring
/-- Hausdorff dimension equality between `Dynamics.alphaFractalLpOneGraph` and
`Set.graphOn (alphaFractal h) (Set.Icc (x 0) (x (Fin.last M)))`. -/
theorem dimH_alphaFractalLpOneGraph_eq :
    dimH (alphaFractalLpOneGraph h) =
      dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) := by
  have himg : (fun p : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ) ↦
      ((p.ofLp.1 : ℝ), p.ofLp.2)) '' alphaFractalLpOneGraph h =
      Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M))) := by
    ext ⟨t, z⟩; simp only [mem_image, mem_alphaFractalLpOneGraph_iff, Set.mem_graphOn]
    refine ⟨?_, fun ⟨ht, htz⟩ ↦ ⟨WithLp.toLp 1 (⟨t, ht⟩, z), by simp [htz], rfl⟩⟩
    rintro ⟨p, hp, hpeq⟩; rcases Prod.ext_iff.mp hpeq with ⟨hpt, hpz⟩
    dsimp only at hpt hpz
    exact ⟨by rw [← hpt]; exact p.ofLp.1.2, by rw [← hpt, ← hpz, hp]⟩
  rw [← himg, dimH_image_toProd_iccProdComplex]
/-- The restricted `α`-fractal IFS `Dynamics.alphaFractalLpOneMap h.strictMono f b α` satisfies
`Dynamics.SatisfiesMetricSOSC` relative to `Dynamics.alphaFractalLpOneGraph h`, witnessed by the
open interior strip `V = {p | (p.ofLp.1 : ℝ) ∈ Set.Ioo (x 0) (x (Fin.last M))}`. -/
theorem satisfiesMetricSOSC_alphaFractalLpOneMap :
    SatisfiesMetricSOSC (alphaFractalLpOneMap h.strictMono f b α) (alphaFractalLpOneGraph h) := by
  let V : Set (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :=
    {p | (p.ofLp.1 : ℝ) ∈ Ioo (x 0) (x (Fin.last M))}
  refine ⟨V, isOpen_Ioo.preimage (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    have hdist := dist_toLp_one_Icc_prod_complex p.ofLp q.ofLp
    simp only [WithLp.toLp_ofLp] at hdist
    rw [Real.dist_eq, hdist, NNReal.coe_one, one_mul]
    linarith [norm_nonneg (p.ofLp.2 - q.ofLp.2)]).continuous, ?_, ?_, ?_⟩
  · have hlt : x 0 < x (Fin.last M) := h.strictMono (Fin.lt_def.mpr (NeZero.pos M))
    let t_mid : ℝ := (x 0 + x (Fin.last M)) / 2
    have ht_oo : t_mid ∈ Ioo (x 0) (x (Fin.last M)) := ⟨by dsimp [t_mid]; linarith,
      by dsimp [t_mid]; linarith⟩
    exact ⟨WithLp.toLp 1 (⟨t_mid, Ioo_subset_Icc_self ht_oo⟩, alphaFractal h t_mid),
      by simpa [V] using ht_oo, (mem_alphaFractalLpOneGraph_iff h).mpr rfl⟩
  · rintro k _ ⟨p, hpV, rfl⟩
    have hmem := fifSubMap_mem_Ioo h.strictMono k hpV
    simpa only [V, alphaFractalLpOneMap_apply, WithLp.ofLp_toLp, mem_ofPred_eq] using
      ⟨(h.strictMono.monotone (Fin.zero_le _)).trans_lt hmem.1,
        hmem.2.trans_le (h.strictMono.monotone (Fin.le_last _))⟩
  · intro i j hij; rw [Set.disjoint_left]
    rintro _ ⟨p, hpV, rfl⟩ ⟨q, hqV, hqp⟩
    have hi_oo := fifSubMap_mem_Ioo h.strictMono i hpV
    have hj_oo := fifSubMap_mem_Ioo h.strictMono j hqV
    have hfst : fifSubMap x i (p.ofLp.1 : ℝ) = fifSubMap x j (q.ofLp.1 : ℝ) := by
      have h1 := congrArg (fun r : WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ) ↦
        (r.ofLp.1 : ℝ)) hqp
      simpa only [alphaFractalLpOneMap_apply, WithLp.ofLp_toLp] using h1.symm
    rw [← hfst] at hj_oo
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : x i.succ ≤ x j.castSucc := h.strictMono.monotone <| by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hlt
      linarith [hi_oo.2, hj_oo.1]
    · have hle : x j.succ ≤ x i.castSucc := h.strictMono.monotone <| by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hgt
      linarith [hj_oo.2, hi_oo.1]

end LiftedGraphAndSOSC
end AlphaFractalLpOne

/-! ### 2. Hausdorff Dimension Bounds for `G(f^α)` and the `WithLp 1` Attractor -/

section AlphaFractalDimensionBounds

variable {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ}
  (h : IsAlphaFractalData x f b α)

/-- When `Dynamics.alphaFractalLpOneMap h.strictMono f b α` is a hyperbolic IFS on
`WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)`, its Hutchinson attractor coincides with
`Dynamics.alphaFractalLpOneGraph h`. -/
theorem alphaFractalLpOneGraph_eq_attractor
    [Nonempty (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ))]
    (hw : IsHyperbolicIFS (alphaFractalLpOneMap h.strictMono f b α)) :
    (hw.attractor : Set (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ))) =
      alphaFractalLpOneGraph h := by
  let B : NonemptyCompacts (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)) :=
    ⟨⟨alphaFractalLpOneGraph h, isCompact_alphaFractalLpOneGraph h⟩,
      nonempty_alphaFractalLpOneGraph h⟩
  exact congrArg SetLike.coe
    (eq_attractor_of_iUnion_image_eq hw (B := B) (iUnion_alphaFractalLpOneMap_graph_eq h)).symm
/-- Two-sided Hausdorff dimension bounds for `Dynamics.alphaFractalLpOneGraph h` in
`WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)` under branchwise `ℓ¹` bi-Lipschitz estimates. -/
theorem dimH_alphaFractalLpOneGraph_bounds {c C : Fin M → ℝ} {r R : ℝ}
    (hcC : ∀ k : Fin M, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ (k : Fin M) (t₁ : ℝ), t₁ ∈ Icc (x 0) (x (Fin.last M)) →
      ∀ (t₂ : ℝ), t₂ ∈ Icc (x 0) (x (Fin.last M)) → ∀ z₁ z₂ : ℂ,
        c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
          |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ∧
        |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ≤
          C k * (|t₁ - t₂| + ‖z₁ - z₂‖))
    (hr : ∑ k : Fin M, (c k) ^ r = 1) (hR : ∑ k : Fin M, (C k) ^ R = 1) :
    ENNReal.ofReal r ≤ dimH (alphaFractalLpOneGraph h) ∧
      dimH (alphaFractalLpOneGraph h) ≤ ENNReal.ofReal R :=
  dimH_bounds_of_satisfiesMetricSOSC
    (isCompact_alphaFractalLpOneGraph h) (nonempty_alphaFractalLpOneGraph h)
    (iUnion_alphaFractalLpOneMap_graph_eq h) hcC
    (bilipschitz_alphaFractalLpOneMap h.strictMono hbilip)
    (satisfiesMetricSOSC_alphaFractalLpOneMap h) hr hR
/-- Two-sided Hausdorff dimension bounds for the Hutchinson attractor of
`Dynamics.alphaFractalLpOneMap h.strictMono f b α` in
`WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ)`. -/
theorem dimH_attractor_alphaFractalLpOneMap_bounds
    [Nonempty (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ))] {c C : Fin M → ℝ} {r R : ℝ}
    (hcC : ∀ k : Fin M, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ (k : Fin M) (t₁ : ℝ), t₁ ∈ Icc (x 0) (x (Fin.last M)) →
      ∀ (t₂ : ℝ), t₂ ∈ Icc (x 0) (x (Fin.last M)) → ∀ z₁ z₂ : ℂ,
        c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
          |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ∧
        |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ≤
          C k * (|t₁ - t₂| + ‖z₁ - z₂‖))
    (hr : ∑ k : Fin M, (c k) ^ r = 1) (hR : ∑ k : Fin M, (C k) ^ R = 1) :
    let hw := isHyperbolicIFS_of_bilipschitz (w := alphaFractalLpOneMap h.strictMono f b α) hcC
      (bilipschitz_alphaFractalLpOneMap h.strictMono hbilip)
    ENNReal.ofReal r ≤ dimH (hw.attractor : Set (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ))) ∧
      dimH (hw.attractor : Set (WithLp 1 (Set.Icc (x 0) (x (Fin.last M)) × ℂ))) ≤
        ENNReal.ofReal R := by
  intro hw
  rw [alphaFractalLpOneGraph_eq_attractor h hw]
  exact dimH_alphaFractalLpOneGraph_bounds h hcC hbilip hr hR
/-- Two-sided Hausdorff dimension bounds for the graph `Set.graphOn (alphaFractal h) J` of a
complex-valued `α`-fractal function on `J = Set.Icc (x 0) (x (Fin.last M))` under branchwise
`ℓ¹` bi-Lipschitz estimates `c_k D((t₁, z₁), (t₂, z₂)) ≤ D(W_k(t₁, z₁), W_k(t₂, z₂)) ≤
C_k D((t₁, z₁), (t₂, z₂))`. -/
theorem dimH_graphOn_alphaFractal_bounds {c C : Fin M → ℝ} {r R : ℝ}
    (hcC : ∀ k : Fin M, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ (k : Fin M) (t₁ : ℝ), t₁ ∈ Icc (x 0) (x (Fin.last M)) →
      ∀ (t₂ : ℝ), t₂ ∈ Icc (x 0) (x (Fin.last M)) → ∀ z₁ z₂ : ℂ,
        c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
          |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ∧
        |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ≤
          C k * (|t₁ - t₂| + ‖z₁ - z₂‖))
    (hr : ∑ k : Fin M, (c k) ^ r = 1) (hR : ∑ k : Fin M, (C k) ^ R = 1) :
    ENNReal.ofReal r ≤ dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) ∧
      dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) ≤ ENNReal.ofReal R := by
  rw [← dimH_alphaFractalLpOneGraph_eq h]
  exact dimH_alphaFractalLpOneGraph_bounds h hcC hbilip hr hR
end AlphaFractalDimensionBounds

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- Concrete non-degenerate complex-valued `α`-fractal system on `[0, 1]` (`M = 3`) satisfying
all hypotheses of `Dynamics.dimH_graphOn_alphaFractal_bounds`, with non-real complex scaling
factors `(α k 0).im ≠ 0`, `b ≠ f`, `alphaFractal h ≠ f`, and `0 < r`. -/
theorem exists_alphaFractal_biLipschitz_dimH_witness :
    ∃ (x : Fin 4 → ℝ) (f b : ℝ → ℂ) (α : Fin 3 → ℝ → ℂ)
      (h : IsAlphaFractalData x f b α) (c C : Fin 3 → ℝ) (r R : ℝ),
      x 0 = 0 ∧ x (Fin.last 3) = 1 ∧
      (∃ t ∈ Icc (x 0) (x (Fin.last 3)), b t ≠ f t) ∧
      (∀ k : Fin 3, (α k 0).im ≠ 0) ∧
      alphaFractal h ≠ f ∧
      (∀ k : Fin 3, 0 < c k ∧ c k ≤ C k ∧ C k < 1) ∧
      (∀ (k : Fin 3) (t₁ : ℝ), t₁ ∈ Icc (x 0) (x (Fin.last 3)) →
        ∀ (t₂ : ℝ), t₂ ∈ Icc (x 0) (x (Fin.last 3)) → ∀ z₁ z₂ : ℂ,
          c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
            |fifSubMap x k t₁ - fifSubMap x k t₂| +
              ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ∧
          |fifSubMap x k t₁ - fifSubMap x k t₂| +
              ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ≤
            C k * (|t₁ - t₂| + ‖z₁ - z₂‖)) ∧
      0 < r ∧ (∑ k : Fin 3, (c k) ^ r = 1) ∧ (∑ k : Fin 3, (C k) ^ R = 1) ∧
      ENNReal.ofReal r ≤ dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last 3)))) ∧
      dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last 3)))) ≤ ENNReal.ofReal R := by
  let x : Fin 4 → ℝ := fun n ↦ (n : ℝ) / 3
  let f : ℝ → ℂ := fun _ ↦ 0
  let b : ℝ → ℂ := fun t ↦ (((1 / 20 : ℝ) * t * (1 - t) : ℝ) : ℂ)
  let α₀ : ℂ := (3 / 10 : ℂ) + (4 / 10 : ℂ) * Complex.I
  let α : Fin 3 → ℝ → ℂ := fun _ _ ↦ α₀
  have hx : StrictMono x := fun i j hij ↦ by
    dsimp [x]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx3 : x (Fin.last 3) = 1 := by norm_num [x, Fin.last]
  have hα₀_norm : ‖α₀‖ = 1 / 2 := by
    have hsq : Complex.normSq α₀ = 1 / 4 := by simp [α₀, Complex.normSq_apply]; norm_num
    rw [Complex.norm_def, hsq, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq]
    norm_num
  have hdata : IsAlphaFractalData x f b α := ⟨hx, continuousOn_const, by fun_prop,
    by norm_num [f, b, x], by norm_num [f, b, x, Fin.last], fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ by dsimp [α]; rw [hα₀_norm]; norm_num⟩
  have hb_lip : ∀ t₁ ∈ Icc (x 0) (x (Fin.last 3)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last 3)),
      ‖b t₁ - b t₂‖ ≤ (1 / 20 : ℝ) * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [hx0, hx3] at ht₁ ht₂
    have hdiff : b t₁ - b t₂ = (((1 / 20 : ℝ) * (1 - (t₁ + t₂)) * (t₁ - t₂) : ℝ) : ℂ) := by
      dsimp [b]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    have habs : |1 - (t₁ + t₂)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht₁.2, ht₂.2], by linarith [ht₁.1, ht₂.1]⟩
    nlinarith [abs_nonneg (t₁ - t₂)]
  let c : Fin 3 → ℝ := fun _ ↦ 1 / 4; let C : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hcC : ∀ k : Fin 3, 0 < c k ∧ c k ≤ C k ∧ C k < 1 := fun _ ↦ by dsimp [c, C]; norm_num
  have hbilip : ∀ (k : Fin 3) (t₁ : ℝ), t₁ ∈ Icc (x 0) (x (Fin.last 3)) →
      ∀ (t₂ : ℝ), t₂ ∈ Icc (x 0) (x (Fin.last 3)) → ∀ z₁ z₂ : ℂ,
        c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
          |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ∧
        |fifSubMap x k t₁ - fifSubMap x k t₂| +
            ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ ≤
          C k * (|t₁ - t₂| + ‖z₁ - z₂‖) := fun k t₁ ht₁ t₂ ht₂ z₁ z₂ ↦ by
    have ha : fifScaleCoeff x k = 1 / 3 := by
      rw [fifScaleCoeff_apply]; dsimp [x, Fin.last]; push_cast; ring
    have hfst : |fifSubMap x k t₁ - fifSubMap x k t₂| = (1 / 3 : ℝ) * |t₁ - t₂| := by
      rw [fifSubMap_apply, fifSubMap_apply,
        show fifScaleCoeff x k * t₁ + fifShiftCoeff x k -
          (fifScaleCoeff x k * t₂ + fifShiftCoeff x k) = fifScaleCoeff x k * (t₁ - t₂) by ring,
        abs_mul, ha, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hq_norm : ‖α₀ * (b t₁ - b t₂)‖ ≤ (1 / 40 : ℝ) * |t₁ - t₂| := by
      rw [norm_mul, hα₀_norm]; linarith [hb_lip t₁ ht₁ t₂ ht₂]
    have hvert_eq : alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂ =
        α₀ * (z₁ - z₂) - α₀ * (b t₁ - b t₂) := by simp only [alphaFractalVertical_apply, f, α]; ring
    have hvert_hi : ‖alphaFractalVertical x f b α k t₁ z₁ -
        alphaFractalVertical x f b α k t₂ z₂‖ ≤
        (1 / 2 : ℝ) * ‖z₁ - z₂‖ + (1 / 40 : ℝ) * |t₁ - t₂| := by
      rw [hvert_eq]
      have htri := norm_sub_le (α₀ * (z₁ - z₂)) (α₀ * (b t₁ - b t₂))
      rw [norm_mul, hα₀_norm] at htri; linarith
    have hvert_lo : (1 / 4 : ℝ) * ‖z₁ - z₂‖ - (1 / 80 : ℝ) * |t₁ - t₂| ≤
        ‖alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂‖ := by
      have htri := norm_sub_norm_le (α₀ * (z₁ - z₂)) (α₀ * (b t₁ - b t₂))
      rw [← hvert_eq, norm_mul, hα₀_norm] at htri
      linarith [norm_nonneg
        (alphaFractalVertical x f b α k t₁ z₁ - alphaFractalVertical x f b α k t₂ z₂)]
    have hdt : 0 ≤ |t₁ - t₂| := abs_nonneg _
    have hlo : c k * (|t₁ - t₂| + ‖z₁ - z₂‖) ≤
        (1 / 3 : ℝ) * |t₁ - t₂| + ((1 / 4 : ℝ) * ‖z₁ - z₂‖ - (1 / 80 : ℝ) * |t₁ - t₂|) := by
      dsimp [c]; linarith
    have hhi : (1 / 3 : ℝ) * |t₁ - t₂| + ((1 / 2 : ℝ) * ‖z₁ - z₂‖ + (1 / 40 : ℝ) * |t₁ - t₂|) ≤
        C k * (|t₁ - t₂| + ‖z₁ - z₂‖) := by dsimp [C]; linarith
    exact ⟨hlo.trans (by rw [← hfst]; exact add_le_add le_rfl hvert_lo),
      le_trans (by rw [hfst]; exact add_le_add le_rfl hvert_hi) hhi⟩
  have hcard : 2 ≤ Fintype.card (Fin 3) := by norm_num
  obtain ⟨r, ⟨hr_sum, hr_pos⟩, _⟩ :=
    existsUnique_sum_rpow_eq_one hcard fun k ↦ ⟨(hcC k).1, (hcC k).2.1.trans_lt (hcC k).2.2⟩
  obtain ⟨R, ⟨hR_sum, _⟩, _⟩ :=
    existsUnique_sum_rpow_eq_one hcard fun k ↦ ⟨(hcC k).1.trans_le (hcC k).2.1, (hcC k).2.2⟩
  obtain ⟨hdim_lo, hdim_hi⟩ := dimH_graphOn_alphaFractal_bounds hdata hcC hbilip hr_sum hR_sum
  have hbf : ∃ t ∈ Icc (x 0) (x (Fin.last 3)), b t ≠ f t :=
    ⟨1 / 2, by rw [hx0, hx3]; norm_num, fun h0 ↦ by
      have hre := congrArg Complex.re h0; norm_num [b, f] at hre⟩
  have him : ∀ k : Fin 3, (α k 0).im ≠ 0 := fun _ ↦ by norm_num [α, α₀]
  have hne : alphaFractal hdata ≠ f := fun heq ↦ by
    have ht1 : (1 / 3 : ℝ) ∈ Icc (x 0) (x (Fin.last 3)) := by rw [hx0, hx3]; norm_num
    have hsub : fifSubMap x 0 (1 / 3) = 1 / 9 := by
      rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]; norm_num [x, Fin.last]
    have heval := alphaFractal_fifSubMap hdata 0 ht1; rw [hsub, heq] at heval
    have him0 := congrArg Complex.im heval; norm_num [f, b, α, α₀] at him0
  exact ⟨x, f, b, α, hdata, c, C, r, R, hx0, hx3, hbf, him, hne, hcC, hbilip,
    hr_pos, hr_sum, hR_sum, hdim_lo, hdim_hi⟩

end ConcreteWitness
end Dynamics
end Papers.arxiv_2204_03622
end
