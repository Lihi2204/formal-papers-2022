module

public import Papers.arxiv_2212_14123.Embedding

/-!
# Comparing Intrinsic and Joint-Embedding Gromov-Monge Distances

Formalizes the general lower bound `(1 / 2) * GM_p(X, Y) ≤ GM_p^{em}(X, Y)` for `p ∈ [1, ∞]` and
exact equality `(1 / 2) * GM_∞(X, Y) = GM_∞^{em}(X, Y)` (`Theorem 5`), together with discrete
`{0, 1}`-simplex families `Δ_n` proving failure of bi-Lipschitz equivalence for `1 ≤ p < ∞`
(`Example 4.1`) and tightness of the constant `1 / 2` (`Example 4.2` and `Remark 4.3`).

## Main declarations

- `Papers.«arxiv-2212.14123».half_mul_gmEDist_le_gmEmbedEDist`,
  `Papers.«arxiv-2212.14123».half_mul_gwEDist_le_gwEmbedEDist`,
  `Papers.«arxiv-2212.14123».half_mul_gmEDist_top_eq_gmEmbedEDist_top`,
  `Papers.«arxiv-2212.14123».DiscreteSimplex`, `Papers.«arxiv-2212.14123».discreteSimplexMM`,
  `Papers.«arxiv-2212.14123».not_biLipschitz_gmEDist_gmEmbedEDist`,
  `Papers.«arxiv-2212.14123».exists_mul_gmEmbedEDist_lt_gmEDist_discreteSimplexMM_point`,
  `Papers.«arxiv-2212.14123».exists_mul_gwEmbedEDist_lt_gwEDist_discreteSimplexMM_point`.

## Source correspondence

- Section (`\label{sec:em_GM}`, Subsection *Comparing Gromov-Monge Distances*):
  `\label{thm:gromov_monge_reformulation}` (`\label{eqn:gromov_monge_reformulation_1}`,
  `\label{eqn:gromov_monge_reformulation_2}`), `\label{examp:no_lipschitz_bound}`,
  `\label{exmp:tightness}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Comparing Intrinsic and Embedding Gromov-Monge and Gromov-Wasserstein Distances -/

private theorem le_two_mul_iff_half_mul_le {a b : ℝ≥0∞} :
    a ≤ 2 * b ↔ (1 / 2 : ℝ≥0∞) * a ≤ b := by
  constructor <;> intro h
  · calc (1 / 2 : ℝ≥0∞) * a ≤ (1 / 2 : ℝ≥0∞) * (2 * b) := mul_le_mul_right h (1 / 2)
      _ = ((1 / 2 : ℝ≥0∞) * 2) * b := (mul_assoc _ _ _).symm
      _ = b := by rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · calc a = 2 * ((1 / 2 : ℝ≥0∞) * a) := by
          rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
      _ ≤ 2 * b := mul_le_mul_right h 2

/-- Pointwise triangle-inequality distortion bound for any metric coupling `f`. -/
private theorem edist_dist_le_isMetricCoupling {M : Type u} {N : Type v} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f) (x x' : M)
    (y y' : N) : edist (dist x x') (dist y y') ≤ f x y + f x' y' := by
  by_cases hx : f x y = ⊤
  · simp [hx]
  by_cases hx' : f x' y' = ⊤
  · simp [hx']
  have h1 : edist x x' ≤ (f x y + edist y y') + f x' y' :=
    (hf.edist_left_le x x' y').trans (add_le_add (hf.le_add_edist_right x y' y) le_rfl)
  have h2 : edist y y' ≤ f x y + (edist x x' + f x' y') :=
    (hf.edist_right_le x y y').trans (add_le_add le_rfl (hf.le_edist_add_left x x' y'))
  have hfin1 : f x y + edist y y' + f x' y' ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hx, edist_ne_top y y'⟩, hx'⟩
  have hfin2 : f x y + (edist x x' + f x' y') ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hx, ENNReal.add_ne_top.mpr ⟨edist_ne_top x x', hx'⟩⟩
  have hr1 := ENNReal.toReal_mono hfin1 h1
  have hr2 := ENNReal.toReal_mono hfin2 h2
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hx, edist_ne_top y y'⟩) hx',
    ENNReal.toReal_add hx (edist_ne_top y y'), ← dist_edist, ← dist_edist] at hr1
  rw [ENNReal.toReal_add hx (ENNReal.add_ne_top.mpr ⟨edist_ne_top x x', hx'⟩),
    ENNReal.toReal_add (edist_ne_top x x') hx', ← dist_edist, ← dist_edist] at hr2
  have habs : |dist x x' - dist y y'| ≤ (f x y).toReal + (f x' y').toReal :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hx',
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal habs

private theorem couplingDistortion_le_two_mul_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M : PolishMetricMeasureSpace.{u}} {N : PolishMetricMeasureSpace.{v}}
    {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {π : Measure (M × N)} (hπ : TauCeti.IsCoupling π M.mu N.mu) :
    couplingDistortion p M N π ≤ 2 * eLpNorm (fun z ↦ f z.1 z.2) p π := by
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let g : M × N → ℝ≥0∞ := fun z ↦ f z.1 z.2
  have hmg : Measurable g := hf.continuous.measurable
  have hmD : Measurable (fun q : (M × N) × (M × N) ↦
      edist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2)) :=
    (continuous_edist.comp ((continuous_dist.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk
      (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))))).measurable
  have hprod := TauCeti.isCoupling_prod π π
  calc couplingDistortion p M N π
      = eLpNorm (fun q : (M × N) × (M × N) ↦
          edist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2)) p (π.prod π) := by
        rw [couplingDistortion_def, TauCeti.gromovWassersteinDistortion_def]
    _ ≤ eLpNorm ((g ∘ Prod.fst) + (g ∘ Prod.snd)) p (π.prod π) :=
        eLpNorm_mono_eNorm hmD.aestronglyMeasurable fun q ↦ by
          simpa only [Pi.add_apply, Function.comp_apply, eNorm_eq_self, g] using
            edist_dist_le_isMetricCoupling hf q.1.1 q.2.1 q.1.2 q.2.2
    _ ≤ eLpNorm (g ∘ Prod.fst) p (π.prod π) +
          eLpNorm (g ∘ Prod.snd) p (π.prod π) := eLpNorm_add_le hp
    _ = 2 * eLpNorm g p π := by
        rw [eLpNorm_comp_measurePreserving hmg.aestronglyMeasurable hprod.measurePreserving_fst,
          eLpNorm_comp_measurePreserving hmg.aestronglyMeasurable hprod.measurePreserving_snd,
          two_mul]

/-- For any Polish metric measure spaces `M` and `N` and `1 ≤ p` (including `p = ⊤`),
`GM_p(M, N) ≤ 2 * GM_p^{em}(M, N)`. -/
theorem gmEDist_le_two_mul_gmEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) :
    gmEDist p M N ≤ 2 * gmEmbedEDist p M N := by
  rw [le_two_mul_iff_half_mul_le, gmEmbedEDist_eq_iInf_isMetricCoupling]
  refine le_iInf₂ fun f hf ↦ le_iInf₂ fun φ hφ ↦ le_two_mul_iff_half_mul_le.mp ?_
  calc gmEDist p M N ≤ mapDistortion p M N φ := gmEDist_le (X := M) (Y := N) hφ
    _ ≤ 2 * eLpNorm (fun z : M × N ↦ f z.1 z.2) p (TauCeti.graphPlan φ M.mu) :=
        couplingDistortion_le_two_mul_eLpNorm hp hf (TauCeti.isCoupling_graphPlan hφ.hasLaw)
    _ = 2 * eLpNorm (fun x ↦ f x (φ x)) p M.mu := by
        rw [TauCeti.graphPlan_def, eLpNorm_map_measure hf.continuous.aestronglyMeasurable
          (measurable_id'.prodMk hφ.measurable).aemeasurable]; rfl

/-- For any Polish metric measure spaces `M` and `N` and `1 ≤ p` (including `p = ⊤`),
`(1 / 2) * GM_p(M, N) ≤ GM_p^{em}(M, N)`. -/
theorem half_mul_gmEDist_le_gmEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) :
    (1 / 2 : ℝ≥0∞) * gmEDist p M N ≤ gmEmbedEDist p M N :=
  le_two_mul_iff_half_mul_le.mp (gmEDist_le_two_mul_gmEmbedEDist hp M N)

/-- For any Polish metric measure spaces `M` and `N` and `1 ≤ p` (including `p = ⊤`),
`GW_p(M, N) ≤ 2 * GW_p^{em}(M, N)`. -/
theorem gwEDist_le_two_mul_gwEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) :
    gwEDist p M N ≤ 2 * gwEmbedEDist p M N := by
  rw [le_two_mul_iff_half_mul_le, gwEmbedEDist_eq_sturmEDist]
  exact TauCeti.le_sturmEDist fun _ hf _ hπ ↦ le_two_mul_iff_half_mul_le.mp <|
    (gwEDist_le (X := M) (Y := N) hπ).trans (couplingDistortion_le_two_mul_eLpNorm hp hf hπ)

/-- For any Polish metric measure spaces `M` and `N` and `1 ≤ p` (including `p = ⊤`),
`(1 / 2) * GW_p(M, N) ≤ GW_p^{em}(M, N)`. -/
theorem half_mul_gwEDist_le_gwEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) :
    (1 / 2 : ℝ≥0∞) * gwEDist p M N ≤ gwEmbedEDist p M N :=
  le_two_mul_iff_half_mul_le.mp (gwEDist_le_two_mul_gwEmbedEDist hp M N)

/-- At `p = ⊤`, the intrinsic and joint-embedding Gromov-Monge distances satisfy the exact
identity `(1 / 2) * GM_∞(M, N) = GM_∞^{em}(M, N)`. -/
theorem half_mul_gmEDist_top_eq_gmEmbedEDist_top (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    (1 / 2 : ℝ≥0∞) * gmEDist ⊤ M N = gmEmbedEDist ⊤ M N := by
  refine le_antisymm (half_mul_gmEDist_le_gmEmbedEDist le_top M N) ?_
  suffices h2 : 2 * gmEmbedEDist ⊤ M N ≤ gmEDist ⊤ M N by
    calc gmEmbedEDist ⊤ M N
        = ((1 / 2 : ℝ≥0∞) * 2) * gmEmbedEDist ⊤ M N := by
          rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ (1 / 2 : ℝ≥0∞) * gmEDist ⊤ M N := by rw [mul_assoc]; exact mul_le_mul_right h2 _
  refine le_gmEDist fun φ₀ hφ₀ ↦ ?_
  by_cases hd : mapDistortion ⊤ M N φ₀ = ⊤
  · rw [hd]; exact le_top
  let r : ℝ := (mapDistortion ⊤ M N φ₀).toReal / 2
  have hr0 : 0 ≤ r := div_nonneg ENNReal.toReal_nonneg zero_le_two
  have h2r : 2 * r = (mapDistortion ⊤ M N φ₀).toReal := by dsimp [r]; ring
  let π₀ : Measure (M × N) := TauCeti.graphPlan φ₀ M.mu
  let S := ↥(π₀.support)
  have hS : ∀ p₁ p₂ : S, |dist p₁.1.1 p₂.1.1 - dist p₁.1.2 p₂.1.2| ≤ 2 * r := fun p₁ p₂ ↦ by
    have hsup : edist (dist p₁.1.1 p₂.1.1) (dist p₁.1.2 p₂.1.2) ≤ mapDistortion ⊤ M N φ₀ := by
      have hmem : (p₁.1, p₂.1) ∈ π₀.support ×ˢ π₀.support := ⟨p₁.2, p₂.2⟩
      rw [mapDistortion_def, PolishMetricMeasureSpace.couplingDistortion_top_eq_iSup_support]
      exact le_biSup (fun q : (M × N) × (M × N) ↦ edist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2)) hmem
    have htr := ENNReal.toReal_mono hd hsup
    rwa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _), ← h2r] at htr
  let f : M → N → ℝ≥0∞ := fun x y ↦ ⨅ q : S, (edist x q.1.1 + ENNReal.ofReal r + edist q.1.2 y)
  have hofR (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd' : 0 ≤ d) :
      ENNReal.ofReal ((a + r + b) + (c + r + d)) =
        (ENNReal.ofReal a + ENNReal.ofReal r + ENNReal.ofReal b) +
          (ENNReal.ofReal c + ENNReal.ofReal r + ENNReal.ofReal d) := by
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg ha hr0) hb) (add_nonneg (add_nonneg hc hr0) hd'),
      ENNReal.ofReal_add (add_nonneg ha hr0) hb, ENNReal.ofReal_add ha hr0,
      ENNReal.ofReal_add (add_nonneg hc hr0) hd', ENNReal.ofReal_add hc hr0]
  have hf : TauCeti.IsMetricCoupling f := by
    refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_, fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
    · rw [ENNReal.add_iInf]; refine iInf_mono fun q ↦ ?_
      calc edist x q.1.1 + ENNReal.ofReal r + edist q.1.2 y
          ≤ (edist x x' + edist x' q.1.1) + ENNReal.ofReal r + edist q.1.2 y := by
            gcongr; exact edist_triangle x x' q.1.1
        _ = edist x x' + (edist x' q.1.1 + ENNReal.ofReal r + edist q.1.2 y) := by ac_rfl
    · rw [ENNReal.iInf_add]; refine iInf_mono fun q ↦ ?_
      calc edist x q.1.1 + ENNReal.ofReal r + edist q.1.2 y
          ≤ edist x q.1.1 + ENNReal.ofReal r + (edist q.1.2 y' + edist y' y) := by
            gcongr; exact edist_triangle q.1.2 y' y
        _ = (edist x q.1.1 + ENNReal.ofReal r + edist q.1.2 y') + edist y' y := by ac_rfl
    · rw [ENNReal.iInf_add]; refine le_iInf fun q₁ ↦ ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun q₂ ↦ ?_
      have hreal : dist x x' ≤
          (dist x q₁.1.1 + r + dist q₁.1.2 y) + (dist x' q₂.1.1 + r + dist q₂.1.2 y) := by
        linarith [dist_triangle x q₁.1.1 x', dist_triangle q₁.1.1 q₂.1.1 x',
          (abs_sub_le_iff.mp (hS q₁ q₂)).1, dist_triangle_right q₁.1.2 q₂.1.2 y,
          dist_comm q₂.1.1 x']
      simpa only [edist_dist, ← hofR _ _ _ _ dist_nonneg dist_nonneg dist_nonneg dist_nonneg] using
        ENNReal.ofReal_le_ofReal hreal
    · rw [ENNReal.iInf_add]; refine le_iInf fun q₁ ↦ ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun q₂ ↦ ?_
      have hreal : dist y y' ≤
          (dist x q₁.1.1 + r + dist q₁.1.2 y) + (dist x q₂.1.1 + r + dist q₂.1.2 y') := by
        linarith [dist_triangle y q₁.1.2 y', dist_triangle q₁.1.2 q₂.1.2 y',
          (abs_sub_le_iff.mp (hS q₁ q₂)).2, dist_triangle_left q₁.1.1 q₂.1.1 x,
          dist_comm y q₁.1.2]
      simpa only [edist_dist, ← hofR _ _ _ _ dist_nonneg dist_nonneg dist_nonneg dist_nonneg] using
        ENNReal.ofReal_le_ofReal hreal
  have hae : ∀ᵐ x ∂M.mu, (x, φ₀ x) ∈ π₀.support :=
    TauCeti.ae_of_ae_graphPlan hφ₀.aemeasurable Measure.support_mem_ae
  have hm_fφ : Measurable (fun x : M ↦ f x (φ₀ x)) :=
    hf.continuous.measurable.comp (measurable_id.prodMk hφ₀.measurable)
  have hnorm : eLpNorm (fun x ↦ f x (φ₀ x)) ⊤ M.mu ≤ ENNReal.ofReal r := by
    rw [eLpNorm_exponent_top hm_fφ.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun x hx ↦ ?_)
    simpa only [eNorm_eq_self, edist_self, zero_add, add_zero] using
      iInf_le (fun q : S ↦ edist x q.1.1 + ENNReal.ofReal r + edist q.1.2 (φ₀ x)) ⟨(x, φ₀ x), hx⟩
  calc 2 * gmEmbedEDist ⊤ M N ≤ 2 * ENNReal.ofReal r :=
        mul_le_mul_right ((gmEmbedEDist_le_of_isMetricCoupling hf hφ₀).trans hnorm) 2
    _ = ENNReal.ofReal (2 * r) := by rw [ENNReal.ofReal_mul zero_le_two]; norm_num
    _ = mapDistortion ⊤ M N φ₀ := by rw [h2r, ENNReal.ofReal_toReal hd]

/-- Equivalent form `GM_∞(M, N) = 2 * GM_∞^{em}(M, N)` at `p = ⊤`. -/
theorem gmEDist_top_eq_two_mul_gmEmbedEDist_top (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    gmEDist ⊤ M N = 2 * gmEmbedEDist ⊤ M N := by
  rw [← half_mul_gmEDist_top_eq_gmEmbedEDist_top, ← mul_assoc, one_div,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-! ### Discrete Simplices, Failure of Bi-Lipschitz Equivalence, and Tightness of `1 / 2` -/

/-- The discrete `n`-simplex carrier `{0, …, n - 1}` equipped with the `{0, 1}` metric
`dist i j = if i = j then 0 else 1`. -/
def DiscreteSimplex (n : ℕ) : Type := Fin n

namespace DiscreteSimplex

/-- Canonical equivalence between `Fin n` and `DiscreteSimplex n`. -/
def ofFin {n : ℕ} : Fin n ≃ DiscreteSimplex n := Equiv.refl (Fin n)

/-- Decidable equality on `DiscreteSimplex n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (DiscreteSimplex n) :=
  fun i j ↦ decidable_of_iff (ofFin.symm i = ofFin.symm j) ofFin.symm.injective.eq_iff

/-- Finite enumeration of `DiscreteSimplex n`. -/
instance instFintype (n : ℕ) : Fintype (DiscreteSimplex n) := Fintype.ofEquiv (Fin n) ofFin

/-- Nonemptiness of `DiscreteSimplex n` for `n ≥ 1`. -/
instance instNonempty (n : ℕ) [NeZero n] : Nonempty (DiscreteSimplex n) :=
  ⟨ofFin ⟨0, NeZero.pos n⟩⟩

@[simp]
theorem card (n : ℕ) : Fintype.card (DiscreteSimplex n) = n :=
  (Fintype.card_congr ofFin.symm).trans (Fintype.card_fin n)

/-- The `{0, 1}` discrete metric on `DiscreteSimplex n`. -/
instance instMetricSpace (n : ℕ) : MetricSpace (DiscreteSimplex n) where
  dist i j := if i = j then 0 else 1
  dist_self _ := by simp
  dist_comm _ _ := by split_ifs <;> subst_vars <;> simp_all
  dist_triangle _ _ _ := by split_ifs <;> subst_vars <;> norm_num at *
  eq_of_dist_eq_zero h := by by_contra hne; simp [hne] at h

theorem dist_eq {n : ℕ} (i j : DiscreteSimplex n) : dist i j = if i = j then 0 else 1 := rfl

theorem dist_of_ne {n : ℕ} {i j : DiscreteSimplex n} (h : i ≠ j) : dist i j = 1 := by
  simp [dist_eq, h]

theorem edist_eq {n : ℕ} (i j : DiscreteSimplex n) : edist i j = if i = j then 0 else 1 := by
  rw [edist_dist, dist_eq]; split_ifs <;> simp

theorem edist_of_ne {n : ℕ} {i j : DiscreteSimplex n} (h : i ≠ j) : edist i j = 1 := by
  simp [edist_eq, h]

theorem edist_le_one {n : ℕ} (i j : DiscreteSimplex n) : edist i j ≤ 1 := by
  rw [edist_eq]; split_ifs <;> simp

/-- The `{0, 1}` metric on `DiscreteSimplex n` induces the discrete topology. -/
instance instDiscreteTopology (n : ℕ) : DiscreteTopology (DiscreteSimplex n) := by
  rw [discreteTopology_iff_isOpen_singleton]; intro i
  have hball : ({i} : Set (DiscreteSimplex n)) = Metric.ball i (1 / 2) := by
    ext j; simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_eq]
    split_ifs with h
    · exact ⟨fun _ ↦ by norm_num, fun _ ↦ h⟩
    · exact ⟨fun h' ↦ False.elim (h h'), fun h' ↦ by norm_num at h'⟩
  exact hball ▸ Metric.isOpen_ball

/-- Borel measurable structure on `DiscreteSimplex n`. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (DiscreteSimplex n) :=
  borel (DiscreteSimplex n)

/-- `DiscreteSimplex n` carries its Borel sigma-algebra. -/
instance instBorelSpace (n : ℕ) : BorelSpace (DiscreteSimplex n) := ⟨rfl⟩

end DiscreteSimplex

/-- Uniform measure on `DiscreteSimplex n` is a probability measure for `n ≥ 1`. -/
instance DiscreteSimplex.instIsProbUniform (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (DiscreteSimplex n))) :=
  ⟨by
    classical
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true_of_mem, implies_true]
    exact ENNReal.div_self
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr Finset.univ_nonempty))
      (ENNReal.natCast_ne_top _)⟩

/-- The uniform discrete `n`-simplex metric measure space `Δ_n` on `DiscreteSimplex n` with
`{0, 1}` metric and uniform probability measure assigning weight `1 / n` to each point. -/
@[reducible] def discreteSimplexMM (n : ℕ) [NeZero n] : PolishMetricMeasureSpace.{0} :=
  let μ : Measure (DiscreteSimplex n) :=
    Measure.uniformOfFinset (Finset.univ : Finset (DiscreteSimplex n))
  have _ : IsProbabilityMeasure μ := DiscreteSimplex.instIsProbUniform n
  have _ : μ.IsOpenPosMeasure := ⟨fun U _ ⟨v, hv⟩ ↦ by
    have hvpos : μ {v} ≠ 0 := by simp [μ, Measure.uniformOfFinset_apply_singleton]
    exact ne_of_gt ((pos_iff_ne_zero.mpr hvpos).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr hv)))⟩
  { Carrier := DiscreteSimplex n, mu := μ }

theorem discreteSimplexMM_mu_apply (n : ℕ) [NeZero n] (s : Set (DiscreteSimplex n))
    [DecidablePred (· ∈ s)] :
    (discreteSimplexMM n).mu s = ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) / n := by
  change Measure.uniformOfFinset (Finset.univ : Finset (DiscreteSimplex n)) s = _
  rw [Measure.uniformOfFinset_apply, Finset.card_univ, DiscreteSimplex.card]
  congr 2; congr 1; ext; simp

/-- Each point of `discreteSimplexMM n` carries probability mass `1 / n`. -/
theorem discreteSimplexMM_mu_singleton (n : ℕ) [NeZero n] (i : DiscreteSimplex n) :
    (discreteSimplexMM n).mu {i} = (n : ℝ≥0∞)⁻¹ := by
  change Measure.uniformOfFinset (Finset.univ : Finset (DiscreteSimplex n)) {i} = _
  simp [Measure.uniformOfFinset_apply_singleton]

private theorem lintegral_prod_discreteSimplexMM (m : ℕ) [NeZero m]
    (g : DiscreteSimplex m × DiscreteSimplex m → ℝ≥0∞) :
    ∫⁻ q, g q ∂((discreteSimplexMM m).mu.prod (discreteSimplexMM m).mu) =
      (∑ q, g q) * ((m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹) := by
  rw [lintegral_fintype]
  have hsing : ∀ q : DiscreteSimplex m × DiscreteSimplex m,
      ((discreteSimplexMM m).mu.prod (discreteSimplexMM m).mu) {q} =
        (m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹ := fun ⟨i₁, i₂⟩ ↦ by
    have hrect : ({(i₁, i₂)} : Set (DiscreteSimplex m × DiscreteSimplex m)) = {i₁} ×ˢ {i₂} := by
      ext ⟨a, b⟩; simp [Prod.ext_iff]
    rw [hrect, Measure.prod_prod, discreteSimplexMM_mu_singleton, discreteSimplexMM_mu_singleton]
  simp_rw [hsing, ← Finset.sum_mul]

/-- `discreteSimplexMM n` has finite `p`-size for all `n ≥ 1` and all exponents `p`. -/
theorem hasFiniteSize_discreteSimplexMM (n : ℕ) [NeZero n] (p : ℝ≥0∞) :
    HasFiniteSize p (discreteSimplexMM n) := by
  rw [hasFiniteSize_iff]
  have hb : ∀ q : DiscreteSimplex n × DiscreteSimplex n,
      edist ((discreteSimplexMM n).toMeasureNetwork.omega q) 0 ≤ 1 := fun ⟨i, j⟩ ↦ by
    rw [PolishMetricMeasureSpace.toMeasureNetwork_omega]; dsimp only
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← edist_dist]
    exact DiscreteSimplex.edist_le_one i j
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [netSize_top]; exact (iSup_le hb).trans_lt ENNReal.one_lt_top
  · rw [netSize_of_ne_top hp_top, TauCeti.gromovWassersteinSize_def]
    have hm : AEStronglyMeasurable
        (fun q : DiscreteSimplex n × DiscreteSimplex n ↦
          edist ((discreteSimplexMM n).toMeasureNetwork.omega q) 0)
        ((discreteSimplexMM n).mu.prod (discreteSimplexMM n).mu) :=
      (measurable_of_countable _).aestronglyMeasurable
    refine ((eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_).trans_lt ENNReal.one_lt_top
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (.of_forall fun q ↦ by simpa only [eNorm_eq_self] using hb q)

/-- For all `n ≥ 1` (`[NeZero n]`) and `1 ≤ p` (including `p = ⊤`),
`1 / 4 ≤ GW_p^{em}(Δ_{2n}, Δ_n)`. -/
theorem one_fourth_le_gwEmbedEDist_discreteSimplexMM (n : ℕ) [NeZero n] {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    (1 / 4 : ℝ≥0∞) ≤ gwEmbedEDist p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) := by
  refine le_trans ?_ (gwEmbedEDist_mono_exponent hp _ _)
  rw [gwEmbedEDist_eq_sturmEDist]
  refine TauCeti.le_sturmEDist fun f hf π hπ ↦ ?_
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun q : DiscreteSimplex (2 * n) × DiscreteSimplex n ↦ f q.1 q.2)
      π := hf.continuous.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]; simp only [eNorm_eq_self]
  classical
  let A : Finset (DiscreteSimplex (2 * n)) :=
    Finset.univ.filter fun i ↦ ∃ j : DiscreteSimplex n, f i j < 1 / 2
  have hcard : A.card ≤ n := by
    let g : DiscreteSimplex (2 * n) → DiscreteSimplex n := fun i ↦
      if hi : i ∈ A then (Finset.mem_filter.mp hi).2.choose
      else Classical.arbitrary (DiscreteSimplex n)
    have hinj : Set.InjOn g A := fun i₁ hi₁ i₂ hi₂ hgi ↦ by
      have hi₁' : i₁ ∈ A := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ A := Finset.mem_coe.mp hi₂
      have h1 : f i₁ (g i₁) < 1 / 2 := by
        simp only [g, hi₁', dite_true]; exact (Finset.mem_filter.mp hi₁').2.choose_spec
      have h2 : f i₂ (g i₁) < 1 / 2 := by
        rw [hgi]; simp only [g, hi₂', dite_true]; exact (Finset.mem_filter.mp hi₂').2.choose_spec
      by_contra hne
      have htri : (1 : ℝ≥0∞) ≤ f i₁ (g i₁) + f i₂ (g i₁) := by
        simpa only [DiscreteSimplex.edist_of_ne hne] using hf.edist_left_le i₁ i₂ (g i₁)
      have hsum : f i₁ (g i₁) + f i₂ (g i₁) < 1 :=
        (ENNReal.add_lt_add h1 h2).trans_eq (by rw [one_div, ENNReal.inv_two_add_inv_two])
      exact (htri.trans_lt hsum).false
    exact (Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
      (by rw [Finset.card_univ, DiscreteSimplex.card])
  let B : Set (DiscreteSimplex (2 * n) × DiscreteSimplex n) := {q | f q.1 q.2 < 1 / 2}
  have hB_meas : MeasurableSet B := (isOpen_discrete B).measurableSet
  have hπB : π B ≤ 1 / 2 := by
    have hsub : B ⊆ (A : Set (DiscreteSimplex (2 * n))) ×ˢ Set.univ := fun ⟨i, j⟩ hij ↦
      ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hij⟩⟩), trivial⟩
    have hfilt : (Finset.univ.filter (· ∈ (A : Set (DiscreteSimplex (2 * n))))) = A := by
      ext i; simp
    calc π B ≤ π ((A : Set (DiscreteSimplex (2 * n))) ×ˢ Set.univ) := measure_mono hsub
      _ = (discreteSimplexMM (2 * n)).mu (A : Set _) :=
          hπ.measure_prod_univ (isOpen_discrete _).measurableSet
      _ = (A.card : ℝ≥0∞) / (2 * n : ℕ) := by rw [discreteSimplexMM_mu_apply, hfilt]
      _ ≤ (n : ℝ≥0∞) / ((2 : ℝ≥0∞) * n) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
      _ = 1 / 2 := by
          have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          rw [div_eq_mul_inv, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
            ← mul_assoc, mul_comm (n : ℝ≥0∞) (2 : ℝ≥0∞)⁻¹, mul_assoc,
            ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n), mul_one, one_div]
  have hπBc : (1 / 2 : ℝ≥0∞) ≤ π Bᶜ := by
    have huniv : π B + π Bᶜ = 1 := by rw [measure_add_measure_compl hB_meas, measure_univ]
    have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by rw [one_div, ENNReal.inv_two_add_inv_two]
    refine (ENNReal.add_le_add_iff_left (measure_ne_top π B)).mp ?_
    calc π B + 1 / 2 ≤ 1 / 2 + 1 / 2 := add_le_add hπB le_rfl
      _ = π B + π Bᶜ := hhalf.trans huniv.symm
  have hB_compl : Bᶜ = {q | (1 / 2 : ℝ≥0∞) ≤ f q.1 q.2} := by ext q; simp [B]
  have hquarter : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [one_div, one_div, h4, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  calc (1 / 4 : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) * π {q | (1 / 2 : ℝ≥0∞) ≤ f q.1 q.2} := by
        rw [hquarter, ← hB_compl]; exact mul_le_mul_right hπBc _
    _ ≤ ∫⁻ q, f q.1 q.2 ∂π := mul_meas_ge_le_lintegral₀ hm.aemeasurable (1 / 2)

/-- For all `n ≥ 1` (`[NeZero n]`) and `1 ≤ p` (including `p = ⊤`),
`1 / 4 ≤ GM_p^{em}(Δ_{2n}, Δ_n)`. -/
theorem one_fourth_le_gmEmbedEDist_discreteSimplexMM (n : ℕ) [NeZero n] {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    (1 / 4 : ℝ≥0∞) ≤ gmEmbedEDist p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) :=
  (one_fourth_le_gwEmbedEDist_discreteSimplexMM n hp).trans (gwEmbedEDist_le_gmEmbedEDist p _ _)

/-- Every transport map from `Δ_{2n}` to `Δ_n` is `2`-to-`1`. -/
private theorem card_fiber_eq_two_of_measurePreserving {n : ℕ} [NeZero n]
    {φ : DiscreteSimplex (2 * n) → DiscreteSimplex n}
    (hφ : MeasurePreserving φ (discreteSimplexMM (2 * n)).mu (discreteSimplexMM n).mu)
    (j : DiscreteSimplex n) :
    (Finset.univ.filter fun i ↦ φ i = j).card = 2 := by
  classical
  have hmap := congrArg (fun m : Measure (DiscreteSimplex n) ↦ m {j}) hφ.map_eq
  rw [Measure.map_apply hφ.measurable (measurableSet_singleton j),
    discreteSimplexMM_mu_apply, discreteSimplexMM_mu_singleton] at hmap
  have hfilt : (Finset.univ.filter fun i : DiscreteSimplex (2 * n) ↦ i ∈ φ ⁻¹' {j}) =
      Finset.univ.filter fun i ↦ φ i = j := by ext i; simp
  rw [hfilt, Nat.cast_mul, Nat.cast_ofNat] at hmap
  have h2n0 : ((2 : ℝ≥0∞) * n) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have h2ntop : ((2 : ℝ≥0∞) * n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)
  have hmul := congrArg (· * ((2 : ℝ≥0∞) * n)) hmap
  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel h2n0 h2ntop, mul_one,
    mul_comm (2 : ℝ≥0∞) (n : ℝ≥0∞), ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
    one_mul] at hmul
  exact_mod_cast hmul

/-- For `n ≥ 1` (`[NeZero n]`) and `1 ≤ p < ⊤`,
`GM_p(Δ_{2n}, Δ_n) = (2 * n) ^ (-(1 / p.toReal))`. -/
theorem gmEDist_discreteSimplexMM_two_mul (n : ℕ) [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) :
    gmEDist p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) =
      (2 * n : ℝ≥0∞) ^ (-(1 / p.toReal)) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hcost : ∀ φ : DiscreteSimplex (2 * n) → DiscreteSimplex n,
      MeasurePreserving φ (discreteSimplexMM (2 * n)).mu (discreteSimplexMM n).mu →
      mapDistortion p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) φ =
        (2 * n : ℝ≥0∞) ^ (-(1 / p.toReal)) := fun φ hφ ↦ by
    have hpow : mapDistortion p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) φ ^ p.toReal =
        ((2 * n : ℝ≥0∞))⁻¹ := by
      rw [mapDistortion_rpow_eq_lintegral (X := discreteSimplexMM (2 * n))
        (Y := discreteSimplexMM n) hp0 hp_top hφ.measurable,
        lintegral_prod_discreteSimplexMM, Nat.cast_mul, Nat.cast_ofNat]
      have hterm : ∀ q : DiscreteSimplex (2 * n) × DiscreteSimplex (2 * n),
          edist ((discreteSimplexMM (2 * n)).toMeasureNetwork.omega q)
            ((discreteSimplexMM n).toMeasureNetwork.omega (φ q.1, φ q.2)) ^ p.toReal =
            if q.1 ≠ q.2 ∧ φ q.1 = φ q.2 then 1 else 0 := fun ⟨i₁, i₂⟩ ↦ by
        rw [PolishMetricMeasureSpace.toMeasureNetwork_omega,
          PolishMetricMeasureSpace.toMeasureNetwork_omega]; dsimp only
        rw [DiscreteSimplex.dist_eq, DiscreteSimplex.dist_eq]
        split_ifs <;> simp_all [ENNReal.zero_rpow_of_pos hr]
      simp_rw [hterm]; rw [Finset.sum_boole]
      have hpart : (Finset.univ.filter
          fun q : DiscreteSimplex (2 * n) × DiscreteSimplex (2 * n) ↦
            q.1 ≠ q.2 ∧ φ q.1 = φ q.2) =
          Finset.univ.biUnion fun j : DiscreteSimplex n ↦
            (Finset.univ.filter fun i ↦ φ i = j).offDiag := by
        ext ⟨i₁, i₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_offDiag]
        exact ⟨fun ⟨hne, heq⟩ ↦ ⟨φ i₁, rfl, heq.symm, hne⟩,
          fun ⟨_, hj₁, hj₂, hne⟩ ↦ ⟨hne, hj₁.trans hj₂.symm⟩⟩
      have hcount : (Finset.univ.filter fun q : DiscreteSimplex (2 * n) × DiscreteSimplex (2 * n) ↦
          q.1 ≠ q.2 ∧ φ q.1 = φ q.2).card = 2 * n := by
        rw [hpart, Finset.card_biUnion]
        · have hfib : ∀ j : DiscreteSimplex n,
              (Finset.univ.filter fun i ↦ φ i = j).offDiag.card = 2 := fun j ↦ by
            rw [Finset.offDiag_card, card_fiber_eq_two_of_measurePreserving hφ j]
          simp [hfib, mul_comm]
        · intro j₁ _ j₂ _ hj; simp only [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨i₁, i₂⟩ h₁ h₂
          simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact hj (h₁.1.symm.trans h₂.1)
      have h2n0 : ((2 : ℝ≥0∞) * n) ≠ 0 :=
        mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
      have h2ntop : ((2 : ℝ≥0∞) * n) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)
      rw [hcount, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
        ENNReal.mul_inv_cancel h2n0 h2ntop, one_mul]
    calc mapDistortion p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) φ
        = (mapDistortion p (discreteSimplexMM (2 * n)) (discreteSimplexMM n) φ ^ p.toReal) ^
            (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      _ = (2 * n : ℝ≥0∞) ^ (-(1 / p.toReal)) := by rw [hpow, ENNReal.inv_rpow, ENNReal.rpow_neg]
  let φ₀ : DiscreteSimplex (2 * n) → DiscreteSimplex n := fun i ↦
    DiscreteSimplex.ofFin ⟨(DiscreteSimplex.ofFin.symm i).1 / 2, by
      have hi := (DiscreteSimplex.ofFin.symm i).2; omega⟩
  have hφ₀ : MeasurePreserving φ₀ (discreteSimplexMM (2 * n)).mu (discreteSimplexMM n).mu := by
    refine ⟨measurable_of_countable φ₀, Measure.ext_of_singleton fun j ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable φ₀) (measurableSet_singleton j),
      discreteSimplexMM_mu_apply, discreteSimplexMM_mu_singleton]
    let k := DiscreteSimplex.ofFin.symm j
    let a₀ : DiscreteSimplex (2 * n) := DiscreteSimplex.ofFin ⟨2 * k.1, by omega⟩
    let a₁ : DiscreteSimplex (2 * n) := DiscreteSimplex.ofFin ⟨2 * k.1 + 1, by omega⟩
    have hne_a : a₀ ≠ a₁ := fun h ↦ by
      have h' := congrArg (fun x ↦ (DiscreteSimplex.ofFin.symm x).1) h
      simp only [a₀, a₁, Equiv.symm_apply_apply] at h'; omega
    have hset : (Finset.univ.filter fun i : DiscreteSimplex (2 * n) ↦ i ∈ φ₀ ⁻¹' {j}) =
        {a₀, a₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, ?_⟩
      · have hik : (DiscreteSimplex.ofFin.symm i).1 / 2 = k.1 := by
          simpa [φ₀, k] using congrArg (fun x ↦ (DiscreteSimplex.ofFin.symm x).1) hi
        have hor : (DiscreteSimplex.ofFin.symm i).1 = 2 * k.1 ∨
            (DiscreteSimplex.ofFin.symm i).1 = 2 * k.1 + 1 := by omega
        exact hor.imp (fun h0 ↦ DiscreteSimplex.ofFin.symm.injective (Fin.ext h0))
          (fun h1 ↦ DiscreteSimplex.ofFin.symm.injective (Fin.ext h1))
      · rintro (rfl | rfl) <;>
        · apply DiscreteSimplex.ofFin.symm.injective
          ext; simp only [φ₀, a₀, a₁, k, Equiv.symm_apply_apply]; omega
    rw [hset, Finset.card_pair hne_a, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
      div_eq_mul_inv, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact le_antisymm
    ((gmEDist_le (X := discreteSimplexMM (2 * n)) (Y := discreteSimplexMM n) hφ₀).trans_eq
      (hcost φ₀ hφ₀))
    (le_gmEDist fun φ hφ ↦ (hcost φ hφ).symm.le)

/-- For every finite exponent `1 ≤ p < ⊤`, `gmEDist p` and `gmEmbedEDist p` are not bi-Lipschitz
equivalent: there is no constant `C` such that `gmEmbedEDist p M N ≤ C * gmEDist p M N` for all
Polish metric measure spaces `M` and `N`. -/
theorem not_biLipschitz_gmEDist_gmEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ¬ ∃ C : ℝ≥0, ∀ M N : PolishMetricMeasureSpace.{0},
        gmEmbedEDist p M N ≤ (C : ℝ≥0∞) * gmEDist p M N := by
  rintro ⟨C, hC⟩
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * (C : ℝ) + 1) ^ p.toReal)
  let n : ℕ := m + 1
  have _ : NeZero n := ⟨Nat.succ_ne_zero m⟩
  have hn_gt : (4 * (C : ℝ) + 1) ^ p.toReal < 2 * (n : ℝ) :=
    hm.trans (by dsimp [n]; push_cast; linarith)
  have hbase_pos : 0 < 4 * (C : ℝ) + 1 := by positivity
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have hrpow_lt : 4 * (C : ℝ) + 1 < (2 * (n : ℝ)) ^ (1 / p.toReal) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) hn_gt (one_div_pos.mpr hr)
    rwa [← Real.rpow_mul hbase_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one] at h
  have hdiv_lt : (C : ℝ) * (2 * (n : ℝ)) ^ (-(1 / p.toReal)) < 1 / 4 := by
    rw [Real.rpow_neg h2n_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos h2n_pos _)]
    linarith
  have henn : (C : ℝ≥0∞) * (2 * n : ℝ≥0∞) ^ (-(1 / p.toReal)) < 1 / 4 := by
    have h2n_eq : (2 * n : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ)) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    have hquarter : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp
    rw [h2n_eq, ENNReal.ofReal_rpow_of_pos h2n_pos, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, hquarter]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdiv_lt
  have hle := (one_fourth_le_gmEmbedEDist_discreteSimplexMM n hp).trans
    (hC (discreteSimplexMM (2 * n)) (discreteSimplexMM n))
  rw [gmEDist_discreteSimplexMM_two_mul n hp hp_top] at hle
  exact (hle.trans_lt henn).false

/-- For `n ≥ 1` (`[NeZero n]`) and `1 ≤ p < ⊤`, the intrinsic Gromov-Monge distance from `Δ_n` to
the one-point space `∗` is `(1 - 1 / n) ^ (1 / p.toReal)`. -/
theorem gmEDist_discreteSimplexMM_point (n : ℕ) [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) :
    gmEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} =
      ENNReal.ofReal (1 - 1 / (n : ℝ)) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [gmEDist_point_right]
  have hpow : netSize p (discreteSimplexMM n) ^ p.toReal = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
    rw [netSize_rpow_eq_lintegral hp0 hp_top, lintegral_prod_discreteSimplexMM]
    have hterm : ∀ q : DiscreteSimplex n × DiscreteSimplex n,
        edist ((discreteSimplexMM n).toMeasureNetwork.omega q) 0 ^ p.toReal =
          if q.1 ≠ q.2 then 1 else 0 := fun ⟨i₁, i₂⟩ ↦ by
      rw [PolishMetricMeasureSpace.toMeasureNetwork_omega]; dsimp only
      rw [DiscreteSimplex.dist_eq]; split_ifs <;> simp_all [ENNReal.zero_rpow_of_pos hr]
    simp_rw [hterm]; rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun q : DiscreteSimplex n × DiscreteSimplex n ↦ q.1 ≠ q.2) =
        (Finset.univ : Finset (DiscreteSimplex n)).offDiag := by
      ext ⟨i₁, i₂⟩; simp [Finset.mem_offDiag]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [hfilt, Finset.offDiag_card, Finset.card_univ, DiscreteSimplex.card]
    have hsub : 1 - 1 / (n : ℝ) = ((n * n - n : ℕ) : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
      rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; field_simp
    rw [hsub, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_natCast]
  calc netSize p (discreteSimplexMM n)
      = (netSize p (discreteSimplexMM n) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (1 - 1 / (n : ℝ)) ^ (1 / p.toReal) := by rw [hpow]

/-- For `n ≥ 1` (`[NeZero n]`) and `1 ≤ p < ⊤`, the intrinsic Gromov-Wasserstein distance from
`Δ_n` to the one-point space `∗` is `(1 - 1 / n) ^ (1 / p.toReal)`. -/
theorem gwEDist_discreteSimplexMM_point (n : ℕ) [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) :
    gwEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} =
      ENNReal.ofReal (1 - 1 / (n : ℝ)) ^ (1 / p.toReal) := by
  rw [gwEDist_point_right, ← gmEDist_point_right, gmEDist_discreteSimplexMM_point n hp hp_top]

@[simp] theorem gmEmbedEDist_discreteSimplexMM_one_point (p : ℝ≥0∞) :
    gmEmbedEDist p (discreteSimplexMM 1) PolishMetricMeasureSpace.point.{0} = 0 := by
  let φM : DiscreteSimplex 1 → PolishMetricMeasureSpace.point.{0} := fun _ ↦ ULift.up ()
  have hM : Isometry φM := Isometry.of_dist_eq fun i j ↦ by
    have hij : i = j := DiscreteSimplex.ofFin.symm.injective (Subsingleton.elim _ _)
    subst hij; simp
  have hmap : (discreteSimplexMM 1).mu.map φM = PolishMetricMeasureSpace.point.{0}.mu := by
    refine Measure.ext_of_singleton fun u ↦ ?_
    obtain rfl : u = ULift.up () := Subsingleton.elim _ _
    rw [Measure.map_apply hM.continuous.measurable (measurableSet_singleton _),
      PolishMetricMeasureSpace.point_mu, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    have hpre : φM ⁻¹' {ULift.up ()} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
    rw [hpre, measure_univ]
  refine nonpos_iff_eq_zero.mp ((gmEmbedEDist_le_of_isometry p hM isometry_id).trans_eq ?_)
  rw [hmap, Measure.map_id, mongeEDist_eq_iInf_eLpNorm]
  exact nonpos_iff_eq_zero.mp
    ((iInf₂_le id (MeasurePreserving.id PolishMetricMeasureSpace.point.{0}.mu)).trans_eq (by simp))

@[simp] theorem gwEmbedEDist_discreteSimplexMM_one_point (p : ℝ≥0∞) :
    gwEmbedEDist p (discreteSimplexMM 1) PolishMetricMeasureSpace.point.{0} = 0 :=
  nonpos_iff_eq_zero.mp
    ((gwEmbedEDist_le_gmEmbedEDist p _ _).trans_eq (gmEmbedEDist_discreteSimplexMM_one_point p))

private theorem gmEmbedEDist_discreteSimplexMM_point_le (n : ℕ) [NeZero n] (p : ℝ≥0∞) :
    gmEmbedEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} ≤ 1 / 2 := by
  let f₀ : DiscreteSimplex n → PolishMetricMeasureSpace.point.{0} → ℝ≥0∞ := fun _ _ ↦ 1 / 2
  have hf₀ : TauCeti.IsMetricCoupling f₀ :=
    { le_edist_add_left := fun _ _ _ ↦ le_add_self
      le_add_edist_right := fun _ _ _ ↦ le_self_add
      edist_left_le := fun i i' _ ↦ (DiscreteSimplex.edist_le_one i i').trans_eq
        (by rw [one_div, ENNReal.inv_two_add_inv_two] : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2)
      edist_right_le := fun _ y y' ↦ by simp [Subsingleton.elim y y'] }
  let φ₀ : DiscreteSimplex n → PolishMetricMeasureSpace.point.{0} := fun _ ↦ ULift.up ()
  have hφ₀ : MeasurePreserving φ₀ (discreteSimplexMM n).mu PolishMetricMeasureSpace.point.{0}.mu :=
    ⟨measurable_const, by simp [φ₀]⟩
  refine (gmEmbedEDist_le_of_isMetricCoupling hf₀ hφ₀).trans ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero measurable_const.aestronglyMeasurable]; exact bot_le
  · rw [eLpNorm_const _ hp0 (NeZero.ne _)]; simp

/-- For `2 ≤ n` (`[NeZero n]`) and `1 ≤ p` (including `p = ⊤`),
`GW_p^{em}(Δ_n, ∗) = 1 / 2`. -/
theorem gwEmbedEDist_discreteSimplexMM_point (n : ℕ) [NeZero n] (hn : 2 ≤ n) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    gwEmbedEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} = 1 / 2 := by
  refine le_antisymm
    ((gwEmbedEDist_le_gmEmbedEDist p _ _).trans (gmEmbedEDist_discreteSimplexMM_point_le n p))
    (le_trans ?_ (gwEmbedEDist_mono_exponent hp _ _))
  rw [gwEmbedEDist_eq_sturmEDist]
  refine TauCeti.le_sturmEDist fun f hf π hπ ↦ ?_
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let pt : PolishMetricMeasureSpace.point.{0} := ULift.up ()
  have hm : AEStronglyMeasurable
      (fun q : DiscreteSimplex n × PolishMetricMeasureSpace.point.{0} ↦ f q.1 q.2) π :=
    hf.continuous.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  have hpt : (fun q : DiscreteSimplex n × PolishMetricMeasureSpace.point.{0} ↦ ‖f q.1 q.2‖ₑ) =
      fun q ↦ f q.1 pt := funext fun ⟨_, y⟩ ↦ by simp [Subsingleton.elim y pt]
  rw [hpt, hπ.lintegral_comp_fst (f := fun i ↦ f i pt) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  simp only [discreteSimplexMM, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, DiscreteSimplex.card, ← Finset.sum_mul]
  have hinner_const : ∀ (c : DiscreteSimplex n → ℝ≥0∞),
      (∑ i : DiscreteSimplex n, ∑ j : DiscreteSimplex n, if i ≠ j then c i else 0) =
        ((n - 1 : ℕ) : ℝ≥0∞) * ∑ i : DiscreteSimplex n, c i := fun c ↦ by
    have hstep : ∀ i : DiscreteSimplex n,
        (∑ j : DiscreteSimplex n, if i ≠ j then c i else 0) = ((n - 1 : ℕ) : ℝ≥0∞) * c i := by
      intro i
      have hcard : (Finset.univ.filter fun j : DiscreteSimplex n ↦ i ≠ j) = Finset.univ.erase i :=
        by ext j; simp [ne_comm]
      rw [← Finset.sum_filter, hcard, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, DiscreteSimplex.card,
        nsmul_eq_mul]
    simp_rw [hstep, ← Finset.mul_sum]
  have hsum_pair : ((n : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞)) ≤
      2 * ((n - 1 : ℕ) : ℝ≥0∞) * ∑ i : DiscreteSimplex n, f i pt := by
    have h1 : (n : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞) =
        ∑ i : DiscreteSimplex n, ∑ j : DiscreteSimplex n, if i ≠ j then (1 : ℝ≥0∞) else 0 := by
      rw [hinner_const (fun _ ↦ 1), Finset.sum_const, Finset.card_univ, DiscreteSimplex.card,
        nsmul_one, mul_comm]
    have h2 : (∑ i : DiscreteSimplex n, ∑ j : DiscreteSimplex n,
          if i ≠ j then (1 : ℝ≥0∞) else 0) ≤
        ∑ i : DiscreteSimplex n, ∑ j : DiscreteSimplex n,
          ((if i ≠ j then f i pt else 0) + (if i ≠ j then f j pt else 0)) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hij
      · simpa only [DiscreteSimplex.edist_of_ne hij] using hf.edist_left_le i j pt
      · simp
    simp_rw [Finset.sum_add_distrib] at h2
    have hright : (∑ i : DiscreteSimplex n, ∑ j : DiscreteSimplex n,
          if i ≠ j then f j pt else 0) = ((n - 1 : ℕ) : ℝ≥0∞) * ∑ j : DiscreteSimplex n, f j pt :=
      by rw [Finset.sum_comm]; simp_rw [ne_comm]; exact hinner_const (fun j ↦ f j pt)
    rw [hinner_const (fun i ↦ f i pt), hright, ← add_mul, ← two_mul] at h2
    exact h1.trans_le h2
  have hn1_0 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_le : (n : ℝ≥0∞) ≤ 2 * ∑ i : DiscreteSimplex n, f i pt := by
    have h := mul_le_mul_left hsum_pair (((n - 1 : ℕ) : ℝ≥0∞)⁻¹)
    rw [mul_assoc, ENNReal.mul_inv_cancel hn1_0 (ENNReal.natCast_ne_top _), mul_one,
      mul_right_comm, mul_assoc 2, ENNReal.mul_inv_cancel hn1_0 (ENNReal.natCast_ne_top _),
      mul_one] at h
    exact h
  have hmul_inv := mul_le_mul_left hn_le ((n : ℝ≥0∞)⁻¹)
  rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
    mul_assoc] at hmul_inv
  simpa using le_two_mul_iff_half_mul_le.mp hmul_inv

/-- For `2 ≤ n` (`[NeZero n]`) and `1 ≤ p` (including `p = ⊤`),
`GM_p^{em}(Δ_n, ∗) = 1 / 2`. -/
theorem gmEmbedEDist_discreteSimplexMM_point (n : ℕ) [NeZero n] (hn : 2 ≤ n) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    gmEmbedEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} = 1 / 2 :=
  le_antisymm (gmEmbedEDist_discreteSimplexMM_point_le n p)
    ((gwEmbedEDist_discreteSimplexMM_point n hn hp).symm.trans_le
      (gwEmbedEDist_le_gmEmbedEDist p _ _))

/-- **Tightness of the factor `1 / 2` for Gromov-Monge distance**: for every `1 ≤ p < ⊤` and every
`c < 2`, there exists `n ≥ 1` such that `c * GM_p^{em}(Δ_n, ∗) < GM_p(Δ_n, ∗)`. -/
theorem exists_mul_gmEmbedEDist_lt_gmEDist_discreteSimplexMM_point {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {c : ℝ≥0} (hc : (c : ℝ) < 2) :
    ∃ (n : ℕ) (_ : NeZero n),
      (c : ℝ≥0∞) * gmEmbedEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} <
        gmEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hc2_nonneg : 0 ≤ (c : ℝ) / 2 := div_nonneg c.coe_nonneg zero_le_two
  have hrpow_lt : ((c : ℝ) / 2) ^ p.toReal < 1 := Real.rpow_lt_one hc2_nonneg (by linarith) hr
  let δ : ℝ := 1 - ((c : ℝ) / 2) ^ p.toReal
  have hδ_pos : 0 < δ := sub_pos.mpr hrpow_lt
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (1 / δ))
  let n : ℕ := m + 1
  have hne : NeZero n := ⟨Nat.succ_ne_zero m⟩
  have hn_gt : max 2 (1 / δ) < (n : ℝ) := hm.trans (by dsimp [n]; push_cast; linarith)
  have hn2 : 2 ≤ n := by exact_mod_cast ((le_max_left 2 (1 / δ)).trans_lt hn_gt).le
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hinv_lt : 1 / (n : ℝ) < δ := by
    have h1 : 1 / δ < (n : ℝ) := (le_max_right 2 (1 / δ)).trans_lt hn_gt
    rwa [div_lt_iff₀ hδ_pos, mul_comm, ← div_lt_iff₀ hn_pos] at h1
  have hbase_lt : ((c : ℝ) / 2) ^ p.toReal < 1 - 1 / (n : ℝ) := by dsimp [δ] at hinv_lt; linarith
  have h1n_pos : 0 < 1 - 1 / (n : ℝ) :=
    lt_of_le_of_lt (Real.rpow_nonneg hc2_nonneg _) hbase_lt
  have hreal_lt : (c : ℝ) / 2 < (1 - 1 / (n : ℝ)) ^ (1 / p.toReal) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hc2_nonneg _) hbase_lt (one_div_pos.mpr hr)
    rwa [← Real.rpow_mul hc2_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one] at h
  refine ⟨n, hne, ?_⟩
  rw [gmEmbedEDist_discreteSimplexMM_point n hn2 hp, gmEDist_discreteSimplexMM_point n hp hp_top,
    ENNReal.ofReal_rpow_of_pos h1n_pos]
  have hclhs : (c : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
      ← div_eq_mul_one_div]
  rw [hclhs]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos h1n_pos _)).mpr hreal_lt

/-- **Tightness of the factor `1 / 2` for Gromov-Wasserstein distance**: for every `1 ≤ p < ⊤` and
every `c < 2`, there exists `n ≥ 1` such that `c * GW_p^{em}(Δ_n, ∗) < GW_p(Δ_n, ∗)`. -/
theorem exists_mul_gwEmbedEDist_lt_gwEDist_discreteSimplexMM_point {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {c : ℝ≥0} (hc : (c : ℝ) < 2) :
    ∃ (n : ℕ) (_ : NeZero n),
      (c : ℝ≥0∞) * gwEmbedEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} <
        gwEDist p (discreteSimplexMM n) PolishMetricMeasureSpace.point.{0} := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨n, hne, hlt⟩ := exists_mul_gmEmbedEDist_lt_gmEDist_discreteSimplexMM_point hp hp_top hc
  refine ⟨n, hne, ?_⟩
  rcases Nat.eq_or_lt_of_le (NeZero.pos n) with hn1 | hn2
  · subst hn1; rw [gmEDist_discreteSimplexMM_point 1 hp hp_top] at hlt
    simp only [Nat.cast_one, div_one, sub_self, ENNReal.ofReal_zero, one_div] at hlt
    rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hr)] at hlt
    exact False.elim (not_lt_zero hlt)
  · rwa [gwEmbedEDist_discreteSimplexMM_point n hn2 hp,
      ← gmEmbedEDist_discreteSimplexMM_point n hn2 hp,
      gwEDist_discreteSimplexMM_point n hp hp_top,
      ← gmEDist_discreteSimplexMM_point n hp hp_top]

end Papers.arxiv_2212_14123
