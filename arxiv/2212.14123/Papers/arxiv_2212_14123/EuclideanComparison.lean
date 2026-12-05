module

public import PaperLib.Geometry.Euclidean.IsometricApproximation
public import Papers.arxiv_2212_14123.EmbeddingComparison
public import Papers.arxiv_2212_14123.EuclideanCorrespondence

/-!
# Bi-Hölder Comparison of `GM_p^{em}` and `M_p^{iso}` on Euclidean Spaces

Formalizes the explicit dimension-only constant $c_n = 4 + 3 a_n$ (`euclideanGMConst`), the
two-sided Hölder comparison between `gmEmbedEDist` and `isoMongeEDist` on bounded Euclidean metric
measure spaces in $\mathbb{R}^n$ (`Theorem 6`), zero-distance rigidity, and a concrete
non-vacuity witness in $\mathbb{R}^2$.

## Main declarations

- `Papers.«arxiv-2212.14123».euclideanGMConst`,
  `Papers.«arxiv-2212.14123».gmEmbedEDist_le_isoMongeEDist`,
  `Papers.«arxiv-2212.14123».isoMongeEDist_eq_zero_of_gmEmbedEDist_eq_zero`,
  `Papers.«arxiv-2212.14123».isoMongeEDist_le_mul_gmEmbedEDist_rpow`,
  `Papers.«arxiv-2212.14123».gmEmbedEDist_le_isoMongeEDist_and_le`,
  `Papers.«arxiv-2212.14123».isoMongeEDist_le_ofReal_diam_mul_gmEmbedEDist_rpow`,
  `Papers.«arxiv-2212.14123».planarExampleX`, `Papers.«arxiv-2212.14123».planarExampleY`,
  `Papers.«arxiv-2212.14123».planarExample_isoMongeEDist_bounds`.

## Source correspondence

- Section (`\label{sec:GM_for_Euclidean_spaces}`): `\label{thm:gromov_monge_Euclidean}`.

## Formalization notes

Propagating the $2^p$ Markov factor from `\label{lem:euclidean_lemma}` into
`\label{thm:gromov_monge_Euclidean}` yields the explicit dimension-only constant $c_n = 4 + 3 a_n$
(`euclideanGMConst`), confirming `Theorem 6` as stated.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Comparison of `gmEmbedEDist` and `isoMongeEDist` on Euclidean Spaces -/

/-- Explicit dimension-only constant $c_n = 4 + 3 a_n$ in the Euclidean Gromov-Monge comparison,
where $a_n$ is the Alestalo–Trotsenko–Väisälä isometric approximation constant
`EuclideanGeometry.isometricApproxConst n`. -/
def euclideanGMConst (n : ℕ) : ℝ≥0 :=
  ⟨4 + 3 * EuclideanGeometry.isometricApproxConst n,
    add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (EuclideanGeometry.isometricApproxConst_nonneg n))⟩

theorem euclideanGMConst_def (n : ℕ) :
    (euclideanGMConst n : ℝ) = 4 + 3 * EuclideanGeometry.isometricApproxConst n := rfl

@[simp]
theorem euclideanGMConst_pos (n : ℕ) : 0 < euclideanGMConst n :=
  NNReal.coe_pos.mp <| by
    rw [euclideanGMConst_def]
    linarith [EuclideanGeometry.isometricApproxConst_pos n]

/-- **Lower bound for Euclidean spaces**: for all `n`, `p`, and Euclidean metric
measure spaces `X` and `Y` in $\mathbb{R}^n$, `gmEmbedEDist p X Y ≤ isoMongeEDist p X Y`. -/
theorem gmEmbedEDist_le_isoMongeEDist (p : ℝ≥0∞) {n : ℕ}
    (X Y : EuclideanMetricMeasureSpace n) :
    gmEmbedEDist p X Y ≤ isoMongeEDist p X Y :=
  le_isoMongeEDist fun T _ hφ ↦
    gmEmbedEDist_le_of_isMetricCoupling
      (TauCeti.IsMetricCoupling.of_isometry
        (T.isometry.comp isometry_subtype_coe) isometry_subtype_coe)
      hφ

private lemma couplingSupport_dist_eq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β]
    [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} [IsProbabilityMeasure π]
    (hae : ∀ᵐ q ∂(π.prod π), dist q.1.1 q.2.1 = dist q.1.2 q.2.2) :
    ∀ {x₁ x₂ : α} {y₁ y₂ : β},
      (x₁, y₁) ∈ π.support → (x₂, y₂) ∈ π.support → dist x₁ x₂ = dist y₁ y₂ := by
  have hc1 : Continuous fun q : (α × β) × (α × β) ↦ dist q.1.1 q.2.1 :=
    Continuous.dist (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  have hc2 : Continuous fun q : (α × β) × (α × β) ↦ dist q.1.2 q.2.2 :=
    Continuous.dist (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
  have hsupp_sub :
      π.support ×ˢ π.support ⊆ {q : (α × β) × (α × β) | dist q.1.1 q.2.1 = dist q.1.2 q.2.2} := by
    rw [← support_prod]
    exact Measure.support_subset_of_isClosed (isClosed_eq hc1 hc2) hae
  intro x₁ x₂ y₁ y₂ h₁ h₂
  exact hsupp_sub (Set.mk_mem_prod h₁ h₂)

private lemma isometry_on_couplingSupport {n : ℕ} {X Y : EuclideanMetricMeasureSpace n}
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π X.mu Y.mu)
    (hae : ∀ᵐ q ∂(π.prod π), dist q.1.1 q.2.1 = dist q.1.2 q.2.2) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      ∀ {x : X} {y : Y}, (x, y) ∈ π.support →
        T (x : EuclideanSpace ℝ (Fin n)) = (y : EuclideanSpace ℝ (Fin n)) := by
  classical
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hdist : ∀ {x₁ x₂ : X} {y₁ y₂ : Y},
      (x₁, y₁) ∈ π.support → (x₂, y₂) ∈ π.support → dist x₁ x₂ = dist y₁ y₂ :=
    couplingSupport_dist_eq hae
  let s : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' (Prod.fst '' π.support)
  have hex_s (u : s) : ∃ q ∈ π.support, (q.1 : EuclideanSpace ℝ (Fin n)) = u.1 := by
    obtain ⟨x, ⟨q, hq, hqx⟩, hxu⟩ := u.2; exact ⟨q, hq, by rw [hqx, hxu]⟩
  let ψ : s → EuclideanSpace ℝ (Fin n) := fun u ↦ ((hex_s u).choose.2 : EuclideanSpace ℝ (Fin n))
  have hψ_isom : Isometry ψ := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    have h₁ := (hex_s u₁).choose_spec; have h₂ := (hex_s u₂).choose_spec
    calc dist (ψ u₁) (ψ u₂)
        = dist (hex_s u₁).choose.2 (hex_s u₂).choose.2 := (Subtype.dist_eq _ _).symm
      _ = dist (hex_s u₁).choose.1 (hex_s u₂).choose.1 := (hdist h₁.1 h₂.1).symm
      _ = dist ((hex_s u₁).choose.1 : EuclideanSpace ℝ (Fin n))
            ((hex_s u₂).choose.1 : EuclideanSpace ℝ (Fin n)) := Subtype.dist_eq _ _
      _ = dist u₁ u₂ := by rw [h₁.2, h₂.2]; exact (Subtype.dist_eq u₁ u₂).symm
  obtain ⟨T, hT⟩ := EuclideanGeometry.exists_isometryEquiv_extend_of_isometry hψ_isom
  refine ⟨T, fun {x y} hxy ↦ ?_⟩
  have hu : (x : EuclideanSpace ℝ (Fin n)) ∈ s := ⟨x, ⟨(x, y), hxy, rfl⟩, rfl⟩
  rw [hT ⟨(x : EuclideanSpace ℝ (Fin n)), hu⟩]
  have hc := (hex_s ⟨(x : EuclideanSpace ℝ (Fin n)), hu⟩).choose_spec
  have hxeq : (hex_s ⟨(x : EuclideanSpace ℝ (Fin n)), hu⟩).choose.1 = x := Subtype.ext hc.2
  have hmem : (x, y) ∈ π.support := hxy
  have hdeq : dist (hex_s ⟨(x : EuclideanSpace ℝ (Fin n)), hu⟩).choose.1 x = 0 := by
    rw [hxeq, dist_self]
  exact congrArg Subtype.val
    (dist_eq_zero.mp ((hdist hc.1 hmem).symm.trans hdeq))

private lemma isoMongeEDist_eq_zero_of_isCoupling_eq
    {n : ℕ} {X Y : EuclideanMetricMeasureSpace n}
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π X.mu Y.mu)
    (hae : ∀ᵐ q ∂(π.prod π), dist q.1.1 q.2.1 = dist q.1.2 q.2.2) (p : ℝ≥0∞) :
    isoMongeEDist p X Y = 0 := by
  classical
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨T, hT_supp⟩ := isometry_on_couplingSupport hπ hae
  have hY_meas : MeasurableSet Y.set := Y.measurableSet_set
  let A : Set X := {x : X | T (x : EuclideanSpace ℝ (Fin n)) ∈ Y.set}
  have hT_meas : Measurable (fun x : X ↦ T (x : EuclideanSpace ℝ (Fin n))) :=
    (T.continuous.comp continuous_subtype_val).measurable
  have hA_meas : MeasurableSet A := hY_meas.preimage hT_meas
  have hA_compl_null : X.mu Aᶜ = 0 := by
    rw [← hπ.fst_eq, Measure.fst_apply hA_meas.compl]
    refine measure_mono_null (fun ⟨x, y⟩ hx ↦ ?_) (ae_iff.mp Measure.support_mem_ae)
    intro hxy; exact hx (by simp [A, hT_supp hxy])
  obtain ⟨y₀⟩ := Y.nonempty
  let φ : X → Y := fun x ↦ if hx : x ∈ A then ⟨T (x : EuclideanSpace ℝ (Fin n)), hx⟩ else y₀
  have hφ_val : (Subtype.val ∘ φ : X → EuclideanSpace ℝ (Fin n)) =
      A.piecewise (fun x : X ↦ T (x : EuclideanSpace ℝ (Fin n)))
        (fun _ ↦ (y₀ : EuclideanSpace ℝ (Fin n))) := by
    ext x; by_cases hx : x ∈ A <;> simp [φ, hx, Set.piecewise]
  have hφ_meas : Measurable φ :=
    (MeasurableEmbedding.subtype_coe hY_meas).measurable_comp_iff.mp
      (hφ_val ▸ Measurable.piecewise hA_meas hT_meas measurable_const)
  have hφ_mp : MeasurePreserving φ X.mu Y.mu := by
    refine ⟨hφ_meas, ?_⟩
    rw [← hπ.fst_eq]
    change (π.map Prod.fst).map φ = Y.mu
    rw [Measure.map_map hφ_meas measurable_fst, ← hπ.snd_eq]
    change π.map (φ ∘ Prod.fst) = π.map Prod.snd
    refine Measure.map_congr ((Filter.eventually_mem_set.mpr Measure.support_mem_ae).mono ?_)
    rintro ⟨x, y⟩ hxy
    have hxA : x ∈ A := by simp [A, hT_supp hxy]
    exact Subtype.ext (by simp [φ, hxA, hT_supp hxy])
  refine nonpos_iff_eq_zero.mp ((isoMongeEDist_le T hφ_mp).trans_eq ?_)
  refine eLpNorm_eq_zero_of_ae_zero ((ae_iff.mpr hA_compl_null).mono fun x hxA ↦ ?_)
  have hφx : (φ x : EuclideanSpace ℝ (Fin n)) = T (x : EuclideanSpace ℝ (Fin n)) := by
    dsimp only [φ]; split_ifs with h
    · rfl
    · exact absurd hxA h
  change edist (T (x : EuclideanSpace ℝ (Fin n))) (φ x : EuclideanSpace ℝ (Fin n)) = 0
  rw [hφx, edist_self]

/-- **Zero-distance rigidity on $\mathbb{R}^n$**: for `1 ≤ p` and arbitrary (possibly unbounded or
non-closed) Euclidean metric measure spaces `X` and `Y` in $\mathbb{R}^n$, if
`gmEmbedEDist p X Y = 0`, then `isoMongeEDist p X Y = 0`. -/
theorem isoMongeEDist_eq_zero_of_gmEmbedEDist_eq_zero {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {X Y : EuclideanMetricMeasureSpace n} (h : gmEmbedEDist p X Y = 0) :
    isoMongeEDist p X Y = 0 := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hgm0 : gmEDist p X Y = 0 := by
    have hle := (half_mul_gmEDist_le_gmEmbedEDist hp X Y).trans_eq h
    rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle) with hhalf | h0
    · exact absurd hhalf (by norm_num)
    · exact h0
  have hgw0 : gwEDist p X Y = 0 :=
    nonpos_iff_eq_zero.mp ((gwEDist_le_gmEDist p X Y).trans_eq hgm0)
  have hweak := (MeasureNetwork.areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels _ _).mp
    ((gwEDist_eq_zero_iff hp0 X Y).mp hgw0)
  obtain ⟨π, hπ, hae⟩ := hweak.exists_isCoupling
  exact isoMongeEDist_eq_zero_of_isCoupling_eq
    (π := (π : Measure (X × Y))) hπ hae p

/-- For `1 ≤ p`, `isoMongeEDist p X Y = 0` iff `gmEmbedEDist p X Y = 0`. -/
@[simp]
theorem isoMongeEDist_eq_zero_iff {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {X Y : EuclideanMetricMeasureSpace n} :
    isoMongeEDist p X Y = 0 ↔ gmEmbedEDist p X Y = 0 :=
  ⟨fun h ↦ nonpos_iff_eq_zero.mp ((gmEmbedEDist_le_isoMongeEDist p X Y).trans_eq h),
    isoMongeEDist_eq_zero_of_gmEmbedEDist_eq_zero hp⟩

private lemma rpow_add_rpow_le_add_rpow {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 1 ≤ r) :
    u ^ r + v ^ r ≤ (u + v) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow hr0.ne']
  · have h1 : (u / (u + v)) ^ r ≤ u / (u + v) := Real.rpow_le_self_of_le_one
      (div_nonneg hu hpos.le) (div_le_one_of_le₀ (le_add_of_nonneg_right hv) hpos.le) hr
    have h2 : (v / (u + v)) ^ r ≤ v / (u + v) := Real.rpow_le_self_of_le_one
      (div_nonneg hv hpos.le) (div_le_one_of_le₀ (le_add_of_nonneg_left hu) hpos.le) hr
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [add_div u v (u + v), div_self hpos.ne'] :
        (u / (u + v)) ^ r + (v / (u + v)) ^ r ≤ 1) (Real.rpow_pos_of_pos hpos r).le
    rwa [add_mul, one_mul, Real.div_rpow hu hpos.le, Real.div_rpow hv hpos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos r).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos r).ne'] at hmul
private lemma ennreal_rpow_ne_zero {a : ℝ≥0∞} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) : a ^ r ≠ 0 := by
  rcases eq_or_ne a ⊤ with rfl | htop
  · simp [hr]
  · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha) htop).ne'

private theorem isoMongeEDist_le_ofReal_of_gmEmbedEDist_lt {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {X Y : EuclideanMetricMeasureSpace n}
    (hX : X.IsBounded) (hY : Y.IsBounded) {ε : ℝ} (hε_lt : ε < 1 / 4)
    (hgm : gmEmbedEDist p X Y <
      ENNReal.ofReal (ε * max (Metric.diam X.set) (Metric.diam Y.set))) :
    isoMongeEDist p X Y ≤
      ENNReal.ofReal ((euclideanGMConst n : ℝ) *
        max (Metric.diam X.set) (Metric.diam Y.set) * ε ^ (1 / 4 : ℝ)) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hr_pos : 0 < p.toReal := zero_lt_one.trans_le hr1
  let D : ℝ := max (Metric.diam X.set) (Metric.diam Y.set)
  have hD_univ : D = max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) := by
    rw [← X.diam_set_eq_univ, ← Y.diam_set_eq_univ]
  have hD_nonneg : 0 ≤ D := le_max_of_le_left Metric.diam_nonneg
  have hεD_pos : 0 < ε * D := ENNReal.ofReal_pos.mp (zero_le.trans_lt hgm)
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg fun h0 ↦ by simp [← h0] at hεD_pos
  have hε_pos : 0 < ε := pos_of_mul_pos_left hεD_pos hD_nonneg
  obtain ⟨Xε, Yε, Rε, φ, -, hRε_meas, -, -, hφ, hcorr, -, hmass, hdist⟩ :=
    exists_correspondence_of_gmEmbedEDist_lt
      (X.isBounded_iff_univ.mp hX) (Y.isBounded_iff_univ.mp hY) hp hp_top
      (by simpa only [← hD_univ] using hgm)
  rw [← hD_univ] at hdist
  obtain ⟨hRε_sub, hRε_fst, -⟩ := hcorr
  let G : Set X := {x : X | (x, φ x) ∈ Rε}
  have hG_meas : MeasurableSet G := hRε_meas.preimage (measurable_id.prodMk hφ.measurable)
  have hG_sub_Xε : G ⊆ Xε := fun x hx ↦ (hRε_sub hx).1
  have h2ε_lt_one : 2 * ε ^ (1 / 2 : ℝ) < 1 := by
    have hhalf : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith [(Real.rpow_lt_rpow hε_pos.le hε_lt (by norm_num)).trans_eq hhalf]
  have h2p_eq : (2 : ℝ) ^ p.toReal * ε ^ (p.toReal / 2) = (2 * ε ^ (1 / 2 : ℝ)) ^ p.toReal := by
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hε_pos.le _),
      ← Real.rpow_mul hε_pos.le, one_div_mul_eq_div]
  have h2p_lt_one : (2 : ℝ) ^ p.toReal * ε ^ (p.toReal / 2) < 1 := by
    rw [h2p_eq]; exact Real.rpow_lt_one (by positivity) h2ε_lt_one hr_pos
  have hG_mass : ENNReal.ofReal (1 - (2 : ℝ) ^ p.toReal * ε ^ (p.toReal / 2)) ≤ X.mu G :=
    (TauCeti.graphPlan_apply hφ.aemeasurable hRε_meas :
      TauCeti.graphPlan φ X.mu Rε = X.mu G) ▸
      hmass.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hG_pos : 0 < X.mu G := (ENNReal.ofReal_pos.mpr (sub_pos.mpr h2p_lt_one)).trans_le hG_mass
  obtain ⟨x₀, hx₀G⟩ : G.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hG_pos
  have hx₀ : x₀ ∈ Xε := hG_sub_Xε hx₀G
  have hGc_mass : X.mu Gᶜ ≤ ENNReal.ofReal ((2 : ℝ) ^ p.toReal * ε ^ (p.toReal / 2)) := by
    have hsum := congrArg ENNReal.toReal (by rw [measure_add_measure_compl hG_meas, measure_univ] :
      X.mu G + X.mu Gᶜ = 1)
    rw [ENNReal.toReal_add (measure_ne_top X.mu G) (measure_ne_top X.mu Gᶜ),
      ENNReal.toReal_one] at hsum
    have hG_tr := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top X.mu G)).mp hG_mass
    exact (ENNReal.ofReal_toReal (measure_ne_top X.mu Gᶜ)) ▸
      ENNReal.ofReal_le_ofReal (by linarith)
  have hex_y (x : X) (hx : x ∈ Xε) : ∃ y : Y, (x, y) ∈ Rε := by
    rw [← hRε_fst] at hx; obtain ⟨⟨x', y⟩, hq, hxeq⟩ := hx; exact ⟨y, hxeq ▸ hq⟩
  let s : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' Xε
  let ψ_sub : s → EuclideanSpace ℝ (Fin n) := fun u ↦
    let x : X := ⟨u.1, Subtype.coe_image_subset X.set Xε u.2⟩
    have hx : x ∈ Xε := by obtain ⟨x', hx', hxeq⟩ := u.2; exact (Subtype.ext hxeq : x' = x) ▸ hx'
    ((hex_y x hx).choose : EuclideanSpace ℝ (Fin n))
  have hψ_sub_spec : ∀ (x : X) (hx : x ∈ Xε), ∃ y : Y, (x, y) ∈ Rε ∧
      ψ_sub ⟨(x : EuclideanSpace ℝ (Fin n)), ⟨x, hx, rfl⟩⟩ = (y : EuclideanSpace ℝ (Fin n)) :=
    fun x hx ↦ ⟨(hex_y x hx).choose, (hex_y x hx).choose_spec, rfl⟩
  let δ : ℝ := ε ^ (1 / 2 : ℝ) * D
  have hδD : δ ≤ D :=
    mul_le_of_le_one_left hD_nonneg (Real.rpow_le_one hε_pos.le (hε_lt.le.trans (by norm_num))
      (by norm_num))
  have hψ_rough : ∀ u v : s,
      |‖ψ_sub u - ψ_sub v‖ - ‖(u : EuclideanSpace ℝ (Fin n)) -
        (v : EuclideanSpace ℝ (Fin n))‖| ≤ δ := by
    rintro ⟨_, ⟨x₁, hx₁, rfl⟩⟩ ⟨_, ⟨x₂, hx₂, rfl⟩⟩
    obtain ⟨y₁, hy₁, hψ₁⟩ := hψ_sub_spec x₁ hx₁
    obtain ⟨y₂, hy₂, hψ₂⟩ := hψ_sub_spec x₂ hx₂
    rw [hψ₁, hψ₂, ← dist_eq_norm, ← dist_eq_norm, ← Subtype.dist_eq, ← Subtype.dist_eq,
      abs_sub_comm]
    exact hdist (x₁, y₁) hy₁ (x₂, y₂) hy₂
  obtain ⟨T, hT⟩ := EuclideanGeometry.exists_isometryEquiv_euclideanSpace_subtype_approx
    (by positivity) hδD (hX.subset (Subtype.coe_image_subset X.set Xε))
    ((Metric.diam_mono (Subtype.coe_image_subset X.set Xε) hX).trans (le_max_left _ _)) hψ_rough
  let a_n : ℝ := EuclideanGeometry.isometricApproxConst n
  have han_nonneg : 0 ≤ a_n := EuclideanGeometry.isometricApproxConst_nonneg n
  have hε2_eq : ε ^ (1 / 2 : ℝ) = ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hε_pos]; norm_num
  have hsqrt_eq : Real.sqrt (δ * D) = ε ^ (1 / 4 : ℝ) * D := by
    have hsq : δ * D = (ε ^ (1 / 4 : ℝ) * D) ^ 2 := by dsimp [δ]; rw [hε2_eq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hε4_le_34 : ε ^ (1 / 4 : ℝ) ≤ 3 / 4 := by
    have h34 : (3 / 4 : ℝ) = ((3 / 4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h34]; exact Real.rpow_le_rpow hε_pos.le (hε_lt.le.trans (by norm_num)) (by norm_num)
  have hbound_G : ∀ x ∈ G, ‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ ≤
      (a_n + ε ^ (1 / 4 : ℝ)) * ε ^ (1 / 4 : ℝ) * D := by
    intro x hxG
    have hx : x ∈ Xε := hG_sub_Xε hxG
    obtain ⟨y, hy, hψx⟩ := hψ_sub_spec x hx
    have hTy : ‖T (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ≤
        a_n * (ε ^ (1 / 4 : ℝ) * D) := by
      simpa only [hψx, hsqrt_eq] using hT ⟨(x : EuclideanSpace ℝ (Fin n)), ⟨x, hx, rfl⟩⟩
    have hyφ : ‖(y : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ ≤
        ε ^ (1 / 2 : ℝ) * D := by
      have hd := hdist (x, y) hy (x, φ x) hxG
      rwa [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, Subtype.dist_eq,
        dist_eq_norm] at hd
    calc ‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖
        ≤ ‖T (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ +
            ‖(y : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ a_n * (ε ^ (1 / 4 : ℝ) * D) + ε ^ (1 / 2 : ℝ) * D := add_le_add hTy hyφ
      _ = (a_n + ε ^ (1 / 4 : ℝ)) * ε ^ (1 / 4 : ℝ) * D := by rw [hε2_eq]; ring
  obtain ⟨y₀, -, hψx₀⟩ := hψ_sub_spec x₀ hx₀
  have hTy₀ : ‖T (x₀ : EuclideanSpace ℝ (Fin n)) - (y₀ : EuclideanSpace ℝ (Fin n))‖ ≤ a_n * D := by
    have h1 : ‖T (x₀ : EuclideanSpace ℝ (Fin n)) - (y₀ : EuclideanSpace ℝ (Fin n))‖ ≤
        a_n * (ε ^ (1 / 4 : ℝ) * D) := by
      simpa only [hψx₀, hsqrt_eq] using hT ⟨(x₀ : EuclideanSpace ℝ (Fin n)), ⟨x₀, hx₀, rfl⟩⟩
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hD_nonneg (hε4_le_34.trans (by norm_num))) han_nonneg)
  have hbound_all : ∀ x : X,
      ‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ ≤ (2 + a_n) * D := by
    intro x
    have hxx₀ : ‖T (x : EuclideanSpace ℝ (Fin n)) - T (x₀ : EuclideanSpace ℝ (Fin n))‖ ≤ D := by
      rw [← dist_eq_norm, T.dist_eq]
      exact (Metric.dist_le_diam_of_mem hX x.2 x₀.2).trans (le_max_left _ _)
    have hy₀φ : ‖(y₀ : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ ≤ D :=
      (dist_eq_norm _ _).symm.trans_le
        ((Metric.dist_le_diam_of_mem hY y₀.2 (φ x).2).trans (le_max_right _ _))
    calc ‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖
        ≤ ‖T (x : EuclideanSpace ℝ (Fin n)) - T (x₀ : EuclideanSpace ℝ (Fin n))‖ +
            (‖T (x₀ : EuclideanSpace ℝ (Fin n)) - (y₀ : EuclideanSpace ℝ (Fin n))‖ +
              ‖(y₀ : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖) :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ (2 + a_n) * D := by linarith
  let F : X → ℝ≥0∞ := fun x ↦
    edist (T (x : EuclideanSpace ℝ (Fin n))) (φ x : EuclideanSpace ℝ (Fin n))
  have hm_F : Measurable F :=
    measurable_edist.comp ((T.continuous.comp continuous_subtype_val).measurable.prodMk
      (measurable_subtype_coe.comp hφ.measurable))
  let u : ℝ := (a_n + ε ^ (1 / 4 : ℝ)) * ε ^ (1 / 4 : ℝ) * D
  let v : ℝ := ((4 + 2 * a_n) * ε ^ (1 / 4 : ℝ)) * ε ^ (1 / 4 : ℝ) * D
  have hu_pos : 0 ≤ u := by positivity
  have hv_pos : 0 ≤ v := by positivity
  have hsetG : ∫⁻ x in G, F x ^ p.toReal ∂X.mu ≤ ENNReal.ofReal (u ^ p.toReal) := by
    have haeG : ∀ᵐ x ∂(X.mu.restrict G), F x ^ p.toReal ≤ ENNReal.ofReal (u ^ p.toReal) :=
      (ae_restrict_mem hG_meas).mono fun x hxG ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg hu_pos hr_pos.le]
        exact ENNReal.rpow_le_rpow
          (by simpa only [F, edist_dist, dist_eq_norm] using
            ENNReal.ofReal_le_ofReal (hbound_G x hxG)) hr_pos.le
    calc ∫⁻ x in G, F x ^ p.toReal ∂X.mu
        ≤ ∫⁻ _ in G, ENNReal.ofReal (u ^ p.toReal) ∂X.mu := lintegral_mono_ae haeG
      _ ≤ ENNReal.ofReal (u ^ p.toReal) := by
          rw [setLIntegral_const]; exact mul_le_of_le_one_right zero_le prob_le_one
  have hsetGc : ∫⁻ x in Gᶜ, F x ^ p.toReal ∂X.mu ≤ ENNReal.ofReal (v ^ p.toReal) := by
    have hbase_pos : 0 ≤ (2 + a_n) * D := by positivity
    have hv_eq : ((2 + a_n) * D) ^ p.toReal * ((2 : ℝ) ^ p.toReal * ε ^ (p.toReal / 2)) =
        v ^ p.toReal := by
      rw [h2p_eq, ← Real.mul_rpow hbase_pos (by positivity)]; congr 1; dsimp [v]; rw [hε2_eq]; ring
    calc ∫⁻ x in Gᶜ, F x ^ p.toReal ∂X.mu
        ≤ ∫⁻ _ in Gᶜ, ENNReal.ofReal (((2 + a_n) * D) ^ p.toReal) ∂X.mu :=
          lintegral_mono fun x ↦ by
            rw [← ENNReal.ofReal_rpow_of_nonneg hbase_pos hr_pos.le]
            exact ENNReal.rpow_le_rpow
              (by simpa only [F, edist_dist, dist_eq_norm] using
                ENNReal.ofReal_le_ofReal (hbound_all x)) hr_pos.le
      _ ≤ ENNReal.ofReal (v ^ p.toReal) := by
          rw [setLIntegral_const, ← hv_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hbase_pos _)]
          exact mul_le_mul_right hGc_mass _
  have huv_le : u + v ≤ (euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ) := by
    have hc : a_n + (5 + 2 * a_n) * ε ^ (1 / 4 : ℝ) ≤ (euclideanGMConst n : ℝ) := by
      rw [euclideanGMConst_def]; nlinarith [hε4_le_34, han_nonneg]
    rw [show u + v = (a_n + (5 + 2 * a_n) * ε ^ (1 / 4 : ℝ)) * D * ε ^ (1 / 4 : ℝ) by
      dsimp [u, v]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hD_pos.le)
      (Real.rpow_nonneg hε_pos.le _)
  have hlint_le : ∫⁻ x : X, F x ^ p.toReal ∂X.mu ≤
      ENNReal.ofReal (((euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ)) ^ p.toReal) := by
    rw [← lintegral_add_compl (fun x : X ↦ F x ^ p.toReal) hG_meas]
    calc (∫⁻ x in G, F x ^ p.toReal ∂X.mu) + ∫⁻ x in Gᶜ, F x ^ p.toReal ∂X.mu
        ≤ ENNReal.ofReal (u ^ p.toReal + v ^ p.toReal) :=
          (add_le_add hsetG hsetGc).trans_eq
            (ENNReal.ofReal_add (Real.rpow_nonneg hu_pos _) (Real.rpow_nonneg hv_pos _)).symm
      _ ≤ ENNReal.ofReal (((euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ)) ^ p.toReal) :=
          ENNReal.ofReal_le_ofReal ((rpow_add_rpow_le_add_rpow hu_pos hv_pos hr1).trans
            (Real.rpow_le_rpow (add_nonneg hu_pos hv_pos) huv_le hr_pos.le))
  have hrhs_pos : 0 < (euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ) :=
    mul_pos (mul_pos (NNReal.coe_pos.mpr (euclideanGMConst_pos n)) hD_pos)
      (Real.rpow_pos_of_pos hε_pos _)
  calc isoMongeEDist p X Y ≤ eLpNorm F p X.mu := isoMongeEDist_le T hφ
    _ = (eLpNorm F p X.mu ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    _ = (∫⁻ x : X, F x ^ p.toReal ∂X.mu) ^ (1 / p.toReal) := by
        rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top hm_F.aemeasurable]
    _ ≤ ENNReal.ofReal ((euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ)) := by
        refine (ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hr_pos.le)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hrhs_pos _),
          ← Real.rpow_mul hrhs_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]

/-- **Upper bound comparing isometry-invariant Monge and embedding Gromov-Monge distance**:
for all dimensions `n`, exponents `1 ≤ p < ⊤`, and arbitrary Euclidean metric measure spaces
`X` and `Y` in $\mathbb{R}^n$,
`isoMongeEDist p X Y ≤ max (ediam X) (ediam Y) ^ (3 / 4) * c_n * (gmEmbedEDist p X Y) ^ (1 / 4)`. -/
theorem isoMongeEDist_le_mul_gmEmbedEDist_rpow {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (X Y : EuclideanMetricMeasureSpace n) :
    isoMongeEDist p X Y ≤
      max (Metric.ediam X.set) (Metric.ediam Y.set) ^ (3 / 4 : ℝ) *
        (euclideanGMConst n : ℝ≥0∞) *
        (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) := by
  let M_e : ℝ≥0∞ := max (Metric.ediam X.set) (Metric.ediam Y.set)
  rcases eq_or_ne (gmEmbedEDist p X Y) 0 with hgm0 | hgm_ne0
  · rw [isoMongeEDist_eq_zero_of_gmEmbedEDist_eq_zero hp hgm0]; exact bot_le
  rcases eq_or_ne M_e 0 with hM0 | hM_ne0
  · have hX0 : Metric.ediam X.set = 0 := nonpos_iff_eq_zero.mp ((le_max_left _ _).trans_eq hM0)
    have hY0 : Metric.ediam Y.set = 0 := nonpos_iff_eq_zero.mp ((le_max_right _ _).trans_eq hM0)
    obtain ⟨x₀⟩ := X.nonempty; obtain ⟨y₀⟩ := Y.nonempty
    have hX_sub : ∀ x : X, x = x₀ := fun x ↦ Subtype.ext <| edist_eq_zero.mp <|
      nonpos_iff_eq_zero.mp ((Metric.edist_le_ediam_of_mem x.2 x₀.2).trans_eq hX0)
    have hY_sub : ∀ y : Y, y = y₀ := fun y ↦ Subtype.ext <| edist_eq_zero.mp <|
      nonpos_iff_eq_zero.mp ((Metric.edist_le_ediam_of_mem y.2 y₀.2).trans_eq hY0)
    let T := IsometryEquiv.addRight
      ((y₀ : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n)))
    let φ : X → Y := fun _ ↦ y₀
    have hφ_mp : MeasurePreserving φ X.mu Y.mu := by
      refine ⟨measurable_const, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply measurable_const hs]
      by_cases hy₀ : y₀ ∈ s
      · simp [Set.eq_univ_of_forall fun y ↦ hY_sub y ▸ hy₀]
      · simp [Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hy₀ (hY_sub y ▸ hy)]
    have hiso0 : isoMongeEDist p X Y = 0 := nonpos_iff_eq_zero.mp <|
      (isoMongeEDist_le T hφ_mp).trans_eq <| eLpNorm_eq_zero_of_ae_zero <| .of_forall fun x ↦ by
        rw [hX_sub x]; simp [T, φ]
    rw [hiso0]; exact bot_le
  have hcn_ne0 : (euclideanGMConst n : ℝ≥0∞) ≠ 0 := by
    simpa [ENNReal.coe_ne_zero] using (euclideanGMConst_pos n).ne'
  have hM_rpow_ne0 : M_e ^ (3 / 4 : ℝ) ≠ 0 := ennreal_rpow_ne_zero hM_ne0 (by norm_num)
  have hgm_rpow_ne0 : (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) ≠ 0 :=
    ennreal_rpow_ne_zero hgm_ne0 (by norm_num)
  by_cases hM_top : M_e = ⊤
  · exact (by rw [hM_top, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul hcn_ne0,
      ENNReal.top_mul hgm_rpow_ne0] :
      M_e ^ (3 / 4 : ℝ) * (euclideanGMConst n : ℝ≥0∞) * (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) = ⊤) ▸
      le_top
  by_cases hgm_top : gmEmbedEDist p X Y = ⊤
  · exact (by rw [hgm_top, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (mul_ne_zero hM_rpow_ne0 hcn_ne0)] :
      M_e ^ (3 / 4 : ℝ) * (euclideanGMConst n : ℝ≥0∞) * (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) = ⊤) ▸
      le_top
  have hX : X.IsBounded :=
    X.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top hM_top (le_max_left _ _))
  have hY : Y.IsBounded :=
    Y.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top hM_top (le_max_right _ _))
  let D : ℝ := max (Metric.diam X.set) (Metric.diam Y.set)
  let d : ℝ := (gmEmbedEDist p X Y).toReal
  have hD_eq : ENNReal.ofReal D = M_e := by
    have hDm : D = M_e.toReal :=
      (ENNReal.toReal_max (X.isBounded_iff_ediam_ne_top.mp hX)
        (Y.isBounded_iff_ediam_ne_top.mp hY)).symm
    rw [hDm, ENNReal.ofReal_toReal hM_top]
  have hd_eq : ENNReal.ofReal d = gmEmbedEDist p X Y := ENNReal.ofReal_toReal hgm_top
  have hD_pos : 0 < D :=
    ENNReal.ofReal_pos.mp (hD_eq ▸ pos_iff_ne_zero.mpr hM_ne0 : 0 < ENNReal.ofReal D)
  have hd_pos : 0 < d :=
    ENNReal.ofReal_pos.mp (hd_eq ▸ pos_iff_ne_zero.mpr hgm_ne0 : 0 < ENNReal.ofReal d)
  have hrhs_eq :
      M_e ^ (3 / 4 : ℝ) * (euclideanGMConst n : ℝ≥0∞) * (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) =
        ENNReal.ofReal ((euclideanGMConst n : ℝ) * D ^ (3 / 4 : ℝ) * d ^ (1 / 4 : ℝ)) := by
    rw [← hD_eq, ← hd_eq, ENNReal.ofReal_rpow_of_pos hD_pos, ENNReal.ofReal_rpow_of_pos hd_pos,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD_pos.le _),
      ← ENNReal.ofReal_mul
        (mul_nonneg (Real.rpow_nonneg hD_pos.le _) (euclideanGMConst n).coe_nonneg)]
    congr 1; ring
  have hfactor : (euclideanGMConst n : ℝ) * D * (d / D) ^ (1 / 4 : ℝ) =
      (euclideanGMConst n : ℝ) * D ^ (3 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
    have hD_split : D ^ (3 / 4 : ℝ) * D ^ (1 / 4 : ℝ) = D := by
      rw [← Real.rpow_add hD_pos]; norm_num
    rw [Real.div_rpow hd_pos.le hD_pos.le]
    calc (euclideanGMConst n : ℝ) * D * (d ^ (1 / 4 : ℝ) / D ^ (1 / 4 : ℝ))
        = (euclideanGMConst n : ℝ) * (D ^ (3 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) *
            (d ^ (1 / 4 : ℝ) / D ^ (1 / 4 : ℝ)) := by rw [hD_split]
      _ = (euclideanGMConst n : ℝ) * D ^ (3 / 4 : ℝ) *
            (D ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) / D ^ (1 / 4 : ℝ))) := by ring
      _ = (euclideanGMConst n : ℝ) * D ^ (3 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
          rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hD_pos _).ne']
  rw [hrhs_eq, ← hfactor]
  by_cases hratio : 1 / 8 ≤ d / D
  · obtain ⟨_, _, φ, hφ, -⟩ := gmEmbedEDist_lt_iff_exists_isMetricCoupling.mp (Ne.lt_top hgm_top)
    obtain ⟨x₀⟩ := X.nonempty; obtain ⟨y₀⟩ := Y.nonempty
    let T := IsometryEquiv.addRight
      ((y₀ : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n)))
    have hbound : ∀ x : X,
        edist (T (x : EuclideanSpace ℝ (Fin n))) (φ x : EuclideanSpace ℝ (Fin n)) ≤
          ENNReal.ofReal (2 * D) := fun x ↦ by
      rw [edist_dist, dist_eq_norm]; refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖(x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ ≤ D :=
        (dist_eq_norm _ _).symm.trans_le
          ((Metric.dist_le_diam_of_mem hX x.2 x₀.2).trans (le_max_left _ _))
      have h2 : ‖(φ x : EuclideanSpace ℝ (Fin n)) - (y₀ : EuclideanSpace ℝ (Fin n))‖ ≤ D :=
        (dist_eq_norm _ _).symm.trans_le
          ((Metric.dist_le_diam_of_mem hY (φ x).2 y₀.2).trans (le_max_right _ _))
      calc ‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖
          = ‖((x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))) -
              ((φ x : EuclideanSpace ℝ (Fin n)) - (y₀ : EuclideanSpace ℝ (Fin n)))‖ := by
            simp only [T, IsometryEquiv.addRight_apply]; congr 1; abel
        _ ≤ 2 * D := (norm_sub_le _ _).trans (by linarith)
    have hle_2D : isoMongeEDist p X Y ≤ ENNReal.ofReal (2 * D) := by
      refine (isoMongeEDist_le T hφ).trans ?_
      refine (eLpNorm_le_of_ae_eNorm_bound (f := fun x : X ↦
        edist (T (x : EuclideanSpace ℝ (Fin n))) (φ x : EuclideanSpace ℝ (Fin n)))
        (measurable_edist.comp ((T.continuous.comp continuous_subtype_val).measurable.prodMk
          (measurable_subtype_coe.comp hφ.measurable))).aestronglyMeasurable
        (.of_forall fun x ↦ by simpa only [eNorm_eq_self] using hbound x)).trans_eq ?_
      rw [measure_univ]; simp
    refine hle_2D.trans (ENNReal.ofReal_le_ofReal ?_)
    have hhalf_le : (1 / 2 : ℝ) ≤ (d / D) ^ (1 / 4 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (1 / 16 : ℝ) ^ (1 / 4 : ℝ) by
        rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hc4 : (4 : ℝ) ≤ (euclideanGMConst n : ℝ) := by
      rw [euclideanGMConst_def]; linarith [EuclideanGeometry.isometricApproxConst_nonneg n]
    have hD_prod : 2 * D ≤ (euclideanGMConst n : ℝ) * (D * (1 / 2 : ℝ)) := by nlinarith
    have hD_mono : (euclideanGMConst n : ℝ) * (D * (1 / 2 : ℝ)) ≤
        (euclideanGMConst n : ℝ) * D * (d / D) ^ (1 / 4 : ℝ) := by
      rw [mul_assoc]; gcongr
    exact hD_prod.trans hD_mono
  · have hratio_lt : d / D < 1 / 8 := not_le.mp hratio
    have htend : Tendsto
        (fun ε : ℝ ↦ ENNReal.ofReal ((euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ)))
        (𝓝[>] (d / D))
        (𝓝 (ENNReal.ofReal ((euclideanGMConst n : ℝ) * D * (d / D) ^ (1 / 4 : ℝ)))) :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (ContinuousAt.continuousWithinAt (continuousAt_const.mul
          (continuousAt_id.rpow_const (Or.inl (div_pos hd_pos hD_pos).ne'))))
    have hev : ∀ᶠ ε in 𝓝[>] (d / D), isoMongeEDist p X Y ≤
        ENNReal.ofReal ((euclideanGMConst n : ℝ) * D * ε ^ (1 / 4 : ℝ)) := by
      refine Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith : d / D < 1 / 4)) ?_
      rintro ε ⟨hε_gt, hε_lt⟩
      refine isoMongeEDist_le_ofReal_of_gmEmbedEDist_lt hp hp_top hX hY hε_lt ?_
      rw [← hd_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (lt_trans (div_pos hd_pos hD_pos) hε_gt)
        hD_pos)).mpr ((div_lt_iff₀ hD_pos).mp hε_gt)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

/-- **Two-sided Euclidean Hölder comparison**: for all `n`, `1 ≤ p < ⊤`,
and `X Y : EuclideanMetricMeasureSpace n`, `gmEmbedEDist p X Y ≤ isoMongeEDist p X Y` and
`isoMongeEDist p X Y ≤ max (ediam X) (ediam Y) ^ (3 / 4) * c_n * (gmEmbedEDist p X Y) ^ (1 / 4)`. -/
theorem gmEmbedEDist_le_isoMongeEDist_and_le {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (X Y : EuclideanMetricMeasureSpace n) :
    gmEmbedEDist p X Y ≤ isoMongeEDist p X Y ∧
      isoMongeEDist p X Y ≤
        max (Metric.ediam X.set) (Metric.ediam Y.set) ^ (3 / 4 : ℝ) *
          (euclideanGMConst n : ℝ≥0∞) * (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) :=
  ⟨gmEmbedEDist_le_isoMongeEDist p X Y, isoMongeEDist_le_mul_gmEmbedEDist_rpow hp hp_top X Y⟩

/-- **Bounded real-diameter Euclidean Hölder comparison**: when `X` and `Y` are
bounded Euclidean spaces in $\mathbb{R}^n$ and `1 ≤ p < ⊤`, `isoMongeEDist p X Y` is at most
`ENNReal.ofReal (max (diam X) (diam Y) ^ (3 / 4) * c_n) * (gmEmbedEDist p X Y) ^ (1 / 4)`. -/
theorem isoMongeEDist_le_ofReal_diam_mul_gmEmbedEDist_rpow {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {X Y : EuclideanMetricMeasureSpace n}
    (hX : X.IsBounded) (hY : Y.IsBounded) :
    isoMongeEDist p X Y ≤
      ENNReal.ofReal (max (Metric.diam X.set) (Metric.diam Y.set) ^ (3 / 4 : ℝ) *
        (euclideanGMConst n : ℝ)) * (gmEmbedEDist p X Y) ^ (1 / 4 : ℝ) := by
  have hX_top : Metric.ediam X.set ≠ ⊤ := X.isBounded_iff_ediam_ne_top.mp hX
  have hY_top : Metric.ediam Y.set ≠ ⊤ := Y.isBounded_iff_ediam_ne_top.mp hY
  have hD_nonneg : 0 ≤ max (Metric.diam X.set) (Metric.diam Y.set) :=
    le_max_of_le_left Metric.diam_nonneg
  have hD_eq : ENNReal.ofReal (max (Metric.diam X.set) (Metric.diam Y.set)) =
      max (Metric.ediam X.set) (Metric.ediam Y.set) := by
    rw [Metric.diam, Metric.diam, ← ENNReal.toReal_max hX_top hY_top,
      ENNReal.ofReal_toReal (max_ne_top hX_top hY_top)]
  refine (isoMongeEDist_le_mul_gmEmbedEDist_rpow hp hp_top X Y).trans_eq ?_
  rw [← hD_eq, ENNReal.ofReal_rpow_of_nonneg hD_nonneg (by norm_num),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD_nonneg _)]

/-! ### Concrete Non-Vacuity Witness in `ℝ²` -/

section PlanarWitness
/-- Three-point Finset `{(0, 0), (1, 0), (0, 1)} ⊂ ℝ²` for `planarExampleX`. -/
def planarFinsetX : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons 0 (Finset.cons (EuclideanSpace.single 0 (1 : ℝ)) {EuclideanSpace.single 1 (1 : ℝ)}
    (Finset.notMem_singleton.mpr fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0))
    (by
      simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1)
/-- Three-point Finset `{(0, 0), (1, 0), (0, 2)} ⊂ ℝ²` for `planarExampleY`. -/
def planarFinsetY : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons 0 (Finset.cons (EuclideanSpace.single 0 (1 : ℝ)) {EuclideanSpace.single 1 (2 : ℝ)}
    (Finset.notMem_singleton.mpr fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0))
    (by
      simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1)
theorem planarFinsetX_nonempty : planarFinsetX.Nonempty := ⟨0, by simp [planarFinsetX]⟩
theorem planarFinsetY_nonempty : planarFinsetY.Nonempty := ⟨0, by simp [planarFinsetY]⟩
/-- Uniform 3-point Euclidean metric measure space on `{(0, 0), (1, 0), (0, 1)} ⊂ ℝ²`. -/
def planarExampleX : EuclideanMetricMeasureSpace 2 :=
  EuclideanMetricMeasureSpace.ofFinsetUniform planarFinsetX planarFinsetX_nonempty
/-- Uniform 3-point Euclidean metric measure space on `{(0, 0), (1, 0), (0, 2)} ⊂ ℝ²`. -/
def planarExampleY : EuclideanMetricMeasureSpace 2 :=
  EuclideanMetricMeasureSpace.ofFinsetUniform planarFinsetY planarFinsetY_nonempty
theorem isBounded_planarExampleX : planarExampleX.IsBounded :=
  EuclideanMetricMeasureSpace.isBounded_ofFinsetUniform planarFinsetX planarFinsetX_nonempty
theorem isBounded_planarExampleY : planarExampleY.IsBounded :=
  EuclideanMetricMeasureSpace.isBounded_ofFinsetUniform planarFinsetY planarFinsetY_nonempty
private theorem planarExampleX_mu_singleton (x : planarExampleX) :
    planarExampleX.mu {x} = (3 : ℝ≥0∞)⁻¹ :=
  EuclideanMetricMeasureSpace.ofFinsetUniform_mu_singleton planarFinsetX planarFinsetX_nonempty x
private theorem planarExampleY_mu_singleton (y : planarExampleY) :
    planarExampleY.mu {y} = (3 : ℝ≥0∞)⁻¹ :=
  EuclideanMetricMeasureSpace.ofFinsetUniform_mu_singleton planarFinsetY planarFinsetY_nonempty y
private theorem mem_planarExampleX_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarExampleX.set ↔
      v = 0 ∨ v = EuclideanSpace.single 0 (1 : ℝ) ∨ v = EuclideanSpace.single 1 (1 : ℝ) := by
  simp [planarExampleX, planarFinsetX]
private theorem mem_planarExampleY_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarExampleY.set ↔
      v = 0 ∨ v = EuclideanSpace.single 0 (1 : ℝ) ∨ v = EuclideanSpace.single 1 (2 : ℝ) := by
  simp [planarExampleY, planarFinsetY]
private theorem planarExampleX_dist_sq_le_two (x₁ x₂ : planarExampleX) : dist x₁ x₂ ^ 2 ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rcases mem_planarExampleX_iff.mp x₁.2 with h₁ | h₁ | h₁ <;>
    rcases mem_planarExampleX_iff.mp x₂.2 with h₂ | h₂ | h₂ <;> simp [h₁, h₂] <;> norm_num
private lemma planar_zero_ne {i : Fin 2} {b : ℝ} (h : (0 : ℝ) ≠ b) :
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single i b :=
  fun heq ↦ h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq)
private lemma planar_axes_ne {a b : ℝ} (ha : a ≠ 0) :
    EuclideanSpace.single (0 : Fin 2) a ≠ (EuclideanSpace.single 1 b : EuclideanSpace ℝ (Fin 2)) :=
  fun heq ↦ ha (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
/-- Non-degeneracy of the planar witness: `0 < gmEmbedEDist p planarExampleX planarExampleY < ⊤`
and `0 < max (ediam planarExampleX) (ediam planarExampleY) < ⊤`, with non-trivial bounds. -/
theorem planarExample_isoMongeEDist_bounds {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    0 < max (Metric.ediam planarExampleX.set) (Metric.ediam planarExampleY.set) ∧
    max (Metric.ediam planarExampleX.set) (Metric.ediam planarExampleY.set) < ⊤ ∧
    0 < gmEmbedEDist p planarExampleX planarExampleY ∧
    gmEmbedEDist p planarExampleX planarExampleY ≤ isoMongeEDist p planarExampleX planarExampleY ∧
    isoMongeEDist p planarExampleX planarExampleY ≤
      max (Metric.ediam planarExampleX.set) (Metric.ediam planarExampleY.set) ^ (3 / 4 : ℝ) *
        (euclideanGMConst 2 : ℝ≥0∞) *
        (gmEmbedEDist p planarExampleX planarExampleY) ^ (1 / 4 : ℝ) ∧
    isoMongeEDist p planarExampleX planarExampleY < ⊤ := by
  classical
  have hM_pos : 0 < max (Metric.ediam planarExampleX.set) (Metric.ediam planarExampleY.set) :=
    ((edist_pos.mpr (planar_zero_ne (i := 0) zero_ne_one)).trans_le
      (Metric.edist_le_ediam_of_mem (mem_planarExampleX_iff.mpr (Or.inl rfl))
        (mem_planarExampleX_iff.mpr (Or.inr (Or.inl rfl))))).trans_le (le_max_left _ _)
  have hM_top : max (Metric.ediam planarExampleX.set) (Metric.ediam planarExampleY.set) < ⊤ :=
    max_lt (lt_top_iff_ne_top.mpr
        (planarExampleX.isBounded_iff_ediam_ne_top.mp isBounded_planarExampleX))
      (lt_top_iff_ne_top.mpr
        (planarExampleY.isBounded_iff_ediam_ne_top.mp isBounded_planarExampleY))
  have hgm_pos : 0 < gmEmbedEDist p planarExampleX planarExampleY := by
    rw [pos_iff_ne_zero]; intro hgm0
    have hgm_in : gmEDist p planarExampleX planarExampleY = 0 := by
      rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp
          ((half_mul_gmEDist_le_gmEmbedEDist hp planarExampleX planarExampleY).trans_eq hgm0))
        with hhalf | h0
      · exact absurd hhalf (by norm_num)
      · exact h0
    have hC1 : IsClosed planarExampleX.set := planarFinsetX.finite_toSet.isClosed
    have hC2 : IsClosed planarExampleY.set := planarFinsetY.finite_toSet.isClosed
    have _ : CompleteSpace planarExampleX := hC1.completeSpace_coe
    have _ : CompleteSpace planarExampleY := hC2.completeSpace_coe
    obtain ⟨f⟩ := (PolishMetricMeasureSpace.gwEDist_eq_zero_iff_areStronglyIsomorphic
      (ne_of_gt (zero_lt_one.trans_le hp)) planarExampleX planarExampleY).mp
      (nonpos_iff_eq_zero.mp ((gwEDist_le_gmEDist p _ _).trans_eq hgm_in))
    let y₁ : planarExampleY :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_planarExampleY_iff.mpr (Or.inr (Or.inl rfl))⟩
    let y₂ : planarExampleY :=
      ⟨EuclideanSpace.single 1 (2 : ℝ), mem_planarExampleY_iff.mpr (Or.inr (Or.inr rfl))⟩
    have hdist_eq : dist (f.toEquiv.symm y₁) (f.toEquiv.symm y₂) = dist y₁ y₂ := by
      have hω := f.omega_eq (f.toEquiv.symm y₁) (f.toEquiv.symm y₂)
      simp only [Equiv.apply_symm_apply] at hω; exact hω.symm
    have h5 : dist y₁ y₂ ^ 2 = 5 := by
      rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp [y₁, y₂]; norm_num
    have h2 : dist (f.toEquiv.symm y₁) (f.toEquiv.symm y₂) ^ 2 ≤ 2 :=
      planarExampleX_dist_sq_le_two _ _
    linarith [show dist (f.toEquiv.symm y₁) (f.toEquiv.symm y₂) ^ 2 = dist y₁ y₂ ^ 2 by
      rw [hdist_eq]]
  have hiso_lt_top : isoMongeEDist p planarExampleX planarExampleY < ⊤ := by
    let x₀ : planarExampleX := ⟨0, mem_planarExampleX_iff.mpr (Or.inl rfl)⟩
    let x₁ : planarExampleX :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_planarExampleX_iff.mpr (Or.inr (Or.inl rfl))⟩
    let x₂ : planarExampleX :=
      ⟨EuclideanSpace.single 1 (1 : ℝ), mem_planarExampleX_iff.mpr (Or.inr (Or.inr rfl))⟩
    let y₀ : planarExampleY := ⟨0, mem_planarExampleY_iff.mpr (Or.inl rfl)⟩
    let y₁ : planarExampleY :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_planarExampleY_iff.mpr (Or.inr (Or.inl rfl))⟩
    let y₂ : planarExampleY :=
      ⟨EuclideanSpace.single 1 (2 : ℝ), mem_planarExampleY_iff.mpr (Or.inr (Or.inr rfl))⟩
    let φ : planarExampleX → planarExampleY := fun x ↦
      if (x : EuclideanSpace ℝ (Fin 2)) = 0 then y₀
      else if (x : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 (1 : ℝ) then y₁ else y₂
    have _ : Countable planarExampleX := planarFinsetX.finite_toSet.countable.to_subtype
    have _ : Countable planarExampleY := planarFinsetY.finite_toSet.countable.to_subtype
    have hφ_meas : Measurable φ := measurable_of_countable φ
    have hne01 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 (1 : ℝ) :=
      planar_zero_ne zero_ne_one
    have hne02 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 1 (1 : ℝ) :=
      planar_zero_ne zero_ne_one
    have hne12 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ EuclideanSpace.single 1 (1 : ℝ) :=
      planar_axes_ne one_ne_zero
    have hne02Y : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 1 (2 : ℝ) :=
      planar_zero_ne (by norm_num)
    have hne12Y : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ EuclideanSpace.single 1 (2 : ℝ) :=
      planar_axes_ne one_ne_zero
    have hφ_mp : MeasurePreserving φ planarExampleX.mu planarExampleY.mu := by
      refine ⟨hφ_meas, Measure.ext_of_singleton fun y ↦ ?_⟩
      rw [Measure.map_apply hφ_meas (measurableSet_singleton y), planarExampleY_mu_singleton]
      rcases (show y = y₀ ∨ y = y₁ ∨ y = y₂ from by
        rcases mem_planarExampleY_iff.mp y.2 with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))) with rfl | rfl | rfl
      · have hpre : φ ⁻¹' {y₀} = {x₀} := by
          ext ⟨u, hu⟩
          have hy1 : y₁ ≠ y₀ := fun h ↦ hne01 (congrArg Subtype.val h).symm
          have hy2 : y₂ ≠ y₀ := fun h ↦ hne02Y (congrArg Subtype.val h).symm
          rcases mem_planarExampleX_iff.mp hu with rfl | rfl | rfl <;>
            simp [φ, x₀, hne01.symm, hne02.symm, hne12.symm, hy1, hy2]
        rw [hpre, planarExampleX_mu_singleton]
      · have hpre : φ ⁻¹' {y₁} = {x₁} := by
          ext ⟨u, hu⟩
          have hy0 : y₀ ≠ y₁ := fun h ↦ hne01 (congrArg Subtype.val h)
          have hy2 : y₂ ≠ y₁ := fun h ↦ hne12Y (congrArg Subtype.val h).symm
          rcases mem_planarExampleX_iff.mp hu with rfl | rfl | rfl <;>
            simp [φ, x₁, hne01, hne01.symm, hne02.symm, hne12.symm, hy0, hy2]
        rw [hpre, planarExampleX_mu_singleton]
      · have hpre : φ ⁻¹' {y₂} = {x₂} := by
          ext ⟨u, hu⟩
          have hy0 : y₀ ≠ y₂ := fun h ↦ hne02Y (congrArg Subtype.val h)
          have hy1 : y₁ ≠ y₂ := fun h ↦ hne12Y (congrArg Subtype.val h)
          rcases mem_planarExampleX_iff.mp hu with rfl | rfl | rfl <;>
            simp [φ, x₂, hne02, hne01.symm, hne12, hne02.symm, hne12.symm, hy0, hy1]
        rw [hpre, planarExampleX_mu_singleton]
    have hbound : ∀ x : planarExampleX,
        edist (x : EuclideanSpace ℝ (Fin 2)) (φ x : EuclideanSpace ℝ (Fin 2)) ≤ 1 :=
      fun ⟨u, hu⟩ ↦ by
        rcases mem_planarExampleX_iff.mp hu with rfl | rfl | rfl
        · simp [φ, y₀]
        · simp [φ, y₁, hne01.symm]
        · simp only [φ, hne02.symm, ↓reduceIte, hne12.symm, y₂, edist_dist, dist_eq_norm]
          have hsub : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) -
              EuclideanSpace.single 1 (2 : ℝ) = EuclideanSpace.single 1 (-1 : ℝ) := by
            ext i; fin_cases i <;> simp; ring
          rw [hsub, PiLp.norm_single, Real.norm_eq_abs]; norm_num
    refine ((isoMongeEDist_le (IsometryEquiv.refl _) hφ_mp).trans ?_).trans_lt ENNReal.one_lt_top
    refine (eLpNorm_le_of_ae_eNorm_bound (f := fun x : planarExampleX ↦
      edist (x : EuclideanSpace ℝ (Fin 2)) (φ x : EuclideanSpace ℝ (Fin 2)))
      (measurable_edist.comp (measurable_subtype_coe.prodMk
        (measurable_subtype_coe.comp hφ_meas))).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa only [eNorm_eq_self] using hbound x)).trans_eq ?_
    rw [measure_univ]; simp
  exact ⟨hM_pos, hM_top, hgm_pos, gmEmbedEDist_le_isoMongeEDist p _ _,
    isoMongeEDist_le_mul_gmEmbedEDist_rpow hp hp_top _ _, hiso_lt_top⟩
end PlanarWitness

end Papers.arxiv_2212_14123
