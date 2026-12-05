module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingming Zhu, Jiawen Zhang,
   "Characterisations for uniform amenability", arXiv:2208.04755,
   https://arxiv.org/abs/2208.04755. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.UniformRoe
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.Invariance
public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.Coarse.MetricNet
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Definitions for Uniform Amenability and Uniform Property A

Foundational analytic, group-theoretic, and coarse-geometric definitions from Jingming Zhu and
Jiawen Zhang, *"Characterisations for uniform amenability"*, `arXiv:2208.04755` (CC0 1.0):

- **$\ell^p$ transport & translations**: `toLp`, `lpUnitNonneg` ($\ell^p(X)_{1,+}$), `ofRealFun`,
  `congrEquiv`, `rightTranslateLp`, `leftTranslateLp`.
- **Uniform amenability**: `IsUniformlyAmenableFamily`,
  `isUniformlyAmenableFamily_iff_lpUnitNonneg`, `IsWordMetricAmenable`.
- **Coarse geometry & Property A**: metric bridges for `CoarseSpace.IsUniformlyLocallyFinite`,
  `Metric.HasBoundedGeometryDiscrete`, `CoarseSpace.IsCoarseEmbedding`, and
  `CoarseSpace.IsCoarseEquiv` (`isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_encard_le`,
  `isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le`,
  `hasBoundedGeometryDiscrete_iff_isUniformlyLocallyFinite`,
  `isCoarseEmbedding_ofPseudoMetricSpace_iff_rho`,
  `isCoarseEquiv_ofPseudoMetricSpace_iff_rho_rNeighborhood`), `rNeighborhood`, `rBoundary`,
  `IsRConnected`, `IsCoarseDisjointUnion`, `CoarseDisjointUnion`,
  `isCoarseDisjointUnion_coarseDisjointUnion`, `HasVariation`, `HasPropertyA` (with
  `hasPropertyA_iff_nonempty_inter`), and `HasUniformPropertyA`.
- **Uniform $\ell^1$-bounded Higson–Roe problem**: `HasUniformL1HigsonRoe`,
  `UniformL1HigsonRoeQuestion`.

## Source correspondence (`characterisations_for_uniform_amenability_rev.tex`)

-  — `IsUniformlyAmenableFamily`.
-  — `CoarseSpace.IsUniformlyLocallyFinite`,
  `CoarseSpace.HasBoundedGeometry`, `Metric.HasBoundedGeometryDiscrete`, `rNeighborhood`,
  `rBoundary`, `IsRConnected`.
-  — `CoarseSpace.IsCoarseEmbedding`,
  `CoarseSpace.IsCoarseEquiv`, `CoarseSpace.IsCoarselyEquivalent`.
-  — `IsCoarseDisjointUnion`, `CoarseDisjointUnion`,
  `isCoarseDisjointUnion_coarseDisjointUnion`.
-  — `HasVariation`.
- , Sec. 2.2 — `IsWordMetricAmenable`, `lpUnitNonneg`,
  `rightTranslateLp`, `leftTranslateLp`, `isUniformlyAmenableFamily_iff_lpUnitNonneg`.
- ,  — `HasPropertyA`,
  `HasUniformPropertyA`.
-  — `HasUniformL1HigsonRoe`, `UniformL1HigsonRoeQuestion`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2208_04755

open Group

/-! ### 0. Bundling `Memℓp` witnesses into `lp` -/

section ToLp
variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- Bundles a family `f : ∀ i, E i` with witness `hf : Memℓp f p` into an element of `lp E p`. -/
def toLp (f : ∀ i, E i) (hf : Memℓp f p) : lp E p := ⟨f, hf⟩
lemma toLp_def (f : ∀ i, E i) (hf : Memℓp f p) : toLp f hf = ⟨f, hf⟩ := rfl
@[simp, grind =] lemma coeFn_toLp {f : ∀ i, E i} (hf : Memℓp f p) :
    (toLp f hf : ∀ i, E i) = f := rfl
@[simp, grind =] lemma toLp_apply {f : ∀ i, E i} (hf : Memℓp f p) (i : α) :
    (toLp f hf : ∀ i, E i) i = f i := rfl
lemma norm_toLp_eq_tsum_rpow {f : ∀ i, E i} (hf : Memℓp f p) (hp : 0 < p.toReal) :
    ‖toLp f hf‖ = (∑' i, ‖f i‖ ^ p.toReal) ^ (1 / p.toReal) :=
  lp.norm_eq_tsum_rpow hp (toLp f hf)
lemma norm_toLp_one {f : ∀ i, E i} (hf : Memℓp f 1) : ‖toLp f hf‖ = ∑' i, ‖f i‖ := by
  simpa using lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) (toLp f hf)
end ToLp

/-! ### 1. Positive unit sphere $\ell^p(X)_{1,+}$, real-to-complex lift, and index transport -/

section UnitNonneg

/-- The positive unit sphere $\ell^p(X)_{1,+}$ of $\ell^p(X, \mathbb{C})$, consisting of elements
of norm $1$ whose coordinates have nonnegative real part and zero imaginary part. -/
def lpUnitNonneg (X : Type*) (p : ℝ≥0∞) : Set (lp (fun _ : X ↦ ℂ) p) :=
  {f : lp (fun _ : X ↦ ℂ) p | ‖f‖ = 1 ∧ ∀ x : X, 0 ≤ (f x).re ∧ (f x).im = 0}
lemma lpUnitNonneg_def (X : Type*) (p : ℝ≥0∞) : lpUnitNonneg X p =
    {f : lp (fun _ : X ↦ ℂ) p | ‖f‖ = 1 ∧ ∀ x : X, 0 ≤ (f x).re ∧ (f x).im = 0} := rfl
lemma mem_lpUnitNonneg_iff {X : Type*} {p : ℝ≥0∞} {f : lp (fun _ : X ↦ ℂ) p} :
    f ∈ lpUnitNonneg X p ↔ ‖f‖ = 1 ∧ ∀ x : X, 0 ≤ (f x).re ∧ (f x).im = 0 := Iff.rfl
lemma norm_eq_one_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} {f : lp (fun _ : X ↦ ℂ) p}
    (hf : f ∈ lpUnitNonneg X p) : ‖f‖ = 1 := hf.1
lemma re_nonneg_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} {f : lp (fun _ : X ↦ ℂ) p}
    (hf : f ∈ lpUnitNonneg X p) (x : X) : 0 ≤ (f x).re := (hf.2 x).1
lemma im_eq_zero_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} {f : lp (fun _ : X ↦ ℂ) p}
    (hf : f ∈ lpUnitNonneg X p) (x : X) : (f x).im = 0 := (hf.2 x).2
lemma apply_eq_ofReal_re_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} {f : lp (fun _ : X ↦ ℂ) p}
    (hf : f ∈ lpUnitNonneg X p) (x : X) : (f : X → ℂ) x = ((f x).re : ℂ) := by
  simpa [im_eq_zero_of_mem_lpUnitNonneg hf x] using (Complex.re_add_im (f x)).symm
lemma norm_apply_eq_re_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} {f : lp (fun _ : X ↦ ℂ) p}
    (hf : f ∈ lpUnitNonneg X p) (x : X) : ‖(f : X → ℂ) x‖ = (f x).re := by
  rw [← Real.norm_of_nonneg (re_nonneg_of_mem_lpUnitNonneg hf x), ← Complex.norm_real]
  exact congrArg norm (apply_eq_ofReal_re_of_mem_lpUnitNonneg hf x)
lemma re_le_one_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} (hp : 0 < p)
    {f : lp (fun _ : X ↦ ℂ) p} (hf : f ∈ lpUnitNonneg X p) (x : X) : (f x).re ≤ 1 := by
  rw [← norm_apply_eq_re_of_mem_lpUnitNonneg hf x, ← norm_eq_one_of_mem_lpUnitNonneg hf]
  exact lp.norm_apply_le_norm hp.ne' f x
lemma re_mem_Icc_of_mem_lpUnitNonneg {X : Type*} {p : ℝ≥0∞} (hp : 0 < p)
    {f : lp (fun _ : X ↦ ℂ) p} (hf : f ∈ lpUnitNonneg X p) (x : X) :
    (f x).re ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨re_nonneg_of_mem_lpUnitNonneg hf x, re_le_one_of_mem_lpUnitNonneg hp hf x⟩
lemma hasSum_re_sq_of_mem_lpUnitNonneg {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg X 2) : HasSum (fun x : X ↦ ((f x).re) ^ 2) 1 := by
  have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) f
  rw [norm_eq_one_of_mem_lpUnitNonneg hf, ENNReal.toReal_ofNat, Real.one_rpow] at hsum
  exact hsum.congr_fun fun x ↦ by
    rw [norm_apply_eq_re_of_mem_lpUnitNonneg hf x, Real.rpow_two]
lemma tsum_re_sq_of_mem_lpUnitNonneg {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg X 2) : (∑' x : X, ((f x).re) ^ 2) = 1 :=
  (hasSum_re_sq_of_mem_lpUnitNonneg hf).tsum_eq

/-- Lifts a real-valued function `f : X → ℝ` satisfying `Memℓp f p` into `lp (fun _ : X ↦ ℂ) p`
by coordinatewise coercion `x ↦ (f x : ℂ)`. -/
def ofRealFun (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p) : lp (fun _ : X ↦ ℂ) p :=
  ⟨fun x ↦ (f x : ℂ), hf.mono' fun x ↦ (Complex.norm_real (f x)).le⟩
lemma ofRealFun_def (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p) :
    ofRealFun p f hf = ⟨fun x ↦ (f x : ℂ), hf.mono' fun x ↦ (Complex.norm_real (f x)).le⟩ := rfl
@[simp, grind =] lemma ofRealFun_apply (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p)
    (x : X) : (ofRealFun p f hf : X → ℂ) x = (f x : ℂ) := rfl
@[simp, grind =] lemma re_ofRealFun_apply (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p)
    (x : X) : ((ofRealFun p f hf : X → ℂ) x).re = f x := Complex.ofReal_re (f x)
@[simp, grind =] lemma im_ofRealFun_apply (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p)
    (x : X) : ((ofRealFun p f hf : X → ℂ) x).im = 0 := Complex.ofReal_im (f x)
@[simp, grind =] lemma support_ofRealFun (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p) :
    Function.support (ofRealFun p f hf : X → ℂ) = Function.support f := by
  ext x; simp [Function.mem_support]
@[simp, grind =] lemma norm_ofRealFun (p : ℝ≥0∞) {X : Type*} (f : X → ℝ) (hf : Memℓp f p) :
    ‖ofRealFun p f hf‖ = ‖toLp f hf‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [lp.norm_eq_card_dsupport, Nat.cast_inj]; congr 1; ext x; simp
  · exact le_antisymm (lp.norm_mono hp fun x ↦ (Complex.norm_real (f x)).le)
      (lp.norm_mono hp fun x ↦ (Complex.norm_real (f x)).ge)
@[simp, grind =] lemma ofRealFun_mem_lpUnitNonneg_iff {p : ℝ≥0∞} {X : Type*}
    {f : X → ℝ} {hf : Memℓp f p} :
    ofRealFun p f hf ∈ lpUnitNonneg X p ↔ ‖toLp f hf‖ = 1 ∧ ∀ x : X, 0 ≤ f x := by
  simp [mem_lpUnitNonneg_iff]
end UnitNonneg

section CongrEquiv

private lemma memℓp_comp_equiv {p : ℝ≥0∞} {X Y : Type*} (e : Y ≃ X) {f : X → ℂ}
    (hf : Memℓp f p) : Memℓp (fun y ↦ f (e y)) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [memℓp_zero_iff] at hf ⊢; exact hf.preimage e.injective.injOn
  · rw [memℓp_infty_iff] at hf ⊢
    have hr : (Set.range fun y ↦ ‖f (e y)‖) = Set.range fun x ↦ ‖f x‖ :=
      e.surjective.range_comp (fun x ↦ ‖f x‖)
    rwa [hr]
  · rw [memℓp_gen_iff hp] at hf ⊢; exact e.summable_iff.mpr hf

private lemma norm_comp_equiv {p : ℝ≥0∞} {X Y : Type*} (e : Y ≃ X) (f : lp (fun _ : X ↦ ℂ) p) :
    ‖(⟨fun y ↦ f (e y), memℓp_comp_equiv e f.prop⟩ : lp (fun _ : Y ↦ ℂ) p)‖ = ‖f‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp only [lp.norm_eq_card_dsupport, Nat.cast_inj]
    exact Finset.card_bij (fun y _ ↦ e y) (fun y hy ↦ by simpa using hy)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun x hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩)
  · simpa only [lp.norm_eq_ciSup] using e.iSup_comp (g := fun x ↦ ‖f x‖)
  · simp only [lp.norm_eq_tsum_rpow hp]; rw [e.tsum_eq (fun x ↦ ‖f x‖ ^ p.toReal)]

/-- Linear isometric equivalence between `lp (fun _ : X ↦ ℂ) p` and `lp (fun _ : Y ↦ ℂ) p`
induced by an index bijection `e : X ≃ Y` via `(congrEquiv p e f) y = f (e.symm y)`. -/
noncomputable def congrEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*} (e : X ≃ Y) :
    lp (fun _ : X ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : Y ↦ ℂ) p where
  toFun f := ⟨fun y ↦ f (e.symm y), by exact memℓp_comp_equiv e.symm f.prop⟩
  invFun g := ⟨fun x ↦ g (e x), by exact memℓp_comp_equiv e g.prop⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by ext x; exact congrArg f (e.symm_apply_apply x)
  right_inv g := by ext y; exact congrArg g (e.apply_symm_apply y)
  norm_map' f := by exact norm_comp_equiv e.symm f

lemma congrEquiv_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*} (e : X ≃ Y)
    (f : lp (fun _ : X ↦ ℂ) p) : (congrEquiv p e f : Y → ℂ) = fun y ↦ f (e.symm y) := rfl
@[simp, grind =] lemma congrEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*} (e : X ≃ Y)
    (f : lp (fun _ : X ↦ ℂ) p) (y : Y) : (congrEquiv p e f : Y → ℂ) y = f (e.symm y) := rfl
@[simp, grind =] lemma congrEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*} (e : X ≃ Y)
    (g : lp (fun _ : Y ↦ ℂ) p) (x : X) : ((congrEquiv p e).symm g : X → ℂ) x = g (e x) := rfl
@[simp, grind =] lemma mem_lpUnitNonneg_congrEquiv_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Type*}
    (e : X ≃ Y) {f : lp (fun _ : X ↦ ℂ) p} :
    congrEquiv p e f ∈ lpUnitNonneg Y p ↔ f ∈ lpUnitNonneg X p := by
  simp only [mem_lpUnitNonneg_iff, LinearIsometryEquiv.norm_map, congrEquiv_apply]
  exact and_congr_right'
    ⟨fun h x ↦ by simpa only [e.symm_apply_apply] using h (e x), fun h y ↦ h (e.symm y)⟩
@[simp, grind =] lemma support_congrEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*} (e : X ≃ Y)
    (f : lp (fun _ : X ↦ ℂ) p) :
    Function.support (congrEquiv p e f : Y → ℂ) = e '' Function.support (f : X → ℂ) := by
  ext y; simp only [Function.mem_support, congrEquiv_apply, Set.mem_image]
  exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
    by rintro ⟨x, hx, rfl⟩; simpa only [e.symm_apply_apply] using hx⟩
end CongrEquiv

/-! ### 2. Group translations on $\ell^p(G)$ and uniform amenability -/

section Translations
variable {G : Type*} [Group G]

/-- Right $\gamma$-translation on $\ell^p(G, \mathbb{C})$ as a linear isometric equivalence,
mapping $f$ to $h \mapsto f(h \gamma)$. -/
noncomputable def rightTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G) :
    lp (fun _ : G ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) p := congrEquiv p (Equiv.mulRight γ⁻¹)
lemma rightTranslateLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G) :
    rightTranslateLp p γ = congrEquiv p (Equiv.mulRight γ⁻¹) := rfl
@[simp, grind =] lemma rightTranslateLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) (h : G) :
    (rightTranslateLp p γ f : G → ℂ) h = f (h * γ) := by simp [rightTranslateLp_def]
@[simp, grind =] lemma rightTranslateLp_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) (h : G) :
    ((rightTranslateLp p γ).symm f : G → ℂ) h = f (h * γ⁻¹) := by simp [rightTranslateLp_def]
@[simp, grind =] lemma rightTranslateLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    rightTranslateLp p (1 : G) =
      LinearIsometryEquiv.refl ℂ (lp (fun _ : G ↦ ℂ) p) := by ext f h; simp
@[simp, grind =] lemma rightTranslateLp_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ₁ γ₂ : G)
    (f : lp (fun _ : G ↦ ℂ) p) : rightTranslateLp p (γ₁ * γ₂) f =
      rightTranslateLp p γ₁ (rightTranslateLp p γ₂ f) := by ext h; simp [mul_assoc]
lemma rightTranslateLp_inv (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G) :
    rightTranslateLp p γ⁻¹ = (rightTranslateLp p γ).symm := by ext f h; simp

/-- Left $\gamma$-translation on $\ell^p(G, \mathbb{C})$ as a linear isometric equivalence,
mapping $f$ to $h \mapsto f(\gamma^{-1} h)$. -/
noncomputable def leftTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G) :
    lp (fun _ : G ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) p := congrEquiv p (Equiv.mulLeft γ)
lemma leftTranslateLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G) :
    leftTranslateLp p γ = congrEquiv p (Equiv.mulLeft γ) := rfl
@[simp, grind =] lemma leftTranslateLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) (h : G) :
    (leftTranslateLp p γ f : G → ℂ) h = f (γ⁻¹ * h) := by simp [leftTranslateLp_def]
@[simp, grind =] lemma leftTranslateLp_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) (h : G) :
    ((leftTranslateLp p γ).symm f : G → ℂ) h = f (γ * h) := by simp [leftTranslateLp_def]
@[simp, grind =] lemma leftTranslateLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    leftTranslateLp p (1 : G) =
      LinearIsometryEquiv.refl ℂ (lp (fun _ : G ↦ ℂ) p) := by ext f h; simp
@[simp, grind =] lemma leftTranslateLp_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ₁ γ₂ : G)
    (f : lp (fun _ : G ↦ ℂ) p) : leftTranslateLp p (γ₁ * γ₂) f =
      leftTranslateLp p γ₁ (leftTranslateLp p γ₂ f) := by ext h; simp [mul_assoc]
lemma leftTranslateLp_inv (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G) :
    leftTranslateLp p γ⁻¹ = (leftTranslateLp p γ).symm := by ext f h; simp
lemma leftTranslateLp_rightTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ₁ γ₂ : G)
    (f : lp (fun _ : G ↦ ℂ) p) : leftTranslateLp p γ₁ (rightTranslateLp p γ₂ f) =
      rightTranslateLp p γ₂ (leftTranslateLp p γ₁ f) := by ext h; simp [mul_assoc]
@[simp, grind =] lemma mem_lpUnitNonneg_rightTranslateLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (γ : G)
    {f : lp (fun _ : G ↦ ℂ) p} : rightTranslateLp p γ f ∈ lpUnitNonneg G p ↔
      f ∈ lpUnitNonneg G p := mem_lpUnitNonneg_congrEquiv_iff (Equiv.mulRight γ⁻¹)
@[simp, grind =] lemma mem_lpUnitNonneg_leftTranslateLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (γ : G)
    {f : lp (fun _ : G ↦ ℂ) p} : leftTranslateLp p γ f ∈ lpUnitNonneg G p ↔
      f ∈ lpUnitNonneg G p := mem_lpUnitNonneg_congrEquiv_iff (Equiv.mulLeft γ)
@[simp, grind =] lemma support_leftTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) : Function.support (leftTranslateLp p γ f : G → ℂ) =
      (γ * ·) '' Function.support (f : G → ℂ) := support_congrEquiv p (Equiv.mulLeft γ) f
@[simp, grind =] lemma support_rightTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) : Function.support (rightTranslateLp p γ f : G → ℂ) =
      (· * γ⁻¹) '' Function.support (f : G → ℂ) := support_congrEquiv p (Equiv.mulRight γ⁻¹) f
@[simp, grind =] lemma norm_sub_rightTranslateLp_inv (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : G)
    (f : lp (fun _ : G ↦ ℂ) p) :
    ‖f - rightTranslateLp p γ⁻¹ f‖ = ‖f - rightTranslateLp p γ f‖ := by
  have h := ((rightTranslateLp p γ).norm_map (f - rightTranslateLp p γ⁻¹ f)).symm
  rw [map_sub, ← rightTranslateLp_mul, mul_inv_cancel, rightTranslateLp_one] at h
  simpa [norm_sub_rev] using h

end Translations

section UniformAmenability

/-- Uniform amenability of an indexed family of generated groups $\{(G_i, S_i)\}_{i \in I}$:
for every $\varepsilon > 0$ there exist $D > 0$ and functions $f_i : G_i \to [0, 1]$ with
$\sum_{\gamma \in G_i} f_i(\gamma)^2 = 1$, $\sum_{\gamma \in G_i} (f_i(\gamma) - f_i(\gamma s))^2
\le \varepsilon^2$ for all $s \in S_i$, and $\mathrm{supp}(f_i) \subseteq B(1_{G_i}, D)$. -/
def IsUniformlyAmenableFamily {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ f : ∀ i, G i → ℝ, ∀ i : I,
    (∀ γ : G i, f i γ ∈ Set.Icc (0 : ℝ) 1) ∧ HasSum (fun γ : G i ↦ (f i γ) ^ 2) 1 ∧
    (∀ s ∈ S i, ∑' γ : G i, (f i γ - f i (γ * s)) ^ 2 ≤ ε ^ 2) ∧
    Function.support (f i) ⊆ {γ : G i | wordDist (S i) 1 γ ≤ D}
lemma isUniformlyAmenableFamily_def {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) :
    IsUniformlyAmenableFamily S = (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ f : ∀ i, G i → ℝ, ∀ i : I,
      (∀ γ : G i, f i γ ∈ Set.Icc (0 : ℝ) 1) ∧ HasSum (fun γ : G i ↦ (f i γ) ^ 2) 1 ∧
      (∀ s ∈ S i, ∑' γ : G i, (f i γ - f i (γ * s)) ^ 2 ≤ ε ^ 2) ∧
      Function.support (f i) ⊆ {γ : G i | wordDist (S i) 1 γ ≤ D}) := rfl
lemma isUniformlyAmenableFamily_iff {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} :
    IsUniformlyAmenableFamily S ↔ ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ f : ∀ i, G i → ℝ, ∀ i : I,
      (∀ γ : G i, f i γ ∈ Set.Icc (0 : ℝ) 1) ∧ HasSum (fun γ : G i ↦ (f i γ) ^ 2) 1 ∧
      (∀ s ∈ S i, ∑' γ : G i, (f i γ - f i (γ * s)) ^ 2 ≤ ε ^ 2) ∧
      Function.support (f i) ⊆ {γ : G i | wordDist (S i) 1 γ ≤ D} := Iff.rfl

/-- Characterization of `IsUniformlyAmenableFamily` in terms of unit nonnegative vectors
$f_i \in \ell^2(G_i)_{1,+}$ satisfying $\|f_i - s \cdot f_i\|_2 \le \varepsilon$ for $s \in S_i$
and $\mathrm{supp}(f_i) \subseteq B(1_{G_i}, D)$. -/
theorem isUniformlyAmenableFamily_iff_lpUnitNonneg {I : Type*} {G : I → Type*}
    [∀ i, Group (G i)] {S : ∀ i, Set (G i)} :
    IsUniformlyAmenableFamily S ↔
      ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
        ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
          f i ∈ lpUnitNonneg (G i) 2 ∧
          (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
          Function.support (f i : G i → ℂ) ⊆ {γ : G i | wordDist (S i) 1 γ ≤ D} := by
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  constructor
  · intro h ε hε
    obtain ⟨D, hD, f, hf⟩ := h ε hε
    have hf_mem : ∀ i, Memℓp (f i) 2 := fun i ↦ (memℓp_gen_iff h2pos).mpr
      ((hf i).2.1.summable.congr fun γ ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])
    refine ⟨D, hD, fun i ↦ ofRealFun 2 (f i) (hf_mem i), fun i ↦ ?_⟩
    obtain ⟨hf_Icc, hf_sum, hf_var, hf_supp⟩ := hf i
    refine ⟨ofRealFun_mem_lpUnitNonneg_iff.mpr ⟨?_, fun γ ↦ (hf_Icc γ).1⟩,
      fun s hs ↦ lp.norm_le_of_tsum_le h2pos hε.le ?_, by rwa [support_ofRealFun]⟩
    · have hsq : ‖toLp (f i) (hf_mem i)‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
        rw [lp.norm_rpow_eq_tsum h2pos]
        exact (hf_sum.congr_fun fun γ ↦ by
          rw [toLp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]).tsum_eq
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [lp.norm_nonneg' (toLp (f i) (hf_mem i))])
    · have hterm : (fun γ : G i ↦
          ‖(ofRealFun 2 (f i) (hf_mem i) -
              rightTranslateLp 2 s (ofRealFun 2 (f i) (hf_mem i))) γ‖ ^
            (2 : ℝ≥0∞).toReal) = fun γ : G i ↦ (f i γ - f i (γ * s)) ^ 2 := by
        ext γ
        simp only [lp.coeFn_sub, Pi.sub_apply, ofRealFun_apply, rightTranslateLp_apply,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat,
          Real.rpow_two, sq_abs]
      rw [hterm, ENNReal.toReal_ofNat, Real.rpow_two]; exact hf_var s hs
  · intro h ε hε
    obtain ⟨D, hD, F, hF⟩ := h ε hε
    refine ⟨D, hD, fun i γ ↦ ((F i : G i → ℂ) γ).re, fun i ↦ ?_⟩
    obtain ⟨hF_unit, hF_var, hF_supp⟩ := hF i
    refine ⟨fun γ ↦ re_mem_Icc_of_mem_lpUnitNonneg (by simp) hF_unit γ,
      hasSum_re_sq_of_mem_lpUnitNonneg hF_unit, fun s hs ↦ ?_, fun γ hγ ↦ hF_supp ?_⟩
    · have hterm : (fun γ : G i ↦ (((F i : G i → ℂ) γ).re - ((F i : G i → ℂ) (γ * s)).re) ^ 2) =
          fun γ : G i ↦ ‖(F i - rightTranslateLp 2 s (F i)) γ‖ ^ (2 : ℝ≥0∞).toReal := by
        ext γ
        have hsub : ((F i - rightTranslateLp 2 s (F i)) : G i → ℂ) γ =
            ((((F i : G i → ℂ) γ).re - ((F i : G i → ℂ) (γ * s)).re : ℝ) : ℂ) := by
          have h1 : ((F i - rightTranslateLp 2 s (F i)) : G i → ℂ) γ =
              (F i : G i → ℂ) γ - (F i : G i → ℂ) (γ * s) := by
            change (F i : G i → ℂ) γ - (rightTranslateLp 2 s (F i) : G i → ℂ) γ = _
            rw [rightTranslateLp_apply]
          rw [h1, Complex.ofReal_sub]
          exact congrArg₂ Sub.sub (apply_eq_ofReal_re_of_mem_lpUnitNonneg hF_unit γ)
            (apply_eq_ofReal_re_of_mem_lpUnitNonneg hF_unit (γ * s))
        change _ = ‖((F i - rightTranslateLp 2 s (F i)) : G i → ℂ) γ‖ ^ (2 : ℝ≥0∞).toReal
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
      rw [hterm, ← lp.norm_rpow_eq_tsum h2pos, ENNReal.toReal_ofNat, Real.rpow_two]
      exact pow_le_pow_left₀ (lp.norm_nonneg' _) (hF_var s hs) 2
    · rw [Function.mem_support] at hγ ⊢
      exact fun h0 ↦ hγ (by simpa using congrArg Complex.re h0)

end UniformAmenability

/-! ### 3. Coarse geometry: bounded geometry, $R$-boundaries, coarse maps, and disjoint unions -/

section BoundedGeometryAndBoundaries

/-- Characterization of `CoarseSpace.IsUniformlyLocallyFinite` on
`CoarseSpace.ofPseudoMetricSpace X` via finiteness and `Set.ncard` bounds on closed balls. -/
theorem isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le
    {X : Type*} [PseudoMetricSpace X] :
    @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) ↔
      ∀ R : ℝ, 0 < R → ∃ M : ℕ, ∀ x : X,
        (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M := by
  rw [@CoarseSpace.isUniformlyLocallyFinite_iff_univ X (CoarseSpace.ofPseudoMetricSpace X),
    @CoarseSpace.isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff X _ Set.univ]
  have hball : ∀ (x : X) (R : ℝ),
      Metric.closedBall x R = {y ∈ (Set.univ : Set X) | dist x y ≤ R} :=
    fun x R ↦ by ext y; simp [Metric.mem_closedBall, dist_comm]
  refine ⟨fun h R _ ↦ ?_, fun h R ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h R; exact ⟨M, fun x ↦ by simpa only [hball x R] using hM x⟩
  · obtain ⟨M, hM⟩ := h (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    refine ⟨M, fun x ↦ ?_⟩
    have hsub : {y ∈ (Set.univ : Set X) | dist x y ≤ R} ⊆ Metric.closedBall x (max R 1) :=
      fun y hy ↦ by rw [Metric.mem_closedBall, dist_comm]; exact hy.2.trans (le_max_left R 1)
    exact ⟨(hM x).1.subset hsub, (Set.ncard_le_ncard hsub (hM x).1).trans (hM x).2⟩

/-- Characterization of `CoarseSpace.IsUniformlyLocallyFinite` on
`CoarseSpace.ofPseudoMetricSpace X` via `Set.encard` bounds on closed balls. -/
theorem isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_encard_le
    {X : Type*} [PseudoMetricSpace X] :
    @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) ↔
      ∀ R : ℝ, 0 < R → ∃ M : ℕ, ∀ x : X, (Metric.closedBall x R).encard ≤ M := by
  simp_rw [isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le,
    Set.encard_le_coe_iff_finite_ncard_le]

/-- Equivalence between `Metric.HasBoundedGeometryDiscrete X` and
`@CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X)`. -/
theorem hasBoundedGeometryDiscrete_iff_isUniformlyLocallyFinite
    {X : Type*} [PseudoMetricSpace X] :
    Metric.HasBoundedGeometryDiscrete X ↔
      @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) := by
  rw [Metric.hasBoundedGeometryDiscrete_iff,
    isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le]

/-- The $R$-neighborhood $\mathcal{N}_R(A) = \{x \in X : d(x, A) \le R\}$ of $A \subseteq X$. -/
def rNeighborhood {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) : Set X :=
  {x : X | Metric.infEDist x A ≤ ENNReal.ofReal R}
/-- The $R$-boundary $\partial_R A = \{x \in X \setminus A : d(x, A) \le R\}$ of $A \subseteq X$. -/
def rBoundary {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) : Set X :=
  {x : X | x ∉ A ∧ Metric.infEDist x A ≤ ENNReal.ofReal R}
lemma rNeighborhood_def {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) :
    rNeighborhood R A = {x : X | Metric.infEDist x A ≤ ENNReal.ofReal R} := rfl
lemma rBoundary_def {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) :
    rBoundary R A = {x : X | x ∉ A ∧ Metric.infEDist x A ≤ ENNReal.ofReal R} := rfl
@[simp, grind =] lemma mem_rNeighborhood_iff {X : Type*} [PseudoMetricSpace X] {R : ℝ}
    {A : Set X} {x : X} : x ∈ rNeighborhood R A ↔ Metric.infEDist x A ≤ ENNReal.ofReal R := Iff.rfl
@[simp, grind =] lemma mem_rBoundary_iff {X : Type*} [PseudoMetricSpace X] {R : ℝ}
    {A : Set X} {x : X} :
    x ∈ rBoundary R A ↔ x ∉ A ∧ Metric.infEDist x A ≤ ENNReal.ofReal R := Iff.rfl
lemma rBoundary_eq_rNeighborhood_diff {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) :
    rBoundary R A = rNeighborhood R A \ A := by ext x; simp [and_comm]
lemma subset_rNeighborhood {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) :
    A ⊆ rNeighborhood R A := fun x hx ↦ by simp [Metric.infEDist_zero_of_mem hx]
@[simp, grind =] lemma rNeighborhood_empty {X : Type*} [PseudoMetricSpace X] (R : ℝ) :
    rNeighborhood R (∅ : Set X) = ∅ := by ext x; simp
@[simp, grind =] lemma rBoundary_empty {X : Type*} [PseudoMetricSpace X] (R : ℝ) :
    rBoundary R (∅ : Set X) = ∅ := by ext x; simp
lemma mem_rNeighborhood_of_mem_of_dist_le {X : Type*} [PseudoMetricSpace X] {R : ℝ} {A : Set X}
    {x a : X} (ha : a ∈ A) (hxa : dist x a ≤ R) : x ∈ rNeighborhood R A :=
  (Metric.infEDist_le_edist_of_mem ha).trans (edist_dist x a ▸ ENNReal.ofReal_le_ofReal hxa)
/-- When $A \subseteq X$ is finite and $R \ge 0$, $x \in \mathcal{N}_R(A)$ holds if and only if
there exists $a \in A$ with $\mathrm{dist}(x, a) \le R$. -/
theorem mem_rNeighborhood_iff_exists_dist_le_of_finite {X : Type*} [PseudoMetricSpace X]
    {R : ℝ} {A : Set X} (hA : A.Finite) (hR : 0 ≤ R) {x : X} :
    x ∈ rNeighborhood R A ↔ ∃ a ∈ A, dist x a ≤ R := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha, hxa⟩ ↦ mem_rNeighborhood_of_mem_of_dist_le ha hxa⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp at hx
  · obtain ⟨a, haFin, hmin⟩ := Finset.exists_min_image hA.toFinset (fun b ↦ edist x b)
      (hA.toFinset_nonempty.mpr hAne)
    have hle : edist x a ≤ Metric.infEDist x A :=
      le_iInf₂ fun b hb ↦ hmin b (hA.mem_toFinset.mpr hb)
    have hdist : ENNReal.ofReal (dist x a) ≤ ENNReal.ofReal R := by
      rw [← edist_dist]; exact hle.trans (mem_rNeighborhood_iff.mp hx)
    exact ⟨a, hA.mem_toFinset.mp haFin, (ENNReal.ofReal_le_ofReal_iff hR).mp hdist⟩
/-- When $A \subseteq X$ is finite and $R \ge 0$, $x \in \partial_R A$ holds if and only if
$x \notin A$ and there exists $a \in A$ with $\mathrm{dist}(x, a) \le R$. -/
theorem mem_rBoundary_iff_exists_dist_le_of_finite {X : Type*} [PseudoMetricSpace X]
    {R : ℝ} {A : Set X} (hA : A.Finite) (hR : 0 ≤ R) {x : X} :
    x ∈ rBoundary R A ↔ x ∉ A ∧ ∃ a ∈ A, dist x a ≤ R := by
  rw [mem_rBoundary_iff, ← mem_rNeighborhood_iff,
    mem_rNeighborhood_iff_exists_dist_le_of_finite hA hR]
/-- A subset $A \subseteq X$ is $R$-connected if any two points in $A$ can be joined by a finite
chain in $A$ of step size at most $R$. -/
def IsRConnected {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ (n : ℕ) (γ : Fin (n + 1) → X),
    γ 0 = x ∧ γ (Fin.last n) = y ∧ (∀ k, γ k ∈ A) ∧
      ∀ i : Fin n, dist (γ i.castSucc) (γ i.succ) ≤ R
lemma isRConnected_def {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A : Set X) :
    IsRConnected R A = (∀ x ∈ A, ∀ y ∈ A, ∃ (n : ℕ) (γ : Fin (n + 1) → X),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ (∀ k, γ k ∈ A) ∧
        ∀ i : Fin n, dist (γ i.castSucc) (γ i.succ) ≤ R) := rfl
lemma isRConnected_iff {X : Type*} [PseudoMetricSpace X] {R : ℝ} {A : Set X} :
    IsRConnected R A ↔ ∀ x ∈ A, ∀ y ∈ A, ∃ (n : ℕ) (γ : Fin (n + 1) → X),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ (∀ k, γ k ∈ A) ∧
        ∀ i : Fin n, dist (γ i.castSucc) (γ i.succ) ≤ R := Iff.rfl
@[simp] lemma isRConnected_empty {X : Type*} [PseudoMetricSpace X] (R : ℝ) :
    IsRConnected R (∅ : Set X) := fun _ hx ↦ hx.elim
@[simp] lemma isRConnected_singleton {X : Type*} [PseudoMetricSpace X] (R : ℝ) (x : X) :
    IsRConnected R ({x} : Set X) := fun _ ha _ hb ↦
  ⟨0, fun _ ↦ x, (Set.mem_singleton_iff.mp ha).symm, (Set.mem_singleton_iff.mp hb).symm,
    fun _ ↦ Set.mem_singleton x, fun i ↦ Fin.elim0 i⟩

end BoundedGeometryAndBoundaries

section CoarseEquivalence

/-- Characterization of `@CoarseSpace.IsCoarseEmbedding` between pseudometric spaces via
non-decreasing nonnegative control functions $\rho_-, \rho_+ : \mathbb{R} \to \mathbb{R}$ tending
to $+\infty$ at $+\infty$. -/
theorem isCoarseEmbedding_ofPseudoMetricSpace_iff_rho
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f ↔ ∃ ρ_minus ρ_plus : ℝ → ℝ,
        Monotone ρ_minus ∧ Monotone ρ_plus ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ ρ_minus t ∧ 0 ≤ ρ_plus t) ∧
        Filter.Tendsto ρ_minus Filter.atTop Filter.atTop ∧
        Filter.Tendsto ρ_plus Filter.atTop Filter.atTop ∧
        ∀ x y : X, ρ_minus (dist x y) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ ρ_plus (dist x y) := by
  rw [CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff]
  refine ⟨fun ⟨ρ₁, ρ₂, h1, h2, htop, hbd⟩ ↦ ⟨fun t ↦ max 0 (ρ₁ t), fun t ↦ max 0 (max t (ρ₂ t)),
    fun _ _ hab ↦ max_le_max_left 0 (h1 hab),
    fun _ _ hab ↦ max_le_max_left 0 (max_le_max hab (h2 hab)),
    fun t _ ↦ ⟨le_max_left 0 (ρ₁ t), le_max_left 0 _⟩,
    Filter.tendsto_atTop_mono (fun t ↦ le_max_right 0 (ρ₁ t)) htop,
    Filter.tendsto_atTop_mono (fun t ↦ (le_max_left t (ρ₂ t)).trans (le_max_right 0 _))
      Filter.tendsto_id,
    fun x y ↦ ⟨max_le dist_nonneg (hbd x y).1,
      (hbd x y).2.trans ((le_max_right _ _).trans (le_max_right 0 _))⟩⟩,
    fun ⟨ρ_minus, ρ_plus, h1, h2, _, htop, _, hbd⟩ ↦ ⟨ρ_minus, ρ_plus, h1, h2, htop, hbd⟩⟩

/-- Characterization of `@CoarseSpace.IsCoarseEquiv` between pseudometric spaces as a coarse
embedding whose range has $C$-neighborhood equal to `Set.univ` for some $C > 0$. -/
theorem isCoarseEquiv_ofPseudoMetricSpace_iff_rho_rNeighborhood
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f ↔
      @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f ∧
        ∃ C : ℝ, 0 < C ∧ rNeighborhood C (Set.range f) = Set.univ := by
  rw [CoarseSpace.isCoarseEquiv_ofPseudoMetricSpace_iff_isCoarseEmbedding]
  refine and_congr_right' ⟨fun ⟨R, _, hR⟩ ↦ ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1),
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩, fun ⟨C, hC, hcov⟩ ↦ ⟨C + 1, by linarith, fun y ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hR y; exact mem_rNeighborhood_of_mem_of_dist_le (Set.mem_range_self x)
      ((dist_comm y (f x)).trans_le (hx.trans (le_max_left R 1)))
  · have hy : Metric.infEDist y (Set.range f) ≤ ENNReal.ofReal C :=
      mem_rNeighborhood_iff.mp (hcov ▸ Set.mem_univ y)
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    obtain ⟨z, ⟨x, rfl⟩, hzx⟩ := Metric.infEDist_lt_iff.mp
      (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hC1).mpr (lt_add_one C)))
    rw [edist_comm, edist_dist] at hzx
    exact ⟨x, ((ENNReal.ofReal_lt_ofReal_iff hC1).mp hzx).le⟩
end CoarseEquivalence

section CoarseDisjointUnion

/-- Relational predicate expressing that a metric space $Y$ identified via
$e : (\sum_n X_n) \simeq Y$ is a coarse disjoint union of $\{X_n\}_{n \in \mathbb{N}}$. -/
def IsCoarseDisjointUnion (X : ℕ → Type*) [∀ n, MetricSpace (X n)]
    {Y : Type*} [MetricSpace Y] (e : (Σ n : ℕ, X n) ≃ Y) : Prop :=
  (∀ (n : ℕ) (x x' : X n), dist (e ⟨n, x⟩) (e ⟨n, x'⟩) = dist x x') ∧
  ∀ ⦃n m : ℕ⦄, n ≠ m → ∀ (x : X n) (y : X m), (n : ℝ) + (m : ℝ) +
    Metric.diam (Set.univ : Set (X n)) + Metric.diam (Set.univ : Set (X m)) ≤
      dist (e ⟨n, x⟩) (e ⟨m, y⟩)
lemma isCoarseDisjointUnion_def (X : ℕ → Type*) [∀ n, MetricSpace (X n)]
    {Y : Type*} [MetricSpace Y] (e : (Σ n : ℕ, X n) ≃ Y) : IsCoarseDisjointUnion X e =
      ((∀ (n : ℕ) (x x' : X n), dist (e ⟨n, x⟩) (e ⟨n, x'⟩) = dist x x') ∧
      ∀ ⦃n m : ℕ⦄, n ≠ m → ∀ (x : X n) (y : X m), (n : ℝ) + (m : ℝ) +
        Metric.diam (Set.univ : Set (X n)) + Metric.diam (Set.univ : Set (X m)) ≤
          dist (e ⟨n, x⟩) (e ⟨m, y⟩)) := rfl
lemma isCoarseDisjointUnion_iff {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {Y : Type*} [MetricSpace Y] {e : (Σ n : ℕ, X n) ≃ Y} : IsCoarseDisjointUnion X e ↔
      (∀ (n : ℕ) (x x' : X n), dist (e ⟨n, x⟩) (e ⟨n, x'⟩) = dist x x') ∧
      ∀ ⦃n m : ℕ⦄, n ≠ m → ∀ (x : X n) (y : X m), (n : ℝ) + (m : ℝ) +
        Metric.diam (Set.univ : Set (X n)) + Metric.diam (Set.univ : Set (X m)) ≤
          dist (e ⟨n, x⟩) (e ⟨m, y⟩) := Iff.rfl

/-- Canonical carrier for a coarse disjoint union of $\{X_n\}_{n \in \mathbb{N}}$. -/
@[ext] structure CoarseDisjointUnion (X : ℕ → Type*) where
  /-- Wraps a pair $\langle n, x \rangle \in \sum_{n \in \mathbb{N}} X_n$. -/
  ofSigma ::
  /-- Extracts the underlying dependent pair in $\sum_{n \in \mathbb{N}} X_n$. -/
  toSigma : Σ n : ℕ, X n
@[simp] lemma CoarseDisjointUnion.toSigma_ofSigma {X : ℕ → Type*} (p : Σ n : ℕ, X n) :
    (CoarseDisjointUnion.ofSigma p).toSigma = p := rfl
@[simp] lemma CoarseDisjointUnion.ofSigma_toSigma {X : ℕ → Type*} (u : CoarseDisjointUnion X) :
    CoarseDisjointUnion.ofSigma u.toSigma = u := rfl
/-- Canonical bijection between `CoarseDisjointUnion X` and $\sum_{n \in \mathbb{N}} X_n$. -/
def CoarseDisjointUnion.equivSigma {X : ℕ → Type*} : CoarseDisjointUnion X ≃ Σ n : ℕ, X n where
  toFun := CoarseDisjointUnion.toSigma; invFun := CoarseDisjointUnion.ofSigma
  left_inv u := by cases u; rfl
  right_inv _ := rfl
@[simp, grind =] lemma CoarseDisjointUnion.equivSigma_apply {X : ℕ → Type*}
    (u : CoarseDisjointUnion X) : CoarseDisjointUnion.equivSigma u = u.toSigma := rfl
@[simp, grind =] lemma CoarseDisjointUnion.equivSigma_symm_apply {X : ℕ → Type*}
    (p : Σ n : ℕ, X n) : CoarseDisjointUnion.equivSigma.symm p = .ofSigma p := rfl
private noncomputable def cduWeight (X : ℕ → Type*) [∀ n, MetricSpace (X n)] (n : ℕ) : ℝ :=
  (n : ℝ) + 1 + Metric.diam (Set.univ : Set (X n))
private lemma cduWeight_pos (X : ℕ → Type*) [∀ n, MetricSpace (X n)] (n : ℕ) :
    0 < cduWeight X n := by
  dsimp [cduWeight]; linarith [Nat.cast_nonneg (α := ℝ) n,
    Metric.diam_nonneg (s := (Set.univ : Set (X n)))]
private lemma dist_le_cduWeight (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)]
    (n : ℕ) (x y : X n) : dist x y ≤ cduWeight X n := by
  have hdiam := Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
    (Set.mem_univ x) (Set.mem_univ y)
  dsimp [cduWeight]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Canonical `MetricSpace` structure on `CoarseDisjointUnion X` for finite metric spaces. -/
noncomputable instance CoarseDisjointUnion.instMetricSpace {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)] : MetricSpace (CoarseDisjointUnion X) where
  dist u v := if h : u.toSigma.1 = v.toSigma.1 then dist (h ▸ u.toSigma.2) v.toSigma.2
    else ((u.toSigma.1 : ℝ) + 1 + Metric.diam (Set.univ : Set (X u.toSigma.1))) +
      ((v.toSigma.1 : ℝ) + 1 + Metric.diam (Set.univ : Set (X v.toSigma.1)))
  dist_self u := by simp
  dist_comm := fun ⟨⟨n, x⟩⟩ ⟨⟨m, y⟩⟩ ↦ by
    change (if h : n = m then dist (h ▸ x) y else cduWeight X n + cduWeight X m) =
      (if h : m = n then dist (h ▸ y) x else cduWeight X m + cduWeight X n)
    rcases eq_or_ne n m with rfl | h
    · rw [dite_eq_left rfl, dite_eq_left rfl, dist_comm]
    · rw [dite_eq_right h, dite_eq_right (Ne.symm h), add_comm]
  dist_triangle := fun ⟨⟨n, x⟩⟩ ⟨⟨m, y⟩⟩ ⟨⟨k, z⟩⟩ ↦ by
    change (if h : n = k then dist (h ▸ x) z else cduWeight X n + cduWeight X k) ≤
      (if h : n = m then dist (h ▸ x) y else cduWeight X n + cduWeight X m) +
        (if h : m = k then dist (h ▸ y) z else cduWeight X m + cduWeight X k)
    rcases eq_or_ne n k with rfl | hnk <;> rcases eq_or_ne n m with rfl | hnm
    · simp only [↓reduceDIte]; exact dist_triangle x y z
    · rw [dite_eq_left rfl, dite_eq_right hnm, dite_eq_right (Ne.symm hnm)]
      linarith [dist_le_cduWeight X n x z, cduWeight_pos X n, cduWeight_pos X m]
    · rw [dite_eq_right hnk, dite_eq_left rfl, dite_eq_right hnk]
      linarith [dist_nonneg (x := x) (y := y)]
    · rcases eq_or_ne m k with rfl | hmk
      · rw [dite_eq_right hnk, dite_eq_right hnm, dite_eq_left rfl]
        linarith [dist_nonneg (x := y) (y := z)]
      · rw [dite_eq_right hnk, dite_eq_right hnm, dite_eq_right hmk]; linarith [cduWeight_pos X m]
  eq_of_dist_eq_zero := fun {u v} hd ↦ by
    rcases u with ⟨⟨n, x⟩⟩; rcases v with ⟨⟨m, y⟩⟩
    change (if h : n = m then dist (h ▸ x) y else cduWeight X n + cduWeight X m) = 0 at hd
    rcases eq_or_ne n m with rfl | h
    · rw [dite_eq_left rfl] at hd
      exact congrArg CoarseDisjointUnion.ofSigma (Sigma.ext rfl (heq_of_eq (eq_of_dist_eq_zero hd)))
    · rw [dite_eq_right h] at hd; linarith [cduWeight_pos X n, cduWeight_pos X m]
@[simp, grind =] lemma CoarseDisjointUnion.dist_ofSigma_same {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)] (n : ℕ) (x x' : X n) :
    dist (CoarseDisjointUnion.ofSigma ⟨n, x⟩) (CoarseDisjointUnion.ofSigma ⟨n, x'⟩) =
      dist x x' := dite_eq_left rfl
lemma CoarseDisjointUnion.dist_ofSigma_ne {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)] {n m : ℕ} (h : n ≠ m) (x : X n) (y : X m) :
    dist (CoarseDisjointUnion.ofSigma ⟨n, x⟩) (CoarseDisjointUnion.ofSigma ⟨m, y⟩) =
      ((n : ℝ) + 1 + Metric.diam (Set.univ : Set (X n))) +
        ((m : ℝ) + 1 + Metric.diam (Set.univ : Set (X m))) := dite_eq_right h
/-- The canonical carrier `CoarseDisjointUnion X` satisfies `IsCoarseDisjointUnion`. -/
theorem isCoarseDisjointUnion_coarseDisjointUnion (X : ℕ → Type*)
    [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)] :
    IsCoarseDisjointUnion X (CoarseDisjointUnion.equivSigma (X := X)).symm := by
  refine ⟨fun n x x' ↦ by simp, fun n m hnm x y ↦ ?_⟩
  simp only [CoarseDisjointUnion.equivSigma_symm_apply, CoarseDisjointUnion.dist_ofSigma_ne hnm]
  linarith
end CoarseDisjointUnion

/-! ### 4. Variation, Property A, and Uniform Property A -/

section VariationAndPropertyA

/-- A map $f : X \to Y$ between pseudometric spaces has $(\varepsilon, R)$-variation if
$\mathrm{dist}(x, y) \le R$ implies $\mathrm{dist}(f(x), f(y)) \le \varepsilon$ for all
$x, y \in X$. -/
def HasVariation {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε R : ℝ) (f : X → Y) : Prop := ∀ x y : X, dist x y ≤ R → dist (f x) (f y) ≤ ε
lemma hasVariation_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε R : ℝ) (f : X → Y) :
    HasVariation ε R f = (∀ x y : X, dist x y ≤ R → dist (f x) (f y) ≤ ε) := rfl
@[simp, grind =] lemma hasVariation_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε R : ℝ} {f : X → Y} :
    HasVariation ε R f ↔ ∀ x y : X, dist x y ≤ R → dist (f x) (f y) ≤ ε := Iff.rfl
lemma HasVariation.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε ε' R R' : ℝ} {f : X → Y} (hf : HasVariation ε R f) (hε : ε ≤ ε') (hR : R' ≤ R) :
    HasVariation ε' R' f := fun x y hxy ↦ (hf x y (hxy.trans hR)).trans hε

/-- Yu's Property A for a pseudometric space $X$: for every $\varepsilon > 0$ and $R > 0$, there
exist nonempty finite subsets $\{A_x\}_{x \in X}$ of $X \times \mathbb{N}$ and $S > 0$ such that
$A_x \cap A_y$ is nonempty with $\sharp(A_x \triangle A_y) / \sharp(A_x \cap A_y) \le \varepsilon$
whenever $\mathrm{dist}(x, y) \le R$, and $A_x \subseteq B(x, S) \times \mathbb{N}$ for all
$x \in X$. -/
def HasPropertyA (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
    ∃ (A : X → Set (X × ℕ)) (S : ℝ), 0 < S ∧ (∀ x : X, (A x).Finite ∧ (A x).Nonempty) ∧
      (∀ x y : X, dist x y ≤ R → (A x ∩ A y).Nonempty ∧
        ((symmDiff (A x) (A y)).ncard : ℝ) / ((A x ∩ A y).ncard : ℝ) ≤ ε) ∧
      ∀ x : X, A x ⊆ Metric.closedBall x S ×ˢ (Set.univ : Set ℕ)
lemma hasPropertyA_def (X : Type*) [PseudoMetricSpace X] :
    HasPropertyA X = (∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ (A : X → Set (X × ℕ)) (S : ℝ), 0 < S ∧ (∀ x : X, (A x).Finite ∧ (A x).Nonempty) ∧
        (∀ x y : X, dist x y ≤ R → (A x ∩ A y).Nonempty ∧
          ((symmDiff (A x) (A y)).ncard : ℝ) / ((A x ∩ A y).ncard : ℝ) ≤ ε) ∧
        ∀ x : X, A x ⊆ Metric.closedBall x S ×ˢ (Set.univ : Set ℕ)) := rfl
lemma hasPropertyA_iff {X : Type*} [PseudoMetricSpace X] :
    HasPropertyA X ↔ ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ (A : X → Set (X × ℕ)) (S : ℝ), 0 < S ∧ (∀ x : X, (A x).Finite ∧ (A x).Nonempty) ∧
        (∀ x y : X, dist x y ≤ R → (A x ∩ A y).Nonempty ∧
          ((symmDiff (A x) (A y)).ncard : ℝ) / ((A x ∩ A y).ncard : ℝ) ≤ ε) ∧
        ∀ x : X, A x ⊆ Metric.closedBall x S ×ˢ (Set.univ : Set ℕ) := Iff.rfl
/-- Characterization of `HasPropertyA` omitting the redundant `(A x).Nonempty` condition, which
follows automatically from `(A x ∩ A x).Nonempty` at `dist x x = 0 ≤ R`. -/
theorem hasPropertyA_iff_nonempty_inter {X : Type*} [PseudoMetricSpace X] :
    HasPropertyA X ↔ ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ (A : X → Set (X × ℕ)) (S : ℝ), 0 < S ∧ (∀ x : X, (A x).Finite) ∧
        (∀ x y : X, dist x y ≤ R → (A x ∩ A y).Nonempty ∧
          ((symmDiff (A x) (A y)).ncard : ℝ) / ((A x ∩ A y).ncard : ℝ) ≤ ε) ∧
        ∀ x : X, A x ⊆ Metric.closedBall x S ×ˢ (Set.univ : Set ℕ) := by
  refine ⟨fun h ε hε R hR ↦ ?_, fun h ε hε R hR ↦ ?_⟩
  · obtain ⟨A, S, hS, hAfin, hinter, hball⟩ := h ε hε R hR
    exact ⟨A, S, hS, fun x ↦ (hAfin x).1, hinter, hball⟩
  · obtain ⟨A, S, hS, hAfin, hinter, hball⟩ := h ε hε R hR
    refine ⟨A, S, hS, fun x ↦ ⟨hAfin x, ?_⟩, hinter, hball⟩
    simpa only [Set.inter_self] using (hinter x x (by simpa only [dist_self] using hR.le)).1

/-- Uniform Property A for a family $\{X_i\}_{i \in I}$ of pseudometric spaces: for every
$\varepsilon > 0$ and $R > 0$, there exist $D > 0$ and maps $\xi_i : X_i \to \ell^2(X_i)_{1,+}$
each having $(\varepsilon, R)$-variation with $\mathrm{supp}(\xi_i(x)) \subseteq B(x, D)$ for all
$x \in X_i$. -/
def HasUniformPropertyA {I : Type*} (X : I → Type*) [∀ i, PseudoMetricSpace (X i)] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
    ∃ D : ℝ, 0 < D ∧ ∃ ξ : ∀ i, X i → lp (fun _ : X i ↦ ℂ) 2, ∀ i : I,
      (∀ x : X i, ξ i x ∈ lpUnitNonneg (X i) 2) ∧ HasVariation ε R (ξ i) ∧
      ∀ x : X i, Function.support (ξ i x : X i → ℂ) ⊆ Metric.closedBall x D
lemma hasUniformPropertyA_def {I : Type*} (X : I → Type*) [∀ i, PseudoMetricSpace (X i)] :
    HasUniformPropertyA X = (∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ D : ℝ, 0 < D ∧ ∃ ξ : ∀ i, X i → lp (fun _ : X i ↦ ℂ) 2, ∀ i : I,
        (∀ x : X i, ξ i x ∈ lpUnitNonneg (X i) 2) ∧ HasVariation ε R (ξ i) ∧
        ∀ x : X i, Function.support (ξ i x : X i → ℂ) ⊆ Metric.closedBall x D) := rfl
lemma hasUniformPropertyA_iff {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] :
    HasUniformPropertyA X ↔ ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ D : ℝ, 0 < D ∧ ∃ ξ : ∀ i, X i → lp (fun _ : X i ↦ ℂ) 2, ∀ i : I,
        (∀ x : X i, ξ i x ∈ lpUnitNonneg (X i) 2) ∧ HasVariation ε R (ξ i) ∧
        ∀ x : X i, Function.support (ξ i x : X i → ℂ) ⊆ Metric.closedBall x D := Iff.rfl
end VariationAndPropertyA

/-! ### 5. Word-metric amenability and the uniform $\ell^1$-bounded Higson–Roe question -/

section WordMetricAmenabilityAndQuestion

/-- Følner amenability of a generated group $(G, S)$ equipped with its word metric
`Group.WithWordDist S`: for every $R > 0$ and $\varepsilon > 0$, there exists a nonempty finite
subset $F \subseteq G$ with finite $R$-boundary satisfying
$\sharp \partial_R F / \sharp F \le \varepsilon$. -/
def IsWordMetricAmenable {G : Type*} [Group G] (S : Set G)
    [Fact (Subgroup.closure S = ⊤)] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ F : Set (WithWordDist S), F.Finite ∧ F.Nonempty ∧ (rBoundary R F).Finite ∧
      ((rBoundary R F).ncard : ℝ) / (F.ncard : ℝ) ≤ ε
lemma isWordMetricAmenable_def {G : Type*} [Group G] (S : Set G) [Fact (Subgroup.closure S = ⊤)] :
    IsWordMetricAmenable S = (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∃ F : Set (WithWordDist S), F.Finite ∧ F.Nonempty ∧ (rBoundary R F).Finite ∧
        ((rBoundary R F).ncard : ℝ) / (F.ncard : ℝ) ≤ ε) := rfl
lemma isWordMetricAmenable_iff {G : Type*} [Group G] {S : Set G} [Fact (Subgroup.closure S = ⊤)] :
    IsWordMetricAmenable S ↔ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∃ F : Set (WithWordDist S), F.Finite ∧ F.Nonempty ∧ (rBoundary R F).Finite ∧
        ((rBoundary R F).ncard : ℝ) / (F.ncard : ℝ) ≤ ε := Iff.rfl

/-- Hypothesis of the uniform $\ell^1$-bounded Higson–Roe question for a family of generated groups
$\{(G_i, S_i)\}_{i \in I}$: for every $\varepsilon > 0$, there exist $M > 0$ and maps
$\xi_i : G_i \to \ell^2(G_i)_{1,+} \cap \ell^1(G_i)$ having $(\varepsilon, 1)$-variation in the
word metric and satisfying $\|\xi_i(x)\|_1 \le M$ for all $x \in G_i$. -/
def HasUniformL1HigsonRoe {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∃ ξ : ∀ i, WithWordDist (S i) → lp (fun _ : WithWordDist (S i) ↦ ℂ) 2, ∀ i : I,
      (∀ x, ξ i x ∈ lpUnitNonneg (WithWordDist (S i)) 2) ∧ HasVariation ε 1 (ξ i) ∧
      ∀ x, ∃ h₁ : Memℓp (ξ i x : WithWordDist (S i) → ℂ) 1,
        ‖toLp (ξ i x : WithWordDist (S i) → ℂ) h₁‖ ≤ M
lemma hasUniformL1HigsonRoe_def {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)] :
    HasUniformL1HigsonRoe S = (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∃ ξ : ∀ i, WithWordDist (S i) → lp (fun _ : WithWordDist (S i) ↦ ℂ) 2, ∀ i : I,
        (∀ x, ξ i x ∈ lpUnitNonneg (WithWordDist (S i)) 2) ∧ HasVariation ε 1 (ξ i) ∧
        ∀ x, ∃ h₁ : Memℓp (ξ i x : WithWordDist (S i) → ℂ) 1,
          ‖toLp (ξ i x : WithWordDist (S i) → ℂ) h₁‖ ≤ M) := rfl
lemma hasUniformL1HigsonRoe_iff {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} [∀ i, Fact (Subgroup.closure (S i) = ⊤)] :
    HasUniformL1HigsonRoe S ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∃ ξ : ∀ i, WithWordDist (S i) → lp (fun _ : WithWordDist (S i) ↦ ℂ) 2, ∀ i : I,
        (∀ x, ξ i x ∈ lpUnitNonneg (WithWordDist (S i)) 2) ∧ HasVariation ε 1 (ξ i) ∧
        ∀ x, ∃ h₁ : Memℓp (ξ i x : WithWordDist (S i) → ℂ) 1,
          ‖toLp (ξ i x : WithWordDist (S i) → ℂ) h₁‖ ≤ M := Iff.rfl

/-- Question asking whether every family of finitely generated groups $\{(G_i, S_i)\}_{i \in I}$
satisfying `HasUniformL1HigsonRoe S` necessarily has uniform Property A in the induced word
metrics (answered in the negative by residual quotients of the free group $\mathbb{F}_2$). -/
def UniformL1HigsonRoeQuestion.{u, v} : Prop :=
  ∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)],
    (∀ i, (S i).Finite) → HasUniformL1HigsonRoe S →
      HasUniformPropertyA (fun i ↦ WithWordDist (S i))
lemma uniformL1HigsonRoeQuestion_def.{u, v} :
    UniformL1HigsonRoeQuestion.{u, v} = (∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)]
      (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)],
      (∀ i, (S i).Finite) → HasUniformL1HigsonRoe S →
        HasUniformPropertyA (fun i ↦ WithWordDist (S i))) := rfl
lemma uniformL1HigsonRoeQuestion_iff.{u, v} :
    UniformL1HigsonRoeQuestion.{u, v} ↔ ∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)]
      (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)],
      (∀ i, (S i).Finite) → HasUniformL1HigsonRoe S →
        HasUniformPropertyA (fun i ↦ WithWordDist (S i)) := Iff.rfl

end WordMetricAmenabilityAndQuestion
end Papers.arxiv_2208_04755
end
