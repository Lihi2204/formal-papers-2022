module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.Polyhedra
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Regularity, Local Stability, and Prevalence of Configuration Domains

Characterization of regular configuration domains, local configuration stability, and full-measure
prevalence of entirely simple template polyhedra
$P(Y, y) = \{x \in \mathbb{R}^n \mid Y x \le y\}$.

## Main declarations

- `degenerateSet`, `degenerateSet_subset_proper_submodule`: the degenerate parameter set
  $\mathcal{R}_I$ for a rank-deficient row submatrix $Y_I$, shown to lie in a proper linear
  subspace of $\mathbb{R}^m$.
- `volume_not_entirelySimple_eq_zero`, `entirelySimple_ae`, `entirelySimple_ae_naturalDomain`,
  `dense_entirelySimple`, `closure_entirelySimple_naturalDomain`,
  `dense_entirelySimple_naturalDomain`: Lebesgue measure-zero non-simplicity, almost-everywhere
  entire simplicity on $\mathbb{Y}$, and density in $\mathbb{Y}$ (`cor::Prevalent`).
- `exists_strict_face_point`, `mem_interior_configDomain_of_entirelySimple`,
  `regularConfigDomain_iff_exists_entirelySimple`: a configuration domain
  $\mathbb{Y}_{\mathcal{I}}$ has nonempty interior if and only if it contains an entirely simple
  parameter (`thm::regularTemplates`).
- `isLocallyConfigStable_iff_mem_interior_configDomain`,
  `locallyConfigStable_iff_entirelySimple`: local configuration stability holds at $y$ if and
  only if $P(Y, y)$ is entirely simple (`cor::LocalStability`).

## Source correspondence

Formalizes Section 3.4 (Theorem 1 `thm::regularTemplates`, Corollary 2 `cor::LocalStability`,
Corollary 3 `cor::Prevalent`) and Appendices A–B of Villanueva, Müller, and Houska,
*Configuration-Constrained Tube MPC*, `arXiv:2208.12554`.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set MeasureTheory

section DegenerateAndPrevalence

variable {m n : ℕ}

/-- The rank of the row submatrix $Y_I$ never exceeds $|I|$. -/
theorem submatrixRows_rank_le_card (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    (submatrixRows Y I).rank ≤ I.card := by
  calc
    (submatrixRows Y I).rank = (submatrixRows Y I)ᵀ.rank := (Matrix.rank_transpose _).symm
    _ ≤ Fintype.card {i // i ∈ I} := Matrix.rank_le_card_width _
    _ = I.card := Fintype.card_coe I

private lemma submatrixRows_mulVecLin_surjective_of_rank_eq
    (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
    (hr : (submatrixRows Y I).rank = I.card) :
    Function.Surjective (submatrixRows Y I).mulVecLin := by
  have hfin :
      Module.finrank ℝ (LinearMap.range (submatrixRows Y I).mulVecLin) =
        Module.finrank ℝ ({i // i ∈ I} → ℝ) := by
    rw [← Matrix.rank, hr, Module.finrank_pi, Fintype.card_coe]
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)

/-- The degenerate parameter set $\mathcal{R}_I$ consisting of parameters $y \in \mathbb{R}^m$
whose face $\mathcal{F}_I(y)$ is nonempty while $\mathrm{rank}(Y_I) < |I|$. -/
def degenerateSet (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {y | (face Y y I).Nonempty ∧ (submatrixRows Y I).rank < I.card}

theorem degenerateSet_def (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    degenerateSet Y I =
      {y | (face Y y I).Nonempty ∧ (submatrixRows Y I).rank < I.card} := by rfl

@[simp]
theorem mem_degenerateSet_iff {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    {y : Fin m → ℝ} :
    y ∈ degenerateSet Y I ↔ (face Y y I).Nonempty ∧ (submatrixRows Y I).rank < I.card := by rfl

/-- $P(Y, y)$ fails to be entirely simple if and only if $y \in \mathcal{R}_I$ for some index
subset $I$. -/
theorem not_isEntirelySimple_iff_exists_mem_degenerateSet {Y : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} :
    ¬ IsEntirelySimple Y y ↔ ∃ I : Finset (Fin m), y ∈ degenerateSet Y I := by
  rw [isEntirelySimple_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨I, hne, hrank⟩
    exact ⟨I, mem_degenerateSet_iff.mpr
      ⟨hne, lt_of_le_of_ne (submatrixRows_rank_le_card Y I) hrank⟩⟩
  · rintro ⟨I, hI⟩ hS
    rw [mem_degenerateSet_iff] at hI
    exact hI.2.ne (hS I hI.1)

/-- Every degenerate set $\mathcal{R}_I$ associated with a rank-deficient row submatrix $Y_I$ is
contained in a proper linear subspace of $\mathbb{R}^m$. -/
theorem degenerateSet_subset_proper_submodule (Y : Matrix (Fin m) (Fin n) ℝ)
    {I : Finset (Fin m)} (hI : (submatrixRows Y I).rank < I.card) :
    ∃ T : Submodule ℝ (Fin m → ℝ), T ≠ ⊤ ∧ degenerateSet Y I ⊆ (T : Set (Fin m → ℝ)) := by
  classical
  let A := submatrixRows Y I
  have hrank : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) <
      Module.finrank ℝ ({i // i ∈ I} → ℝ) := by
    rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi, Fintype.card_coe]
    exact hI
  have hsum := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) := by omega
  have hker_ne : LinearMap.ker Aᵀ.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_mul : Aᵀ *ᵥ v = 0 := hv_mem
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ v ⬝ᵥ subvec y I
      map_add' := fun y₁ y₂ ↦ by
        rw [show subvec (y₁ + y₂) I = subvec y₁ I + subvec y₂ I from funext fun _ ↦ by simp,
          dotProduct_add]
      map_smul' := fun c y ↦ by
        rw [show subvec (c • y) I = c • subvec y I from funext fun _ ↦ by simp,
          dotProduct_smul, RingHom.id_apply] }
  refine ⟨LinearMap.ker φ, ?_, ?_⟩
  · intro htop
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : {i // i ∈ I}, v i₀ ≠ 0 := by
      by_contra hzero; apply hv_ne; ext i; by_contra hi; exact hzero ⟨i, hi⟩
    let e : Fin m → ℝ := Pi.single i₀.1 (1 : ℝ)
    have he_mem : e ∈ LinearMap.ker φ := by rw [htop]; trivial
    have hφe : φ e = v i₀ := by
      change v ⬝ᵥ subvec e I = v i₀
      have hsub : subvec e I = Pi.single i₀ (1 : ℝ) := by
        ext i
        by_cases h : i = i₀
        · subst h; simp [e]
        · have hne : i.1 ≠ i₀.1 := fun hcoe ↦ h (Subtype.ext hcoe)
          simp [e, h, hne]
      rw [hsub, dotProduct_single, mul_one]
    exact hi₀ (hφe.symm.trans he_mem)
  · intro y hy
    rw [mem_degenerateSet_iff] at hy
    rcases hy.1 with ⟨x, hx⟩
    rw [mem_face_iff_eq] at hx
    have hAx : A *ᵥ x = subvec y I := by ext i; simpa [A] using hx.2 i.1 i.2
    change v ⬝ᵥ subvec y I = 0
    rw [← hAx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv_mul, zero_dotProduct]

/-- Every degenerate parameter set $\mathcal{R}_I$ has Lebesgue measure zero in $\mathbb{R}^m$. -/
theorem volume_degenerateSet_eq_zero (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    volume (degenerateSet Y I) = 0 := by
  by_cases hI : (submatrixRows Y I).rank < I.card
  · obtain ⟨T, hT_ne, hT_sub⟩ := degenerateSet_subset_proper_submodule Y hI
    have : (volume : Measure (Fin m → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin m)
    exact measure_mono_null hT_sub (Measure.addHaar_submodule volume T hT_ne)
  · have hempty : degenerateSet Y I = ∅ := by ext y; simp [hI]
    rw [hempty, measure_empty]

/-- The set of parameters $y \in \mathbb{R}^m$ for which $P(Y, y)$ is not entirely simple has
Lebesgue measure zero. -/
theorem volume_not_entirelySimple_eq_zero {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    volume {y : Fin m → ℝ | ¬ IsEntirelySimple Y y} = 0 := by
  have heq :
      {y : Fin m → ℝ | ¬ IsEntirelySimple Y y} = ⋃ I : Finset (Fin m), degenerateSet Y I := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    exact not_isEntirelySimple_iff_exists_mem_degenerateSet
  rw [heq]
  exact measure_iUnion_null fun I ↦ volume_degenerateSet_eq_zero Y I

/-- For any template matrix $Y$, $P(Y, y)$ is entirely simple for Lebesgue-almost every
$y \in \mathbb{R}^m$. -/
theorem entirelySimple_ae {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    ∀ᵐ y ∂volume, IsEntirelySimple Y y :=
  ae_iff.mpr (volume_not_entirelySimple_eq_zero Y)

/-- For any template matrix $Y$, $P(Y, y)$ is entirely simple for Lebesgue-almost every parameter
$y$ in the natural domain $\mathbb{Y}$. -/
theorem entirelySimple_ae_naturalDomain {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    ∀ᵐ y ∂(volume.restrict (naturalDomain Y)), IsEntirelySimple Y y :=
  ae_restrict_of_ae (entirelySimple_ae Y)

/-- Parameters yielding entirely simple template polyhedra are dense in $\mathbb{R}^m$. -/
theorem dense_entirelySimple {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    Dense {y : Fin m → ℝ | IsEntirelySimple Y y} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  have hpos : 0 < volume U := hU.measure_pos volume hUne
  by_contra hdisj
  have hsub : U ⊆ {y : Fin m → ℝ | ¬ IsEntirelySimple Y y} := by
    intro y hyU hyS
    exact hdisj ⟨y, hyU, hyS⟩
  have hzero : volume U = 0 := measure_mono_null hsub (volume_not_entirelySimple_eq_zero Y)
  exact hpos.ne' hzero

/-- The natural domain $\mathbb{Y}$ equals the closure of its interior in $\mathbb{R}^m$. -/
theorem closure_interior_naturalDomain {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    closure (interior (naturalDomain Y)) = naturalDomain Y := by
  apply Subset.antisymm
  · have hclosed : IsClosed (naturalDomain Y) := by
      rw [← configDomain_singleton_empty]
      exact isClosed_configDomain Y {∅}
    exact hclosed.closure_subset_iff.mpr interior_subset
  · intro y hy
    obtain ⟨_, hconv, y₀, hy₀⟩ := naturalDomain_isPolyhedralCone_and_nonempty_interior Y
    rw [mem_closure_iff]
    intro U hU hyU
    let γ : ℝ → (Fin m → ℝ) := fun t ↦ (1 - t) • y + t • y₀
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = y := by simp [γ]
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ U :=
      hcont.continuousAt.eventually_mem (hU.mem_nhds (by simpa [hγ0] using hyU))
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨δ, hδ_pos, hδ⟩
    let t : ℝ := min (1 : ℝ) (δ / 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ_pos)
    have ht_le : t ≤ 1 := min_le_left _ _
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    refine ⟨γ t, hδ ht_dist, ?_⟩
    exact hconv.combo_self_interior_mem_interior hy hy₀ (sub_nonneg.mpr ht_le) ht_pos
      (sub_add_cancel 1 t)

/-- Entirely simple parameters in $\mathbb{Y}$ are dense in $\mathbb{Y}$. -/
theorem closure_entirelySimple_naturalDomain {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    closure {y ∈ naturalDomain Y | IsEntirelySimple Y y} = naturalDomain Y := by
  apply Subset.antisymm
  · have hclosed : IsClosed (naturalDomain Y) := by
      rw [← configDomain_singleton_empty]
      exact isClosed_configDomain Y {∅}
    exact hclosed.closure_subset_iff.mpr (fun _ hy ↦ hy.1)
  · intro y hy
    have hy_cl : y ∈ closure (interior (naturalDomain Y)) := by
      rw [closure_interior_naturalDomain]
      exact hy
    rw [mem_closure_iff] at hy_cl ⊢
    intro U hU hyU
    obtain ⟨z₀, hz₀_U, hz₀_int⟩ := hy_cl U hU hyU
    have hopen : IsOpen (U ∩ interior (naturalDomain Y)) := hU.inter isOpen_interior
    obtain ⟨z, ⟨hzU, hzint⟩, hzS⟩ :=
      dense_iff_inter_open.mp (dense_entirelySimple Y) _ hopen ⟨z₀, hz₀_U, hz₀_int⟩
    exact ⟨z, hzU, interior_subset hzint, hzS⟩

/-- The set of entirely simple parameters in $\mathbb{Y}$ is dense in the subspace topology of
$\mathbb{Y}$. -/
theorem dense_entirelySimple_naturalDomain {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    Dense {y : naturalDomain Y | IsEntirelySimple Y y.1} := by
  rw [dense_iff_inter_open]
  rintro U ⟨V, hV, rfl⟩ ⟨⟨y, hy⟩, hyV⟩
  have hy_cl : y ∈ closure {z ∈ naturalDomain Y | IsEntirelySimple Y z} := by
    rw [closure_entirelySimple_naturalDomain]
    exact hy
  obtain ⟨z, hzV, hz_mem⟩ := mem_closure_iff.mp hy_cl V hV hyV
  exact ⟨⟨z, hz_mem.1⟩, hzV, hz_mem.2⟩

end DegenerateAndPrevalence

section Regularity

variable {m n : ℕ}

/-- On an entirely simple polyhedron $P(Y, \sigma)$, every nonempty face $\mathcal{F}_I(\sigma)$
contains a point where all non-$I$ constraints $Y_j x < \sigma_j$ hold strictly. -/
theorem exists_strict_face_point (Y : Matrix (Fin m) (Fin n) ℝ)
    {σ : Fin m → ℝ} {I : Finset (Fin m)} (hI : (face Y σ I).Nonempty)
    (hS : IsEntirelySimple Y σ) :
    ∃ x ∈ face Y σ I, ∀ j ∉ I, (Y *ᵥ x) j < σ j := by
  classical
  let J : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ j ∉ I ∧ ∀ x ∈ face Y σ I, (Y *ᵥ x) j = σ j
  have hface_eq : face Y σ (I ∪ J) = face Y σ I := by
    apply Subset.antisymm (face_anti Y σ Finset.subset_union_left)
    intro x hx
    rw [mem_face_iff] at hx ⊢
    refine ⟨hx.1, fun k hk ↦ ?_⟩
    rcases Finset.mem_union.mp hk with hkI | hkJ
    · exact hx.2 k hkI
    · have hJ := (Finset.mem_filter.mp hkJ).2.2 x (mem_face_iff.mpr hx)
      exact hJ.ge
  have hIJ_ne : (face Y σ (I ∪ J)).Nonempty := by
    rwa [hface_eq]
  let K : Finset (Fin m) := Finset.univ \ (I ∪ J)
  have hxstar : ∃ xStar ∈ face Y σ (I ∪ J), ∀ k ∉ I ∪ J, (Y *ᵥ xStar) k < σ k := by
    by_cases hK : K.Nonempty
    · have hex : ∀ k : Fin m, k ∈ K → ∃ x ∈ face Y σ I, (Y *ᵥ x) k < σ k := by
        intro k hk
        have hk' := Finset.mem_sdiff.mp hk
        have hk_notIJ : k ∉ I ∪ J := hk'.2
        have hk_notI : k ∉ I := fun h ↦ hk_notIJ (Finset.mem_union_left J h)
        have hk_notJ : k ∉ J := fun h ↦ hk_notIJ (Finset.mem_union_right I h)
        have hnotall : ¬ ∀ x ∈ face Y σ I, (Y *ᵥ x) k = σ k := by
          intro hall
          exact hk_notJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_notI, hall⟩)
        push Not at hnotall
        rcases hnotall with ⟨x, hx, hne⟩
        have hle : (Y *ᵥ x) k ≤ σ k := (mem_face_iff.mp hx).1 k
        exact ⟨x, hx, lt_of_le_of_ne hle hne⟩
      have hex' : ∀ k : {k // k ∈ K}, ∃ x ∈ face Y σ I, (Y *ᵥ x) k.1 < σ k.1 :=
        fun k ↦ hex k.1 k.2
      choose x_of hx_of_mem hx_of_lt using hex'
      let w : {k // k ∈ K} → ℝ := fun _ ↦ (K.card : ℝ)⁻¹
      have hcard_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
      have hw_pos : ∀ k : {k // k ∈ K}, 0 < w k := fun _ ↦ inv_pos.mpr hcard_pos
      have hw_sum : ∑ k : {k // k ∈ K}, w k = 1 := by
        simp [w, hcard_pos.ne']
      let xStar : Fin n → ℝ := ∑ k : {k // k ∈ K}, w k • x_of k
      refine ⟨xStar, ?_, ?_⟩
      · rw [hface_eq]
        exact (convex_face Y σ I).sum_mem (fun k _ ↦ (hw_pos k).le) hw_sum
          (fun k _ ↦ hx_of_mem k)
      · intro k hk_notIJ
        have hkK : k ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_notIJ⟩
        have hmul : (Y *ᵥ xStar) k = ∑ j : {j // j ∈ K}, w j * (Y *ᵥ x_of j) k := by
          simp only [xStar, mulVec_sum, Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hmul]
        let k₀ : {j // j ∈ K} := ⟨k, hkK⟩
        have hsplit := (Finset.add_sum_erase Finset.univ
          (fun j ↦ w j * (Y *ᵥ x_of j) k) (Finset.mem_univ k₀)).symm
        have hsplit_rhs := (Finset.add_sum_erase Finset.univ
          (fun j ↦ w j * σ k) (Finset.mem_univ k₀)).symm
        have hlt_k₀ : w k₀ * (Y *ᵥ x_of k₀) k < w k₀ * σ k :=
          mul_lt_mul_of_pos_left (hx_of_lt k₀) (hw_pos k₀)
        have hle_rest :
            ∑ j ∈ Finset.univ.erase k₀, w j * (Y *ᵥ x_of j) k ≤
              ∑ j ∈ Finset.univ.erase k₀, w j * σ k :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ((mem_face_iff.mp (hx_of_mem j)).1 k) (hw_pos j).le
        have hlt_sum :
            ∑ j : {j // j ∈ K}, w j * (Y *ᵥ x_of j) k < ∑ j : {j // j ∈ K}, w j * σ k := by
          rw [hsplit, hsplit_rhs]
          exact add_lt_add_of_lt_of_le hlt_k₀ hle_rest
        have hrhs : ∑ j : {j // j ∈ K}, w j * σ k = σ k := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        exact hrhs ▸ hlt_sum
    · obtain ⟨x₀, hx₀⟩ := hIJ_ne
      exact ⟨x₀, hx₀, fun k hk ↦
        absurd ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩ hK⟩
  rcases hxstar with ⟨xStar, hxStar_mem, hxStar_lt⟩
  have hJ_empty : J = ∅ := by
    by_contra hJ_ne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hJ_ne
    have hj_notI : j ∉ I := (Finset.mem_filter.mp hj).2.1
    have hj_eq : ∀ x ∈ face Y σ I, (Y *ᵥ x) j = σ j := (Finset.mem_filter.mp hj).2.2
    have hrank : (submatrixRows Y (I ∪ J)).rank = (I ∪ J).card :=
      isEntirelySimple_iff.mp hS (I ∪ J) hIJ_ne
    have hsurj := submatrixRows_mulVecLin_surjective_of_rank_eq Y (I ∪ J) hrank
    let target : {k // k ∈ I ∪ J} → ℝ := fun k ↦ if k.1 = j then (-1 : ℝ) else 0
    obtain ⟨d, hd⟩ := hsurj target
    have hd_eval : ∀ k (hk : k ∈ I ∪ J), (Y *ᵥ d) k = if k = j then (-1 : ℝ) else 0 :=
      fun k hk ↦ by simpa [target] using congr_fun hd ⟨k, hk⟩
    let M : ℝ := 1 + ∑ k ∈ K, |(Y *ᵥ d) k|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ k ∈ K, |(Y *ᵥ d) k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let t : ℝ :=
      if hK : K.Nonempty then (K.inf' hK fun k ↦ σ k - (Y *ᵥ xStar) k) / M else 1
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hK
      · refine div_pos ?_ hM_pos
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact sub_pos.mpr (hxStar_lt k (Finset.mem_sdiff.mp hk).2)
      · exact zero_lt_one
    let x' : Fin n → ℝ := xStar + t • d
    have hx'_face : x' ∈ face Y σ I := by
      rw [mem_face_iff]
      have hxStar_eq := (mem_face_iff_eq.mp hxStar_mem).2
      refine ⟨fun k ↦ ?_, fun i hi ↦ ?_⟩
      · rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hkIJ : k ∈ I ∪ J
        · rw [hxStar_eq k hkIJ, hd_eval k hkIJ]
          split_ifs <;> linarith
        · have hkK : k ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkIJ⟩
          have hK_ne : K.Nonempty := ⟨k, hkK⟩
          have habs_le : |(Y *ᵥ d) k| ≤ M := by
            have hle := Finset.single_le_sum (f := fun r ↦ |(Y *ᵥ d) r|)
              (fun r _ ↦ abs_nonneg _) hkK
            linarith
          have ht_eq : t = (K.inf' hK_ne fun r ↦ σ r - (Y *ᵥ xStar) r) / M := by
            dsimp only [t]; split_ifs; rfl
          have hmul_le : t * (Y *ᵥ d) k ≤ σ k - (Y *ᵥ xStar) k := by
            calc
              t * (Y *ᵥ d) k ≤ t * |(Y *ᵥ d) k| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
              _ ≤ t * M := mul_le_mul_of_nonneg_left habs_le ht_pos.le
              _ = K.inf' hK_ne (fun r ↦ σ r - (Y *ᵥ xStar) r) := by
                rw [ht_eq, div_mul_cancel₀ _ hM_pos.ne']
              _ ≤ σ k - (Y *ᵥ xStar) k := Finset.inf'_le _ hkK
          linarith
      · rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hiIJ : i ∈ I ∪ J := Finset.mem_union_left J hi
        have hij : i ≠ j := fun h ↦ hj_notI (h ▸ hi)
        rw [hxStar_eq i hiIJ, hd_eval i hiIJ, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          mul_zero, add_zero]
    have hx'_j : (Y *ᵥ x') j = σ j - t := by
      have hxStar_eq := (mem_face_iff_eq.mp hxStar_mem).2
      have hjIJ : j ∈ I ∪ J := Finset.mem_union_right I hj
      rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hxStar_eq j hjIJ, hd_eval j hjIJ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      ring
    have hcontra := hj_eq x' hx'_face
    linarith
  rw [hJ_empty, Finset.union_empty] at hxStar_mem hxStar_lt
  exact ⟨xStar, hxStar_mem, hxStar_lt⟩

/-- Around an entirely simple parameter $\sigma \in \mathbb{Y}_{\{I\}}$, the singleton
configuration domain $\mathbb{Y}_{\{I\}}$ contains $\sigma$ in its interior. -/
theorem mem_interior_configDomain_singleton_of_entirelySimple
    (Y : Matrix (Fin m) (Fin n) ℝ) {σ : Fin m → ℝ} {I : Finset (Fin m)}
    (hI : (face Y σ I).Nonempty) (hS : IsEntirelySimple Y σ) :
    σ ∈ interior (configDomain Y {I}) := by
  classical
  obtain ⟨xStar, hxStar_mem, hxStar_lt⟩ := exists_strict_face_point Y hI hS
  have hrank : (submatrixRows Y I).rank = I.card := isEntirelySimple_iff.mp hS I hI
  have hsurj := submatrixRows_mulVecLin_surjective_of_rank_eq Y I hrank
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
    (submatrixRows Y I).mulVecLin (LinearMap.range_eq_top.mpr hsurj)
  have hR_apply : ∀ v (i : {i // i ∈ I}), (Y *ᵥ R v) i.1 = v i := by
    intro v i
    have h1 := LinearMap.congr_fun hR v
    have h2 := congr_fun h1 i
    simpa using h2
  let x : (Fin m → ℝ) → (Fin n → ℝ) := fun y ↦ xStar + R (subvec (y - σ) I)
  have hx_cont : Continuous x := by
    refine continuous_const.add ?_
    refine (LinearMap.continuous_of_finiteDimensional R).comp ?_
    refine continuous_pi fun i ↦ ?_
    simp only [subvec_apply, Pi.sub_apply]
    exact (continuous_apply (ι := Fin m) (A := fun _ ↦ ℝ) i.1).sub continuous_const
  let U : Set (Fin m → ℝ) := ⋂ j ∈ Finset.univ \ I, {y : Fin m → ℝ | (Y *ᵥ x y) j < y j}
  have hU_open : IsOpen U := by
    refine (Finset.finite_toSet _).isOpen_biInter fun j _ ↦ ?_
    have hY_cont : Continuous (fun y : Fin m → ℝ ↦ (Y *ᵥ x y) j) :=
      (continuous_apply j).comp
        ((LinearMap.continuous_of_finiteDimensional Y.mulVecLin).comp hx_cont)
    exact isOpen_lt hY_cont (continuous_apply j)
  have hσU : σ ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro j hj
    have hxσ : x σ = xStar := by
      have hsub0 : subvec (0 : Fin m → ℝ) I = 0 := by
        ext i; simp
      simp [x, hsub0]
    rw [hxσ]
    exact hxStar_lt j hj
  have hU_sub : U ⊆ configDomain Y {I} := by
    intro y hy
    rw [mem_configDomain_iff]
    intro J hJ
    rw [mem_singleton_iff.mp hJ]
    refine ⟨x y, ?_⟩
    rw [mem_face_iff]
    have hxStar_eq := (mem_face_iff_eq.mp hxStar_mem).2
    have h_eq : ∀ i ∈ I, (Y *ᵥ x y) i = y i := by
      intro i hi
      simp only [x, mulVec_add, Pi.add_apply, hxStar_eq i hi]
      rw [hR_apply (subvec (y - σ) I) ⟨i, hi⟩]
      simp
    refine ⟨fun j ↦ ?_, fun i hi ↦ (h_eq i hi).ge⟩
    by_cases hj : j ∈ I
    · exact (h_eq j hj).le
    · have hyj := mem_iInter₂.mp hy j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      exact le_of_lt hyj
  exact interior_maximal hU_sub hU_open hσU

/-- Any entirely simple parameter $\sigma \in \mathbb{Y}_{\mathcal{I}}$ lies in the interior of
$\mathbb{Y}_{\mathcal{I}}$. -/
theorem mem_interior_configDomain_of_entirelySimple
    (Y : Matrix (Fin m) (Fin n) ℝ) {ℐ : Set (Finset (Fin m))} {σ : Fin m → ℝ}
    (hσ : σ ∈ configDomain Y ℐ) (hS : IsEntirelySimple Y σ) :
    σ ∈ interior (configDomain Y ℐ) := by
  classical
  have hsingle : ∀ I : {I // I ∈ ℐ}, ∃ U : Set (Fin m → ℝ),
      IsOpen U ∧ σ ∈ U ∧ U ⊆ configDomain Y {I.1} := fun I ↦
    ⟨interior (configDomain Y {I.1}), isOpen_interior,
      mem_interior_configDomain_singleton_of_entirelySimple Y
        ((mem_configDomain_iff.mp hσ) I.1 I.2) hS,
      interior_subset⟩
  choose U hU_open hσU hU_sub using hsingle
  exact interior_maximal
    (fun y hy ↦ mem_configDomain_iff.mpr fun I hI ↦
      (mem_configDomain_iff.mp (hU_sub ⟨I, hI⟩ (mem_iInter.mp hy ⟨I, hI⟩))) I (mem_singleton I))
    (isOpen_iInter_of_finite hU_open) (mem_iInter.mpr hσU)

/-- A configuration domain $\mathbb{Y}_{\mathcal{I}}$ is regular if and only if there exists
$\sigma \in \mathbb{Y}_{\mathcal{I}}$ such that $P(Y, \sigma)$ is entirely simple. -/
theorem regularConfigDomain_iff_exists_entirelySimple {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) :
    IsRegularConfigDomain Y ℐ ↔ ∃ σ ∈ configDomain Y ℐ, IsEntirelySimple Y σ := by
  rw [isRegularConfigDomain_iff]
  constructor
  · intro hne
    have hpos : 0 < volume (interior (configDomain Y ℐ)) := isOpen_interior.measure_pos volume hne
    by_contra hno
    have hsub : interior (configDomain Y ℐ) ⊆ {y : Fin m → ℝ | ¬ IsEntirelySimple Y y} := by
      intro σ hσ hS
      exact hno ⟨σ, interior_subset hσ, hS⟩
    have hzero : volume (interior (configDomain Y ℐ)) = 0 :=
      measure_mono_null hsub (volume_not_entirelySimple_eq_zero Y)
    exact hpos.ne' hzero
  · rintro ⟨σ, hσ, hS⟩
    exact ⟨σ, mem_interior_configDomain_of_entirelySimple Y hσ hS⟩

/-- For every index set $I \in \mathcal{I}$ in a regular configuration domain
$\mathbb{Y}_{\mathcal{I}}$, the row submatrix $Y_I$ has full row rank $|I|$. -/
theorem rank_eq_card_of_isRegularConfigDomain {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) {ℐ : Set (Finset (Fin m))}
    (hreg : IsRegularConfigDomain Y ℐ) {I : Finset (Fin m)} (hI : I ∈ ℐ) :
    (submatrixRows Y I).rank = I.card := by
  obtain ⟨σ, hσ, hS⟩ := (regularConfigDomain_iff_exists_entirelySimple Y ℐ).mp hreg
  exact isEntirelySimple_iff.mp hS I ((mem_configDomain_iff.mp hσ) I hI)

end Regularity

section LocalStability

/-- A polyhedron $P(Y, y)$ is locally configuration stable if and only if $y$ lies in the
interior of the configuration domain $\mathbb{Y}_{\mathcal{C}(y)}$. -/
theorem isLocallyConfigStable_iff_mem_interior_configDomain {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsLocallyConfigStable Y y ↔ y ∈ interior (configDomain Y (faceConfig Y y)) := by
  rw [isLocallyConfigStable_iff, mem_interior_iff_mem_nhds]
  constructor
  · intro h
    filter_upwards [h] with y' hy'
    rw [mem_configDomain_iff]
    intro I hI
    rw [← hy'] at hI
    exact mem_faceConfig_iff.mp hI
  · intro hy
    have hsub₁ : ∀ᶠ y' in nhds y, faceConfig Y y ⊆ faceConfig Y y' := by
      filter_upwards [hy] with y' hy' I hI
      exact mem_faceConfig_iff.mpr ((mem_configDomain_iff.mp hy') I hI)
    have hall : ∀ᶠ y' in nhds y, ∀ I : Finset (Fin m),
        I ∉ faceConfig Y y → I ∉ faceConfig Y y' := by
      rw [Filter.eventually_all]
      intro I
      by_cases hI : I ∈ faceConfig Y y
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hI h
      · have hopen : IsOpen (configDomain Y {I})ᶜ := (isClosed_configDomain Y {I}).isOpen_compl
        filter_upwards [hopen.mem_nhds (by simpa using hI)] with y' hy' _ hmem
        exact hy' (by simpa using hmem)
    have hsub₂ : ∀ᶠ y' in nhds y, faceConfig Y y' ⊆ faceConfig Y y := by
      filter_upwards [hall] with y' hy' I hI
      by_contra hnot
      exact hy' I hnot hI
    filter_upwards [hsub₁, hsub₂] with y' h₁ h₂
    exact Subset.antisymm h₂ h₁

/-- A template polyhedron $P(Y, y)$ is locally configuration stable if and only if it is entirely
simple. -/
theorem locallyConfigStable_iff_entirelySimple {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsLocallyConfigStable Y y ↔ IsEntirelySimple Y y := by
  rw [isLocallyConfigStable_iff_mem_interior_configDomain]
  constructor
  · intro hy
    by_contra hnot
    obtain ⟨I, hI⟩ := not_isEntirelySimple_iff_exists_mem_degenerateSet.mp hnot
    rw [mem_degenerateSet_iff] at hI
    obtain ⟨T, hT_ne, hT_sub⟩ := degenerateSet_subset_proper_submodule Y hI.2
    have hdom_sub : configDomain Y (faceConfig Y y) ⊆ (T : Set (Fin m → ℝ)) := fun y' hy' ↦
      hT_sub (mem_degenerateSet_iff.mpr
        ⟨(mem_configDomain_iff.mp hy') I (mem_faceConfig_iff.mpr hI.1), hI.2⟩)
    have hpos : 0 < volume (interior (configDomain Y (faceConfig Y y))) :=
      isOpen_interior.measure_pos volume ⟨y, hy⟩
    have : (volume : Measure (Fin m → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin m)
    exact hpos.ne' (measure_mono_null (interior_subset.trans hdom_sub)
      (Measure.addHaar_submodule volume T hT_ne))
  · intro hS
    exact mem_interior_configDomain_of_entirelySimple Y
      (mem_configDomain_iff.mpr fun _ hI ↦ mem_faceConfig_iff.mp hI) hS

end LocalStability

end Papers.arxiv_2208_12554
