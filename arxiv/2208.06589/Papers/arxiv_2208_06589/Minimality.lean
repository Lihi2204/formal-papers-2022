module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Musavvir Ali and Ehtesham Akhter, "$X$-convexity and Applications of Quasi-$X$-Convex Functions",
arXiv:2208.06589 (dated 2022-08-13), https://arxiv.org/abs/2208.06589.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4, with errata notes; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2208_06589.Defs

/-!
# Minimality, Collapse, and Uniform-Norm Optimality Theorems

Formalizes the Section 4 minimality, collapse, sharp reachability, and uniform-norm optimality
theorems from Musavvir Ali and Ehtesham Akhter, *"$X$-convexity and Applications of Quasi-$X$-Convex
Functions"* (`arXiv:2208.06589`, dated 2022-08-13), in `namespace Papers.arxiv_2208_06589` under
standard Lean axioms.

## Main declarations

- Global and strict local/global minimizers: `globalMinimizerSet`, `IsStrictGlobalMinOn`,
  `globalMinimizerSet_eq_lowerLevelSet_of_mem`, `globalMinimizerSet_eq_lowerLevelSet_sInf`,
  `IsStrictLocalMinOn`.
- Structure and uniqueness of minimizers:
  `IsXConvexFunOn.isXConvexClosedOn_globalMinimizerSet`,
  `IsXConvexFunOn.isXConvexSet_globalMinimizerSet`,
  `IsQuasiXConvexFunOn.isXConvexClosedOn_globalMinimizerSet`,
  `IsQuasiXConvexFunOn.isXConvexSet_globalMinimizerSet`,
  `IsStrictlyXConvexFunOn.subsingleton_globalMinimizerSet`,
  `IsStrictlyQuasiXConvexFunOn.subsingleton_globalMinimizerSet`, `thm48_unique_globalMin`.
- Sharp neighborhood-reachability local-to-global optimality:
  `xConvex_ne_of_eq_self`, `IsXConvexFunOn.isMinOn_of_isLocalMinOn_reach`,
  `IsStrictlyXConvexFunOn.isMinOn_of_isLocalMinOn_reach`,
  `IsQuasiXConvexFunOn.isStrictGlobalMinOn_of_reach`,
  `IsSemistrictlyQuasiXConvexFunOn.isMinOn_of_isLocalMinOn_reach`,
  `exists_Ioo_xConvex_mem_of_mem_interior`, `exists_Ioo_xConvex_mem_of_eq_self`,
  `reachability_nontrivial_witness`.
- Section 4 uniform-norm collapse and local-to-global optimality (Theorems 4.5, 4.7, 4.10):
  `eqOn_id_of_isXConvexSet_norm_lt`, `thm45_localMin_isGlobalMin`,
  `thm45_strict_localMin_isUniqueGlobalMin`, `thm47_strictLocalMin_isStrictGlobalMin`,
  `thm410_localMin_isGlobalMin`, `uniformNormBound_nontrivial_witness`.
-/

public section

namespace Papers.arxiv_2208_06589

open Set Filter Topology

section BasicMinDefs

variable {E : Type*}

/-- The set `{r ∈ M | IsMinOn φ M r}` of global minimizers of `φ` on `M`. -/
def globalMinimizerSet (M : Set E) (φ : E → ℝ) : Set E :=
  {r ∈ M | IsMinOn φ M r}

theorem globalMinimizerSet_def (M : Set E) (φ : E → ℝ) :
    globalMinimizerSet M φ = {r ∈ M | IsMinOn φ M r} := by rfl

@[simp, grind =]
theorem mem_globalMinimizerSet_iff {M : Set E} {φ : E → ℝ} {r : E} :
    r ∈ globalMinimizerSet M φ ↔ r ∈ M ∧ IsMinOn φ M r := by rfl

/-- Strict global minimizer predicate on `M`: `r ∈ M` and `φ r < φ t` for all `t ∈ M` with
`t ≠ r`. -/
def IsStrictGlobalMinOn (M : Set E) (φ : E → ℝ) (r : E) : Prop :=
  r ∈ M ∧ ∀ t ∈ M, t ≠ r → φ r < φ t

theorem isStrictGlobalMinOn_def (M : Set E) (φ : E → ℝ) (r : E) :
    IsStrictGlobalMinOn M φ r = (r ∈ M ∧ ∀ t ∈ M, t ≠ r → φ r < φ t) := by rfl

@[simp, grind =]
theorem isStrictGlobalMinOn_iff {M : Set E} {φ : E → ℝ} {r : E} :
    IsStrictGlobalMinOn M φ r ↔ r ∈ M ∧ ∀ t ∈ M, t ≠ r → φ r < φ t := by rfl

/-- Every strict global minimizer is a global minimizer. -/
theorem IsStrictGlobalMinOn.isMinOn {M : Set E} {φ : E → ℝ} {r : E}
    (h : IsStrictGlobalMinOn M φ r) : IsMinOn φ M r := by
  intro t ht
  rcases eq_or_ne t r with rfl | hne
  · exact le_rfl
  · exact (h.2 t ht hne).le

/-- When `r₀ ∈ globalMinimizerSet M φ`, `globalMinimizerSet M φ` equals the lower level set at
`φ r₀`. -/
theorem globalMinimizerSet_eq_lowerLevelSet_of_mem {M : Set E} {φ : E → ℝ} {r₀ : E}
    (hr₀ : r₀ ∈ globalMinimizerSet M φ) :
    globalMinimizerSet M φ = lowerLevelSet M φ (φ r₀) := by
  ext r
  simp only [mem_globalMinimizerSet_iff, mem_lowerLevelSet_iff, isMinOn_iff]
  constructor
  · rintro ⟨hrM, hmin⟩
    exact ⟨hrM, (isMinOn_iff.mp hmin) r₀ hr₀.1⟩
  · rintro ⟨hrM, hle⟩
    exact ⟨hrM, fun t ht ↦ hle.trans ((isMinOn_iff.mp hr₀.2) t ht)⟩

/-- When `(globalMinimizerSet M φ).Nonempty`, `globalMinimizerSet M φ` equals the lower level set
at `sInf (φ '' M)`. -/
theorem globalMinimizerSet_eq_lowerLevelSet_sInf {M : Set E} {φ : E → ℝ}
    (hne : (globalMinimizerSet M φ).Nonempty) :
    globalMinimizerSet M φ = lowerLevelSet M φ (sInf (φ '' M)) := by
  obtain ⟨r₀, hr₀⟩ := hne
  have hglb : IsGLB (φ '' M) (φ r₀) := by
    rw [isGLB_iff_le_iff]
    intro b
    simp only [mem_lowerBounds, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun hb t ht ↦ hb.trans (hr₀.2 ht), fun hb ↦ hb r₀ hr₀.1⟩
  have hsInf : sInf (φ '' M) = φ r₀ := hglb.csInf_eq ⟨φ r₀, r₀, hr₀.1, rfl⟩
  rw [hsInf]
  exact globalMinimizerSet_eq_lowerLevelSet_of_mem hr₀

/-- Strict local minimizer predicate on `M`: `r ∈ M` and there exists `N ∈ 𝓝 r` such that
`φ r < φ t` for all `t ∈ M ∩ N` with `t ≠ r`. -/
def IsStrictLocalMinOn [TopologicalSpace E] (M : Set E) (φ : E → ℝ) (r : E) : Prop :=
  r ∈ M ∧ ∃ N ∈ 𝓝 r, ∀ t ∈ M ∩ N, t ≠ r → φ r < φ t

theorem isStrictLocalMinOn_def [TopologicalSpace E] (M : Set E) (φ : E → ℝ) (r : E) :
    IsStrictLocalMinOn M φ r = (r ∈ M ∧ ∃ N ∈ 𝓝 r, ∀ t ∈ M ∩ N, t ≠ r → φ r < φ t) := by rfl

@[simp, grind =]
theorem isStrictLocalMinOn_iff [TopologicalSpace E] {M : Set E} {φ : E → ℝ} {r : E} :
    IsStrictLocalMinOn M φ r ↔ r ∈ M ∧ ∃ N ∈ 𝓝 r, ∀ t ∈ M ∩ N, t ≠ r → φ r < φ t := by rfl

/-- Every strict local minimizer is a local minimizer on `M`. -/
theorem IsStrictLocalMinOn.isLocalMinOn [TopologicalSpace E] {M : Set E} {φ : E → ℝ} {r : E}
    (h : IsStrictLocalMinOn M φ r) : IsLocalMinOn φ M r := by
  obtain ⟨_, N, hN, hstrict⟩ := h
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨N, hN, fun t ⟨htN, htM⟩ ↦ ?_⟩
  rcases eq_or_ne t r with rfl | hne
  · exact le_rfl
  · exact (hstrict t ⟨htM, htN⟩ hne).le

end BasicMinDefs

section AlgebraicOptimality

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set of global minimizers of an $X$-convex function is closed under `δ • (r - t) + g t`. -/
theorem IsXConvexFunOn.isXConvexClosedOn_globalMinimizerSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) : IsXConvexClosedOn g (globalMinimizerSet M φ) := by
  rw [isXConvexClosedOn_iff]
  intro r hr t ht δ hδ
  refine ⟨hφ.isXConvexSet.mem_xConvex hr.1 ht.1 hδ, fun s hs ↦ ?_⟩
  calc
    φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t := hφ.le hr.1 ht.1 hδ
    _ ≤ δ * φ s + (1 - δ) * φ s :=
      add_le_add (mul_le_mul_of_nonneg_left (hr.2 hs) hδ.1)
        (mul_le_mul_of_nonneg_left (ht.2 hs) (sub_nonneg.mpr hδ.2))
    _ = φ s := by ring

/-- If an $X$-convex function attains its global minimum on `M`, its global minimizer set is
$X$-convex w.r.t. `g`. -/
theorem IsXConvexFunOn.isXConvexSet_globalMinimizerSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) (hne : (globalMinimizerSet M φ).Nonempty) :
    IsXConvexSet g (globalMinimizerSet M φ) :=
  isXConvexSet_iff.mpr ⟨hne, hφ.isXConvexClosedOn_globalMinimizerSet⟩

/-- The set of global minimizers of a quasi-$X$-convex function is closed under
`δ • (r - t) + g t`. -/
theorem IsQuasiXConvexFunOn.isXConvexClosedOn_globalMinimizerSet {M : Set E} {g : E → E}
    {φ : E → ℝ} (hφ : IsQuasiXConvexFunOn M g φ) :
    IsXConvexClosedOn g (globalMinimizerSet M φ) := by
  rw [isXConvexClosedOn_iff]
  intro r hr t ht δ hδ
  exact ⟨hφ.isXConvexSet.mem_xConvex hr.1 ht.1 hδ, fun s hs ↦
    (hφ.le hr.1 ht.1 hδ).trans (max_le (hr.2 hs) (ht.2 hs))⟩

/-- If a quasi-$X$-convex function attains its global minimum on `M`, its global minimizer set is
$X$-convex w.r.t. `g`. -/
theorem IsQuasiXConvexFunOn.isXConvexSet_globalMinimizerSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsQuasiXConvexFunOn M g φ) (hne : (globalMinimizerSet M φ).Nonempty) :
    IsXConvexSet g (globalMinimizerSet M φ) :=
  isXConvexSet_iff.mpr ⟨hne, hφ.isXConvexClosedOn_globalMinimizerSet⟩

/-- Any strictly $X$-convex function has at most one global minimizer on `M`. -/
theorem IsStrictlyXConvexFunOn.subsingleton_globalMinimizerSet {M : Set E} {g : E → E}
    {φ : E → ℝ} (hφ : IsStrictlyXConvexFunOn M g φ) :
    (globalMinimizerSet M φ).Subsingleton := by
  rintro r₁ ⟨hr₁M, hmin₁⟩ r₂ ⟨hr₂M, hmin₂⟩
  by_contra hne
  have heq : φ r₁ = φ r₂ := le_antisymm (hmin₁ hr₂M) (hmin₂ hr₁M)
  have hlt := hφ.lt hr₁M hr₂M hne (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have hmem := hφ.isXConvexSet.mem_xConvex hr₁M hr₂M ⟨by norm_num, by norm_num⟩ (δ := 1 / 2)
  have hle : φ r₁ ≤ φ ((1 / 2 : ℝ) • (r₁ - r₂) + g r₂) := (isMinOn_iff.mp hmin₁) _ hmem
  linarith

/-- Any strictly quasi-$X$-convex function attains its global minimum at most once on `M`. -/
theorem IsStrictlyQuasiXConvexFunOn.subsingleton_globalMinimizerSet {M : Set E} {g : E → E}
    {φ : E → ℝ} (hφ : IsStrictlyQuasiXConvexFunOn M g φ) :
    (globalMinimizerSet M φ).Subsingleton := by
  rintro u₁ ⟨hu₁M, hmin₁⟩ u₂ ⟨hu₂M, hmin₂⟩
  by_contra hne
  have heq : φ u₁ = φ u₂ := le_antisymm (hmin₁ hu₂M) (hmin₂ hu₁M)
  have hlt := hφ.lt hu₁M hu₂M hne (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have hmem := hφ.isXConvexSet.mem_xConvex hu₁M hu₂M ⟨by norm_num, by norm_num⟩ (δ := 1 / 2)
  have hle : φ u₁ ≤ φ ((1 / 2 : ℝ) • (u₁ - u₂) + g u₂) := (isMinOn_iff.mp hmin₁) _ hmem
  rw [heq] at hle
  rw [heq, max_self] at hlt
  exact hlt.not_ge hle

/-- Unique-minimizer formulation: a strictly quasi-$X$-convex function cannot attain its minimum at
two distinct points of `M`. -/
theorem thm48_unique_globalMin {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyQuasiXConvexFunOn M g φ) {u₁ u₂ : E} (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M)
    (hmin₁ : IsMinOn φ M u₁) (hmin₂ : IsMinOn φ M u₂) : u₁ = u₂ :=
  hφ.subsingleton_globalMinimizerSet ⟨hu₁, hmin₁⟩ ⟨hu₂, hmin₂⟩

/-- When `g r = r`, `s ≠ r`, and `δ ≠ 0`, `δ • (s - r) + g r ≠ r`. -/
theorem xConvex_ne_of_eq_self {g : E → E} {r s : E} {δ : ℝ} (hgr : g r = r) (hne : s ≠ r)
    (hδ : δ ≠ 0) : δ • (s - r) + g r ≠ r := by
  intro heq
  rw [hgr, add_eq_right, smul_eq_zero] at heq
  rcases heq with rfl | hsr
  · exact hδ rfl
  · exact hne (sub_eq_zero.mp hsr)

/-- Sharp local-to-global minimality for $X$-convex functions under explicit neighborhood
reachability `∀ s ∈ M, ∃ δ ∈ (0, 1), δ • (s - r) + g r ∈ N` (allowing `g ≠ id` and `g r ≠ r`).
-/
theorem IsXConvexFunOn.isMinOn_of_isLocalMinOn_reach {M N : Set E} {g : E → E} {φ : E → ℝ}
    {r : E} (hφ : IsXConvexFunOn M g φ) (hr : r ∈ M) (hloc : IsMinOn φ (M ∩ N) r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) : IsMinOn φ M r := by
  intro s hs
  by_contra hnot
  have hlt : φ s < φ r := lt_of_not_ge hnot
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  have hzM : δ • (s - r) + g r ∈ M := hφ.isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hle_z : φ (δ • (s - r) + g r) ≤ δ * φ s + (1 - δ) * φ r :=
    hφ.le hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hlt_r : δ * φ s + (1 - δ) * φ r < φ r := by nlinarith [hδ.1]
  exact (hlt_r.trans_le' hle_z).not_ge (hloc ⟨hzM, hzN⟩)

/-- Sharp local-to-global minimality for strictly $X$-convex functions under explicit neighborhood
reachability `∀ s ∈ M, s ≠ r → ∃ δ ∈ (0, 1), δ • (s - r) + g r ∈ N`. -/
theorem IsStrictlyXConvexFunOn.isMinOn_of_isLocalMinOn_reach {M N : Set E} {g : E → E}
    {φ : E → ℝ} {r : E} (hφ : IsStrictlyXConvexFunOn M g φ) (hr : r ∈ M)
    (hloc : IsMinOn φ (M ∩ N) r)
    (hreach : ∀ s ∈ M, s ≠ r → ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) :
    IsMinOn φ M r := by
  intro s hs
  by_contra hnot
  have hlt : φ s < φ r := lt_of_not_ge hnot
  have hne : s ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs hne
  have hzM : δ • (s - r) + g r ∈ M := hφ.isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hlt_z : φ (δ • (s - r) + g r) < δ * φ s + (1 - δ) * φ r := hφ.lt hs hr hne hδ
  have hle_r : δ * φ s + (1 - δ) * φ r ≤ φ r := by nlinarith [hδ.1.le, hlt.le]
  exact (hlt_z.trans_le hle_r).not_ge (hloc ⟨hzM, hzN⟩)

/-- Sharp strict-local-to-strict-global minimality for quasi-$X$-convex functions under explicit
neighborhood reachability avoiding `r`. -/
theorem IsQuasiXConvexFunOn.isStrictGlobalMinOn_of_reach {M N : Set E} {g : E → E} {φ : E → ℝ}
    {r : E} (hφ : IsQuasiXConvexFunOn M g φ) (hr : r ∈ M)
    (hstrict : ∀ t ∈ M ∩ N, t ≠ r → φ r < φ t)
    (hreach : ∀ s ∈ M, s ≠ r → ∃ δ ∈ Ioo (0 : ℝ) 1,
      δ • (s - r) + g r ∈ N ∧ δ • (s - r) + g r ≠ r) :
    IsStrictGlobalMinOn M φ r := by
  refine ⟨hr, fun s hs hne ↦ ?_⟩
  by_contra hnot
  have hle : φ s ≤ φ r := le_of_not_gt hnot
  obtain ⟨δ, hδ, hzN, hz_ne⟩ := hreach s hs hne
  have hzM : δ • (s - r) + g r ∈ M := hφ.isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hle_z : φ (δ • (s - r) + g r) ≤ max (φ s) (φ r) :=
    hφ.le hs hr ⟨hδ.1.le, hδ.2.le⟩
  rw [max_eq_right hle] at hle_z
  exact hle_z.not_gt (hstrict _ ⟨hzM, hzN⟩ hz_ne)

/-- Sharp local-to-global minimality for semi-strictly quasi-$X$-convex functions under explicit
neighborhood reachability `∀ s ∈ M, ∃ δ ∈ (0, 1), δ • (s - r) + g r ∈ N`. -/
theorem IsSemistrictlyQuasiXConvexFunOn.isMinOn_of_isLocalMinOn_reach {M N : Set E} {g : E → E}
    {φ : E → ℝ} {r : E} (hφ : IsSemistrictlyQuasiXConvexFunOn M g φ) (hr : r ∈ M)
    (hloc : IsMinOn φ (M ∩ N) r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) : IsMinOn φ M r := by
  intro s hs
  by_contra hnot
  have hlt : φ s < φ r := lt_of_not_ge hnot
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  have hzM : δ • (s - r) + g r ∈ M := hφ.isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hlt_z : φ (δ • (s - r) + g r) < max (φ s) (φ r) := hφ.lt hs hr hlt.ne hδ
  rw [max_eq_right hlt.le] at hlt_z
  exact hlt_z.not_ge (hloc ⟨hzM, hzN⟩)

end AlgebraicOptimality

section TopologicalOptimality

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Reachability helper in a topological vector space: if `g r ∈ interior N`, then for every `s`,
there exists `δ ∈ (0, 1)` with `δ • (s - r) + g r ∈ N`. -/
theorem exists_Ioo_xConvex_mem_of_mem_interior [ContinuousAdd E] [ContinuousSMul ℝ E]
    {g : E → E} {N : Set E} {r : E} (hgr : g r ∈ interior N) (s : E) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N := by
  let γ : ℝ → E := fun δ ↦ δ • (s - r) + g r
  have hcont : Continuous γ := (continuous_id.smul continuous_const).add continuous_const
  have hγ0 : γ 0 = g r := by simp [γ]
  have hNgr : N ∈ 𝓝 (g r) := mem_interior_iff_mem_nhds.mp hgr
  have hpre : γ ⁻¹' N ∈ 𝓝 (0 : ℝ) := hcont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hNgr)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨δ, ⟨hδ_pos, hδ_lt⟩, hball hδ_ball⟩

/-- Reachability specialization when `g r = r` and `N ∈ 𝓝 r`. -/
theorem exists_Ioo_xConvex_mem_of_eq_self [ContinuousAdd E] [ContinuousSMul ℝ E]
    {g : E → E} {N : Set E} {r : E} (hgr : g r = r) (hN : N ∈ 𝓝 r) (s : E) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N := by
  refine exists_Ioo_xConvex_mem_of_mem_interior ?_ s
  rw [hgr]
  exact mem_interior_iff_mem_nhds.mpr hN

/-- Concrete nonconvex, non-collapsing (`g ≠ id`, `g r ≠ r`) joint witness for local-to-global
minimality under neighborhood reachability on `[1, 2] ∪ [3, ∞)` with `g(t) = t + 3`. -/
theorem reachability_nontrivial_witness :
    let φ : ℝ → ℝ := fun x ↦ if x < 3 then 1 else 0
    let N : Set ℝ := Ioo 2 7
    IsXConvexFunOn example32Set example32Map φ ∧ (3 : ℝ) ∈ example32Set ∧ N ∈ 𝓝 (3 : ℝ) ∧
      IsMinOn φ (example32Set ∩ N) 3 ∧
      (∀ s ∈ example32Set, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - 3) + example32Map 3 ∈ N) ∧
      example32Map 3 ≠ 3 ∧ IsMinOn φ example32Set 3 := by
  intro φ N
  have hφ : IsXConvexFunOn example32Set example32Map φ := by
    refine isXConvexFunOn_iff.mpr ⟨isXConvexSet_example32Set, fun r hr t ht δ hδ ↦ ?_⟩
    rw [mem_example32Set_iff] at hr ht
    have hr1 : 1 ≤ r := by rcases hr with ⟨h1, _⟩ | h3 <;> linarith
    have ht1 : 1 ≤ t := by rcases ht with ⟨h1, _⟩ | h3 <;> linarith
    have hnotlt : ¬ δ • (r - t) + example32Map t < 3 := by
      rw [example32Map_apply, smul_eq_mul]
      have hlin : 1 ≤ δ * r + (1 - δ) * t := by nlinarith [hδ.1, hδ.2]
      linarith
    dsimp only [φ]
    split_ifs <;> first | exact absurd ‹_› hnotlt | nlinarith [hδ.1, hδ.2]
  have hN : N ∈ 𝓝 (3 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hmin_loc : IsMinOn φ (example32Set ∩ N) 3 := by
    intro y ⟨hySet, hyN⟩
    rw [mem_example32Set_iff] at hySet
    have hy3 : ¬ y < 3 := by rcases hySet with ⟨_, hy2⟩ | hy3 <;> linarith [(mem_Ioo.mp hyN).1]
    change φ 3 ≤ φ y
    dsimp only [φ]
    split_ifs <;> linarith
  have hreach : ∀ s ∈ example32Set, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - 3) + example32Map 3 ∈ N := by
    intro s _
    have hg3 : example32Map (3 : ℝ) ∈ interior N := by
      rw [isOpen_Ioo.interior_eq, example32Map_apply]
      norm_num
    exact exists_Ioo_xConvex_mem_of_mem_interior hg3 s
  have h3 : (3 : ℝ) ∈ example32Set := mem_example32Set_iff.mpr (Or.inr le_rfl)
  refine ⟨hφ, h3, hN, hmin_loc, hreach, by rw [example32Map_apply]; norm_num, ?_⟩
  exact hφ.isMinOn_of_isLocalMinOn_reach h3 hmin_loc hreach

end TopologicalOptimality

section Section4UniformNormTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any $X$-convex set `M` satisfying the uniform bound
`∀ s r ∈ M, ∀ δ ∈ [0, 1], ‖δ • (s - r) + g r - r‖ < ν` forces `g r = r` for all `r ∈ M` (and in
particular `0 < ν` from `M.Nonempty`). -/
theorem eqOn_id_of_isXConvexSet_norm_lt {M : Set E} {g : E → E} {ν : ℝ}
    (hM : IsXConvexSet g M)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν) :
    ∀ r ∈ M, g r = r := by
  intro r hr
  by_contra hne
  have hpos : 0 < ‖g r - r‖ := norm_sub_pos_iff.mpr hne
  let x : ℕ → E := Nat.rec r (fun _ prev ↦ (1 : ℝ) • (prev - r) + g r)
  have hxM : ∀ k : ℕ, x k ∈ M := by
    intro k
    induction k with
    | zero => exact hr
    | succ k ih => exact hM.mem_xConvex ih hr ⟨zero_le_one, le_rfl⟩
  have hxdiff : ∀ k : ℕ, x k - r = (k : ℝ) • (g r - r) := by
    intro k
    induction k with
    | zero => simp [x]
    | succ k ih =>
      calc
        x (k + 1) - r = ((1 : ℝ) • (x k - r) + g r) - r := rfl
        _ = (x k - r) + (g r - r) := by rw [one_smul, add_sub_assoc]
        _ = (k : ℝ) • (g r - r) + (1 : ℝ) • (g r - r) := by rw [ih, one_smul]
        _ = ((k + 1 : ℕ) : ℝ) • (g r - r) := by
            rw [← add_smul]; push_cast; rfl
  obtain ⟨K, hK⟩ := exists_nat_gt (ν / ‖g r - r‖)
  have hlt := hbnd (x K) (hxM K) r hr 1 ⟨zero_le_one, le_rfl⟩
  have hstep : (1 : ℝ) • (x K - r) + g r - r = x (K + 1) - r := rfl
  rw [hstep, hxdiff (K + 1), norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hlt
  have hbig : ν < ((K + 1 : ℕ) : ℝ) * ‖g r - r‖ := by
    have hK1 : ν / ‖g r - r‖ < ((K + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact (div_lt_iff₀ hpos).mp hK1
  linarith

/-- If `M` is $X$-convex w.r.t. `g` and satisfies `∀ s r ∈ M, ∀ δ ∈ [0, 1],
‖δ • (s - r) + g r - r‖ < ν`, then every local minimum of an $X$-convex function `φ` on `M` is a
global minimum of `φ` on `M`. -/
theorem thm45_localMin_isGlobalMin {M : Set E} {g : E → E} {φ : E → ℝ} {ν : ℝ}
    (hφ : IsXConvexFunOn M g φ)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    {r : E} (hr : r ∈ M) (hloc : IsLocalMinOn φ M r) : IsMinOn φ M r := by
  have hgr : g r = r := eqOn_id_of_isXConvexSet_norm_lt hφ.isXConvexSet hbnd r hr
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hloc
  refine hφ.isMinOn_of_isLocalMinOn_reach hr (fun y hy ↦ hsub ⟨hy.2, hy.1⟩) ?_
  intro s _
  exact exists_Ioo_xConvex_mem_of_eq_self hgr hN s

/-- Under the uniform norm bound, every local minimum of a strictly $X$-convex function `φ` on `M`
is the unique global minimum of `φ` on `M`. -/
theorem thm45_strict_localMin_isUniqueGlobalMin {M : Set E} {g : E → E} {φ : E → ℝ} {ν : ℝ}
    (hφ : IsStrictlyXConvexFunOn M g φ)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    {r : E} (hr : r ∈ M) (hloc : IsLocalMinOn φ M r) :
    IsMinOn φ M r ∧ ∀ r₀ ∈ M, IsMinOn φ M r₀ → r₀ = r := by
  have hgr : g r = r := eqOn_id_of_isXConvexSet_norm_lt hφ.isXConvexSet hbnd r hr
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hloc
  have hmin : IsMinOn φ M r :=
    hφ.isMinOn_of_isLocalMinOn_reach hr (fun y hy ↦ hsub ⟨hy.2, hy.1⟩)
      (fun s _ _ ↦ exists_Ioo_xConvex_mem_of_eq_self hgr hN s)
  exact ⟨hmin, fun r₀ hr₀ hmin₀ ↦
    hφ.subsingleton_globalMinimizerSet ⟨hr₀, hmin₀⟩ ⟨hr, hmin⟩⟩

/-- Under the uniform norm bound, every strict local minimum of a quasi-$X$-convex function `φ` on
`M` is a strict global minimum of `φ` on `M`. -/
theorem thm47_strictLocalMin_isStrictGlobalMin {M : Set E} {g : E → E} {φ : E → ℝ} {ν : ℝ}
    (hφ : IsQuasiXConvexFunOn M g φ)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    {r : E} (hloc : IsStrictLocalMinOn M φ r) : IsStrictGlobalMinOn M φ r := by
  obtain ⟨hr, N, hN, hstrict⟩ := hloc
  have hgr : g r = r := eqOn_id_of_isXConvexSet_norm_lt hφ.isXConvexSet hbnd r hr
  refine hφ.isStrictGlobalMinOn_of_reach hr hstrict fun s _ hne ↦ ?_
  obtain ⟨δ, hδ, hzN⟩ := exists_Ioo_xConvex_mem_of_eq_self hgr hN s
  exact ⟨δ, hδ, hzN, xConvex_ne_of_eq_self hgr hne hδ.1.ne'⟩

/-- Under the uniform norm bound, every local minimum of a semi-strictly quasi-$X$-convex function
`φ` on `M` is a global minimum of `φ` on `M`. -/
theorem thm410_localMin_isGlobalMin {M : Set E} {g : E → E} {φ : E → ℝ} {ν : ℝ}
    (hφ : IsSemistrictlyQuasiXConvexFunOn M g φ)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    {r : E} (hr : r ∈ M) (hloc : IsLocalMinOn φ M r) : IsMinOn φ M r := by
  have hgr : g r = r := eqOn_id_of_isXConvexSet_norm_lt hφ.isXConvexSet hbnd r hr
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hloc
  refine hφ.isMinOn_of_isLocalMinOn_reach hr (fun y hy ↦ hsub ⟨hy.2, hy.1⟩) ?_
  intro s _
  exact exists_Ioo_xConvex_mem_of_eq_self hgr hN s

/-- Non-degenerate joint-hypothesis witness for Theorems 4.5, 4.7, and 4.10 on `[0, 1]` with
`g = id`, `ν = 2`, `φ x = x ^ 2`, and `r = 0`. -/
theorem uniformNormBound_nontrivial_witness :
    let M : Set ℝ := Icc (0 : ℝ) 1
    let g : ℝ → ℝ := id
    let ν : ℝ := 2
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let r : ℝ := 0
    M.Nontrivial ∧ (0 : ℝ) < ν ∧ IsXConvexFunOn M g φ ∧ IsStrictlyXConvexFunOn M g φ ∧
      IsQuasiXConvexFunOn M g φ ∧ IsSemistrictlyQuasiXConvexFunOn M g φ ∧
      (∀ s ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - t) + g t - t‖ < ν) ∧
      IsStrictLocalMinOn M φ r ∧ IsLocalMinOn φ M r ∧ IsStrictGlobalMinOn M φ r ∧
      IsMinOn φ M r := by
  intro M g ν φ r
  have hM_nontriv : M.Nontrivial :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  have hM_xc : IsXConvexSet g M :=
    isXConvexSet_id_of_convex (convex_Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩
  have hφ_xc : IsXConvexFunOn M g φ := by
    refine isXConvexFunOn_iff.mpr ⟨hM_xc, fun s _ t _ δ hδ ↦ ?_⟩
    simp only [φ, g, id_eq, smul_eq_mul]
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
    have hsq : 0 ≤ δ * (1 - δ) * (s - t) ^ 2 := by positivity [hδ.1]
    have hid : δ * s ^ 2 + (1 - δ) * t ^ 2 - (δ * (s - t) + t) ^ 2 =
        δ * (1 - δ) * (s - t) ^ 2 := by ring
    linarith
  have hφ_sxc : IsStrictlyXConvexFunOn M g φ := by
    refine isStrictlyXConvexFunOn_iff.mpr ⟨hM_xc, fun s _ t _ hne δ hδ ↦ ?_⟩
    simp only [φ, g, id_eq, smul_eq_mul]
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
    have hst : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hsq : 0 < δ * (1 - δ) * (s - t) ^ 2 := by positivity [hδ.1]
    have hid : δ * s ^ 2 + (1 - δ) * t ^ 2 - (δ * (s - t) + t) ^ 2 =
        δ * (1 - δ) * (s - t) ^ 2 := by ring
    linarith
  have hφ_qxc : IsQuasiXConvexFunOn M g φ := by
    refine isQuasiXConvexFunOn_iff.mpr ⟨hM_xc, fun s hs t ht δ hδ ↦ ?_⟩
    exact (hφ_xc.le hs ht hδ).trans (by
      nlinarith [hδ.1, hδ.2, le_max_left (φ s) (φ t), le_max_right (φ s) (φ t)])
  have hφ_sqxc : IsSemistrictlyQuasiXConvexFunOn M g φ := by
    refine isSemistrictlyQuasiXConvexFunOn_iff.mpr ⟨hM_xc, fun s hs t ht hne δ hδ ↦ ?_⟩
    have hne' : s ≠ t := fun h ↦ hne (congrArg φ h)
    exact (hφ_sxc.lt hs ht hne' hδ).trans_le (by
      nlinarith [hδ.1, hδ.2, le_max_left (φ s) (φ t), le_max_right (φ s) (φ t)])
  have hbnd : ∀ s ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - t) + g t - t‖ < ν := by
    intro s hs t ht δ hδ
    simp only [g, id_eq, add_sub_cancel_right, smul_eq_mul, Real.norm_eq_abs, ν]
    exact abs_lt.mpr ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2],
      by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2]⟩
  have hsgmin : IsStrictGlobalMinOn M φ r :=
    ⟨⟨le_rfl, zero_le_one⟩, fun t _ hne ↦ by simpa [φ, r] using sq_pos_of_ne_zero hne⟩
  have hslmin : IsStrictLocalMinOn M φ r :=
    ⟨⟨le_rfl, zero_le_one⟩, univ, univ_mem, fun t ht hne ↦ hsgmin.2 t ht.1 hne⟩
  exact ⟨hM_nontriv, by norm_num, hφ_xc, hφ_sxc, hφ_qxc, hφ_sqxc, hbnd,
    hslmin, hslmin.isLocalMinOn, hsgmin, hsgmin.isMinOn⟩

end Section4UniformNormTheorems

end Papers.arxiv_2208_06589
