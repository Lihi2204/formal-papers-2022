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

public import Papers.arxiv_2208_06589.Defs

/-!
# Properties of $X$-Convex and Quasi-$X$-Convex Functions

Formalizes Section 4's epigraph, composition, nonnegative linear combination, and lower level set
results from Musavvir Ali and Ehtesham Akhter, *"$X$-convexity and Applications of
Quasi-$X$-Convex Functions"* (`arXiv:2208.06589`, dated 2022-08-13), in
`namespace Papers.arxiv_2208_06589` under standard Lean axioms (Section 4's local-to-global
minimality and collapse theorems live in `Papers.arxiv_2208_06589.Minimality`).

## Main declarations

- `Papers.arxiv_2208_06589.IsXConvexFunOn.isXConvexSet_epigraphOn`,
  `Papers.arxiv_2208_06589.isXConvexFunOn_iff_isXConvexSet_epigraphOn`,
  `Papers.arxiv_2208_06589.isXConvexFunOn_univ_iff_isXConvexSet_epigraphEReal`.
- `Papers.arxiv_2208_06589.IsXConvexFunOn.comp_monotoneOn_convexOn`,
  `Papers.arxiv_2208_06589.IsXConvexFunOn.add`,
  `Papers.arxiv_2208_06589.IsXConvexFunOn.const_mul`,
  `Papers.arxiv_2208_06589.isXConvexFunOn_finset_sum_mul`,
  `Papers.arxiv_2208_06589.isXConvexFunOn_fin_sum_mul`.
- `Papers.arxiv_2208_06589.IsXConvexFunOn.isXConvexClosedOn_lowerLevelSet`,
  `Papers.arxiv_2208_06589.IsXConvexFunOn.isXConvexSet_lowerLevelSet`,
  `Papers.arxiv_2208_06589.isQuasiXConvexFunOn_iff_isXConvexClosedOn_lowerLevelSet`,
  `Papers.arxiv_2208_06589.isQuasiXConvexFunOn_iff_isXConvexSet_lowerLevelSet`,
  `Papers.arxiv_2208_06589.IsQuasiXConvexFunOn.comp_monotoneOn`.
- Counterexamples: `Papers.arxiv_2208_06589.not_isXConvexFunOn_comp_without_isXConvexFunOn`,
  `Papers.arxiv_2208_06589.not_isXConvexSet_lowerLevelSet_without_isXConvexFunOn`,
  `Papers.arxiv_2208_06589.not_isXConvexFunOn_min_abs_id`.

## Source correspondence

Anchored to `main.tex` (dated 2022-08-13):

- Section 4, Proposition 4.1: `IsXConvexFunOn.isXConvexSet_epigraphOn`,
  `isXConvexFunOn_of_isXConvexSet_epigraphOn`, `isXConvexFunOn_iff_isXConvexSet_epigraphOn`,
  `isXConvexFunOn_univ_iff_isXConvexSet_epigraphEReal`.
- Section 4, Theorem 4.2: `IsXConvexFunOn.comp_monotoneOn_convexOn`,
  `not_isXConvexFunOn_comp_without_isXConvexFunOn`.
- Section 4, Theorem 4.3: `IsXConvexFunOn.add`, `IsXConvexFunOn.const_mul`,
  `isXConvexFunOn_finset_sum_mul`, `isXConvexFunOn_fin_sum_mul`.
- Section 4, Theorem 4.4: `IsXConvexFunOn.isXConvexClosedOn_lowerLevelSet`,
  `IsXConvexFunOn.isXConvexSet_lowerLevelSet`,
  `not_isXConvexSet_lowerLevelSet_without_isXConvexFunOn`.
- Section 4, Theorem 4.6: `isQuasiXConvexFunOn_iff_isXConvexClosedOn_lowerLevelSet`,
  `isQuasiXConvexFunOn_iff_isXConvexSet_lowerLevelSet`.
- Section 4, Theorem 4.9: `IsQuasiXConvexFunOn.comp_monotoneOn`,
  `not_isXConvexFunOn_min_abs_id`.

## Formalization Notes

- Theorems 4.2 and 4.4 omit the hypothesis that `\phi` is $X$-convex w.r.t. `g` in their
  statements, even though both proofs immediately assume it; refuted without that hypothesis
  on `M = \mathbb{R}`, `g = \mathrm{id}`, `\phi(x) = -x^2`
  (`not_isXConvexFunOn_comp_without_isXConvexFunOn`,
  `not_isXConvexSet_lowerLevelSet_without_isXConvexFunOn`).
- Theorem 4.9 concludes that `\theta \circ \phi` is $X$-convex rather than quasi-$X$-convex
  (the proof itself concludes quasi-$X$-convexity); refuted on `M = I = \mathbb{R}`,
  `g = \theta = \mathrm{id}`, `\phi(x) = \min(|x|, 1)` (`not_isXConvexFunOn_min_abs_id`).
- Local-to-global minimality and collapse theorems (Theorems 4.5, 4.7, 4.8, and 4.10) live in
  `Papers.arxiv_2208_06589.Minimality`.
-/

namespace Papers.arxiv_2208_06589

public section

open Set

section EpigraphAndCompositions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The epigraph of an $X$-convex function `φ` on `M` w.r.t. `g` is an $X$-convex set in `E × ℝ`
with respect to `Prod.map g id`. -/
theorem IsXConvexFunOn.isXConvexSet_epigraphOn {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) : IsXConvexSet (Prod.map g id) (epigraphOn M φ) := by
  obtain ⟨r₀, hr₀⟩ := hφ.isXConvexSet.nonempty
  rw [isXConvexSet_iff, isXConvexClosedOn_iff]
  refine ⟨⟨(r₀, φ r₀), mem_epigraphOn_iff.mpr ⟨hr₀, le_rfl⟩⟩, ?_⟩
  rintro ⟨r, η⟩ hr ⟨t, μ⟩ ht δ hδ
  rcases mem_epigraphOn_iff.mp hr with ⟨hrM, hrle⟩
  rcases mem_epigraphOn_iff.mp ht with ⟨htM, htle⟩
  refine mem_epigraphOn_iff.mpr ⟨hφ.isXConvexSet.mem_xConvex hrM htM hδ, ?_⟩
  have hle : φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t := hφ.le hrM htM hδ
  have hrhs : δ * φ r + (1 - δ) * φ t ≤ δ * η + (1 - δ) * μ := by
    nlinarith [hδ.1, sub_nonneg.mpr hδ.2]
  have hfst : (δ • ((r, η) - (t, μ)) + Prod.map g id (t, μ)).1 = δ • (r - t) + g t := rfl
  have hsnd : (δ • ((r, η) - (t, μ)) + Prod.map g id (t, μ)).2 = δ * η + (1 - δ) * μ := by
    change δ * (η - μ) + μ = δ * η + (1 - δ) * μ
    ring
  rw [hfst, hsnd]
  exact hle.trans hrhs

/-- Converse to epigraph $X$-convexity: if `epigraphOn M φ` is $X$-convex w.r.t. `Prod.map g id`,
then `φ` is $X$-convex on `M` w.r.t. `g`. -/
theorem isXConvexFunOn_of_isXConvexSet_epigraphOn {M : Set E} {g : E → E} {φ : E → ℝ}
    (hepi : IsXConvexSet (Prod.map g id) (epigraphOn M φ)) : IsXConvexFunOn M g φ := by
  have hM : IsXConvexSet g M := by
    obtain ⟨⟨r₀, _⟩, hr₀⟩ := hepi.nonempty
    rw [isXConvexSet_iff, isXConvexClosedOn_iff]
    refine ⟨⟨r₀, (mem_epigraphOn_iff.mp hr₀).1⟩, fun r hr t ht δ hδ ↦ ?_⟩
    have hm := hepi.mem_xConvex (r := (r, φ r)) (mem_epigraphOn_iff.mpr ⟨hr, le_rfl⟩)
      (t := (t, φ t)) (mem_epigraphOn_iff.mpr ⟨ht, le_rfl⟩) hδ
    exact (mem_epigraphOn_iff.mp hm).1
  rw [isXConvexFunOn_iff]
  refine ⟨hM, fun r hr t ht δ hδ ↦ ?_⟩
  have hm := hepi.mem_xConvex (r := (r, φ r)) (mem_epigraphOn_iff.mpr ⟨hr, le_rfl⟩)
    (t := (t, φ t)) (mem_epigraphOn_iff.mpr ⟨ht, le_rfl⟩) hδ
  have hmem := (mem_epigraphOn_iff.mp hm).2
  have hfst : (δ • ((r, φ r) - (t, φ t)) + Prod.map g id (t, φ t)).1 = δ • (r - t) + g t := rfl
  have hsnd : (δ • ((r, φ r) - (t, φ t)) + Prod.map g id (t, φ t)).2 =
      δ * φ r + (1 - δ) * φ t := by
    change δ * (φ r - φ t) + φ t = δ * φ r + (1 - δ) * φ t
    ring
  rwa [hfst, hsnd] at hmem

/-- A real-valued function `φ` is $X$-convex on `M` w.r.t. `g` if and only if its epigraph
`epigraphOn M φ` is $X$-convex w.r.t. `Prod.map g id`. -/
theorem isXConvexFunOn_iff_isXConvexSet_epigraphOn {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsXConvexFunOn M g φ ↔ IsXConvexSet (Prod.map g id) (epigraphOn M φ) :=
  ⟨IsXConvexFunOn.isXConvexSet_epigraphOn, isXConvexFunOn_of_isXConvexSet_epigraphOn⟩

/-- On `univ`, `φ` is $X$-convex w.r.t. `g` if and only if `epigraphEReal (fun x ↦ (φ x : EReal))`
is $X$-convex w.r.t. `Prod.map g id`. -/
theorem isXConvexFunOn_univ_iff_isXConvexSet_epigraphEReal {g : E → E} {φ : E → ℝ} :
    IsXConvexFunOn univ g φ ↔
      IsXConvexSet (Prod.map g id) (epigraphEReal (fun x ↦ (φ x : EReal))) := by
  rw [epigraphEReal_coe_eq_epigraphOn]
  exact isXConvexFunOn_iff_isXConvexSet_epigraphOn

/-- Composition of an $X$-convex function `φ` with a nondecreasing convex function `θ` on a convex
target set `I` containing `φ '' M` yields an $X$-convex function `θ ∘ φ` on `M` w.r.t. `g`. -/
theorem IsXConvexFunOn.comp_monotoneOn_convexOn {M : Set E} {g : E → E} {φ : E → ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ} (hφ : IsXConvexFunOn M g φ) (hmaps : MapsTo φ M I) (hmono : MonotoneOn θ I)
    (hθ : ConvexOn ℝ I θ) : IsXConvexFunOn M g (θ ∘ φ) := by
  rw [isXConvexFunOn_iff]
  refine ⟨hφ.isXConvexSet, fun r hr t ht δ hδ ↦ ?_⟩
  have hmem_z : δ • (r - t) + g t ∈ M := hφ.isXConvexSet.mem_xConvex hr ht hδ
  have hmem_comb : δ * φ r + (1 - δ) * φ t ∈ I :=
    (convex_iff_combo_mem.mp hθ.1) (φ r) (hmaps hr) (φ t) (hmaps ht) δ hδ
  have hle_φ : φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t := hφ.le hr ht hδ
  have h1 : θ (φ (δ • (r - t) + g t)) ≤ θ (δ * φ r + (1 - δ) * φ t) :=
    hmono (hmaps hmem_z) hmem_comb hle_φ
  have h2 : θ (δ * φ r + (1 - δ) * φ t) ≤ δ * θ (φ r) + (1 - δ) * θ (φ t) :=
    (convexOn_iff_combo_le.mp hθ).2 (φ r) (hmaps hr) (φ t) (hmaps ht) δ hδ
  exact h1.trans h2

/-- Without $X$-convexity of `φ`, composing an increasing convex function `θ : I → ℝ` on an
$X$-convex target `I` with `φ` need not produce an $X$-convex function (here for any fixed `g'`).
-/
theorem not_isXConvexFunOn_comp_without_isXConvexFunOn :
    let M : Set ℝ := univ
    let I : Set ℝ := univ
    let φ : ℝ → ℝ := fun x ↦ -x ^ 2
    let θ : ℝ → ℝ := id
    IsXConvexSet id M ∧ MapsTo φ M I ∧ IsXConvexSet id I ∧ MonotoneOn θ I ∧
      ConvexOn ℝ I θ ∧ ∀ g' : ℝ → ℝ, ¬ IsXConvexFunOn M g' (θ ∘ φ) := by
  refine ⟨isXConvexSet_id_of_convex convex_univ ⟨0, trivial⟩, mapsTo_univ _ _,
    isXConvexSet_id_of_convex convex_univ ⟨0, trivial⟩, monotoneOn_id, convexOn_id convex_univ,
    fun g' hxc ↦ ?_⟩
  have h1 := hxc.le (r := -2 * g' 0) trivial (t := 0) trivial (δ := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  simp only [Function.comp_def, id_eq, smul_eq_mul, sub_zero] at h1
  have hg0 : g' 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g' 0)])
  have h2 := hxc.le (r := 1) trivial (t := 0) trivial (δ := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  simp only [Function.comp_def, id_eq, hg0, smul_eq_mul, sub_zero, add_zero] at h2
  norm_num at h2

end EpigraphAndCompositions

section ConicalCombinationsAndLevelSets

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sum of two $X$-convex functions sharing the same map `g` is $X$-convex w.r.t. `g`. -/
theorem IsXConvexFunOn.add {M : Set E} {g : E → E} {φ₁ φ₂ : E → ℝ}
    (h₁ : IsXConvexFunOn M g φ₁) (h₂ : IsXConvexFunOn M g φ₂) :
    IsXConvexFunOn M g (φ₁ + φ₂) := by
  rw [isXConvexFunOn_iff]
  refine ⟨h₁.isXConvexSet, fun r hr t ht δ hδ ↦ ?_⟩
  have hle1 := h₁.le hr ht hδ
  have hle2 := h₂.le hr ht hδ
  simp only [Pi.add_apply]
  linarith

/-- A nonnegative scalar multiple of an $X$-convex function is $X$-convex w.r.t. the same map
`g`. -/
theorem IsXConvexFunOn.const_mul {M : Set E} {g : E → E} {φ : E → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hφ : IsXConvexFunOn M g φ) : IsXConvexFunOn M g (fun x ↦ α * φ x) := by
  rw [isXConvexFunOn_iff]
  refine ⟨hφ.isXConvexSet, fun r hr t ht δ hδ ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (hφ.le hr ht hδ) hα
  linarith

/-- Any finite nonnegative linear combination of $X$-convex functions sharing the same map `g` on
an $X$-convex set `M` is $X$-convex w.r.t. `g`. -/
theorem isXConvexFunOn_finset_sum_mul {ι : Type*} (s : Finset ι) {M : Set E} {g : E → E}
    (hM : IsXConvexSet g M) {c : ι → ℝ} {φ : ι → E → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hφ : ∀ i ∈ s, IsXConvexFunOn M g (φ i)) :
    IsXConvexFunOn M g (fun x ↦ ∑ i ∈ s, c i * φ i x) := by
  rw [isXConvexFunOn_iff]
  refine ⟨hM, fun r hr t ht δ hδ ↦ ?_⟩
  have hsum : ∑ i ∈ s, c i * φ i (δ • (r - t) + g t) ≤
      ∑ i ∈ s, (δ * (c i * φ i r) + (1 - δ) * (c i * φ i t)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle := mul_le_mul_of_nonneg_left ((hφ i hi).le hr ht hδ) (hc i hi)
    linarith
  calc
    ∑ i ∈ s, c i * φ i (δ • (r - t) + g t) ≤
        ∑ i ∈ s, (δ * (c i * φ i r) + (1 - δ) * (c i * φ i t)) := hsum
    _ = δ * ∑ i ∈ s, c i * φ i r + (1 - δ) * ∑ i ∈ s, c i * φ i t := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Indexed `Fin n` nonnegative linear combination of $X$-convex functions sharing the same map
`g` on an $X$-convex set `M`. -/
theorem isXConvexFunOn_fin_sum_mul {n : ℕ} {M : Set E} {g : E → E} (hM : IsXConvexSet g M)
    {c : Fin n → ℝ} {φ : Fin n → E → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hφ : ∀ i, IsXConvexFunOn M g (φ i)) :
    IsXConvexFunOn M g (fun x ↦ ∑ i : Fin n, c i * φ i x) :=
  isXConvexFunOn_finset_sum_mul Finset.univ hM (fun i _ ↦ hc i) (fun i _ ↦ hφ i)

/-- Every lower level set of an $X$-convex function is closed under `δ • (r - t) + g t`. -/
theorem IsXConvexFunOn.isXConvexClosedOn_lowerLevelSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) (η : ℝ) : IsXConvexClosedOn g (lowerLevelSet M φ η) := by
  rw [isXConvexClosedOn_iff]
  intro r hr t ht δ hδ
  rcases mem_lowerLevelSet_iff.mp hr with ⟨hrM, hrle⟩
  rcases mem_lowerLevelSet_iff.mp ht with ⟨htM, htle⟩
  refine mem_lowerLevelSet_iff.mpr ⟨hφ.isXConvexSet.mem_xConvex hrM htM hδ, ?_⟩
  have hle := hφ.le hrM htM hδ
  have hrhs : δ * φ r + (1 - δ) * φ t ≤ η := by
    nlinarith [hδ.1, sub_nonneg.mpr hδ.2]
  exact hle.trans hrhs

/-- Every nonempty lower level set of an $X$-convex function is $X$-convex w.r.t. `g`. -/
theorem IsXConvexFunOn.isXConvexSet_lowerLevelSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) {η : ℝ} (hne : (lowerLevelSet M φ η).Nonempty) :
    IsXConvexSet g (lowerLevelSet M φ η) :=
  isXConvexSet_iff.mpr ⟨hne, hφ.isXConvexClosedOn_lowerLevelSet η⟩

/-- Without $X$-convexity of `φ`, a nonempty lower level set of `φ` on an $X$-convex set need not
be $X$-convex (here `M = ℝ`, `g = id`, `φ(x) = -x^2`, `η = -1`). -/
theorem not_isXConvexSet_lowerLevelSet_without_isXConvexFunOn :
    let M : Set ℝ := univ
    let φ : ℝ → ℝ := fun x ↦ -x ^ 2
    let η : ℝ := -1
    IsXConvexSet id M ∧ (lowerLevelSet M φ η).Nonempty ∧
      ¬ IsXConvexSet id (lowerLevelSet M φ η) := by
  refine ⟨isXConvexSet_id_of_convex convex_univ ⟨0, trivial⟩,
    ⟨1, mem_lowerLevelSet_iff.mpr ⟨trivial, by norm_num⟩⟩, fun h ↦ ?_⟩
  have hm := h.mem_xConvex (r := (1 : ℝ)) (mem_lowerLevelSet_iff.mpr ⟨trivial, by norm_num⟩)
    (t := (-1 : ℝ)) (mem_lowerLevelSet_iff.mpr ⟨trivial, by norm_num⟩)
    (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [mem_lowerLevelSet_iff, id_eq, smul_eq_mul] at hm
  norm_num at hm

/-- A function `φ` on an $X$-convex set `M` is quasi-$X$-convex w.r.t. `g` if and only if every
lower level set `lowerLevelSet M φ η` is closed under `δ • (r - t) + g t`. -/
theorem isQuasiXConvexFunOn_iff_isXConvexClosedOn_lowerLevelSet {M : Set E} {g : E → E}
    {φ : E → ℝ} :
    IsQuasiXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ η : ℝ, IsXConvexClosedOn g (lowerLevelSet M φ η) := by
  constructor
  · intro hφ
    refine ⟨hφ.isXConvexSet, fun η ↦ ?_⟩
    rw [isXConvexClosedOn_iff]
    intro r hr t ht δ hδ
    have hrM := (mem_lowerLevelSet_iff.mp hr).1
    have htM := (mem_lowerLevelSet_iff.mp ht).1
    refine mem_lowerLevelSet_iff.mpr ⟨hφ.isXConvexSet.mem_xConvex hrM htM hδ, ?_⟩
    have hle := hφ.le hrM htM hδ
    have hmax : max (φ r) (φ t) ≤ η :=
      max_le (mem_lowerLevelSet_iff.mp hr).2 (mem_lowerLevelSet_iff.mp ht).2
    exact hle.trans hmax
  · rintro ⟨hM, hlev⟩
    rw [isQuasiXConvexFunOn_iff]
    refine ⟨hM, fun r hr t ht δ hδ ↦ ?_⟩
    let η : ℝ := max (φ r) (φ t)
    have hrL : r ∈ lowerLevelSet M φ η := mem_lowerLevelSet_iff.mpr ⟨hr, le_max_left (φ r) (φ t)⟩
    have htL : t ∈ lowerLevelSet M φ η := mem_lowerLevelSet_iff.mpr ⟨ht, le_max_right (φ r) (φ t)⟩
    exact (mem_lowerLevelSet_iff.mp ((isXConvexClosedOn_iff.mp (hlev η)) r hrL t htL δ hδ)).2

/-- A function `φ` on an $X$-convex set `M` is quasi-$X$-convex w.r.t. `g` if and only if every
nonempty lower level set `lowerLevelSet M φ η` is an $X$-convex set w.r.t. `g`. -/
theorem isQuasiXConvexFunOn_iff_isXConvexSet_lowerLevelSet {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsQuasiXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧
        ∀ η : ℝ, (lowerLevelSet M φ η).Nonempty → IsXConvexSet g (lowerLevelSet M φ η) := by
  rw [isQuasiXConvexFunOn_iff_isXConvexClosedOn_lowerLevelSet]
  refine and_congr_right fun _ ↦
    ⟨fun h η hne ↦ isXConvexSet_iff.mpr ⟨hne, h η⟩, fun h η ↦ ?_⟩
  rw [isXConvexClosedOn_iff]
  intro r hr t ht δ hδ
  exact (h η ⟨r, hr⟩).mem_xConvex hr ht hδ

/-- Composition of a quasi-$X$-convex function `φ` with a nondecreasing function `θ` on a target
set `I` containing `φ '' M` yields a quasi-$X$-convex function `θ ∘ φ` on `M` w.r.t. `g`. -/
theorem IsQuasiXConvexFunOn.comp_monotoneOn {M : Set E} {g : E → E} {φ : E → ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ} (hφ : IsQuasiXConvexFunOn M g φ) (hmaps : MapsTo φ M I) (hmono : MonotoneOn θ I) :
    IsQuasiXConvexFunOn M g (θ ∘ φ) := by
  rw [isQuasiXConvexFunOn_iff]
  refine ⟨hφ.isXConvexSet, fun r hr t ht δ hδ ↦ ?_⟩
  have hmem_z : δ • (r - t) + g t ∈ M := hφ.isXConvexSet.mem_xConvex hr ht hδ
  have hle_φ : φ (δ • (r - t) + g t) ≤ max (φ r) (φ t) := hφ.le hr ht hδ
  rcases le_total (φ r) (φ t) with hrt | htr
  · rw [max_eq_right hrt] at hle_φ
    exact (hmono (hmaps hmem_z) (hmaps ht) hle_φ).trans (le_max_right _ _)
  · rw [max_eq_left htr] at hle_φ
    exact (hmono (hmaps hmem_z) (hmaps hr) hle_φ).trans (le_max_left _ _)

/-- Counterexample showing that composing a nondecreasing convex function `θ` with a
quasi-$X$-convex function `φ` need not produce an $X$-convex function (here `φ(x) = min |x| 1`
fails $X$-convexity on `ℝ` for every map `g' : ℝ → ℝ`). -/
theorem not_isXConvexFunOn_min_abs_id :
    let M : Set ℝ := univ
    let I : Set ℝ := univ
    let φ : ℝ → ℝ := fun x ↦ min |x| 1
    let θ : ℝ → ℝ := id
    IsQuasiXConvexFunOn M id φ ∧ MapsTo φ M I ∧ IsXConvexSet id I ∧ MonotoneOn θ I ∧
      ConvexOn ℝ I θ ∧ ∀ g' : ℝ → ℝ, ¬ IsXConvexFunOn M g' (θ ∘ φ) := by
  refine ⟨?_, mapsTo_univ _ _, isXConvexSet_id_of_convex convex_univ ⟨0, trivial⟩, monotoneOn_id,
    convexOn_id convex_univ, ?_⟩
  · rw [isQuasiXConvexFunOn_iff]
    refine ⟨isXConvexSet_id_of_convex convex_univ ⟨0, trivial⟩, fun r _ t _ δ hδ ↦ ?_⟩
    simp only [id_eq, smul_eq_mul]
    have hlin_abs : |δ * (r - t) + t| ≤ max |r| |t| := by
      have hconv : |δ * (r - t) + t| ≤ δ * |r| + (1 - δ) * |t| := by
        have hrew : δ * (r - t) + t = δ * r + (1 - δ) * t := by ring
        rw [hrew]
        exact (abs_add_le _ _).trans
          (by rw [abs_mul, abs_mul, abs_of_nonneg hδ.1, abs_of_nonneg (sub_nonneg.mpr hδ.2)])
      have hmax : δ * |r| + (1 - δ) * |t| ≤ max |r| |t| := by
        nlinarith [hδ.1, hδ.2, le_max_left |r| |t|, le_max_right |r| |t|]
      exact hconv.trans hmax
    have hmin_mono : min |δ * (r - t) + t| 1 ≤ min (max |r| |t|) 1 := min_le_min_right 1 hlin_abs
    rcases le_total |r| |t| with hrt | htr
    · rw [max_eq_right hrt] at hmin_mono; exact hmin_mono.trans (le_max_right _ _)
    · rw [max_eq_left htr] at hmin_mono; exact hmin_mono.trans (le_max_left _ _)
  · intro g' hxc
    have h0 := hxc.le (r := 0) trivial (t := 0) trivial (δ := 0) ⟨le_rfl, zero_le_one⟩
    simp only [Function.comp_def, id_eq, zero_smul, zero_add, abs_zero, zero_mul] at h0
    norm_num at h0
    have h13 := hxc.le (r := 2) trivial (t := 0) trivial (δ := 1 / 3) ⟨by norm_num, by norm_num⟩
    simp only [Function.comp_def, id_eq, h0, smul_eq_mul, sub_zero, add_zero] at h13
    norm_num at h13

end ConicalCombinationsAndLevelSets

end

end Papers.arxiv_2208_06589
