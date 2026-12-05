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

public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Preliminaries and $X$-Convexity Definitions

Core definitions from Sections 2 and 3 of Musavvir Ali and Ehtesham Akhter, *"$X$-convexity and
Applications of Quasi-$X$-Convex Functions"* (`arXiv:2208.06589`, dated 2022-08-13), in
`namespace Papers.arxiv_2208_06589` under standard Lean axioms.

## Main declarations

- Section 2, Definition 2.1: `Papers.arxiv_2208_06589.epigraphEReal`, `hypographEReal`,
  `lowerLevelSetEReal`, `upperLevelSetEReal`, `epigraphOn`, `hypographOn`, `lowerLevelSet`,
  `upperLevelSet` and their `EReal` bridges.
- Section 2, Definitions 2.2–2.4: `convex_iff_combo_mem`, `convexOn_iff_combo_le`,
  `IsStrictlyQuasiconvexOn`, `IsSemistrictlyQuasiconvexOn`, `IsStrictlyQuasiconcaveOn`,
  `IsSemistrictlyQuasiconcaveOn`.
- Section 3, Definitions 3.1, 3.3, 3.6 and Example 3.2: `IsXConvexClosedOn`, `IsXConvexSet`,
  `xConvex_id_eq`, `example32Set`, `example32Map`, `IsXConvexFunOn`, `IsStrictlyXConvexFunOn`,
  `IsXConcaveFunOn`, `IsStrictlyXConcaveFunOn`, `IsQuasiXConvexFunOn`,
  `IsStrictlyQuasiXConvexFunOn`, `IsSemistrictlyQuasiXConvexFunOn`, `IsQuasiXConcaveFunOn`,
  `IsStrictlyQuasiXConcaveFunOn`, `IsSemistrictlyQuasiXConcaveFunOn`.
-/

public section

namespace Papers.arxiv_2208_06589

open Set
open scoped Convex

/-! ### Section 2: Epigraphs, hypographs, level sets, and convexity -/

section GraphsAndLevelSets

variable {E : Type*}

/-- The epigraph `{(r, η) ∈ E × ℝ | φ r ≤ η}` of `φ : E → EReal`. -/
def epigraphEReal (φ : E → EReal) : Set (E × ℝ) := {p | φ p.1 ≤ (p.2 : EReal)}
theorem epigraphEReal_def (φ : E → EReal) :
    epigraphEReal φ = {p | φ p.1 ≤ (p.2 : EReal)} := by rfl
@[simp, grind =] theorem mem_epigraphEReal_iff {φ : E → EReal} {p : E × ℝ} :
    p ∈ epigraphEReal φ ↔ φ p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- The hypograph `{(r, η) ∈ E × ℝ | η ≤ φ r}` of `φ : E → EReal`. -/
def hypographEReal (φ : E → EReal) : Set (E × ℝ) := {p | (p.2 : EReal) ≤ φ p.1}
theorem hypographEReal_def (φ : E → EReal) :
    hypographEReal φ = {p | (p.2 : EReal) ≤ φ p.1} := by rfl
@[simp, grind =] theorem mem_hypographEReal_iff {φ : E → EReal} {p : E × ℝ} :
    p ∈ hypographEReal φ ↔ (p.2 : EReal) ≤ φ p.1 := Iff.rfl

/-- The lower level set `{r ∈ E | φ r ≤ η}` of `φ : E → EReal`. -/
def lowerLevelSetEReal (φ : E → EReal) (η : ℝ) : Set E := {r | φ r ≤ (η : EReal)}
theorem lowerLevelSetEReal_def (φ : E → EReal) (η : ℝ) :
    lowerLevelSetEReal φ η = {r | φ r ≤ (η : EReal)} := by rfl
@[simp, grind =] theorem mem_lowerLevelSetEReal_iff {φ : E → EReal} {η : ℝ} {r : E} :
    r ∈ lowerLevelSetEReal φ η ↔ φ r ≤ (η : EReal) := Iff.rfl

/-- The upper level set `{r ∈ E | η ≤ φ r}` of `φ : E → EReal`. -/
def upperLevelSetEReal (φ : E → EReal) (η : ℝ) : Set E := {r | (η : EReal) ≤ φ r}
theorem upperLevelSetEReal_def (φ : E → EReal) (η : ℝ) :
    upperLevelSetEReal φ η = {r | (η : EReal) ≤ φ r} := by rfl
@[simp, grind =] theorem mem_upperLevelSetEReal_iff {φ : E → EReal} {η : ℝ} {r : E} :
    r ∈ upperLevelSetEReal φ η ↔ (η : EReal) ≤ φ r := Iff.rfl

/-- The epigraph `{(r, η) ∈ E × ℝ | r ∈ M ∧ φ r ≤ η}` of `φ : E → ℝ` restricted to `M`. -/
def epigraphOn (M : Set E) (φ : E → ℝ) : Set (E × ℝ) := {p | p.1 ∈ M ∧ φ p.1 ≤ p.2}
theorem epigraphOn_def (M : Set E) (φ : E → ℝ) :
    epigraphOn M φ = {p | p.1 ∈ M ∧ φ p.1 ≤ p.2} := by rfl
@[simp, grind =] theorem mem_epigraphOn_iff {M : Set E} {φ : E → ℝ} {p : E × ℝ} :
    p ∈ epigraphOn M φ ↔ p.1 ∈ M ∧ φ p.1 ≤ p.2 := Iff.rfl

/-- The hypograph `{(r, η) ∈ E × ℝ | r ∈ M ∧ η ≤ φ r}` of `φ : E → ℝ` restricted to `M`. -/
def hypographOn (M : Set E) (φ : E → ℝ) : Set (E × ℝ) := {p | p.1 ∈ M ∧ p.2 ≤ φ p.1}
theorem hypographOn_def (M : Set E) (φ : E → ℝ) :
    hypographOn M φ = {p | p.1 ∈ M ∧ p.2 ≤ φ p.1} := by rfl
@[simp, grind =] theorem mem_hypographOn_iff {M : Set E} {φ : E → ℝ} {p : E × ℝ} :
    p ∈ hypographOn M φ ↔ p.1 ∈ M ∧ p.2 ≤ φ p.1 := Iff.rfl

/-- The lower level set `{r ∈ M | φ r ≤ η}` of `φ : E → ℝ` on `M`. -/
def lowerLevelSet (M : Set E) (φ : E → ℝ) (η : ℝ) : Set E := {r ∈ M | φ r ≤ η}
theorem lowerLevelSet_def (M : Set E) (φ : E → ℝ) (η : ℝ) :
    lowerLevelSet M φ η = {r ∈ M | φ r ≤ η} := by rfl
@[simp, grind =] theorem mem_lowerLevelSet_iff {M : Set E} {φ : E → ℝ} {η : ℝ} {r : E} :
    r ∈ lowerLevelSet M φ η ↔ r ∈ M ∧ φ r ≤ η := Iff.rfl

/-- The upper level set `{r ∈ M | η ≤ φ r}` of `φ : E → ℝ` on `M`. -/
def upperLevelSet (M : Set E) (φ : E → ℝ) (η : ℝ) : Set E := {r ∈ M | η ≤ φ r}
theorem upperLevelSet_def (M : Set E) (φ : E → ℝ) (η : ℝ) :
    upperLevelSet M φ η = {r ∈ M | η ≤ φ r} := by rfl
@[simp, grind =] theorem mem_upperLevelSet_iff {M : Set E} {φ : E → ℝ} {η : ℝ} {r : E} :
    r ∈ upperLevelSet M φ η ↔ r ∈ M ∧ η ≤ φ r := Iff.rfl

/-- `epigraphEReal` of a real function coerced into `EReal` coincides with `epigraphOn univ`. -/
theorem epigraphEReal_coe_eq_epigraphOn (φ : E → ℝ) :
    epigraphEReal (fun x ↦ (φ x : EReal)) = epigraphOn univ φ := by ext p; simp

/-- `hypographEReal` of a real function coerced into `EReal` coincides with `hypographOn univ`. -/
theorem hypographEReal_coe_eq_hypographOn (φ : E → ℝ) :
    hypographEReal (fun x ↦ (φ x : EReal)) = hypographOn univ φ := by ext p; simp

/-- `lowerLevelSetEReal` of a coerced real function agrees with `lowerLevelSet univ`. -/
theorem lowerLevelSetEReal_coe_eq_lowerLevelSet (φ : E → ℝ) (η : ℝ) :
    lowerLevelSetEReal (fun x ↦ (φ x : EReal)) η = lowerLevelSet univ φ η := by ext x; simp

/-- `upperLevelSetEReal` of a coerced real function agrees with `upperLevelSet univ`. -/
theorem upperLevelSetEReal_coe_eq_upperLevelSet (φ : E → ℝ) (η : ℝ) :
    upperLevelSetEReal (fun x ↦ (φ x : EReal)) η = upperLevelSet univ φ η := by ext x; simp

end GraphsAndLevelSets

section ConvexAndQuasiconvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Parameterization of `Convex ℝ M` via `δ • r + (1 - δ) • t ∈ M` for `δ ∈ [0, 1]`. -/
theorem convex_iff_combo_mem {M : Set E} :
    Convex ℝ M ↔ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, δ • r + (1 - δ) • t ∈ M := by
  rw [convex_iff_add_mem]
  refine ⟨fun h r hr t ht δ hδ ↦ h hr ht hδ.1 (sub_nonneg.mpr hδ.2) (add_sub_cancel δ 1),
    fun h r hr t ht a b ha hb hab ↦ ?_⟩
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  exact h r hr t ht a ⟨ha, ha1⟩

/-- Parameterization of `ConvexOn ℝ M φ` via `δ ∈ [0, 1]`. -/
theorem convexOn_iff_combo_le {M : Set E} {φ : E → ℝ} :
    ConvexOn ℝ M φ ↔ Convex ℝ M ∧
      ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) ≤ δ * φ r + (1 - δ) * φ t := by
  constructor
  · rintro ⟨hM, hφ⟩
    refine ⟨hM, fun r hr t ht δ hδ ↦ ?_⟩
    simpa only [smul_eq_mul] using hφ hr ht hδ.1 (sub_nonneg.mpr hδ.2) (add_sub_cancel δ 1)
  · rintro ⟨hM, hφ⟩
    refine ⟨hM, fun r hr t ht a b ha hb hab ↦ ?_⟩
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    simpa only [smul_eq_mul] using hφ r hr t ht a ⟨ha, ha1⟩

/-- `φ` is strictly quasi-convex on `M` if `M` is convex and `φ (δ • r + (1 - δ) • t) <
max (φ r) (φ t)` for all distinct `r, t ∈ M` and `δ ∈ (0, 1)`. -/
def IsStrictlyQuasiconvexOn (M : Set E) (φ : E → ℝ) : Prop :=
  Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
    φ (δ • r + (1 - δ) • t) < max (φ r) (φ t)
theorem isStrictlyQuasiconvexOn_def (M : Set E) (φ : E → ℝ) :
    IsStrictlyQuasiconvexOn M φ =
      (Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) < max (φ r) (φ t)) := by rfl
@[simp, grind =] theorem isStrictlyQuasiconvexOn_iff {M : Set E} {φ : E → ℝ} :
    IsStrictlyQuasiconvexOn M φ ↔
      Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) < max (φ r) (φ t) := Iff.rfl

/-- `φ` is semi-strictly quasi-convex on `M` if `M` is convex and `φ (δ • r + (1 - δ) • t) <
max (φ r) (φ t)` whenever `r, t ∈ M`, `φ r ≠ φ t`, and `δ ∈ (0, 1)`. -/
def IsSemistrictlyQuasiconvexOn (M : Set E) (φ : E → ℝ) : Prop :=
  Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
    φ (δ • r + (1 - δ) • t) < max (φ r) (φ t)
theorem isSemistrictlyQuasiconvexOn_def (M : Set E) (φ : E → ℝ) :
    IsSemistrictlyQuasiconvexOn M φ =
      (Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) < max (φ r) (φ t)) := by rfl
@[simp, grind =] theorem isSemistrictlyQuasiconvexOn_iff {M : Set E} {φ : E → ℝ} :
    IsSemistrictlyQuasiconvexOn M φ ↔
      Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) < max (φ r) (φ t) := Iff.rfl

/-- `φ` is strictly quasi-concave on `M` if `-φ` is strictly quasi-convex on `M`. -/
def IsStrictlyQuasiconcaveOn (M : Set E) (φ : E → ℝ) : Prop :=
  IsStrictlyQuasiconvexOn M (-φ)
theorem isStrictlyQuasiconcaveOn_def (M : Set E) (φ : E → ℝ) :
    IsStrictlyQuasiconcaveOn M φ = IsStrictlyQuasiconvexOn M (-φ) := by rfl
@[simp, grind =] theorem isStrictlyQuasiconcaveOn_iff {M : Set E} {φ : E → ℝ} :
    IsStrictlyQuasiconcaveOn M φ ↔
      Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        min (φ r) (φ t) < φ (δ • r + (1 - δ) • t) := by
  simp only [IsStrictlyQuasiconcaveOn, isStrictlyQuasiconvexOn_iff, Pi.neg_apply,
    lt_max_iff, neg_lt_neg_iff, min_lt_iff]

/-- `φ` is semi-strictly quasi-concave on `M` if `-φ` is semi-strictly quasi-convex on `M`. -/
def IsSemistrictlyQuasiconcaveOn (M : Set E) (φ : E → ℝ) : Prop :=
  IsSemistrictlyQuasiconvexOn M (-φ)
theorem isSemistrictlyQuasiconcaveOn_def (M : Set E) (φ : E → ℝ) :
    IsSemistrictlyQuasiconcaveOn M φ = IsSemistrictlyQuasiconvexOn M (-φ) := by rfl
@[simp, grind =] theorem isSemistrictlyQuasiconcaveOn_iff {M : Set E} {φ : E → ℝ} :
    IsSemistrictlyQuasiconcaveOn M φ ↔
      Convex ℝ M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        min (φ r) (φ t) < φ (δ • r + (1 - δ) • t) := by
  simp only [IsSemistrictlyQuasiconcaveOn, isSemistrictlyQuasiconvexOn_iff, Pi.neg_apply,
    ne_eq, neg_inj, lt_max_iff, neg_lt_neg_iff, min_lt_iff]

end ConvexAndQuasiconvex

/-! ### Section 3: $X$-convex sets and functions -/

section XConvexSets

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closure of `M : Set E` under `δ • (r - t) + g t ∈ M` for `r, t ∈ M` and `δ ∈ [0, 1]`. -/
def IsXConvexClosedOn (g : E → E) (M : Set E) : Prop :=
  ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, δ • (r - t) + g t ∈ M
theorem isXConvexClosedOn_def (g : E → E) (M : Set E) :
    IsXConvexClosedOn g M =
      (∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, δ • (r - t) + g t ∈ M) := by rfl
@[simp, grind =] theorem isXConvexClosedOn_iff {g : E → E} {M : Set E} :
    IsXConvexClosedOn g M ↔
      ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, δ • (r - t) + g t ∈ M := Iff.rfl

/-- `M : Set E` is $X$-convex with respect to `g : E → E` if `M` is nonempty and closed under
`δ • (r - t) + g t` for all `r, t ∈ M` and `δ ∈ [0, 1]`. -/
def IsXConvexSet (g : E → E) (M : Set E) : Prop :=
  M.Nonempty ∧ IsXConvexClosedOn g M
theorem isXConvexSet_def (g : E → E) (M : Set E) :
    IsXConvexSet g M = (M.Nonempty ∧ IsXConvexClosedOn g M) := by rfl
@[simp, grind =] theorem isXConvexSet_iff {g : E → E} {M : Set E} :
    IsXConvexSet g M ↔ M.Nonempty ∧ IsXConvexClosedOn g M := Iff.rfl

/-- Nonemptiness projection for `IsXConvexSet`. -/
theorem IsXConvexSet.nonempty {g : E → E} {M : Set E} (hM : IsXConvexSet g M) : M.Nonempty := hM.1

/-- Membership of `δ • (r - t) + g t` for `r, t ∈ M` and `δ ∈ [0, 1]`. -/
theorem IsXConvexSet.mem_xConvex {g : E → E} {M : Set E} (hM : IsXConvexSet g M)
    {r t : E} (hr : r ∈ M) (ht : t ∈ M) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    δ • (r - t) + g t ∈ M := hM.2 r hr t ht δ hδ

/-- For `g = id`, `δ • (r - t) + t = δ • r + (1 - δ) • t`. -/
theorem xConvex_id_eq {r t : E} (δ : ℝ) : δ • (r - t) + t = δ • r + (1 - δ) • t := by
  rw [smul_sub, sub_smul, one_smul]; abel

/-- Every nonempty convex set is $X$-convex with respect to `id`. -/
theorem isXConvexSet_id_of_convex {M : Set E} (hM : Convex ℝ M) (hne : M.Nonempty) :
    IsXConvexSet id M := by
  refine ⟨hne, fun r hr t ht δ hδ ↦ ?_⟩
  rw [id_eq, xConvex_id_eq]
  exact (convex_iff_combo_mem.mp hM) r hr t ht δ hδ

/-- On any nonempty set `M`, `IsXConvexSet id M` coincides with convexity of `M`. -/
theorem isXConvexSet_id_iff {M : Set E} (hne : M.Nonempty) :
    IsXConvexSet id M ↔ Convex ℝ M := by
  refine ⟨fun h ↦ convex_iff_combo_mem.mpr fun r hr t ht δ hδ ↦ ?_,
    fun h ↦ isXConvexSet_id_of_convex h hne⟩
  rw [← xConvex_id_eq]
  exact h.mem_xConvex hr ht hδ

end XConvexSets

section Example32

/-- The disconnected set `[1, 2] ∪ [3, ∞) ⊆ ℝ`. -/
def example32Set : Set ℝ := Icc 1 2 ∪ Ici 3
theorem example32Set_def : example32Set = Icc 1 2 ∪ Ici 3 := by rfl
@[simp, grind =] theorem mem_example32Set_iff {r : ℝ} :
    r ∈ example32Set ↔ 1 ≤ r ∧ r ≤ 2 ∨ 3 ≤ r := by simp [example32Set]

/-- The translation map `t ↦ t + 3`. -/
def example32Map : ℝ → ℝ := fun t ↦ t + 3
theorem example32Map_def : example32Map = fun t ↦ t + 3 := by rfl
@[simp, grind =] theorem example32Map_apply (t : ℝ) : example32Map t = t + 3 := by rfl

/-- `[1, 2] ∪ [3, ∞)` is $X$-convex with respect to `t ↦ t + 3`. -/
theorem isXConvexSet_example32Set : IsXConvexSet example32Map example32Set := by
  refine ⟨⟨1, mem_example32Set_iff.mpr (Or.inl ⟨le_rfl, by norm_num⟩)⟩, fun r hr t ht δ hδ ↦ ?_⟩
  rw [mem_example32Set_iff] at hr ht ⊢
  have hr1 : 1 ≤ r := by rcases hr with ⟨h1, _⟩ | h3 <;> linarith
  have ht1 : 1 ≤ t := by rcases ht with ⟨h1, _⟩ | h3 <;> linarith
  have hlin : 1 ≤ δ * r + (1 - δ) * t := by nlinarith [hδ.1, hδ.2]
  right
  simp only [example32Map_apply, smul_eq_mul]
  linarith

end Example32

section XConvexFunctions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `φ : E → ℝ` is $X$-convex on `M` with respect to `g` if `M` is $X$-convex w.r.t. `g` and
`φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t` for all `r, t ∈ M` and `δ ∈ [0, 1]`. -/
def IsXConvexFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
    φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t
theorem isXConvexFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsXConvexFunOn M g φ =
      (IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t) := by rfl
@[simp, grind =] theorem isXConvexFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t := Iff.rfl

/-- Domain $X$-convexity projection for `IsXConvexFunOn`. -/
theorem IsXConvexFunOn.isXConvexSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) : IsXConvexSet g M := hφ.1

/-- Pointwise inequality projection for `IsXConvexFunOn`. -/
theorem IsXConvexFunOn.le {M : Set E} {g : E → E} {φ : E → ℝ} (hφ : IsXConvexFunOn M g φ)
    {r t : E} (hr : r ∈ M) (ht : t ∈ M) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t := hφ.2 r hr t ht δ hδ

/-- `φ : E → ℝ` is strictly $X$-convex on `M` with respect to `g` if `M` is $X$-convex w.r.t. `g`
and `φ (δ • (r - t) + g t) < δ * φ r + (1 - δ) * φ t` for distinct `r, t ∈ M` and `δ ∈ (0, 1)`.
-/
def IsStrictlyXConvexFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
    φ (δ • (r - t) + g t) < δ * φ r + (1 - δ) * φ t
theorem isStrictlyXConvexFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsStrictlyXConvexFunOn M g φ =
      (IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < δ * φ r + (1 - δ) * φ t) := by rfl
@[simp, grind =] theorem isStrictlyXConvexFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsStrictlyXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < δ * φ r + (1 - δ) * φ t := Iff.rfl

/-- Domain $X$-convexity projection for `IsStrictlyXConvexFunOn`. -/
theorem IsStrictlyXConvexFunOn.isXConvexSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyXConvexFunOn M g φ) : IsXConvexSet g M := hφ.1

/-- Strict pointwise inequality projection for `IsStrictlyXConvexFunOn`. -/
theorem IsStrictlyXConvexFunOn.lt {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyXConvexFunOn M g φ) {r t : E} (hr : r ∈ M) (ht : t ∈ M) (hne : r ≠ t)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    φ (δ • (r - t) + g t) < δ * φ r + (1 - δ) * φ t := hφ.2 r hr t ht hne δ hδ

/-- `φ` is $X$-concave on `M` with respect to `g` if `-φ` is $X$-convex on `M` w.r.t. `g`. -/
def IsXConcaveFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexFunOn M g (-φ)
theorem isXConcaveFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsXConcaveFunOn M g φ = IsXConvexFunOn M g (-φ) := by rfl
@[simp, grind =] theorem isXConcaveFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsXConcaveFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        δ * φ r + (1 - δ) * φ t ≤ φ (δ • (r - t) + g t) := by
  simp only [IsXConcaveFunOn, isXConvexFunOn_iff, Pi.neg_apply, mul_neg, ← neg_add, neg_le_neg_iff]

/-- `φ` is strictly $X$-concave on `M` with respect to `g` if `-φ` is strictly $X$-convex. -/
def IsStrictlyXConcaveFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsStrictlyXConvexFunOn M g (-φ)
theorem isStrictlyXConcaveFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsStrictlyXConcaveFunOn M g φ = IsStrictlyXConvexFunOn M g (-φ) := by rfl
@[simp, grind =] theorem isStrictlyXConcaveFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsStrictlyXConcaveFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        δ * φ r + (1 - δ) * φ t < φ (δ • (r - t) + g t) := by
  simp only [IsStrictlyXConcaveFunOn, isStrictlyXConvexFunOn_iff, Pi.neg_apply, mul_neg,
    ← neg_add, neg_lt_neg_iff]

/-- Every convex function on a nonempty set is $X$-convex with respect to `id`. -/
theorem isXConvexFunOn_id_of_convexOn {M : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ M φ)
    (hne : M.Nonempty) : IsXConvexFunOn M id φ := by
  obtain ⟨hM, hconv⟩ := convexOn_iff_combo_le.mp hφ
  refine ⟨isXConvexSet_id_of_convex hM hne, fun r hr t ht δ hδ ↦ ?_⟩
  rw [id_eq, xConvex_id_eq]
  exact hconv r hr t ht δ hδ

/-- On a nonempty set `M`, $X$-convexity w.r.t. `id` coincides with `ConvexOn ℝ M φ`. -/
theorem isXConvexFunOn_id_iff {M : Set E} {φ : E → ℝ} (hne : M.Nonempty) :
    IsXConvexFunOn M id φ ↔ ConvexOn ℝ M φ := by
  refine ⟨fun h ↦ convexOn_iff_combo_le.mpr ⟨(isXConvexSet_id_iff hne).mp h.1, ?_⟩,
    fun h ↦ isXConvexFunOn_id_of_convexOn h hne⟩
  intro r hr t ht δ hδ
  rw [← xConvex_id_eq]
  exact h.le hr ht hδ

/-- Every strictly convex function on a nonempty set is strictly $X$-convex w.r.t. `id`. -/
theorem isStrictlyXConvexFunOn_id_of_strictConvexOn {M : Set E} {φ : E → ℝ}
    (hφ : StrictConvexOn ℝ M φ) (hne : M.Nonempty) : IsStrictlyXConvexFunOn M id φ := by
  obtain ⟨hM, hstrict⟩ := hφ
  refine ⟨isXConvexSet_id_of_convex hM hne, fun r hr t ht hne' δ hδ ↦ ?_⟩
  rw [id_eq, xConvex_id_eq]
  simpa only [smul_eq_mul] using hstrict hr ht hne' hδ.1 (sub_pos.mpr hδ.2) (add_sub_cancel δ 1)

end XConvexFunctions

section QuasiXConvexFunctions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `φ : E → ℝ` is quasi-$X$-convex on `M` with respect to `g` if `M` is $X$-convex w.r.t. `g`
and `φ (δ • (r - t) + g t) ≤ max (φ r) (φ t)` for all `r, t ∈ M` and `δ ∈ [0, 1]`. -/
def IsQuasiXConvexFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
    φ (δ • (r - t) + g t) ≤ max (φ r) (φ t)
theorem isQuasiXConvexFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsQuasiXConvexFunOn M g φ =
      (IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        φ (δ • (r - t) + g t) ≤ max (φ r) (φ t)) := by rfl
@[simp, grind =] theorem isQuasiXConvexFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsQuasiXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        φ (δ • (r - t) + g t) ≤ max (φ r) (φ t) := Iff.rfl

/-- Domain $X$-convexity projection for `IsQuasiXConvexFunOn`. -/
theorem IsQuasiXConvexFunOn.isXConvexSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsQuasiXConvexFunOn M g φ) : IsXConvexSet g M := hφ.1

/-- Pointwise max inequality projection for `IsQuasiXConvexFunOn`. -/
theorem IsQuasiXConvexFunOn.le {M : Set E} {g : E → E} {φ : E → ℝ} (hφ : IsQuasiXConvexFunOn M g φ)
    {r t : E} (hr : r ∈ M) (ht : t ∈ M) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    φ (δ • (r - t) + g t) ≤ max (φ r) (φ t) := hφ.2 r hr t ht δ hδ

/-- `φ : E → ℝ` is strictly quasi-$X$-convex on `M` with respect to `g` if `M` is $X$-convex
w.r.t. `g` and `φ (δ • (r - t) + g t) < max (φ r) (φ t)` for distinct `r, t ∈ M` and `δ ∈ (0, 1)`.
-/
def IsStrictlyQuasiXConvexFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
    φ (δ • (r - t) + g t) < max (φ r) (φ t)
theorem isStrictlyQuasiXConvexFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsStrictlyQuasiXConvexFunOn M g φ =
      (IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < max (φ r) (φ t)) := by rfl
@[simp, grind =] theorem isStrictlyQuasiXConvexFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsStrictlyQuasiXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < max (φ r) (φ t) := Iff.rfl

/-- Domain $X$-convexity projection for `IsStrictlyQuasiXConvexFunOn`. -/
theorem IsStrictlyQuasiXConvexFunOn.isXConvexSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyQuasiXConvexFunOn M g φ) : IsXConvexSet g M := hφ.1

/-- Strict pointwise max inequality projection for `IsStrictlyQuasiXConvexFunOn`. -/
theorem IsStrictlyQuasiXConvexFunOn.lt {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyQuasiXConvexFunOn M g φ) {r t : E} (hr : r ∈ M) (ht : t ∈ M) (hne : r ≠ t)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    φ (δ • (r - t) + g t) < max (φ r) (φ t) := hφ.2 r hr t ht hne δ hδ

/-- `φ : E → ℝ` is semi-strictly quasi-$X$-convex on `M` with respect to `g` if `M` is $X$-convex
w.r.t. `g` and `φ (δ • (r - t) + g t) < max (φ r) (φ t)` whenever `r, t ∈ M`, `φ r ≠ φ t`, and
`δ ∈ (0, 1)`. -/
def IsSemistrictlyQuasiXConvexFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
    φ (δ • (r - t) + g t) < max (φ r) (φ t)
theorem isSemistrictlyQuasiXConvexFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsSemistrictlyQuasiXConvexFunOn M g φ =
      (IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < max (φ r) (φ t)) := by rfl
@[simp, grind =] theorem isSemistrictlyQuasiXConvexFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsSemistrictlyQuasiXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < max (φ r) (φ t) := Iff.rfl

/-- Domain $X$-convexity projection for `IsSemistrictlyQuasiXConvexFunOn`. -/
theorem IsSemistrictlyQuasiXConvexFunOn.isXConvexSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsSemistrictlyQuasiXConvexFunOn M g φ) : IsXConvexSet g M := hφ.1

/-- Strict pointwise max inequality projection for `IsSemistrictlyQuasiXConvexFunOn`. -/
theorem IsSemistrictlyQuasiXConvexFunOn.lt {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsSemistrictlyQuasiXConvexFunOn M g φ) {r t : E} (hr : r ∈ M) (ht : t ∈ M)
    (hne : φ r ≠ φ t) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    φ (δ • (r - t) + g t) < max (φ r) (φ t) := hφ.2 r hr t ht hne δ hδ

/-- `φ` is quasi-$X$-concave on `M` w.r.t. `g` if `-φ` is quasi-$X$-convex on `M` w.r.t. `g`. -/
def IsQuasiXConcaveFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsQuasiXConvexFunOn M g (-φ)
theorem isQuasiXConcaveFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsQuasiXConcaveFunOn M g φ = IsQuasiXConvexFunOn M g (-φ) := by rfl
@[simp, grind =] theorem isQuasiXConcaveFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsQuasiXConcaveFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        min (φ r) (φ t) ≤ φ (δ • (r - t) + g t) := by
  simp only [IsQuasiXConcaveFunOn, isQuasiXConvexFunOn_iff, Pi.neg_apply, le_max_iff,
    neg_le_neg_iff, min_le_iff]

/-- `φ` is strictly quasi-$X$-concave on `M` w.r.t. `g` if `-φ` is strictly quasi-$X$-convex. -/
def IsStrictlyQuasiXConcaveFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsStrictlyQuasiXConvexFunOn M g (-φ)
theorem isStrictlyQuasiXConcaveFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsStrictlyQuasiXConcaveFunOn M g φ = IsStrictlyQuasiXConvexFunOn M g (-φ) := by rfl
@[simp, grind =] theorem isStrictlyQuasiXConcaveFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsStrictlyQuasiXConcaveFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        min (φ r) (φ t) < φ (δ • (r - t) + g t) := by
  simp only [IsStrictlyQuasiXConcaveFunOn, isStrictlyQuasiXConvexFunOn_iff, Pi.neg_apply,
    lt_max_iff, neg_lt_neg_iff, min_lt_iff]

/-- `φ` is semi-strictly quasi-$X$-concave on `M` w.r.t. `g` if `-φ` is semi-strictly
quasi-$X$-convex. -/
def IsSemistrictlyQuasiXConcaveFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsSemistrictlyQuasiXConvexFunOn M g (-φ)
theorem isSemistrictlyQuasiXConcaveFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsSemistrictlyQuasiXConcaveFunOn M g φ = IsSemistrictlyQuasiXConvexFunOn M g (-φ) := by rfl
@[simp, grind =] theorem isSemistrictlyQuasiXConcaveFunOn_iff {M : Set E} {g : E → E}
    {φ : E → ℝ} :
    IsSemistrictlyQuasiXConcaveFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, φ r ≠ φ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        min (φ r) (φ t) < φ (δ • (r - t) + g t) := by
  simp only [IsSemistrictlyQuasiXConcaveFunOn, isSemistrictlyQuasiXConvexFunOn_iff, Pi.neg_apply,
    ne_eq, neg_inj, lt_max_iff, neg_lt_neg_iff, min_lt_iff]

end QuasiXConvexFunctions

end Papers.arxiv_2208_06589
