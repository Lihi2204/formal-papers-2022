module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Vishnubhotla, "Minimal Dynamical
   System for $\mathbb{R}^n$", arXiv:2211.16413 (v1), https://arxiv.org/abs/2211.16413. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16413.CubeAction
public import PaperLib.Dynamics.Minimal.RegularUltrafilter

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Universal Ambit for $\mathbb{R}^n$

This module recalls the theory of strong inclusion and regular ultrafilters on topological additive
groups from `PaperLib.Dynamics.Minimal.RegularUltrafilter` and proves Theorem 2 of Vishnubhotla
(`arXiv:2211.16413v1`), establishing that
$(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$ is isomorphic to
the universal $\mathbb{R}^n$-ambit (both in the canonical `AddAction.UniversalAmbit` model and
directly in the regular-ultrafilter model `AddAction.RegularUltrafilter`).

## Main declarations

- `Papers.«arxiv-2211.16413».StrongInclusion`: recall of `AddAction.StrongInclusion` ($F \Subset U$
  in a topological additive group $G$).
- `Papers.«arxiv-2211.16413».RegularUltrafilter`: recall of `AddAction.RegularUltrafilter G` with
  `RegularUltrafilter.principal`, `RegularUltrafilter.leftTranslate`, `RegularUltrafilter.evalRuc`,
  `RegularUltrafilter.band_mem_of_evalRuc`, and `RegularUltrafilter.toUniversalAmbit`.
- `Papers.«arxiv-2211.16413».rnToAmbitQuotient`: the canonical embedding
  $\iota_n : \mathbb{R}^n \to (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$.
- `Papers.«arxiv-2211.16413».universalAmbitToQuotient`,
  `Papers.«arxiv-2211.16413».surjective_universalAmbitToQuotient`,
  `Papers.«arxiv-2211.16413».universalAmbitToQuotient_unit`: the canonical surjective ambit
  morphism $\phi : \mathcal{S}(\mathbb{R}^n) \to (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$.
- `Papers.«arxiv-2211.16413».disjoint_closure_rnToAmbitQuotient_of_uniform_separated`: disjointness
  of closures in $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ of uniformly separated subsets of
  $\mathbb{R}^n$ (interior and boundary cases).
- `Papers.«arxiv-2211.16413».injective_universalAmbitToQuotient`,
  `Papers.«arxiv-2211.16413».universalAmbitRnEquiv`,
  `Papers.«arxiv-2211.16413».ambitQuotient_isUniversalAmbit`: **Theorem 2**, proving that
  $(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$ is
  isomorphic to the universal $\mathbb{R}^n$-ambit.
- `Papers.«arxiv-2211.16413».regularUltrafilterToQuotient`,
  `Papers.«arxiv-2211.16413».surjective_regularUltrafilterToQuotient`,
  `Papers.«arxiv-2211.16413».regularUltrafilterToQuotient_principal`,
  `Papers.«arxiv-2211.16413».regularUltrafilterRnEquiv`,
  `Papers.«arxiv-2211.16413».regularUltrafilter_isUniversalAmbit`: direct regular-ultrafilter
  realization of Theorem 2 matching $(\mathbb{R}^n, S(\mathbb{R}^n), \pi; \mathcal{F}_0)$.

## Source correspondence

- `main.tex` (`arXiv:2211.16413v1`, Sections 2–3):
  - Lines 63–70: `StrongInclusion`, `RegularUltrafilter`, `RegularUltrafilter.principal`,
    `RegularUltrafilter.leftTranslate`, `RegularUltrafilter.toUniversalAmbit`,
    `regularUltrafilter_isUniversalAmbit`.
  - Lines 158–160 (Theorem 2): `universalAmbitRnEquiv`, `ambitQuotient_isUniversalAmbit`,
    `regularUltrafilterRnEquiv`.
  - Lines 161–165: `rnToAmbitQuotient`, `universalAmbitToQuotient`,
    `surjective_universalAmbitToQuotient`, `universalAmbitToQuotient_unit`,
    `regularUltrafilterToQuotient`, `surjective_regularUltrafilterToQuotient`,
    `regularUltrafilterToQuotient_principal`.
  - Lines 166–201: `exists_eps_of_strongInclusion_disjoint`,
    `disjoint_closure_rnToAmbitQuotient_of_uniform_separated`.
  - Line 202: `injective_universalAmbitToQuotient`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16413

open Filter Function Set Topology
open scoped Pointwise

/-! ### 1. Strong inclusion and regular ultrafilters -/

section RegularUltrafilter

/-- Strong inclusion $F \Subset U$ in a topological additive group $G$: $F$ is closed, $U$ is
open, and there exists an open neighborhood $V$ of $0$ satisfying $V + F \subseteq U$. -/
abbrev StrongInclusion {G : Type*} [AddGroup G] [TopologicalSpace G] (F U : Set G) : Prop :=
  AddAction.StrongInclusion F U

/-- Definitional unfolding of `StrongInclusion`. -/
theorem strongInclusion_def {G : Type*} [AddGroup G] [TopologicalSpace G] (F U : Set G) :
    StrongInclusion F U =
      (IsClosed F ∧ IsOpen U ∧ ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ V + F ⊆ U) :=
  AddAction.strongInclusion_def F U

/-- Equivalence characterization of `StrongInclusion`. -/
theorem strongInclusion_iff {G : Type*} [AddGroup G] [TopologicalSpace G] (F U : Set G) :
    StrongInclusion F U ↔
      IsClosed F ∧ IsOpen U ∧ ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ V + F ⊆ U :=
  AddAction.strongInclusion_iff

/-- If $F \Subset U$, then $F$ is closed. -/
theorem StrongInclusion.isClosed {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G}
    (h : StrongInclusion F U) : IsClosed F :=
  AddAction.StrongInclusion.isClosed h

/-- If $F \Subset U$, then $U$ is open. -/
theorem StrongInclusion.isOpen {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G}
    (h : StrongInclusion F U) : IsOpen U :=
  AddAction.StrongInclusion.isOpen h

/-- Strong inclusion implies ordinary set inclusion $F \subseteq U$. -/
theorem StrongInclusion.subset {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G}
    (h : StrongInclusion F U) : F ⊆ U :=
  AddAction.StrongInclusion.subset h

/-- Strong inclusion is monotone under shrinking closed sets on the left and enlarging open sets
on the right. -/
theorem StrongInclusion.mono {G : Type*} [AddGroup G] [TopologicalSpace G] {F F' U U' : Set G}
    (h : StrongInclusion F U) (hF' : IsClosed F') (hsubF : F' ⊆ F)
    (hU' : IsOpen U') (hsubU : U ⊆ U') : StrongInclusion F' U' :=
  AddAction.StrongInclusion.mono h hF' hU' hsubF hsubU

/-- The empty set is strongly included in every open set. -/
theorem StrongInclusion.empty_left {G : Type*} [AddGroup G] [TopologicalSpace G] {U : Set G}
    (hU : IsOpen U) : StrongInclusion (∅ : Set G) U :=
  AddAction.StrongInclusion.empty_left hU

/-- Every closed set is strongly included in `Set.univ`. -/
theorem StrongInclusion.univ_right {G : Type*} [AddGroup G] [TopologicalSpace G] {F : Set G}
    (hF : IsClosed F) : StrongInclusion F Set.univ :=
  AddAction.StrongInclusion.univ_right hF

/-- Left translation preserves strong inclusion: if $F \Subset U$, then
$(g + F) \Subset (g + U)$. -/
theorem StrongInclusion.leftTranslate {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {F U : Set G} (h : StrongInclusion F U) (g : G) :
    StrongInclusion ((g + ·) '' F) ((g + ·) '' U) :=
  AddAction.StrongInclusion.leftTranslate h g

/-- A regular ultrafilter $\mathcal{F}$ on a topological additive group $G$. -/
abbrev RegularUltrafilter (G : Type*) [AddGroup G] [TopologicalSpace G] :=
  AddAction.RegularUltrafilter G

namespace RegularUltrafilter

/-- `Set.univ` belongs to every regular ultrafilter. -/
theorem univ_mem {G : Type*} [AddGroup G] [TopologicalSpace G] (F : RegularUltrafilter G) :
    Set.univ ∈ F.sets :=
  AddAction.RegularUltrafilter.univ_mem F

/-- Any two sets in a regular ultrafilter have nonempty intersection. -/
theorem nonempty_inter {G : Type*} [AddGroup G] [TopologicalSpace G] (F : RegularUltrafilter G)
    {U₁ U₂ : Set G} (h₁ : U₁ ∈ F.sets) (h₂ : U₂ ∈ F.sets) : (U₁ ∩ U₂).Nonempty :=
  AddAction.RegularUltrafilter.nonempty_inter h₁ h₂

/-- Any finite collection of sets in a regular ultrafilter contains a common member of the regular
ultrafilter. -/
theorem exists_mem_subset_biInter {G ι : Type*} [AddGroup G] [TopologicalSpace G]
    (F : RegularUltrafilter G) (s : Finset ι) {f : ι → Set G} (hf : ∀ i ∈ s, f i ∈ F.sets) :
    ∃ U ∈ F.sets, U ⊆ ⋂ i ∈ s, f i :=
  AddAction.RegularUltrafilter.exists_mem_subset_biInter s.finite_toSet hf

/-- Any two distinct regular ultrafilters contain disjoint open members. -/
theorem exists_disjoint_of_ne {G : Type*} [AddGroup G] [TopologicalSpace G]
    {F₁ F₂ : RegularUltrafilter G} (hne : F₁ ≠ F₂) :
    ∃ U₁ ∈ F₁.sets, ∃ U₂ ∈ F₂.sets, Disjoint U₁ U₂ :=
  AddAction.RegularUltrafilter.exists_disjoint_of_ne hne

/-- Distinct regular ultrafilters admit open sets $V_1 \in \mathcal{F}_1$,
$V_2 \in \mathcal{F}_2$ and disjoint open sets $U_1 \in \mathcal{F}_1$, $U_2 \in \mathcal{F}_2$
with $\mathrm{cl}\, V_1 \Subset U_1$ and $\mathrm{cl}\, V_2 \Subset U_2$. -/
theorem exists_closure_strongInclusion_disjoint_of_ne {G : Type*} [AddGroup G]
    [TopologicalSpace G] {F₁ F₂ : RegularUltrafilter G} (hne : F₁ ≠ F₂) :
    ∃ V₁ ∈ F₁.sets, ∃ U₁ ∈ F₁.sets, ∃ V₂ ∈ F₂.sets, ∃ U₂ ∈ F₂.sets,
      StrongInclusion (closure V₁) U₁ ∧ StrongInclusion (closure V₂) U₂ ∧ Disjoint U₁ U₂ := by
  obtain ⟨V₁, hV₁, U₁, hU₁, U₂, hU₂, hSI₁, hdisj⟩ :=
    AddAction.RegularUltrafilter.exists_closure_strongInclusion_disjoint_of_ne hne
  obtain ⟨V₂, hV₂, hSI₂⟩ := F₂.exists_closure_strongInclusion hU₂ hU₂
  rw [Set.inter_self] at hSI₂
  exact ⟨V₁, hV₁, U₁, hU₁, V₂, hV₂, U₂, hU₂, hSI₁, hSI₂, hdisj⟩

/-- The principal regular ultrafilter $\mathcal{F}_g = \{U \text{ open} \mid g \in U\}$ of a
point $g \in G$ in a topological additive group $G$. -/
abbrev principal {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (g : G) :
    RegularUltrafilter G :=
  AddAction.RegularUltrafilter.principal g

/-- Membership characterization for principal regular ultrafilters. -/
theorem mem_principal_iff {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {g : G} {U : Set G} :
    U ∈ (principal g).sets ↔ IsOpen U ∧ g ∈ U :=
  AddAction.RegularUltrafilter.mem_principal_iff g U

/-- Left translation $L_g(\mathcal{F}) = \{g + U \mid U \in \mathcal{F}\}$ on regular
ultrafilters (`main.tex:68`). -/
abbrev leftTranslate {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (g : G) (F : RegularUltrafilter G) : RegularUltrafilter G :=
  AddAction.RegularUltrafilter.leftTranslate g F

/-- Left translation sends `principal h` to `principal (g + h)`. -/
theorem leftTranslate_principal {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (g h : G) :
    leftTranslate g (principal h) = principal (g + h) :=
  AddAction.RegularUltrafilter.leftTranslate_principal g h

end RegularUltrafilter

end RegularUltrafilter

/-! ### 2. Strong inclusion, right uniform continuity, and $\mathbb{R}^n$ box separation -/

section SeparationAndAmbit

/-- Canonical right-uniformly-continuous evaluation of a regular ultrafilter $\mathcal{F}$ on a
topological additive group $G$ (`main.tex:63-70`). -/
noncomputable abbrev RegularUltrafilter.evalRuc {G : Type*} [AddGroup G] [TopologicalSpace G]
    (F : RegularUltrafilter G) (f : G → unitInterval) : unitInterval :=
  AddAction.RegularUltrafilter.evalRuc F f

/-- For any $\varepsilon > 0$ and $f \in \mathrm{RUC}(G, [0, 1])$, the $\varepsilon$-band around
`RegularUltrafilter.evalRuc F f` belongs to the regular ultrafilter `F` (`main.tex:63-70`). -/
theorem RegularUltrafilter.band_mem_of_evalRuc {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (F : RegularUltrafilter G) {f : G → unitInterval}
    (hf : AddAction.RightUniformCont G f) {ε : ℝ} (hε : 0 < ε) :
    {g : G | dist (f g) (RegularUltrafilter.evalRuc F f) < ε} ∈ F.sets :=
  AddAction.RegularUltrafilter.band_mem_of_evalRuc F hf hε

/-- Canonical map `RegularUltrafilter G → AddAction.UniversalAmbit G` sending $\mathcal{F}$
to its RUC-evaluation functional (`main.tex:67-70`). -/
noncomputable abbrev RegularUltrafilter.toUniversalAmbit {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (F : RegularUltrafilter G) :
    AddAction.UniversalAmbit G :=
  AddAction.RegularUltrafilter.toUniversalAmbit G F

/-- `RegularUltrafilter.toUniversalAmbit` sends `principal g` to
`AddAction.universalAmbitUnit G g`. -/
theorem RegularUltrafilter.toUniversalAmbit_principal {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (g : G) :
    RegularUltrafilter.toUniversalAmbit (RegularUltrafilter.principal g) =
      AddAction.universalAmbitUnit G g :=
  AddAction.RegularUltrafilter.toUniversalAmbit_principal G g

/-- Left translation of a regular ultrafilter corresponds to the canonical action on
`AddAction.UniversalAmbit G` (`main.tex:68-70`). -/
theorem RegularUltrafilter.toUniversalAmbit_leftTranslate {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (g : G) (F : RegularUltrafilter G) :
    RegularUltrafilter.toUniversalAmbit (RegularUltrafilter.leftTranslate g F) =
      g +ᵥ RegularUltrafilter.toUniversalAmbit F :=
  AddAction.RegularUltrafilter.toUniversalAmbit_leftTranslate G g F

/-- On $\mathbb{R}^n$, any strongly separated pair $F \Subset U$ is separated by a right
uniformly continuous function `f ∈ RUC(ℝⁿ, [0, 1])` (`main.tex:67-70`). -/
theorem exists_rightUniformCont_of_strongInclusion_rn (n : ℕ) {F U : Set (Fin n → ℝ)}
    (hSI : StrongInclusion F U) :
    ∃ f : (Fin n → ℝ) → unitInterval, AddAction.RightUniformCont (Fin n → ℝ) f ∧
      (∀ x ∈ F, f x = 0) ∧ (∀ x ∈ Uᶜ, f x = 1) :=
  AddAction.exists_rightUniformCont_of_strongInclusion hSI

/-- On $\mathbb{R}^n$, the canonical map `RegularUltrafilter.toUniversalAmbit` is injective:
distinct regular ultrafilters determine distinct points of `AddAction.UniversalAmbit (Fin n → ℝ)`.
-/
theorem RegularUltrafilter.toUniversalAmbit_injective_rn (n : ℕ) :
    Function.Injective (RegularUltrafilter.toUniversalAmbit (G := Fin n → ℝ)) :=
  AddAction.RegularUltrafilter.toUniversalAmbit_injective (Fin n → ℝ)

/-- Symmetric `ℓ^∞` separation from `StrongInclusion (closure V₁) U₁`,
`StrongInclusion (closure V₂) U₂`, and `Disjoint U₁ U₂` in $\mathbb{R}^n$ (`main.tex:166`). -/
theorem exists_eps_of_strongInclusion_disjoint (n : ℕ) {V₁ U₁ V₂ U₂ : Set (Fin n → ℝ)}
    (h₁ : StrongInclusion (closure V₁) U₁) (h₂ : StrongInclusion (closure V₂) U₂)
    (hdisj : Disjoint U₁ U₂) :
    ∃ ε : ℝ, 0 < ε ∧
      Disjoint ((Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-ε) ε) + closure V₁) (closure V₂) ∧
      ∀ x ∈ closure V₁, ∀ y ∈ closure V₂, ∃ k : Fin n, ε ≤ |x k - y k| := by
  obtain ⟨_, _, W₁, hW₁_open, h0W₁, hW₁⟩ := h₁
  have hnhd : W₁ ∈ 𝓝 (0 : Fin n → ℝ) := hW₁_open.mem_nhds h0W₁
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhd
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro y ⟨v, hv, x, hx₁, rfl⟩ hx₂
    have hv_ball : v ∈ Metric.ball (0 : Fin n → ℝ) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro k
      have hvk := hv k (Set.mem_univ k)
      rw [Set.mem_Ioo] at hvk
      rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
      exact hvk
    have hvx_U₁ : v + x ∈ U₁ := hW₁ ⟨v, hball hv_ball, x, hx₁, rfl⟩
    have hvx_U₂ : v + x ∈ U₂ := StrongInclusion.subset h₂ hx₂
    exact Set.disjoint_left.mp hdisj hvx_U₁ hvx_U₂
  · intro x hx₁ y hx₂
    by_contra hlt
    push Not at hlt
    have hyx_W₁ : y - x ∈ W₁ := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro k
      rw [Pi.sub_apply, Pi.zero_apply, Real.dist_eq, sub_zero, abs_sub_comm]
      exact hlt k
    have hy_U₁ : y ∈ U₁ := by
      have heq : (y - x) + x = y := sub_add_cancel y x
      rw [← heq]
      exact hW₁ ⟨y - x, hyx_W₁, x, hx₁, rfl⟩
    exact Set.disjoint_left.mp hdisj hy_U₁ (StrongInclusion.subset h₂ hx₂)

/-- The canonical embedding $\iota_n : \mathbb{R}^n \to (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$
sending $\vec{x}$ to $\vec{x} +_v [(0, 0)]_h = [(\lfloor \vec{x} \rfloor, \{\vec{x}\})]_h$. -/
noncomputable def rnToAmbitQuotient (n : ℕ) (x : Fin n → ℝ) : AmbitQuotient n :=
  x +ᵥ ambitBase n

/-- Definitional formula for `rnToAmbitQuotient` in terms of floor and fractional part. -/
theorem rnToAmbitQuotient_eq_ambitQuotMk (n : ℕ) (x : Fin n → ℝ) :
    rnToAmbitQuotient n x =
      ambitQuotMk (stoneCechUnit fun k ↦ ⌊x k⌋)
        (fun k ↦ ⟨Int.fract (x k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) :=
  vadd_ambitBase n x

/-- Compatibility of `rnToAmbitQuotient` with the grid quotient homeomorphism
`gridQuotientHomeomorphRn`. -/
theorem rnToAmbitQuotient_eq_gridQuotientToAmbitQuotient (n : ℕ) (x : Fin n → ℝ) :
    rnToAmbitQuotient n x =
      gridQuotientToAmbitQuotient n ((gridQuotientHomeomorphRn n).symm x) := by
  let a : (Fin n → ℤ) × UnitCube n :=
    (fun k ↦ ⌊x k⌋, fun k ↦ ⟨Int.fract (x k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hgrid : gridToRn a = x := by
    ext k
    exact Int.floor_add_fract (x k)
  calc
    rnToAmbitQuotient n x = ambitQuotMk (stoneCechUnit a.1) a.2 := vadd_ambitBase n x
    _ = gridQuotientToAmbitQuotient n (gridQuotMk a.1 a.2) := rfl
    _ = gridQuotientToAmbitQuotient n ((gridQuotientHomeomorphRn n).symm (gridToRn a)) := by
      rw [gridQuotientHomeomorphRn_symm_gridToRn]
    _ = gridQuotientToAmbitQuotient n ((gridQuotientHomeomorphRn n).symm x) := by
      rw [hgrid]

/-- Continuity of the canonical map $\iota_n : \mathbb{R}^n \to
(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
@[continuity, fun_prop]
theorem continuous_rnToAmbitQuotient (n : ℕ) : Continuous (rnToAmbitQuotient n) :=
  continuous_id.vadd continuous_const

/-- The canonical surjective ambit homomorphism $\phi : \mathcal{S}(\mathbb{R}^n) \to
(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ (`main.tex:162-164`). -/
noncomputable def universalAmbitToQuotient (n : ℕ) :
    AddAction.AmbitHom (Fin n → ℝ) (AddAction.universalAmbitBase (Fin n → ℝ)) (ambitBase n) :=
  Classical.choose <|
    (AddAction.isUniversalAmbit_universalAmbit (Fin n → ℝ)).exists_surjective_ambitHom
      (AmbitQuotient n) (ambitBase n) (ambitQuotient_isAmbit n)

/-- The canonical ambit morphism `universalAmbitToQuotient n` is surjective (`main.tex:161`). -/
theorem surjective_universalAmbitToQuotient (n : ℕ) :
    Function.Surjective (universalAmbitToQuotient n) :=
  (Classical.choose_spec <|
    (AddAction.isUniversalAmbit_universalAmbit (Fin n → ℝ)).exists_surjective_ambitHom
      (AmbitQuotient n) (ambitBase n) (ambitQuotient_isAmbit n))

/-- The canonical ambit morphism `universalAmbitToQuotient n` extends the embedding
`rnToAmbitQuotient n` along `AddAction.universalAmbitUnit` (`main.tex:164`). -/
@[simp]
theorem universalAmbitToQuotient_unit (n : ℕ) (x : Fin n → ℝ) :
    universalAmbitToQuotient n (AddAction.universalAmbitUnit (Fin n → ℝ) x) =
      rnToAmbitQuotient n x := by
  have hunit : AddAction.universalAmbitUnit (Fin n → ℝ) x =
      x +ᵥ AddAction.universalAmbitBase (Fin n → ℝ) := by
    calc
      AddAction.universalAmbitUnit (Fin n → ℝ) x =
          AddAction.universalAmbitUnit (Fin n → ℝ) (x + 0) := by rw [add_zero]
      _ = x +ᵥ AddAction.universalAmbitUnit (Fin n → ℝ) 0 :=
          (AddAction.vadd_universalAmbitUnit (Fin n → ℝ) x 0).symm
      _ = x +ᵥ AddAction.universalAmbitBase (Fin n → ℝ) := rfl
  rw [hunit, (universalAmbitToQuotient n).map_vadd, (universalAmbitToQuotient n).map_base]
  rfl

end SeparationAndAmbit

/-! ### 3. Disjoint closures in $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ and Theorem 2 -/

section TheoremTwo

private theorem mem_closure_stoneCechUnit_witness {n : ℕ} {S : Set (Fin n → ℝ)}
    {p : StoneCech (Fin n → ℤ)} {i : UnitCube n}
    (hcl : (p, i) ∈ closure ((fun a : StoneCech (Fin n → ℤ) × UnitCube n ↦
      ambitQuotMk a.1 a.2) ⁻¹' (rnToAmbitQuotient n '' S)))
    {δ : ℝ} (hδ : 0 < δ) :
    p ∈ closure (stoneCechUnit ''
      {z : Fin n → ℤ | ∃ u : UnitCube n, (∀ k : Fin n, |(u k : ℝ) - (i k : ℝ)| < δ) ∧
        ambitQuotMk (stoneCechUnit z) u ∈ rnToAmbitQuotient n '' S}) := by
  let q : StoneCech (Fin n → ℤ) × UnitCube n → AmbitQuotient n := fun a ↦ ambitQuotMk a.1 a.2
  let F : Set (AmbitQuotient n) := rnToAmbitQuotient n '' S
  let B : Set (UnitCube n) := {u : UnitCube n | ∀ k : Fin n, |(u k : ℝ) - (i k : ℝ)| < δ}
  let X : Set (Fin n → ℤ) := {z : Fin n → ℤ | ∃ u : UnitCube n, u ∈ B ∧ q (stoneCechUnit z, u) ∈ F}
  change p ∈ closure (stoneCechUnit '' X)
  have hB_open : IsOpen B := by
    have hpi : B = Set.univ.pi fun k : Fin n ↦
        {t : unitInterval | |(t : ℝ) - (i k : ℝ)| < δ} := by
      ext u
      simp [B]
    rw [hpi]
    refine isOpen_set_pi Set.finite_univ fun k _ ↦ ?_
    exact isOpen_lt
      ((continuous_subtype_val.sub continuous_const).abs) continuous_const
  have hiB : i ∈ B := fun k ↦ by simpa using hδ
  rw [mem_closure_iff]
  intro W hW_open hpW
  obtain ⟨⟨p', u'⟩, ⟨hp'W, hu'B⟩, hmemF⟩ :=
    mem_closure_iff.mp hcl (W ×ˢ B) (hW_open.prod hB_open) ⟨hpW, hiB⟩
  rcases hmemF with ⟨y, hyS, hy_eq⟩
  have hq_eq : q (p', u') = rnToAmbitQuotient n y := hy_eq.symm
  dsimp only [q] at hq_eq
  rw [rnToAmbitQuotient_eq_ambitQuotMk] at hq_eq
  obtain ⟨A', B', _, _, hp'_eq, _⟩ := (ambitQuotMk_eq_iff _ p' _ u').mp hq_eq
  let N' : Fin n → ℤ := signedIndicator A' B'
  let z : Fin n → ℤ := intShift N' fun k ↦ ⌊y k⌋
  have hp'_unit : p' = stoneCechUnit z := by
    rw [hp'_eq, stoneCechShift_stoneCechUnit]
  refine ⟨stoneCechUnit z, hp'_unit ▸ hp'W, z, ⟨u', hu'B, ?_⟩, rfl⟩
  rw [← hp'_unit]
  exact ⟨y, hyS, hy_eq⟩

private theorem gridToRn_eq_of_ambitQuotMk_eq {n : ℕ} {z : Fin n → ℤ} {u : UnitCube n}
    {y : Fin n → ℝ} (h : ambitQuotMk (stoneCechUnit z) u = rnToAmbitQuotient n y) :
    gridToRn (z, u) = y := by
  rw [rnToAmbitQuotient_eq_ambitQuotMk] at h
  obtain ⟨A', B', hA', hB', hz_eq, hu_eq⟩ := (ambitQuotMk_eq_iff _ (stoneCechUnit z) _ u).mp h
  rw [stoneCechShift_stoneCechUnit] at hz_eq
  have hz_int : z = intShift (signedIndicator A' B') fun k ↦ ⌊y k⌋ :=
    isEmbedding_stoneCechUnit.injective hz_eq
  ext k
  have h1 : (z k : ℝ) = (⌊y k⌋ : ℝ) + (signedIndicator A' B' k : ℝ) := by
    have := congrFun hz_int k
    simp only [intShift_apply] at this
    exact_mod_cast this
  have h2 : (u k : ℝ) = (cubeFlip (A' ∪ B')
      (fun m ↦ ⟨Int.fract (y m), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) k : ℝ) := by
    rw [hu_eq]
  have h3 := cubeFlip_add_signedIndicator hA' hB' k
  have hgrid : gridToRn (z, u) k = (z k : ℝ) + (u k : ℝ) := rfl
  rw [hgrid, h1, h2]
  have hadd : (cubeFlip (A' ∪ B')
      (fun m ↦ ⟨Int.fract (y m), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) k : ℝ) +
      (signedIndicator A' B' k : ℝ) = Int.fract (y k) := h3
  have hfloor := Int.floor_add_fract (y k)
  linarith

/-- Uniformly separated subsets $S_1, S_2 \subseteq \mathbb{R}^n$ have disjoint closures in
$(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ (`main.tex:166-201`, Cases 1 and 2). -/
theorem disjoint_closure_rnToAmbitQuotient_of_uniform_separated (n : ℕ)
    {S₁ S₂ : Set (Fin n → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, ∃ k : Fin n, ε ≤ |x k - y k|) :
    Disjoint (closure (rnToAmbitQuotient n '' S₁)) (closure (rnToAmbitQuotient n '' S₂)) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨⟨p, i⟩, rfl⟩ := Quotient.exists_rep w
  let q : StoneCech (Fin n → ℤ) × UnitCube n → AmbitQuotient n := fun a ↦ ambitQuotMk a.1 a.2
  let F₁ : Set (AmbitQuotient n) := rnToAmbitQuotient n '' S₁
  let F₂ : Set (AmbitQuotient n) := rnToAmbitQuotient n '' S₂
  have hcl_pre : ∀ F : Set (AmbitQuotient n),
      closure F = q '' closure (q ⁻¹' F) := by
    intro F
    refine Set.Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ ((isClosedMap_ambitQuotMk n) _ isClosed_closure)
      rintro y hyF
      obtain ⟨a, rfl⟩ := (isQuotientMap_ambitQuotMk n).surjective y
      exact ⟨a, subset_closure hyF, rfl⟩
    · have hsub : q '' (q ⁻¹' F) ⊆ F := Set.image_preimage_subset q F
      exact (image_closure_subset_closure_image (isQuotientMap_ambitQuotMk n).continuous).trans
        (closure_mono hsub)
  have hw₁' : ambitQuotMk p i ∈ q '' closure (q ⁻¹' F₁) := hcl_pre F₁ ▸ hw₁
  have hw₂' : ambitQuotMk p i ∈ q '' closure (q ⁻¹' F₂) := hcl_pre F₂ ▸ hw₂
  obtain ⟨⟨p₁, i₁⟩, hx₁_cl, hq₁_eq⟩ := hw₁'
  obtain ⟨⟨p₂, i₂⟩, hx₂_cl, hq₂_eq⟩ := hw₂'
  obtain ⟨A₁, B₁, hA₁, hB₁, hp₁_eq, hi₁_eq⟩ := (ambitQuotMk_eq_iff p p₁ i i₁).mp hq₁_eq
  obtain ⟨A₂, B₂, hA₂, hB₂, hp₂_eq, hi₂_eq⟩ := (ambitQuotMk_eq_iff p p₂ i i₂).mp hq₂_eq
  let N₁ : Fin n → ℤ := signedIndicator A₁ B₁
  let N₂ : Fin n → ℤ := signedIndicator A₂ B₂
  let β_vec : Fin n → ℤ := N₂ - N₁
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by positivity
  let X₁ : Set (Fin n → ℤ) :=
    {z : Fin n → ℤ | ∃ u : UnitCube n, (∀ k : Fin n, |(u k : ℝ) - (i₁ k : ℝ)| < δ) ∧
      q (stoneCechUnit z, u) ∈ F₁}
  let X₂ : Set (Fin n → ℤ) :=
    {z : Fin n → ℤ | ∃ u : UnitCube n, (∀ k : Fin n, |(u k : ℝ) - (i₂ k : ℝ)| < δ) ∧
      q (stoneCechUnit z, u) ∈ F₂}
  have hp₁_cl : p₁ ∈ closure (stoneCechUnit '' X₁) :=
    mem_closure_stoneCechUnit_witness hx₁_cl hδ_pos
  have hp₂_cl : p₂ ∈ closure (stoneCechUnit '' X₂) :=
    mem_closure_stoneCechUnit_witness hx₂_cl hδ_pos
  have hp₁_from_p₂ : stoneCechShift (-β_vec) p₂ = p₁ := by
    rw [hp₁_eq, hp₂_eq, ← stoneCechShift_add]
    congr 1
    simp [β_vec, N₁, N₂]
  have hp₁_cl₂ : p₁ ∈ closure (stoneCechUnit '' (intShift (-β_vec) '' X₂)) := by
    have himg : stoneCechShiftHomeomorph (-β_vec) '' (stoneCechUnit '' X₂) =
        stoneCechUnit '' (intShift (-β_vec) '' X₂) := by
      ext r
      simp only [Set.mem_image, stoneCechShiftHomeomorph_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨intShift (-β_vec) z, ⟨z, hz, rfl⟩, (stoneCechShift_stoneCechUnit (-β_vec) z).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨stoneCechUnit z, ⟨z, hz, rfl⟩, stoneCechShift_stoneCechUnit (-β_vec) z⟩
    have hp₁_homeo : p₁ ∈ (stoneCechShiftHomeomorph (-β_vec)) '' closure (stoneCechUnit '' X₂) :=
      ⟨p₂, hp₂_cl, hp₁_from_p₂⟩
    rw [(stoneCechShiftHomeomorph (-β_vec)).image_closure, himg] at hp₁_homeo
    exact hp₁_homeo
  have hnotdisj : ¬ Disjoint X₁ (intShift (-β_vec) '' X₂) := by
    intro hdisj
    have hcl_disj := TopologicalSpace.disjoint_closure_stoneCechUnit_image_of_disjoint
      (isClosed_discrete X₁) (isClosed_discrete (intShift (-β_vec) '' X₂)) hdisj
    exact Set.disjoint_left.mp hcl_disj hp₁_cl hp₁_cl₂
  rw [Set.not_disjoint_iff] at hnotdisj
  obtain ⟨z, hzX₁, z', hz'X₂, hz'_eq⟩ := hnotdisj
  have hz₂_eq : z' + (-β_vec) = z := by
    simpa [intShift_def] using hz'_eq
  have hz₂ : z + β_vec ∈ X₂ := by
    have : z + β_vec = z' := by
      rw [← hz₂_eq]
      abel
    exact this ▸ hz'X₂
  obtain ⟨u₁, hu₁_close, y₁, hy₁S, hy₁_eq⟩ := hzX₁
  obtain ⟨u₂, hu₂_close, y₂, hy₂S, hy₂_eq⟩ := hz₂
  have hy₁_val : gridToRn (z, u₁) = y₁ := gridToRn_eq_of_ambitQuotMk_eq hy₁_eq.symm
  have hy₂_val : gridToRn (z + β_vec, u₂) = y₂ := gridToRn_eq_of_ambitQuotMk_eq hy₂_eq.symm
  obtain ⟨k, hk_sep⟩ := hsep y₁ hy₁S y₂ hy₂S
  have h1 : (i₁ k : ℝ) + (N₁ k : ℝ) = (i k : ℝ) := by
    rw [hi₁_eq]
    exact cubeFlip_add_signedIndicator hA₁ hB₁ k
  have h2 : (i₂ k : ℝ) + (N₂ k : ℝ) = (i k : ℝ) := by
    rw [hi₂_eq]
    exact cubeFlip_add_signedIndicator hA₂ hB₂ k
  have hβ_cancel : (β_vec k : ℝ) + (i₂ k : ℝ) - (i₁ k : ℝ) = 0 := by
    have hβk : (β_vec k : ℝ) = (N₂ k : ℝ) - (N₁ k : ℝ) := by
      simp [β_vec]
    linarith
  have hdiff : y₁ k - y₂ k =
      ((u₁ k : ℝ) - (i₁ k : ℝ)) - ((u₂ k : ℝ) - (i₂ k : ℝ)) := by
    rw [← hy₁_val, ← hy₂_val, gridToRn_apply, gridToRn_apply]
    simp only [Pi.add_apply, Int.cast_add]
    linarith
  have habs_lt : |y₁ k - y₂ k| < ε := by
    rw [hdiff]
    have htri := abs_sub ((u₁ k : ℝ) - (i₁ k : ℝ)) ((u₂ k : ℝ) - (i₂ k : ℝ))
    have hlt₁ : |(u₁ k : ℝ) - (i₁ k : ℝ)| < ε / 3 := hu₁_close k
    have hlt₂ : |(u₂ k : ℝ) - (i₂ k : ℝ)| < ε / 3 := hu₂_close k
    linarith
  linarith

/-- Injectivity of the canonical ambit homomorphism
$\phi : \mathcal{S}(\mathbb{R}^n) \to (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$
(`main.tex:165-202`). -/
theorem injective_universalAmbitToQuotient (n : ℕ) :
    Function.Injective (universalAmbitToQuotient n) := by
  intro x₁ x₂ h_eq
  by_contra hne
  have hval_ne : x₁.val ≠ x₂.val := fun h ↦ hne (AddAction.UniversalAmbit.ext h)
  obtain ⟨⟨f, hf⟩, hfx⟩ := Function.ne_iff.mp hval_ne
  let a : ℝ := (x₁.val ⟨f, hf⟩ : ℝ)
  let b : ℝ := (x₂.val ⟨f, hf⟩ : ℝ)
  have hab : a ≠ b := fun h ↦ hfx (Subtype.ext h)
  let d : ℝ := |a - b|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hab)
  let S₁ : Set (Fin n → ℝ) := {y : Fin n → ℝ | |(f y : ℝ) - a| ≤ d / 4}
  let S₂ : Set (Fin n → ℝ) := {y : Fin n → ℝ | |(f y : ℝ) - b| ≤ d / 4}
  obtain ⟨W, hW_nhds, hW_ruc⟩ := hf (d / 2) (by positivity)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hW_nhds
  have hsep : ∀ y₁ ∈ S₁, ∀ y₂ ∈ S₂, ∃ k : Fin n, ε ≤ |y₁ k - y₂ k| := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hlt
    push Not at hlt
    have hy_W : y₂ - y₁ ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro k
      rw [Pi.sub_apply, Pi.zero_apply, Real.dist_eq, sub_zero, abs_sub_comm]
      exact hlt k
    have hdist_f : |(f y₂ : ℝ) - (f y₁ : ℝ)| < d / 2 := by
      have hstep := hW_ruc y₁ (y₂ - y₁) hy_W
      rw [sub_add_cancel, Subtype.dist_eq, Real.dist_eq] at hstep
      exact hstep
    have hy₁' : |(f y₁ : ℝ) - a| ≤ d / 4 := hy₁
    have hy₂' : |(f y₂ : ℝ) - b| ≤ d / 4 := hy₂
    have htri : d ≤ |(f y₁ : ℝ) - a| + |(f y₂ : ℝ) - (f y₁ : ℝ)| + |(f y₂ : ℝ) - b| := by
      have hid : a - b = (a - (f y₁ : ℝ)) + ((f y₁ : ℝ) - (f y₂ : ℝ)) + ((f y₂ : ℝ) - b) := by
        ring
      dsimp only [d]
      rw [hid]
      have h1 := abs_add_le ((a - (f y₁ : ℝ)) + ((f y₁ : ℝ) - (f y₂ : ℝ))) ((f y₂ : ℝ) - b)
      have h2 := abs_add_le (a - (f y₁ : ℝ)) ((f y₁ : ℝ) - (f y₂ : ℝ))
      rw [abs_sub_comm a (f y₁ : ℝ), abs_sub_comm (f y₁ : ℝ) (f y₂ : ℝ)] at h2
      linarith
    linarith
  have hmem_cl : ∀ (x : AddAction.UniversalAmbit (Fin n → ℝ)) (c : ℝ)
      (hc : (x.val ⟨f, hf⟩ : ℝ) = c),
      x ∈ closure (AddAction.universalAmbitUnit (Fin n → ℝ) ''
        {y : Fin n → ℝ | |(f y : ℝ) - c| ≤ d / 4}) := by
    intro x c hc
    rw [mem_closure_iff]
    intro O hO_open hxO
    let U : Set (AddAction.UniversalAmbit (Fin n → ℝ)) :=
      {z : AddAction.UniversalAmbit (Fin n → ℝ) | |(z.val ⟨f, hf⟩ : ℝ) - c| < d / 4}
    have heval_cont : Continuous (fun z : AddAction.UniversalAmbit (Fin n → ℝ) ↦
        (z.val ⟨f, hf⟩ : ℝ)) := by
      let ruc : {g : (Fin n → ℝ) → unitInterval //
          AddAction.RightUniformCont (Fin n → ℝ) g} := ⟨f, hf⟩
      have hsub : Continuous (fun z : AddAction.UniversalAmbit (Fin n → ℝ) ↦ z.val) :=
        continuous_induced_dom
      exact continuous_subtype_val.comp ((continuous_apply ruc).comp hsub)
    have hU_open : IsOpen U := isOpen_lt (heval_cont.sub continuous_const).abs continuous_const
    have hxU : x ∈ U := by
      simp only [U, Set.mem_ofPred_eq, hc, sub_self, abs_zero]
      positivity
    obtain ⟨_, ⟨hzO, hzU⟩, y, rfl⟩ :=
      (AddAction.denseRange_universalAmbitUnit (Fin n → ℝ)).inter_open_nonempty
        (O ∩ U) (hO_open.inter hU_open) ⟨x, hxO, hxU⟩
    refine ⟨AddAction.universalAmbitUnit (Fin n → ℝ) y, hzO, y, ?_, rfl⟩
    have hyU : |(f y : ℝ) - c| < d / 4 := hzU
    exact hyU.le
  have hx₁_cl : x₁ ∈ closure (AddAction.universalAmbitUnit (Fin n → ℝ) '' S₁) :=
    hmem_cl x₁ a rfl
  have hx₂_cl : x₂ ∈ closure (AddAction.universalAmbitUnit (Fin n → ℝ) '' S₂) :=
    hmem_cl x₂ b rfl
  let φ := universalAmbitToQuotient n
  have hφ_im : ∀ S : Set (Fin n → ℝ),
      φ '' (AddAction.universalAmbitUnit (Fin n → ℝ) '' S) = rnToAmbitQuotient n '' S := by
    intro S
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
      exact ⟨y, hyS, (universalAmbitToQuotient_unit n y).symm⟩
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨AddAction.universalAmbitUnit (Fin n → ℝ) y, ⟨y, hyS, rfl⟩,
        universalAmbitToQuotient_unit n y⟩
  have hφx₁ : φ x₁ ∈ closure (rnToAmbitQuotient n '' S₁) := by
    rw [← hφ_im S₁]
    exact image_closure_subset_closure_image φ.continuous ⟨x₁, hx₁_cl, rfl⟩
  have hφx₂ : φ x₂ ∈ closure (rnToAmbitQuotient n '' S₂) := by
    rw [← hφ_im S₂]
    exact image_closure_subset_closure_image φ.continuous ⟨x₂, hx₂_cl, rfl⟩
  have hdisj := disjoint_closure_rnToAmbitQuotient_of_uniform_separated n hε_pos hsep
  exact Set.disjoint_left.mp hdisj hφx₁ (h_eq ▸ hφx₂)

/-- **Theorem 2 (`arXiv:2211.16413v1`, Section 3)**: the canonical isomorphism of
$\mathbb{R}^n$-ambits
$\mathcal{S}(\mathbb{R}^n) \simeq (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
noncomputable def universalAmbitRnEquiv (n : ℕ) :
    AddAction.AmbitEquiv (Fin n → ℝ)
      (AddAction.universalAmbitBase (Fin n → ℝ)) (ambitBase n) :=
  AddAction.AmbitEquiv.ambitEquivOfInjective (ambitQuotient_isAmbit n)
    (universalAmbitToQuotient n) (injective_universalAmbitToQuotient n)

/-- **Theorem 2 (`arXiv:2211.16413v1`, Section 3)**: the dynamical system
$(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$ is a universal
$\mathbb{R}^n$-ambit. -/
theorem ambitQuotient_isUniversalAmbit (n : ℕ) :
    AddAction.IsUniversalAmbit (Fin n → ℝ) (ambitBase n) :=
  (AddAction.isUniversalAmbit_universalAmbit (Fin n → ℝ)).of_ambitEquiv
    (universalAmbitRnEquiv n)

/-- The canonical surjective ambit homomorphism
$\phi : (\mathbb{R}^n, S(\mathbb{R}^n), \pi, \mathcal{F}_0) \to
(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$
(`main.tex:161-164`). -/
noncomputable def regularUltrafilterToQuotient (n : ℕ) :
    AddAction.AmbitHom (Fin n → ℝ)
      (AddAction.RegularUltrafilter.principal (0 : Fin n → ℝ)) (ambitBase n) :=
  (universalAmbitToQuotient n).comp
    (AddAction.RegularUltrafilter.ambitEquivUniversalAmbit (Fin n → ℝ)).toAmbitHom

/-- The canonical ambit morphism `regularUltrafilterToQuotient n` is surjective
(`main.tex:161`). -/
theorem surjective_regularUltrafilterToQuotient (n : ℕ) :
    Function.Surjective (regularUltrafilterToQuotient n) :=
  (surjective_universalAmbitToQuotient n).comp
    (AddAction.RegularUltrafilter.ambitEquivUniversalAmbit (Fin n → ℝ)).toHomeomorph.surjective

/-- The canonical ambit morphism `regularUltrafilterToQuotient n` extends `rnToAmbitQuotient n`
along principal regular ultrafilters (`main.tex:164`). -/
@[simp]
theorem regularUltrafilterToQuotient_principal (n : ℕ) (x : Fin n → ℝ) :
    regularUltrafilterToQuotient n (AddAction.RegularUltrafilter.principal x) =
      rnToAmbitQuotient n x := by
  have hx : AddAction.RegularUltrafilter.principal x =
      x +ᵥ AddAction.RegularUltrafilter.principal (0 : Fin n → ℝ) := by
    change AddAction.RegularUltrafilter.principal x =
      AddAction.RegularUltrafilter.leftTranslate x (AddAction.RegularUltrafilter.principal 0)
    rw [AddAction.RegularUltrafilter.leftTranslate_principal, add_zero]
  rw [hx, (regularUltrafilterToQuotient n).map_vadd, (regularUltrafilterToQuotient n).map_base]
  rfl

/-- **Theorem 2 (`arXiv:2211.16413v1`, Section 3)**: the canonical isomorphism of
$\mathbb{R}^n$-ambits
$(\mathbb{R}^n, S(\mathbb{R}^n), \pi; \mathcal{F}_0) \simeq
(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$
(`main.tex:158-202`). -/
noncomputable def regularUltrafilterRnEquiv (n : ℕ) :
    AddAction.AmbitEquiv (Fin n → ℝ)
      (AddAction.RegularUltrafilter.principal (0 : Fin n → ℝ)) (ambitBase n) :=
  (AddAction.RegularUltrafilter.ambitEquivUniversalAmbit (Fin n → ℝ)).trans
    (universalAmbitRnEquiv n)

/-- **Theorem 2 (`arXiv:2211.16413v1`, Section 3)**: the regular-ultrafilter dynamical system
$(\mathbb{R}^n, S(\mathbb{R}^n), \pi; \mathcal{F}_0)$ is a universal $\mathbb{R}^n$-ambit
(`main.tex:70, 158-202`). -/
theorem regularUltrafilter_isUniversalAmbit (n : ℕ) :
    AddAction.IsUniversalAmbit (Fin n → ℝ)
      (AddAction.RegularUltrafilter.principal (0 : Fin n → ℝ)) :=
  AddAction.isUniversalAmbit_regularUltrafilter (Fin n → ℝ)

end TheoremTwo

end Papers.arxiv_2211_16413
