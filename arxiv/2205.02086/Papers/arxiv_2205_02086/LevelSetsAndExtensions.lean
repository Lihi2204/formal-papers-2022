module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02086.Defs
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Topology.Order.IntermediateValue

/-!
# Level Sets and Extensions of Intrinsically Lipschitz Sections

This module formalizes Theorem `thm3` (parts `(i)` and `(ii)`) and Section 5 of Daniela Di Donato
and Enrico Le Donne, *Intrinsically Lipschitz sections and applications to metric groups*
(`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`). All results are proved under standard Lean axioms.

## Main declarations

- `IsBiLipschitzOnFibers`, `IsBiLipschitzOnFibers.fiberHomeomorph`: maps restricting to
  $L$-bi-Lipschitz homeomorphisms on every fiber $\pi^{-1}(y)$.
- `restrictProj`: restriction of $\pi : X \to Y$ to $\pi^{-1}(Y') \to Y'$.
- `exists_section_range_eq_preimage`: level sets $f^{-1}(z_0)$ of $L$-Lipschitz maps that are
  $L$-bi-Lipschitz on fibers are graphs of intrinsically $(1 + L^2)$-Lipschitz sections.
- `lipschitz_of_three_regions`: geodesic three-region piecewise-Lipschitz gluing criterion.
- `extensionAtom`: piecewise-linear cone building block and its regularity/fiber estimates.
- `exists_extension_levelSet_of_cone`, `exists_global_extension_of_partial`,
  `exists_extension_levelSet_of_dist`, `exists_extension_levelSet_of_equiv_dist`: extensions of
  partial intrinsically Lipschitz sections as zero level sets and global sections.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- Definition (lines 269–270): `IsBiLipschitzOnFibers`, `IsBiLipschitzOnFibers.fiberHomeomorph`.
- Theorem `\label{thm3}` part `(\ref{thm3}.i)` / `\eqref{equationluogoz0_intro}` (lines 282–295,
  979–998): `exists_section_range_eq_preimage`.
- Theorem `\label{thm3}` part `(\ref{thm3}.ii)` / `\eqref{equationluogozeri_intro}` (lines
  297–307, 1008–1054): `extensionAtom`, `exists_extension_levelSet_of_cone`,
  `exists_global_extension_of_partial`, `exists_extension_levelSet_of_dist`,
  `exists_extension_levelSet_of_equiv_dist`.

## Formalization notes

In the proof of `\label{thm3}` part `(ii)` (`2023_10_02-DD_LD.tex`, lines 1015–1054), equation
`\eqref{int}` sets $f_{x_0}(x) = 2(\tau(x) - \tau(x_0)) - \alpha \delta_{\tau_0}(x)$ on
$\{|\tau - \tau_0| \le \alpha \delta_{\tau_0}\}$ with $\alpha = k L$, while line 1052 evaluates it
as $2(\tau(\bar x_0) - \tau(x_0) - \alpha \delta_{\tau_0}(\bar x_0)) \le 0$ and line 1048 omits
the bi-Lipschitz factor $k_\rho$ between $\rho$ and $d$. Using the cone cutoff
$\beta = 2 k k_\rho L$ preserves continuity across the boundary with slopes $1, 2, 3$ and yields
constant $2 k (k k_\rho L + 2)$, specializing to $2 k (L k + 2)$ when $\rho = d$
(`exists_extension_levelSet_of_dist`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### Maps Bi-Lipschitz on Fibers -/

section BiLipschitzOnFibers

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
variable {π : X → Y} {f : X → Z} {L L' : ℝ}

/-- A map `f : X → Z` is *`L`-bi-Lipschitz on fibers* of `π : X → Y` if `1 ≤ L` and on every fiber
`π ⁻¹' {y}` it is surjective onto `Z` and satisfies the two-sided `L`-bi-Lipschitz estimate. -/
def IsBiLipschitzOnFibers (π : X → Y) (f : X → Z) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ y : Y,
    Function.Surjective (fun x : π ⁻¹' {y} ↦ f x.1) ∧
    ∀ x₁ ∈ π ⁻¹' {y}, ∀ x₂ ∈ π ⁻¹' {y},
      L⁻¹ * dist x₁ x₂ ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ L * dist x₁ x₂

/-- Definitional unfolding of `IsBiLipschitzOnFibers`. -/
theorem isBiLipschitzOnFibers_def :
    IsBiLipschitzOnFibers π f L =
      (1 ≤ L ∧ ∀ y : Y,
        Function.Surjective (fun x : π ⁻¹' {y} ↦ f x.1) ∧
        ∀ x₁ ∈ π ⁻¹' {y}, ∀ x₂ ∈ π ⁻¹' {y},
          L⁻¹ * dist x₁ x₂ ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ L * dist x₁ x₂) := by
  rfl

/-- Characterization of `IsBiLipschitzOnFibers`. -/
@[simp, grind =]
theorem isBiLipschitzOnFibers_iff :
    IsBiLipschitzOnFibers π f L ↔
      1 ≤ L ∧ ∀ y : Y,
        Function.Surjective (fun x : π ⁻¹' {y} ↦ f x.1) ∧
        ∀ x₁ ∈ π ⁻¹' {y}, ∀ x₂ ∈ π ⁻¹' {y},
          L⁻¹ * dist x₁ x₂ ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ L * dist x₁ x₂ :=
  Iff.rfl

/-- Extracts `1 ≤ L` from `IsBiLipschitzOnFibers π f L`. -/
theorem IsBiLipschitzOnFibers.one_le (hf : IsBiLipschitzOnFibers π f L) : 1 ≤ L := hf.1

/-- Positivity `0 < L` of the fiber bi-Lipschitz constant. -/
theorem IsBiLipschitzOnFibers.pos (hf : IsBiLipschitzOnFibers π f L) : 0 < L :=
  zero_lt_one.trans_le hf.one_le

/-- Surjectivity of `f` restricted to the fiber `π ⁻¹' {y}`. -/
theorem IsBiLipschitzOnFibers.surjective_on_fiber (hf : IsBiLipschitzOnFibers π f L) (y : Y) :
    Function.Surjective (fun x : π ⁻¹' {y} ↦ f x.1) := (hf.2 y).1

/-- Lower distance bound on a fiber for a map bi-Lipschitz on fibers. -/
theorem IsBiLipschitzOnFibers.inv_mul_dist_le (hf : IsBiLipschitzOnFibers π f L) {y : Y}
    {x₁ x₂ : X} (hx₁ : x₁ ∈ π ⁻¹' {y}) (hx₂ : x₂ ∈ π ⁻¹' {y}) :
    L⁻¹ * dist x₁ x₂ ≤ dist (f x₁) (f x₂) := ((hf.2 y).2 x₁ hx₁ x₂ hx₂).1

/-- Upper distance bound on a fiber for a map bi-Lipschitz on fibers. -/
theorem IsBiLipschitzOnFibers.dist_le_mul (hf : IsBiLipschitzOnFibers π f L) {y : Y}
    {x₁ x₂ : X} (hx₁ : x₁ ∈ π ⁻¹' {y}) (hx₂ : x₂ ∈ π ⁻¹' {y}) :
    dist (f x₁) (f x₂) ≤ L * dist x₁ x₂ := ((hf.2 y).2 x₁ hx₁ x₂ hx₂).2

/-- Co-Lipschitz distance bound for two points in the same fiber. -/
theorem IsBiLipschitzOnFibers.dist_le_mul_of_eq (hf : IsBiLipschitzOnFibers π f L) {x₁ x₂ : X}
    (h : π x₁ = π x₂) : dist x₁ x₂ ≤ L * dist (f x₁) (f x₂) :=
  (inv_mul_le_iff₀ hf.pos).mp (hf.inv_mul_dist_le (y := π x₂) h rfl)

/-- Monotonicity of `IsBiLipschitzOnFibers` in the constant `L`. -/
theorem IsBiLipschitzOnFibers.mono (hf : IsBiLipschitzOnFibers π f L) (hL : L ≤ L') :
    IsBiLipschitzOnFibers π f L' :=
  ⟨hf.one_le.trans hL, fun y ↦ ⟨hf.surjective_on_fiber y, fun _ hx₁ _ hx₂ ↦
    ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hf.pos hL) dist_nonneg).trans
      (hf.inv_mul_dist_le hx₁ hx₂),
     (hf.dist_le_mul hx₁ hx₂).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)⟩⟩⟩

/-- On each fiber `π ⁻¹' {y}`, a map `L`-bi-Lipschitz on fibers satisfies `BiLipschitzWith`. -/
theorem IsBiLipschitzOnFibers.biLipschitzWith_fiber (hf : IsBiLipschitzOnFibers π f L) (y : Y) :
    BiLipschitzWith L.toNNReal L.toNNReal (fun x : π ⁻¹' {y} ↦ f x.1) := by
  rw [biLipschitzWith_self_iff_dist (Real.toNNReal_pos.mpr hf.pos)]
  intro x₁ x₂
  rw [Real.coe_toNNReal _ hf.pos.le, Subtype.dist_eq]
  exact ⟨hf.inv_mul_dist_le x₁.2 x₂.2, hf.dist_le_mul x₁.2 x₂.2⟩

end BiLipschitzOnFibers

section FiberHomeomorph

variable {X Y Z : Type*} [MetricSpace X] [PseudoMetricSpace Z]
variable {π : X → Y} {f : X → Z} {L : ℝ}

/-- When `X` is a metric space, a map `f : X → Z` that is `L`-bi-Lipschitz on fibers restricts on
every fiber `π ⁻¹' {y}` to a homeomorphism `(π ⁻¹' {y}) ≃ₜ Z`. -/
noncomputable def IsBiLipschitzOnFibers.fiberHomeomorph (hf : IsBiLipschitzOnFibers π f L)
    (y : Y) : (π ⁻¹' {y}) ≃ₜ Z :=
  let hbi := hf.biLipschitzWith_fiber y
  let e : (π ⁻¹' {y}) ≃ Z := Equiv.ofBijective _ ⟨hbi.injective, hf.surjective_on_fiber y⟩
  { toEquiv := e
    continuous_toFun := hbi.continuous
    continuous_invFun := (Equiv.biLipschitzWith_symm (e := e) hbi).continuous }

/-- Evaluation of `fiberHomeomorph` is given by `f`. -/
@[simp]
theorem IsBiLipschitzOnFibers.fiberHomeomorph_apply (hf : IsBiLipschitzOnFibers π f L) (y : Y)
    (x : π ⁻¹' {y}) : hf.fiberHomeomorph y x = f x.1 := by rfl

/-- Applying `f` to the inverse of `fiberHomeomorph` recovers the input. -/
theorem IsBiLipschitzOnFibers.apply_fiberHomeomorph_symm (hf : IsBiLipschitzOnFibers π f L)
    (y : Y) (z : Z) : f ((hf.fiberHomeomorph y).symm z).1 = z :=
  (hf.fiberHomeomorph y).apply_symm_apply z

/-- The fiber homeomorphism `fiberHomeomorph y` is `L`-bi-Lipschitz. -/
theorem IsBiLipschitzOnFibers.biLipschitzWith_fiberHomeomorph (hf : IsBiLipschitzOnFibers π f L)
    (y : Y) : BiLipschitzWith L.toNNReal L.toNNReal (hf.fiberHomeomorph y) :=
  hf.biLipschitzWith_fiber y

/-- The inverse of `fiberHomeomorph y` is `L`-bi-Lipschitz. -/
theorem IsBiLipschitzOnFibers.biLipschitzWith_fiberHomeomorph_symm
    (hf : IsBiLipschitzOnFibers π f L) (y : Y) :
    BiLipschitzWith L.toNNReal L.toNNReal (hf.fiberHomeomorph y).symm :=
  Equiv.biLipschitzWith_symm (e := (hf.fiberHomeomorph y).toEquiv) (hf.biLipschitzWith_fiber y)

end FiberHomeomorph

/-! ### Restricted Projections for Partial Sections -/

section RestrictProj

/-- The restriction of `π : X → Y` to the preimage `π ⁻¹' Y'` of a subset `Y' : Set Y`. -/
def restrictProj {X Y : Type*} (π : X → Y) (Y' : Set Y) : (π ⁻¹' Y') → Y' :=
  fun x ↦ ⟨π x.1, x.2⟩

/-- Definitional unfolding of `restrictProj`. -/
theorem restrictProj_def {X Y : Type*} (π : X → Y) (Y' : Set Y) :
    restrictProj π Y' = fun x : π ⁻¹' Y' ↦ (⟨π x.1, x.2⟩ : Y') := by rfl

/-- Evaluation of `restrictProj` on a point of `π ⁻¹' Y'`. -/
@[simp, grind =]
theorem restrictProj_apply {X Y : Type*} (π : X → Y) (Y' : Set Y) (x : π ⁻¹' Y') :
    restrictProj π Y' x = ⟨π x.1, x.2⟩ := by rfl

/-- A partial intrinsically Lipschitz section `φ : Y' → π ⁻¹' Y'` projects to the identity on
`Y'`. -/
theorem IsIntrinsicallyLipschitz.restrictProj_map {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {Y' : Set Y} {φ : Y' → (π ⁻¹' Y')} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) (y : Y') : π (φ y).1 = y.1 :=
  congrArg Subtype.val (hφ.leftInverse y)

/-- Pointwise fiber comparison in the ambient metric for a partial intrinsically Lipschitz section
on `Y'`. -/
theorem IsIntrinsicallyLipschitz.restrictProj_dist_le {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {Y' : Set Y} {φ : Y' → (π ⁻¹' Y')} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) (y₁ y₂ : Y') {z : X}
    (hz : π z = y₂.1) : dist (φ y₁).1 (φ y₂).1 ≤ L * dist (φ y₁).1 z := by
  have hz' : z ∈ π ⁻¹' Y' := by change π z ∈ Y'; rw [hz]; exact y₂.2
  have h := hφ.dist_le_mul_dist y₁ ⟨z, hz'⟩
  rwa [show restrictProj π Y' ⟨z, hz'⟩ = y₂ from Subtype.ext hz] at h

end RestrictProj

/-! ### Level Sets as Intrinsically Lipschitz Graphs -/

section LevelSetToSection

/-- Every level set `f ⁻¹' {z₀}` of an `L`-Lipschitz map `f : X → Z` that is `L`-bi-Lipschitz on
fibers of `π : X → Y` is the graph of an intrinsically `(1 + L ^ 2)`-Lipschitz section of `π`. -/
theorem exists_section_range_eq_preimage {X Y Z : Type*} [MetricSpace X] [PseudoMetricSpace Z]
    {π : X → Y} {f : X → Z} {L : ℝ} (z₀ : Z)
    (hf_lip : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ L * dist x₁ x₂)
    (hf_fib : IsBiLipschitzOnFibers π f L) :
    ∃ φ : Y → X, IsIntrinsicallyLipschitz π φ (1 + L ^ 2) ∧ Set.range φ = f ⁻¹' {z₀} := by
  let φ : Y → X := fun y ↦ ((hf_fib.fiberHomeomorph y).symm z₀).1
  have hsec : Function.LeftInverse π φ := fun y ↦ ((hf_fib.fiberHomeomorph y).symm z₀).2
  have hfφ : ∀ y : Y, f (φ y) = z₀ := fun y ↦ hf_fib.apply_fiberHomeomorph_symm y z₀
  refine ⟨φ, ?_, ?_⟩
  · rw [isIntrinsicallyLipschitz_iff]
    refine ⟨hsec, by linarith [sq_nonneg L], fun y₁ y₂ ↦ ?_⟩
    have hpos : 0 < 1 + L ^ 2 := by positivity
    rw [← div_le_iff₀' hpos, Metric.le_infDist ⟨φ y₂, hsec y₂⟩]
    intro x₂ hx₂
    rw [div_le_iff₀' hpos]
    have hx₂_eq : π x₂ = π (φ y₂) := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx₂; rw [hx₂, hsec y₂]
    calc
      dist (φ y₁) (φ y₂) ≤ dist (φ y₁) x₂ + dist x₂ (φ y₂) := dist_triangle _ _ _
      _ ≤ dist (φ y₁) x₂ + L * dist (f x₂) (f (φ y₂)) :=
          add_le_add le_rfl (hf_fib.dist_le_mul_of_eq hx₂_eq)
      _ = dist (φ y₁) x₂ + L * dist (f x₂) (f (φ y₁)) := by rw [hfφ y₂, hfφ y₁]
      _ ≤ dist (φ y₁) x₂ + L * (L * dist x₂ (φ y₁)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf_lip x₂ (φ y₁)) hf_fib.pos.le)
      _ = (1 + L ^ 2) * dist (φ y₁) x₂ := by rw [dist_comm x₂ (φ y₁)]; ring
  · ext x
    refine ⟨by rintro ⟨y, rfl⟩; exact hfφ y, fun hx ↦ ⟨π x, dist_le_zero.mp ?_⟩⟩
    calc
      dist (φ (π x)) x ≤ L * dist (f (φ (π x))) (f x) := hf_fib.dist_le_mul_of_eq (hsec (π x))
      _ = 0 := by rw [hfφ (π x), Set.mem_preimage.mp hx, dist_self, mul_zero]

end LevelSetToSection

/-! ### Geodesic Three-Region Piecewise-Lipschitz Criterion -/

section GeodesicPiecewiseLipschitz

private lemma continuous_of_abs_sub_le_mul_dist {X : Type*} [PseudoMetricSpace X]
    {g : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x y : X, |g x - g y| ≤ M * dist x y) :
    Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x y ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ hM]; exact hg x y).continuous

/-- Geodesic three-region piecewise-Lipschitz criterion: if `X` is a geodesic space, `h : X → ℝ`
is continuous, `A : Set X` is closed, `V₁ V₂ : Set X` are disjoint open sets with `Aᶜ = V₁ ∪ V₂`,
`h` is `M`-Lipschitz on `A`, and `h` agrees on `V₁` (resp. `V₂`) with globally `M`-Lipschitz
functions `g₁` (resp. `g₂`), then `h` is globally `M`-Lipschitz on `X`. -/
theorem lipschitz_of_three_regions {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {h g₁ g₂ : X → ℝ} {A V₁ V₂ : Set X} {M : ℝ} (hM : 0 ≤ M) (hh_cont : Continuous h)
    (hA_closed : IsClosed A) (hV₁_open : IsOpen V₁) (hV₂_open : IsOpen V₂)
    (hdisj : Disjoint V₁ V₂) (hcov : Aᶜ = V₁ ∪ V₂)
    (hA_lip : ∀ x ∈ A, ∀ y ∈ A, |h x - h y| ≤ M * dist x y)
    (hg₁_lip : ∀ x y : X, |g₁ x - g₁ y| ≤ M * dist x y)
    (hg₂_lip : ∀ x y : X, |g₂ x - g₂ y| ≤ M * dist x y)
    (hV₁_eq : Set.EqOn h g₁ V₁) (hV₂_eq : Set.EqOn h g₂ V₂) (x y : X) :
    |h x - h y| ≤ M * dist x y := by
  have hg₁_cont := continuous_of_abs_sub_le_mul_dist hM hg₁_lip
  have hg₂_cont := continuous_of_abs_sub_le_mul_dist hM hg₂_lip
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have h_gap : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      (∀ t ∈ Ioo a b, γ t ∉ A) → |h (γ a) - h (γ b)| ≤ M * (b - a) * dist x y := by
    intro a b ha hb hab hdisjA
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hγ_Ioo := hγ.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2))
      have hcov_Ioo : ∀ t ∈ Ioo a b, γ t ∈ V₁ ∪ V₂ := fun t ht ↦
        hcov ▸ Set.mem_compl (hdisjA t ht)
      have hside : (∀ t ∈ Ioo a b, γ t ∈ V₁) ∨ (∀ t ∈ Ioo a b, γ t ∈ V₂) := by
        by_contra hneither
        push Not at hneither
        obtain ⟨⟨t₁, ht₁, ht₁V₁⟩, ⟨t₂, ht₂, ht₂V₂⟩⟩ := hneither
        obtain ⟨t, _, ⟨_, htV₁⟩, ⟨_, htV₂⟩⟩ := isPreconnected_Ioo _ _
          (hγ_Ioo.isOpen_inter_preimage isOpen_Ioo hV₁_open)
          (hγ_Ioo.isOpen_inter_preimage isOpen_Ioo hV₂_open)
          (fun t ht ↦ (hcov_Ioo t ht).imp (fun h1 ↦ ⟨ht, h1⟩) (fun h2 ↦ ⟨ht, h2⟩))
          ⟨t₂, ht₂, ht₂, (hcov_Ioo t₂ ht₂).resolve_right ht₂V₂⟩
          ⟨t₁, ht₁, ht₁, (hcov_Ioo t₁ ht₁).resolve_left ht₁V₁⟩
        exact Set.disjoint_left.mp hdisj htV₁ htV₂
      have h_eq_end : ∀ {g : X → ℝ}, Continuous g →
          (∀ x₁ x₂ : X, |g x₁ - g x₂| ≤ M * dist x₁ x₂) →
          (∀ t ∈ Ioo a b, h (γ t) = g (γ t)) →
          |h (γ a) - h (γ b)| ≤ M * (b - a) * dist x y := by
        intro g hg_cont hg_lip heq
        have hγ_Icc := hγ.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)
        have heq_at : ∀ c ∈ Icc a b, h (γ c) = g (γ c) := fun c hc ↦ by
          have : (𝓝[Ioo a b] c).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
          exact tendsto_nhds_unique
            ((((hh_cont.comp_continuousOn hγ_Icc) c hc).mono_left
              (nhdsWithin_mono c Ioo_subset_Icc_self)).congr'
              (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq))
            (((hg_cont.comp_continuousOn hγ_Icc) c hc).mono_left
              (nhdsWithin_mono c Ioo_subset_Icc_self))
        rw [heq_at a (left_mem_Icc.mpr hab), heq_at b (right_mem_Icc.mpr hab)]
        calc
          |g (γ a) - g (γ b)| ≤ M * dist (γ a) (γ b) := hg_lip (γ a) (γ b)
          _ = M * (|a - b| * dist x y) := by rw [hγ.dist_eq a ha b hb]
          _ = M * (b - a) * dist x y := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), mul_assoc]
      rcases hside with h1 | h2
      · exact h_eq_end hg₁_cont hg₁_lip fun t ht ↦ hV₁_eq (h1 t ht)
      · exact h_eq_end hg₂_cont hg₂_lip fun t ht ↦ hV₂_eq (h2 t ht)
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' A
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · simpa [hγ.source, hγ.target] using h_gap (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one fun t ht htA ↦ by
        have htS : t ∈ S := ⟨Ioo_subset_Icc_self ht, htA⟩; rwa [hS_empty] at htS
  · have hS_closed := hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hA_closed
    have hS_lo : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_hi : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    let p : ℝ := sInf S
    let q : ℝ := sSup S
    have hp : p ∈ S := hS_closed.csInf_mem hS_ne hS_lo
    have hq : q ∈ S := hS_closed.csSup_mem hS_ne hS_hi
    have hpq : p ≤ q := le_csSup hS_hi hp
    have h0p : |h (γ 0) - h (γ p)| ≤ M * (p - 0) * dist x y :=
      h_gap (left_mem_Icc.mpr zero_le_one) hp.1 hp.1.1 fun t ht htA ↦
        ht.2.not_ge (csInf_le hS_lo ⟨⟨ht.1.le, ht.2.le.trans hp.1.2⟩, htA⟩)
    have hpq_est : |h (γ p) - h (γ q)| ≤ M * (q - p) * dist x y := by
      calc
        |h (γ p) - h (γ q)| ≤ M * dist (γ p) (γ q) := hA_lip (γ p) hp.2 (γ q) hq.2
        _ = M * (|p - q| * dist x y) := by rw [hγ.dist_eq p hp.1 q hq.1]
        _ = M * (q - p) * dist x y := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq), mul_assoc]
    have hq1 : |h (γ q) - h (γ 1)| ≤ M * (1 - q) * dist x y :=
      h_gap hq.1 (right_mem_Icc.mpr zero_le_one) hq.1.2 fun t ht htA ↦
        ht.1.not_ge (le_csSup hS_hi ⟨⟨hq.1.1.trans ht.1.le, ht.2.le⟩, htA⟩)
    have htri : |h x - h y| ≤
        |h (γ 0) - h (γ p)| + |h (γ p) - h (γ q)| + |h (γ q) - h (γ 1)| := by
      rw [show h x - h y = (h (γ 0) - h (γ p) + (h (γ p) - h (γ q))) + (h (γ q) - h (γ 1)) by
        rw [hγ.source, hγ.target]; ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith

end GeodesicPiecewiseLipschitz

/-! ### Building-Block Function for Extensions -/

section ExtensionAtom

variable {X : Type*}

/-- Piecewise-linear building-block function with slopes `1, 2, 3` relative to `τ x - τ₀` and
cone threshold `β * δ x`. -/
noncomputable def extensionAtom (τ δ : X → ℝ) (τ₀ β : ℝ) (x : X) : ℝ :=
  if τ x - τ₀ > β * δ x then τ x - τ₀
  else if τ x - τ₀ < -(β * δ x) then 3 * (τ x - τ₀)
  else 2 * (τ x - τ₀) - β * δ x

/-- Definitional unfolding of `extensionAtom`. -/
theorem extensionAtom_def (τ δ : X → ℝ) (τ₀ β : ℝ) :
    extensionAtom τ δ τ₀ β = fun x ↦
      if τ x - τ₀ > β * δ x then τ x - τ₀
      else if τ x - τ₀ < -(β * δ x) then 3 * (τ x - τ₀)
      else 2 * (τ x - τ₀) - β * δ x := by rfl

/-- Pointwise evaluation of `extensionAtom`. -/
theorem extensionAtom_apply (τ δ : X → ℝ) (τ₀ β : ℝ) (x : X) :
    extensionAtom τ δ τ₀ β x =
      if τ x - τ₀ > β * δ x then τ x - τ₀
      else if τ x - τ₀ < -(β * δ x) then 3 * (τ x - τ₀)
      else 2 * (τ x - τ₀) - β * δ x := by rfl

/-- Concave minimum representation of `extensionAtom` whenever `0 ≤ β * δ x`. -/
theorem extensionAtom_eq_min {τ δ : X → ℝ} {τ₀ β : ℝ} {x : X} (h : 0 ≤ β * δ x) :
    extensionAtom τ δ τ₀ β x =
      min (τ x - τ₀) (min (2 * (τ x - τ₀) - β * δ x) (3 * (τ x - τ₀))) := by
  rw [extensionAtom_apply]
  split_ifs with h1 h2
  · exact (min_eq_left (le_min (by linarith) (by linarith))).symm
  · have h_in : min (2 * (τ x - τ₀) - β * δ x) (3 * (τ x - τ₀)) = 3 * (τ x - τ₀) :=
      min_eq_right (by linarith)
    rw [h_in, min_eq_right (by linarith)]
  · push Not at h1 h2
    have h_in : min (2 * (τ x - τ₀) - β * δ x) (3 * (τ x - τ₀)) = 2 * (τ x - τ₀) - β * δ x :=
      min_eq_left (by linarith)
    rw [h_in, min_eq_right (by linarith)]

/-- Value of `extensionAtom` in the upper region `τ x - τ₀ > β * δ x`. -/
theorem extensionAtom_of_gt {τ δ : X → ℝ} {τ₀ β : ℝ} {x : X} (h : β * δ x < τ x - τ₀) :
    extensionAtom τ δ τ₀ β x = τ x - τ₀ := by
  rw [extensionAtom_apply]; split_ifs <;> linarith

/-- Value of `extensionAtom` in the lower region `τ x - τ₀ < -(β * δ x)` when `0 ≤ β * δ x`. -/
theorem extensionAtom_of_lt {τ δ : X → ℝ} {τ₀ β : ℝ} {x : X} (hnonneg : 0 ≤ β * δ x)
    (h : τ x - τ₀ < -(β * δ x)) : extensionAtom τ δ τ₀ β x = 3 * (τ x - τ₀) := by
  rw [extensionAtom_apply]; split_ifs <;> linarith

/-- Value of `extensionAtom` inside the cone `|τ x - τ₀| ≤ β * δ x`. -/
theorem extensionAtom_of_abs_le {τ δ : X → ℝ} {τ₀ β : ℝ} {x : X} (h : |τ x - τ₀| ≤ β * δ x) :
    extensionAtom τ δ τ₀ β x = 2 * (τ x - τ₀) - β * δ x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  rw [extensionAtom_apply]; split_ifs <;> linarith

/-- `extensionAtom` vanishes at a point where `τ x₀ = τ₀` and `δ x₀ = 0`. -/
theorem extensionAtom_self {τ δ : X → ℝ} {τ₀ β : ℝ} {x₀ : X} (hτ : τ x₀ = τ₀) (hδ : δ x₀ = 0) :
    extensionAtom τ δ τ₀ β x₀ = 0 := by
  rw [extensionAtom_of_abs_le] <;> simp [hτ, hδ]

/-- `extensionAtom` is nonpositive whenever `2 * |τ x - τ₀| ≤ β * δ x`. -/
theorem extensionAtom_nonpos_of_two_mul_abs_le {τ δ : X → ℝ} {τ₀ β : ℝ} {x : X}
    (h : 2 * |τ x - τ₀| ≤ β * δ x) : extensionAtom τ δ τ₀ β x ≤ 0 := by
  rw [extensionAtom_eq_min ((mul_nonneg (by norm_num) (abs_nonneg _)).trans h)]
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [le_abs_self (τ x - τ₀)]))

/-- Continuity of `extensionAtom` when `τ` and `δ` are continuous and `0 ≤ β * δ x`. -/
theorem extensionAtom_continuous [TopologicalSpace X] {τ δ : X → ℝ} {τ₀ β : ℝ}
    (hτ : Continuous τ) (hδ : Continuous δ) (hnonneg : ∀ x : X, 0 ≤ β * δ x) :
    Continuous (extensionAtom τ δ τ₀ β) := by
  rw [show extensionAtom τ δ τ₀ β =
      fun x ↦ min (τ x - τ₀) (min (2 * (τ x - τ₀) - β * δ x) (3 * (τ x - τ₀))) from
    funext fun x ↦ extensionAtom_eq_min (hnonneg x)]
  fun_prop

/-- Along points where `δ` is constant and `β * δ ≥ 0`, `extensionAtom` grows monotonically with
`τ` with slopes between `1` and `3`. -/
theorem extensionAtom_fiber_bounds {τ δ : X → ℝ} {τ₀ β : ℝ} {x₁ x₂ : X}
    (hδ : δ x₁ = δ x₂) (hnonneg : 0 ≤ β * δ x₁) (hτ : τ x₁ ≤ τ x₂) :
    τ x₂ - τ x₁ ≤ extensionAtom τ δ τ₀ β x₂ - extensionAtom τ δ τ₀ β x₁ ∧
      extensionAtom τ δ τ₀ β x₂ - extensionAtom τ δ τ₀ β x₁ ≤ 3 * (τ x₂ - τ x₁) := by
  set t₁ : ℝ := τ x₁ - τ₀; set t₂ : ℝ := τ x₂ - τ₀; set c : ℝ := β * δ x₁
  have ht : t₁ ≤ t₂ := sub_le_sub_right hτ τ₀
  rw [extensionAtom_eq_min hnonneg,
    show extensionAtom τ δ τ₀ β x₂ = min t₂ (min (2 * t₂ - c) (3 * t₂)) by
      simpa [t₂, c, hδ] using extensionAtom_eq_min (τ := τ) (δ := δ) (τ₀ := τ₀) (β := β) (x := x₂)
        (hδ ▸ hnonneg)]
  set g₁ : ℝ := min t₁ (min (2 * t₁ - c) (3 * t₁))
  set g₂ : ℝ := min t₂ (min (2 * t₂ - c) (3 * t₂))
  have hlo : g₁ + (t₂ - t₁) ≤ g₂ := le_min
    (by linarith [min_le_left t₁ (min (2 * t₁ - c) (3 * t₁))])
    (le_min (by linarith [(min_le_right t₁ _).trans (min_le_left (2 * t₁ - c) (3 * t₁))])
      (by linarith [(min_le_right t₁ _).trans (min_le_right (2 * t₁ - c) (3 * t₁))]))
  have hhi : g₂ ≤ g₁ + 3 * (t₂ - t₁) := by
    change g₂ ≤ min t₁ (min (2 * t₁ - c) (3 * t₁)) + 3 * (t₂ - t₁)
    rw [min_add, min_add]
    exact le_min (by linarith [min_le_left t₂ (min (2 * t₂ - c) (3 * t₂))])
      (le_min (by linarith [(min_le_right t₂ _).trans (min_le_left (2 * t₂ - c) (3 * t₂))])
        (by linarith [(min_le_right t₂ _).trans (min_le_right (2 * t₂ - c) (3 * t₂))]))
  have hdiff : t₂ - t₁ = τ x₂ - τ x₁ := by dsimp [t₁, t₂]; ring
  constructor <;> linarith

/-- Global Lipschitz bound for `extensionAtom` on a geodesic space when `δ` is `k`-Lipschitz on
the cone `{x | |τ x - τ₀| ≤ β * δ x}`. -/
theorem extensionAtom_lipschitz [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {τ δ : X → ℝ} {τ₀ β k : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂)
    (hδ_cont : Continuous δ) (hδ_nonneg : ∀ x : X, 0 ≤ δ x)
    (hδ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ₀| ≤ β * δ x₁ → |τ x₂ - τ₀| ≤ β * δ x₂ →
      |δ x₁ - δ x₂| ≤ k * dist x₁ x₂) (x y : X) :
    |extensionAtom τ δ τ₀ β x - extensionAtom τ δ τ₀ β y| ≤
      max (3 * k) (2 * k + β * k) * dist x y := by
  have hτ_cont := continuous_of_abs_sub_le_mul_dist hk hτ_lip
  have hnonneg : ∀ z : X, 0 ≤ β * δ z := fun z ↦ mul_nonneg hβ (hδ_nonneg z)
  set M : ℝ := max (3 * k) (2 * k + β * k)
  let A : Set X := {z : X | |τ z - τ₀| ≤ β * δ z}
  let V₁ : Set X := {z : X | β * δ z < τ z - τ₀}
  let V₂ : Set X := {z : X | τ z - τ₀ < -(β * δ z)}
  refine lipschitz_of_three_regions (A := A) (V₁ := V₁) (V₂ := V₂)
    (g₁ := fun z ↦ τ z - τ₀) (g₂ := fun z ↦ 3 * (τ z - τ₀))
    (le_trans (by linarith) (le_max_left _ _))
    (extensionAtom_continuous hτ_cont hδ_cont hnonneg)
    (isClosed_le (continuous_abs.comp (hτ_cont.sub continuous_const))
      (continuous_const.mul hδ_cont))
    (isOpen_lt (continuous_const.mul hδ_cont) (hτ_cont.sub continuous_const))
    (isOpen_lt (hτ_cont.sub continuous_const) (continuous_const.mul hδ_cont).neg) ?_ ?_ ?_ ?_ ?_
    (fun _ hz ↦ extensionAtom_of_gt hz) (fun z hz ↦ extensionAtom_of_lt (hnonneg z) hz) x y
  · exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      have := hnonneg z; dsimp [V₁, V₂] at hz₁ hz₂; linarith
  · ext z
    simp only [A, V₁, V₂, mem_compl_iff, mem_ofPred_eq, mem_union, not_le, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith);
      exact Or.inl h; exact Or.inr (by linarith)]
  · intro x₁ hx₁ x₂ hx₂
    rw [extensionAtom_of_abs_le hx₁, extensionAtom_of_abs_le hx₂,
      show (2 * (τ x₁ - τ₀) - β * δ x₁) - (2 * (τ x₂ - τ₀) - β * δ x₂) =
        2 * (τ x₁ - τ x₂) - β * (δ x₁ - δ x₂) by ring]
    have h1 := mul_le_mul_of_nonneg_left (hτ_lip x₁ x₂) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left (hδ_lip x₁ x₂ hx₁ hx₂) hβ
    have h3 : |2 * (τ x₁ - τ x₂) - β * (δ x₁ - δ x₂)| ≤
        2 * |τ x₁ - τ x₂| + β * |δ x₁ - δ x₂| := by
      simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hβ] using
        abs_sub (2 * (τ x₁ - τ x₂)) (β * (δ x₁ - δ x₂))
    have h4 := mul_le_mul_of_nonneg_right (le_max_right (3 * k) (2 * k + β * k))
      (dist_nonneg (x := x₁) (y := x₂))
    linarith
  · intro x₁ x₂
    rw [show (τ x₁ - τ₀) - (τ x₂ - τ₀) = τ x₁ - τ x₂ by ring]
    exact (hτ_lip x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) dist_nonneg)
  · intro x₁ x₂
    rw [show 3 * (τ x₁ - τ₀) - 3 * (τ x₂ - τ₀) = 3 * (τ x₁ - τ x₂) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := mul_le_mul_of_nonneg_left (hτ_lip x₁ x₂) (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (3 * k) (2 * k + β * k))
      (dist_nonneg (x := x₁) (y := x₂))
    linarith

end ExtensionAtom

/-! ### Extensions of Partial Intrinsically Lipschitz Sections -/

section ExtensionTheorem

variable {X Y : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y]
variable {π : X → Y} {k L : ℝ} {τ : X → ℝ} {Y' : Set Y} {φ : Y' → (π ⁻¹' Y')}

/-- Extension theorem for partial intrinsically Lipschitz sections on a geodesic metric space:
given an open quotient map `π : X → Y`, a fiber bi-Lipschitz coordinate `τ : X → ℝ` whose level
sets are graphs of intrinsically `k`-Lipschitz sections `φ_level τ₀`, and a continuous
`k_ρ`-bi-Lipschitz distance surrogate `ρ` whose cone distance functions
`x ↦ ρ x₀ (φ_level τ₀ (π x))` are `k`-Lipschitz on `{|τ - τ₀| ≤ 2 k k_ρ L δ}`, every partial
intrinsically `L`-Lipschitz section `φ : Y' → π ⁻¹' Y'` has its graph contained in `f ⁻¹' {0}` for
a `K`-Lipschitz map `f : X → ℝ` that is `K`-bi-Lipschitz on fibers, with
`K = 2 * k * (k * k_ρ * L + 2)`. -/
theorem exists_extension_levelSet_of_cone (hπ : IsOpenQuotientMap π)
    {k_ρ : ℝ} (hk_ρ : 1 ≤ k_ρ) {ρ : X → X → ℝ} (hρ_cont : ∀ x₀ : X, Continuous (ρ x₀))
    (hρ_bilip : ∀ x y : X, k_ρ⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ k_ρ * dist x y)
    (hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂)
    (hτ_fib : IsBiLipschitzOnFibers π τ k) (φ_level : ℝ → Y → X)
    (hlevel_ils : ∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) k)
    (hlevel_range : ∀ τ₀ : ℝ, Set.range (φ_level τ₀) = τ ⁻¹' {τ₀})
    (hδ_lip : ∀ (τ₀ : ℝ) (x₀ : X), τ x₀ = τ₀ → ∀ x₁ x₂ : X,
      |τ x₁ - τ₀| ≤ 2 * k * k_ρ * L * ρ x₀ (φ_level τ₀ (π x₁)) →
      |τ x₂ - τ₀| ≤ 2 * k * k_ρ * L * ρ x₀ (φ_level τ₀ (π x₂)) →
      |ρ x₀ (φ_level τ₀ (π x₁)) - ρ x₀ (φ_level τ₀ (π x₂))| ≤ k * dist x₁ x₂)
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) :
    ∃ f : X → ℝ,
      (∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ 2 * k * (k * k_ρ * L + 2) * dist x₁ x₂) ∧
      IsBiLipschitzOnFibers π f (2 * k * (k * k_ρ * L + 2)) ∧
      Set.range (fun y : Y' ↦ (φ y : X)) ⊆ f ⁻¹' {0} := by
  have hk := hτ_fib.one_le; have hk_pos := hτ_fib.pos
  have hk_ρ_pos : 0 < k_ρ := zero_lt_one.trans_le hk_ρ
  have hL := hφ.one_le
  set β : ℝ := 2 * k * k_ρ * L; set K : ℝ := 2 * k * (k * k_ρ * L + 2)
  have hβ_nonneg : 0 ≤ β := by positivity
  have hkkρ : 1 ≤ k * k_ρ := by nlinarith
  have hkkρL : 1 ≤ k * k_ρ * L := by nlinarith
  have hk_le_K : k ≤ K := by dsimp [K]; nlinarith
  have h3k_le_K : 3 * k ≤ K := by dsimp [K]; nlinarith
  have hM_le_K : max (3 * k) (2 * k + β * k) ≤ K := max_le h3k_le_K (by dsimp [β, K]; nlinarith)
  rcases Y'.eq_empty_or_nonempty with rfl | hY'_ne
  · exact ⟨τ, fun x₁ x₂ ↦ (hτ_lip x₁ x₂).trans (mul_le_mul_of_nonneg_right hk_le_K dist_nonneg),
      hτ_fib.mono hk_le_K, by rintro _ ⟨⟨_, hy⟩, _⟩; exact hy.elim⟩
  · have : Nonempty Y' := hY'_ne.to_subtype
    let δ : Y' → X → ℝ := fun y z ↦ ρ (φ y).1 (φ_level (τ (φ y).1) (π z))
    let atom : Y' → X → ℝ := fun y ↦ extensionAtom τ (δ y) (τ (φ y).1) β
    have hδ_nonneg : ∀ (y : Y') (z : X), 0 ≤ δ y z := fun y z ↦
      (mul_nonneg (inv_nonneg.mpr hk_ρ_pos.le) dist_nonneg).trans (hρ_bilip _ _).1
    have hδ_cont : ∀ y : Y', Continuous (δ y) := fun y ↦
      (hρ_cont (φ y).1).comp (((hlevel_ils (τ (φ y).1)).continuous hπ).comp hπ.continuous)
    have hδ_self : ∀ y : Y', δ y (φ y).1 = 0 := fun y ↦ by
      have hfix : φ_level (τ (φ y).1) (π (φ y).1) = (φ y).1 :=
        (hlevel_ils (τ (φ y).1)).mem_range_iff.mp (by rw [hlevel_range]; exact rfl)
      have hb := hρ_bilip (φ y).1 (φ y).1
      rw [dist_self, mul_zero, mul_zero] at hb
      change ρ (φ y).1 (φ_level (τ (φ y).1) (π (φ y).1)) = 0
      rw [hfix]; exact le_antisymm hb.2 hb.1
    have hatom_lip : ∀ (y : Y') (x₁ x₂ : X), |atom y x₁ - atom y x₂| ≤ K * dist x₁ x₂ :=
      fun y x₁ x₂ ↦ (extensionAtom_lipschitz hk_pos.le hβ_nonneg hτ_lip (hδ_cont y) (hδ_nonneg y)
        (hδ_lip (τ (φ y).1) (φ y).1 rfl) x₁ x₂).trans
        (mul_le_mul_of_nonneg_right hM_le_K dist_nonneg)
    have hatom_nonpos : ∀ y₁ y₂ : Y', atom y₁ (φ y₂).1 ≤ 0 := fun y₁ y₂ ↦ by
      refine extensionAtom_nonpos_of_two_mul_abs_le ?_
      have hdist_φ := hφ.restrictProj_dist_le y₁ y₂ (z := φ_level (τ (φ y₁).1) (π (φ y₂).1))
        (by rw [(hlevel_ils (τ (φ y₁).1)).leftInverse, hφ.restrictProj_map y₂])
      have hdist_ρ : dist (φ y₁).1 (φ_level (τ (φ y₁).1) (π (φ y₂).1)) ≤ k_ρ * δ y₁ (φ y₂).1 :=
        (inv_mul_le_iff₀ hk_ρ_pos).mp (hρ_bilip _ _).1
      calc
        2 * |τ (φ y₂).1 - τ (φ y₁).1| ≤ 2 * (k * dist (φ y₂).1 (φ y₁).1) :=
            mul_le_mul_of_nonneg_left (hτ_lip _ _) (by norm_num)
        _ = 2 * k * dist (φ y₁).1 (φ y₂).1 := by rw [dist_comm]; ring
        _ ≤ 2 * k * (L * (k_ρ * δ y₁ (φ y₂).1)) := mul_le_mul_of_nonneg_left
            (hdist_φ.trans (mul_le_mul_of_nonneg_left hdist_ρ hφ.pos.le)) (by positivity)
        _ = β * δ y₁ (φ y₂).1 := by dsimp [β]; ring
    let f : X → ℝ := fun x ↦ ⨆ y : Y', atom y x
    have hf_bdd : ∀ x : X, BddAbove (Set.range fun y : Y' ↦ atom y x) := fun x ↦ by
      obtain ⟨y₀⟩ := ‹Nonempty Y'›
      refine ⟨K * dist x (φ y₀).1, ?_⟩
      rintro _ ⟨y, rfl⟩
      linarith [hatom_nonpos y y₀, hatom_lip y x (φ y₀).1,
        le_abs_self (atom y x - atom y (φ y₀).1)]
    have hf_lip : ∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ K * dist x₁ x₂ := by
      have hhalf : ∀ x₁ x₂ : X, f x₁ - f x₂ ≤ K * dist x₁ x₂ := fun x₁ x₂ ↦
        sub_le_iff_le_add'.mpr (ciSup_le fun y ↦ by
          linarith [le_ciSup (hf_bdd x₂) y, hatom_lip y x₁ x₂,
            le_abs_self (atom y x₁ - atom y x₂)])
      exact fun x₁ x₂ ↦
        abs_sub_le_iff.mpr ⟨hhalf x₁ x₂, by simpa only [dist_comm] using hhalf x₂ x₁⟩
    have hf_fiber_mono : ∀ {y : Y} {x₁ x₂ : X}, x₁ ∈ π ⁻¹' {y} → x₂ ∈ π ⁻¹' {y} →
        τ x₁ ≤ τ x₂ → τ x₂ - τ x₁ ≤ f x₂ - f x₁ ∧ f x₂ - f x₁ ≤ 3 * (τ x₂ - τ x₁) := by
      intro y x₁ x₂ hx₁ hx₂ hτ_le
      have hb : ∀ y' : Y', τ x₂ - τ x₁ ≤ atom y' x₂ - atom y' x₁ ∧
          atom y' x₂ - atom y' x₁ ≤ 3 * (τ x₂ - τ x₁) := fun y' ↦
        extensionAtom_fiber_bounds (by dsimp [δ]; rw [hx₁.trans hx₂.symm])
          (mul_nonneg hβ_nonneg (hδ_nonneg y' x₁)) hτ_le
      have h1 : f x₁ ≤ f x₂ - (τ x₂ - τ x₁) := ciSup_le fun y' ↦ by
        linarith [(hb y').1, le_ciSup (hf_bdd x₂) y']
      have h2 : f x₂ ≤ f x₁ + 3 * (τ x₂ - τ x₁) := ciSup_le fun y' ↦ by
        linarith [(hb y').2, le_ciSup (hf_bdd x₁) y']
      exact ⟨by linarith, by linarith⟩
    have hf_cont := continuous_of_abs_sub_le_mul_dist (hk_pos.le.trans hk_le_K) hf_lip
    refine ⟨f, hf_lip, ⟨hk.trans hk_le_K, fun y ↦ ⟨?_, ?_⟩⟩, ?_⟩
    · intro c
      let e : (π ⁻¹' {y}) ≃ₜ ℝ := hτ_fib.fiberHomeomorph y
      let g : ℝ → ℝ := fun t ↦ f (e.symm t).1
      have hg_cont : Continuous g := hf_cont.comp (continuous_subtype_val.comp e.symm.continuous)
      have hg_mono : ∀ {s t : ℝ}, s ≤ t → t - s ≤ g t - g s := fun {s t} hst ↦ by
        have hτe : ∀ r : ℝ, τ (e.symm r).1 = r := fun r ↦ hτ_fib.apply_fiberHomeomorph_symm y r
        simpa only [g, hτe] using (hf_fiber_mono (e.symm s).2 (e.symm t).2 (by rwa [hτe, hτe])).1
      have hc_mem : c ∈ Icc (g (min 0 (c - g 0))) (g (max 0 (c - g 0))) :=
        ⟨by linarith [hg_mono (min_le_left 0 (c - g 0)), min_le_right 0 (c - g 0)],
         by linarith [hg_mono (le_max_left 0 (c - g 0)), le_max_right 0 (c - g 0)]⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc
        ((min_le_left 0 (c - g 0)).trans (le_max_left _ _)) hg_cont.continuousOn hc_mem
      exact ⟨e.symm t, ht⟩
    · intro x₁ hx₁ x₂ hx₂
      have hord : ∀ {a b : X}, a ∈ π ⁻¹' {y} → b ∈ π ⁻¹' {y} → τ a ≤ τ b →
          |τ a - τ b| ≤ |f a - f b| ∧ |f a - f b| ≤ 3 * |τ a - τ b| := fun {a b} ha hb hle ↦ by
        obtain ⟨h1, h2⟩ := hf_fiber_mono ha hb hle
        rw [abs_sub_comm (τ a), abs_of_nonneg (sub_nonneg.mpr hle),
          abs_sub_comm (f a), abs_of_nonneg (by linarith)]
        exact ⟨h1, h2⟩
      have habs : |τ x₁ - τ x₂| ≤ |f x₁ - f x₂| ∧ |f x₁ - f x₂| ≤ 3 * |τ x₁ - τ x₂| :=
        (le_total (τ x₁) (τ x₂)).elim (hord hx₁ hx₂)
          (fun h ↦ by simpa only [abs_sub_comm] using hord hx₂ hx₁ h)
      rw [Real.dist_eq]
      have hτ_lo := hτ_fib.inv_mul_dist_le hx₁ hx₂
      have hτ_hi := hτ_fib.dist_le_mul hx₁ hx₂
      rw [Real.dist_eq] at hτ_lo hτ_hi
      refine ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hk_pos hk_le_K) dist_nonneg).trans
        (hτ_lo.trans habs.1), ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hτ_hi (by norm_num : (0 : ℝ) ≤ 3)
      have h2 := mul_le_mul_of_nonneg_right h3k_le_K (dist_nonneg (x := x₁) (y := x₂))
      linarith [habs.2]
    · rintro _ ⟨y, rfl⟩
      change f (φ y).1 = 0
      refine le_antisymm (ciSup_le fun y' ↦ hatom_nonpos y' y) ?_
      linarith [le_ciSup (hf_bdd (φ y).1) y, extensionAtom_self (τ := τ) (δ := δ y)
        (τ₀ := τ (φ y).1) (β := β) rfl (hδ_self y)]

/-- Global extension corollary: under the hypotheses of `exists_extension_levelSet_of_cone`, every
partially defined intrinsically `L`-Lipschitz section `φ : Y' → π ⁻¹' Y'` extends to a global
intrinsically `(1 + (2 * k * (k * k_ρ * L + 2)) ^ 2)`-Lipschitz section `φ_ext : Y → X`. -/
theorem exists_global_extension_of_partial (hπ : IsOpenQuotientMap π)
    {k_ρ : ℝ} (hk_ρ : 1 ≤ k_ρ) {ρ : X → X → ℝ} (hρ_cont : ∀ x₀ : X, Continuous (ρ x₀))
    (hρ_bilip : ∀ x y : X, k_ρ⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ k_ρ * dist x y)
    (hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂)
    (hτ_fib : IsBiLipschitzOnFibers π τ k) (φ_level : ℝ → Y → X)
    (hlevel_ils : ∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) k)
    (hlevel_range : ∀ τ₀ : ℝ, Set.range (φ_level τ₀) = τ ⁻¹' {τ₀})
    (hδ_lip : ∀ (τ₀ : ℝ) (x₀ : X), τ x₀ = τ₀ → ∀ x₁ x₂ : X,
      |τ x₁ - τ₀| ≤ 2 * k * k_ρ * L * ρ x₀ (φ_level τ₀ (π x₁)) →
      |τ x₂ - τ₀| ≤ 2 * k * k_ρ * L * ρ x₀ (φ_level τ₀ (π x₂)) →
      |ρ x₀ (φ_level τ₀ (π x₁)) - ρ x₀ (φ_level τ₀ (π x₂))| ≤ k * dist x₁ x₂)
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) :
    ∃ φ_ext : Y → X,
      IsIntrinsicallyLipschitz π φ_ext (1 + (2 * k * (k * k_ρ * L + 2)) ^ 2) ∧
      Set.range (fun y : Y' ↦ (φ y : X)) ⊆ Set.range φ_ext ∧
      ∀ y : Y', φ_ext y.1 = (φ y).1 := by
  obtain ⟨f, hf_lip, hf_fib, hsub⟩ := exists_extension_levelSet_of_cone hπ hk_ρ hρ_cont hρ_bilip
    hτ_lip hτ_fib φ_level hlevel_ils hlevel_range hδ_lip hφ
  obtain ⟨φ_ext, hφ_ext, hrange⟩ := exists_section_range_eq_preimage (0 : ℝ)
    (fun x₁ x₂ ↦ by simpa only [Real.dist_eq] using hf_lip x₁ x₂) hf_fib
  have hgraph : Set.range (fun y : Y' ↦ (φ y : X)) ⊆ Set.range φ_ext := hrange.symm ▸ hsub
  refine ⟨φ_ext, hφ_ext, hgraph, fun y ↦ ?_⟩
  rw [← hφ.restrictProj_map y]
  exact hφ_ext.mem_range_iff.mp (hgraph ⟨y, rfl⟩)

/-- Specialization of `exists_extension_levelSet_of_cone` to the ambient distance `ρ = dist`
(`k_ρ = 1`), yielding the constant `K = 2 * k * (L * k + 2)`. -/
theorem exists_extension_levelSet_of_dist (hπ : IsOpenQuotientMap π)
    (hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂)
    (hτ_fib : IsBiLipschitzOnFibers π τ k) (φ_level : ℝ → Y → X)
    (hlevel_ils : ∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) k)
    (hlevel_range : ∀ τ₀ : ℝ, Set.range (φ_level τ₀) = τ ⁻¹' {τ₀})
    (hδ_lip : ∀ (τ₀ : ℝ) (x₀ : X), τ x₀ = τ₀ → ∀ x₁ x₂ : X,
      |τ x₁ - τ₀| ≤ 2 * k * L * dist x₀ (φ_level τ₀ (π x₁)) →
      |τ x₂ - τ₀| ≤ 2 * k * L * dist x₀ (φ_level τ₀ (π x₂)) →
      |dist x₀ (φ_level τ₀ (π x₁)) - dist x₀ (φ_level τ₀ (π x₂))| ≤ k * dist x₁ x₂)
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) :
    ∃ f : X → ℝ,
      (∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ 2 * k * (L * k + 2) * dist x₁ x₂) ∧
      IsBiLipschitzOnFibers π f (2 * k * (L * k + 2)) ∧
      Set.range (fun y : Y' ↦ (φ y : X)) ⊆ f ⁻¹' {0} := by
  have h := exists_extension_levelSet_of_cone (k_ρ := 1) (ρ := dist) hπ le_rfl
    (fun _ ↦ continuous_const.dist continuous_id) (fun _ _ ↦ by simp) hτ_lip hτ_fib φ_level
    hlevel_ils hlevel_range
    (fun τ₀ x₀ hx₀ x₁ x₂ h1 h2 ↦ hδ_lip τ₀ x₀ hx₀ x₁ x₂
      (by simpa only [mul_one] using h1) (by simpa only [mul_one] using h2)) hφ
  rwa [show 2 * k * (k * 1 * L + 2) = 2 * k * (L * k + 2) by ring] at h

/-- Specialization of `exists_extension_levelSet_of_cone` to a symmetric distance function
`ρ : X → X → ℝ` satisfying the triangle inequality and `k`-bi-Lipschitz equivalent to `dist`,
deducing continuity of `ρ` automatically and yielding constant `K = 2 * k * (k ^ 2 * L + 2)`. -/
theorem exists_extension_levelSet_of_equiv_dist (hπ : IsOpenQuotientMap π)
    {ρ : X → X → ℝ} (hρ_symm : ∀ x y : X, ρ x y = ρ y x)
    (hρ_tri : ∀ x y z : X, ρ x z ≤ ρ x y + ρ y z)
    (hρ_bilip : ∀ x y : X, k⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ k * dist x y)
    (hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂)
    (hτ_fib : IsBiLipschitzOnFibers π τ k) (φ_level : ℝ → Y → X)
    (hlevel_ils : ∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) k)
    (hlevel_range : ∀ τ₀ : ℝ, Set.range (φ_level τ₀) = τ ⁻¹' {τ₀})
    (hδ_lip : ∀ (τ₀ : ℝ) (x₀ : X), τ x₀ = τ₀ → ∀ x₁ x₂ : X,
      |τ x₁ - τ₀| ≤ 2 * k ^ 2 * L * ρ x₀ (φ_level τ₀ (π x₁)) →
      |τ x₂ - τ₀| ≤ 2 * k ^ 2 * L * ρ x₀ (φ_level τ₀ (π x₂)) →
      |ρ x₀ (φ_level τ₀ (π x₁)) - ρ x₀ (φ_level τ₀ (π x₂))| ≤ k * dist x₁ x₂)
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) :
    ∃ f : X → ℝ,
      (∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ 2 * k * (k ^ 2 * L + 2) * dist x₁ x₂) ∧
      IsBiLipschitzOnFibers π f (2 * k * (k ^ 2 * L + 2)) ∧
      Set.range (fun y : Y' ↦ (φ y : X)) ⊆ f ⁻¹' {0} := by
  have hρ_cont : ∀ x₀ : X, Continuous (ρ x₀) := fun x₀ ↦
    continuous_of_abs_sub_le_mul_dist hτ_fib.pos.le fun z₁ z₂ ↦ abs_sub_le_iff.mpr
      ⟨by linarith [hρ_tri x₀ z₂ z₁, hρ_symm z₁ z₂, (hρ_bilip z₁ z₂).2],
       by linarith [hρ_tri x₀ z₁ z₂, (hρ_bilip z₁ z₂).2]⟩
  have hβ_eq : 2 * k * k * L = 2 * k ^ 2 * L := by ring
  have h := exists_extension_levelSet_of_cone (k_ρ := k) hπ hτ_fib.one_le hρ_cont hρ_bilip
    hτ_lip hτ_fib φ_level hlevel_ils hlevel_range
    (fun τ₀ x₀ hx₀ x₁ x₂ h1 h2 ↦ hδ_lip τ₀ x₀ hx₀ x₁ x₂
      (by rwa [← hβ_eq]) (by rwa [← hβ_eq])) hφ
  rwa [show 2 * k * (k * k * L + 2) = 2 * k * (k ^ 2 * L + 2) by ring] at h

end ExtensionTheorem

end Papers.arxiv_2205_02086
