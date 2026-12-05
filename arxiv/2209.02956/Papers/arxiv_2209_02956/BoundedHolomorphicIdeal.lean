module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   D. Ruiz-Casternado, "On composition ideals and dual ideals of bounded holomorphic mappings",
   arXiv:2209.02956, https://arxiv.org/abs/2209.02956. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachIdeal.Basic
public import PaperLib.Analysis.BanachIdeal.MujicaLinearization

/-!
# Ideals and Composition Ideals of Bounded Holomorphic Mappings

Formalizes Sections 1 and 2 of M. G. Cabrera-Padilla, A. Jiménez-Vargas, and D. Ruiz-Casternado,
*On composition ideals and dual ideals of bounded holomorphic mappings* (`arXiv:2209.02956`):

## Main declarations

* `Papers.arxiv_2209_02956.mujica_linearization_theorem`: Mujica's linearization theorem for
  bounded holomorphic mappings.
* `Papers.arxiv_2209_02956.HolomorphicIdeal`,
  `Papers.arxiv_2209_02956.BoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.NormedBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.NormedBoundedHolomorphicIdeal.Carrier`,
  `Papers.arxiv_2209_02956.BanachBoundedHolomorphicIdeal`: ideals of holomorphic and bounded
  holomorphic mappings and their closed, injective, surjective, normed, and Banach variants.
* `Papers.arxiv_2209_02956.compBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.compBoundedHolomorphicNorm`: composition ideal $\mathcal{I} \circ
  \mathcal{H}^\infty$ and its factorization infimum norm.
* `Papers.arxiv_2209_02956.mem_compBoundedHolomorphicIdeal_iff_linearization_mem`,
  `Papers.arxiv_2209_02956.compBoundedHolomorphicNorm_eq_opNorm_linearization`,
  `Papers.arxiv_2209_02956.compBoundedHolomorphicNorm_attained_mujica`,
  `Papers.arxiv_2209_02956.compBoundedHolomorphicLinearEquiv`,
  `Papers.arxiv_2209_02956.compBoundedHolomorphicLinearIsometryEquiv`: linearization
  characterization, infimum attainment at Mujica's factorization $T_f \circ g_U$, and isometric
  isomorphism $(\mathcal{I} \circ \mathcal{H}^\infty)(U, F) \simeq_{\mathrm{li}}
  \mathcal{I}(\mathcal{G}^\infty(U), F)$.
* `Papers.arxiv_2209_02956.compBoundedHolomorphicIdeal_isClosed`,
  `Papers.arxiv_2209_02956.compNormedBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.compBanachBoundedHolomorphicIdeal`: permanence of closedness,
  normed, and Banach structures under composition.
* `Papers.arxiv_2209_02956.component_le_of_compBoundedHolomorphicIdeal_le`,
  `Papers.arxiv_2209_02956.component_eq_top_of_compBoundedHolomorphicIdeal_eq_top`,
  `Papers.arxiv_2209_02956.compBoundedHolomorphicIdeal_eq_top_of_id_mem`: comparison and
  saturation properties of composition ideals (Proposition 2.6).
* `Papers.arxiv_2209_02956.compBoundedHolomorphicIdeal_nonvacuity_witness`: unconditional
  non-degenerate witness on the open unit disc in $\mathcal{K} \circ \mathcal{H}^\infty$.

## Source correspondence

* `main.tex` (`arXiv:2209.02956`, Sections 1–2):
  *  — `mujica_linearization_theorem`.
  *  — `HolomorphicIdeal`, `BoundedHolomorphicIdeal`,
    `NormedBoundedHolomorphicIdeal`, `BanachBoundedHolomorphicIdeal`.
  *  — `compBoundedHolomorphicIdeal`, `compBoundedHolomorphicNorm`.
  *  — `mem_compBoundedHolomorphicIdeal_iff_linearization_mem`,
    `compBoundedHolomorphicNorm_eq_opNorm_linearization`,
    `compBoundedHolomorphicNorm_attained_mujica`, `compBoundedHolomorphicLinearEquiv`,
    `compBoundedHolomorphicLinearIsometryEquiv`.
  *  — `compBoundedHolomorphicIdeal_isClosed`,
    `compNormedBoundedHolomorphicIdeal`, `compBanachBoundedHolomorphicIdeal`.
  * Proposition 2.6 — `component_le_of_compBoundedHolomorphicIdeal_le`,
    `component_eq_top_of_compBoundedHolomorphicIdeal_eq_top`,
    `compBoundedHolomorphicIdeal_eq_top_of_id_mem`.
  * Non-vacuity witness — `compBoundedHolomorphicIdeal_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace
open TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2209_02956

/-! ### Section 1: Mujica's Linearization Theorem -/

/-- Mujica's linearization theorem: for an open subset `U` of a complex Banach
space `E`, (1) `H^∞(U)` is isometrically isomorphic to `G^∞(U)^*` via `predualDualEquiv U`,
(2) `mujicaMap U` is bounded holomorphic with image in the unit sphere of `G^∞(U)`,
(3) every `f ∈ H^∞(U, F)` into a complex Banach space `F` factors uniquely as `T_f ∘ g_U` with
`‖T_f‖ = ‖f‖`, and (4) `f ↦ T_f` is an isometric isomorphism onto `G^∞(U) →L[ℂ] F`. -/
theorem mujica_linearization_theorem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Opens E) :
    Function.Bijective (predualDualEquiv U) ∧
      Set.range (mujicaMap U : U →ᵇ geometricPredual U) ⊆ Metric.sphere 0 1 ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F],
        (∀ f : boundedHolomorphicFunctions F U,
          postcomp (linearization (U := U) f) (mujicaMap U) = f ∧
          (∀ T : geometricPredual U →L[ℂ] F,
            postcomp T (mujicaMap U) = f → T = linearization (U := U) f) ∧
          ‖linearization (U := U) f‖ = ‖f‖) ∧
        Function.Bijective (linearizationEquiv U F) := by
  refine ⟨(predualDualEquiv U).bijective, range_mujicaMap_subset_sphere U, fun F _ _ _ ↦ ?_⟩
  refine ⟨fun f ↦ ⟨postcomp_linearization_mujicaMap f, fun T hT ↦ ?_, norm_linearization f⟩,
    (linearizationEquiv U F).bijective⟩
  refine eq_linearization_of_comp_mujicaMap f fun x ↦ ?_
  have hx := DFunLike.congr_fun (congrArg Subtype.val hT) x
  simpa only [BoundedHolomorphicFunctions.postcomp_apply] using hx

/-! ### Section 2: Holomorphic and Bounded-Holomorphic Ideals -/

/-- An ideal of holomorphic mappings: assigns to every pair of complex
Banach spaces `(E, F)` and open set `U : Opens E` a `ℂ`-linear subspace of holomorphic maps
`U → F` containing rank-one maps `x ↦ g(x) • y` and invariant under `S ∘ f ∘ h`. -/
structure HolomorphicIdeal : Type (u + 1) where
  /-- Membership predicate on maps `E → F` holomorphic on `U`. -/
  mem : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F], Opens E → (E → F) → Prop
  /-- Membership depends only on the values of the map on `U`. -/
  congr : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E} {f g : E → F},
    Set.EqOn f g U → mem E F U f → mem E F U g
  /-- Every member is holomorphic on `U`. -/
  differentiableOn : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E} {f : E → F},
    mem E F U f → DifferentiableOn ℂ f U
  /-- Zero map belongs to every component. -/
  zero_mem : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
    mem E F U (fun _ ↦ 0)
  /-- Closedness under addition. -/
  add_mem : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E} {f₁ f₂ : E → F},
    mem E F U f₁ → mem E F U f₂ → mem E F U (f₁ + f₂)
  /-- Closedness under scalar multiplication. -/
  smul_mem : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E} (c : ℂ) {f : E → F},
    mem E F U f → mem E F U (c • f)
  /-- Rank-one holomorphic maps `x ↦ g(x) • y` belong to the ideal. -/
  smulRight_mem : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E) {g : E → ℂ},
    DifferentiableOn ℂ g U → ∀ (y : F), mem E F U (fun x ↦ g x • y)
  /-- Two-sided ideal property under holomorphic precomposition and linear postcomposition. -/
  comp_mem : ∀ {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Opens H} {U : Opens E} (S : F →L[ℂ] G) {f : E → F} {h : H → E},
    mem E F U f → DifferentiableOn ℂ h V → Set.MapsTo h V U → mem H G V (S ∘ f ∘ h)

/-- An ideal of bounded holomorphic mappings: assigns to every pair of
complex Banach spaces `(E, F)` and open set `U : Opens E` a `ℂ`-submodule of `H^∞(U, F)`
containing rank-one maps `smulLeft g y` and invariant under
`postcomp S (compHolomorphic h hh hUV f)`. -/
structure BoundedHolomorphicIdeal : Type (u + 1) where
  /-- Component `ℂ`-submodule of `boundedHolomorphicFunctions F U`. -/
  component : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
    Submodule ℂ (boundedHolomorphicFunctions F U)
  /-- Every rank-one bounded holomorphic map `g · y` belongs to `component E F U`. -/
  smulLeft_mem : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
    (g : boundedHolomorphicFunctions ℂ U) (y : F), smulLeft g y ∈ component E F U
  /-- Two-sided ideal property under holomorphic pullback and linear postcomposition. -/
  comp_mem : ∀ {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Opens H} {U : Opens E} (S : F →L[ℂ] G) (f : boundedHolomorphicFunctions F U)
    {h : H → E} (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U),
    f ∈ component E F U → postcomp S (compHolomorphic h hh hUV f) ∈ component H G V

namespace BoundedHolomorphicIdeal

/-- Extensionality for bounded-holomorphic ideals. -/
@[ext]
theorem ext {I J : BoundedHolomorphicIdeal.{u}}
    (h : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
      (f : boundedHolomorphicFunctions F U),
      f ∈ I.component E F U ↔ f ∈ J.component E F U) : I = J := by
  cases I; cases J; congr; funext E F _ _ _ _ _ _ U; exact Submodule.ext (h E F U)

instance : PartialOrder BoundedHolomorphicIdeal.{u} where
  le I J := ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
    I.component E F U ≤ J.component E F U
  le_refl _ _ _ _ _ _ _ _ _ _ := le_rfl
  le_trans _ _ _ hIJ hJK E F _ _ _ _ _ _ U := le_trans (hIJ E F U) (hJK E F U)
  le_antisymm _ _ hIJ hJI := ext fun E F _ _ _ _ _ _ U f ↦
    ⟨fun h ↦ hIJ E F U h, fun h ↦ hJI E F U h⟩

/-- A bounded-holomorphic ideal is **closed** if each component `I.component E F U` is closed in
`H^∞(U, F)` with the supremum norm topology. -/
def IsClosed (I : BoundedHolomorphicIdeal.{u}) : Prop :=
  ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
    _root_.IsClosed (I.component E F U : Set (boundedHolomorphicFunctions F U))

/-- A bounded-holomorphic ideal is **injective** if `f ∈ I.component E F U` whenever
`postcomp ι.toContinuousLinearMap f ∈ I.component E G U` for an isometric linear embedding
`ι : F →ₗᵢ[ℂ] G`. -/
def IsInjective (I : BoundedHolomorphicIdeal.{u}) : Prop :=
  ∀ {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (U : Opens E) (f : boundedHolomorphicFunctions F U) (ι : F →ₗᵢ[ℂ] G),
    postcomp ι.toContinuousLinearMap f ∈ I.component E G U → f ∈ I.component E F U

/-- A bounded-holomorphic ideal is **surjective** if `f ∈ I.component E F U` whenever
`compHolomorphic π hπ hVU f ∈ I.component H F V` for a holomorphic map `π : V → U` with
`Set.SurjOn π V U`. -/
def IsSurjective (I : BoundedHolomorphicIdeal.{u}) : Prop :=
  ∀ {H E F : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {V : Opens H} {U : Opens E} (f : boundedHolomorphicFunctions F U)
    {π : H → E} (hπ : DifferentiableOn ℂ π V) (hVU : Set.MapsTo π V U),
    Set.SurjOn π V U → compHolomorphic π hπ hVU f ∈ I.component H F V → f ∈ I.component E F U

end BoundedHolomorphicIdeal

/-- Intersection `I^H ∩ H^∞` of a holomorphic ideal with bounded holomorphic mappings. -/
def HolomorphicIdeal.toBoundedHolomorphicIdeal (I : HolomorphicIdeal.{u}) :
    BoundedHolomorphicIdeal.{u} where
  component E F _ _ _ _ _ _ U :=
    { carrier := {f : boundedHolomorphicFunctions F U | I.mem E F U (extend f)}
      zero_mem' := I.congr (fun x hx ↦ by simp [extend_apply _ ⟨x, hx⟩]) (I.zero_mem E F U)
      add_mem' {f₁ f₂} hf₁ hf₂ := I.congr (fun x hx ↦ by
        simp [extend_apply _ ⟨x, hx⟩]) (I.add_mem hf₁ hf₂)
      smul_mem' c {f} hf := I.congr (fun x hx ↦ by
        simp [extend_apply _ ⟨x, hx⟩]) (I.smul_mem c hf) }
  smulLeft_mem E F _ _ _ _ _ _ U g y :=
    I.congr (fun x hx ↦ by simp [extend_apply _ ⟨x, hx⟩])
      (I.smulRight_mem E F U (differentiableOn_extend g) y)
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S f {h} hh hUV hf :=
    I.congr (fun x hx ↦ by
      simp [extend_apply _ ⟨x, hx⟩, extend_apply _ ⟨h x, hUV hx⟩])
      (I.comp_mem S hf hh hUV)

/-- A **normed bounded-holomorphic ideal**: a `BoundedHolomorphicIdeal`
equipped with component norms dominating `‖f‖_∞` and satisfying `(N1)`–`(N3)`. -/
structure NormedBoundedHolomorphicIdeal extends BoundedHolomorphicIdeal.{u} where
  /-- Ideal norm on each component `component E F U`. -/
  idealNorm : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E},
    component E F U → ℝ
  /-- Triangle inequality for `idealNorm` (`(N1)`). -/
  idealNorm_add_le : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f₁ f₂ : component E F U), idealNorm (f₁ + f₂) ≤ idealNorm f₁ + idealNorm f₂
  /-- Absolute homogeneity of `idealNorm` (`(N1)`). -/
  idealNorm_smul : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (c : ℂ) (f : component E F U), idealNorm (c • f) = ‖c‖ * idealNorm f
  /-- The ideal norm dominates the supremum norm (`(N1)`). -/
  norm_le_idealNorm : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f : component E F U), ‖(f : boundedHolomorphicFunctions F U)‖ ≤ idealNorm f
  /-- Exact norm identity on rank-one bounded holomorphic maps (`(N2)`). -/
  idealNorm_smulLeft : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
    (g : boundedHolomorphicFunctions ℂ U) (y : F),
    idealNorm ⟨smulLeft g y, smulLeft_mem E F U g y⟩ = ‖g‖ * ‖y‖
  /-- Submultiplicativity under linear postcomposition and holomorphic pullback (`(N3)`). -/
  idealNorm_comp_le : ∀ {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Opens H} {U : Opens E} (S : F →L[ℂ] G) (f : component E F U)
    {h : H → E} (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U),
    idealNorm ⟨postcomp S (compHolomorphic h hh hUV f.1), comp_mem S f.1 hh hUV f.2⟩ ≤
      ‖S‖ * idealNorm f

namespace NormedBoundedHolomorphicIdeal

section NormLaws

variable (N : NormedBoundedHolomorphicIdeal.{u}) {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}

/-- The ideal norm is nonnegative. -/
theorem idealNorm_nonneg (f : N.component E F U) : 0 ≤ N.idealNorm f :=
  (norm_nonneg (f : boundedHolomorphicFunctions F U)).trans (N.norm_le_idealNorm f)

/-- The zero map has ideal norm zero. -/
@[simp] theorem idealNorm_zero : N.idealNorm (0 : N.component E F U) = 0 := by
  simpa using N.idealNorm_smul (0 : ℂ) (0 : N.component E F U)

/-- Negating a map preserves its ideal norm. -/
@[simp] theorem idealNorm_neg (f : N.component E F U) : N.idealNorm (-f) = N.idealNorm f := by
  simpa using N.idealNorm_smul (-1 : ℂ) f

/-- A map in a normed bounded-holomorphic ideal has ideal norm zero iff it is zero. -/
@[simp] theorem idealNorm_eq_zero_iff (f : N.component E F U) : N.idealNorm f = 0 ↔ f = 0 :=
  ⟨fun h ↦ Subtype.ext (norm_le_zero_iff.mp (h ▸ N.norm_le_idealNorm f)),
    fun h ↦ h ▸ N.idealNorm_zero⟩

end NormLaws

section Carrier

variable (N : NormedBoundedHolomorphicIdeal.{u}) (E F : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)

/-- The normed carrier of bounded holomorphic mappings in `N.component E F U`, equipped with
the ideal norm `N.idealNorm`. -/
@[ext]
structure Carrier where
  /-- The underlying bounded holomorphic mapping. -/
  toBoundedHolomorphic : boundedHolomorphicFunctions F U
  /-- Proof that the mapping lies in `N.component E F U`. -/
  mem_component : toBoundedHolomorphic ∈ N.component E F U

variable {N E F U}

theorem Carrier.toBoundedHolomorphic_injective :
    Function.Injective (Carrier.toBoundedHolomorphic :
      N.Carrier E F U → boundedHolomorphicFunctions F U) :=
  fun _ _ ↦ Carrier.ext

instance : Zero (N.Carrier E F U) := ⟨⟨0, (N.component E F U).zero_mem⟩⟩
instance : Add (N.Carrier E F U) :=
  ⟨fun f g ↦ ⟨f.toBoundedHolomorphic + g.toBoundedHolomorphic,
    (N.component E F U).add_mem f.mem_component g.mem_component⟩⟩
instance : Neg (N.Carrier E F U) :=
  ⟨fun f ↦ ⟨-f.toBoundedHolomorphic, (N.component E F U).neg_mem f.mem_component⟩⟩
instance : Sub (N.Carrier E F U) :=
  ⟨fun f g ↦ ⟨f.toBoundedHolomorphic - g.toBoundedHolomorphic,
    (N.component E F U).sub_mem f.mem_component g.mem_component⟩⟩
instance {R : Type*} [SMul R ℂ] [SMul R (boundedHolomorphicFunctions F U)]
    [IsScalarTower R ℂ (boundedHolomorphicFunctions F U)] : SMul R (N.Carrier E F U) :=
  ⟨fun c f ↦ ⟨c • f.toBoundedHolomorphic,
    (N.component E F U).smul_of_tower_mem c f.mem_component⟩⟩

instance : AddCommGroup (N.Carrier E F U) :=
  Carrier.toBoundedHolomorphic_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (N.Carrier E F U) :=
  Carrier.toBoundedHolomorphic_injective.module ℂ
    { toFun := Carrier.toBoundedHolomorphic, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

variable (N E F U) in
/-- The ideal norm packaged as an `AddGroupNorm` on `N.Carrier E F U`. -/
def Carrier.addGroupNorm : AddGroupNorm (N.Carrier E F U) where
  toFun f := N.idealNorm ⟨f.toBoundedHolomorphic, f.mem_component⟩
  map_zero' := N.idealNorm_zero
  add_le' f g := N.idealNorm_add_le ⟨f.toBoundedHolomorphic, f.mem_component⟩
    ⟨g.toBoundedHolomorphic, g.mem_component⟩
  neg' f := N.idealNorm_neg ⟨f.toBoundedHolomorphic, f.mem_component⟩
  eq_zero_of_map_eq_zero' f hf := by
    rw [N.idealNorm_eq_zero_iff, Subtype.ext_iff] at hf; exact Carrier.ext hf

instance : NormedAddCommGroup (N.Carrier E F U) :=
  (Carrier.addGroupNorm N E F U).toNormedAddCommGroup

/-- The norm on `N.Carrier E F U` is `N.idealNorm`. -/
theorem Carrier.norm_def (f : N.Carrier E F U) :
    ‖f‖ = N.idealNorm ⟨f.toBoundedHolomorphic, f.mem_component⟩ := rfl

instance : NormedSpace ℂ (N.Carrier E F U) where
  norm_smul_le c f := by
    rw [Carrier.norm_def, Carrier.norm_def]
    exact (N.idealNorm_smul c ⟨f.toBoundedHolomorphic, f.mem_component⟩).le

end Carrier

/-- Extensionality for normed bounded-holomorphic ideals. -/
@[ext]
theorem ext {N₁ N₂ : NormedBoundedHolomorphicIdeal.{u}}
    (hcomp : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
      (f : boundedHolomorphicFunctions F U),
      f ∈ N₁.component E F U ↔ f ∈ N₂.component E F U)
    (hnorm : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
      (f : boundedHolomorphicFunctions F U)
      (h₁ : f ∈ N₁.component E F U) (h₂ : f ∈ N₂.component E F U),
      N₁.idealNorm ⟨f, h₁⟩ = N₂.idealNorm ⟨f, h₂⟩) : N₁ = N₂ := by
  have hbase : N₁.toBoundedHolomorphicIdeal = N₂.toBoundedHolomorphicIdeal :=
    BoundedHolomorphicIdeal.ext hcomp
  cases N₁ with | mk base₁ norm₁ _ _ _ _ _ =>
  cases N₂ with | mk base₂ norm₂ _ _ _ _ _ =>
  cases hbase
  congr
  funext E F _ _ _ _ _ _ U ⟨f, hf⟩
  exact hnorm E F U f hf hf

end NormedBoundedHolomorphicIdeal

/-- A **Banach bounded-holomorphic ideal**: a
`NormedBoundedHolomorphicIdeal` whose carriers `Carrier E F U` are complete. -/
structure BanachBoundedHolomorphicIdeal extends NormedBoundedHolomorphicIdeal.{u} where
  /-- Each component carrier `Carrier E F U` is a Banach space. -/
  completeSpace : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
    CompleteSpace (toNormedBoundedHolomorphicIdeal.Carrier E F U)

namespace BanachBoundedHolomorphicIdeal

/-- Extensionality for Banach bounded-holomorphic ideals. -/
@[ext]
theorem ext {B₁ B₂ : BanachBoundedHolomorphicIdeal.{u}}
    (h : B₁.toNormedBoundedHolomorphicIdeal = B₂.toNormedBoundedHolomorphicIdeal) :
    B₁ = B₂ := by
  cases B₁; cases B₂; cases h; rfl

end BanachBoundedHolomorphicIdeal

/-! ### Section 2: Composition Ideals `I ∘ H` and `I ∘ H^∞` -/

/-- Membership in the holomorphic composition ideal `I ∘ H(U, F)`:
`f` factors as `T ∘ g` for a complex Banach space `G`, `T ∈ I(G, F)`, and holomorphic `g : U → G`.
-/
def compHolomorphicMem (I : ContinuousLinearMap.OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (U : Opens E) (f : E → F) : Prop :=
  ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : CompleteSpace G)
    (T : G →L[ℂ] F) (g : E → G),
    T ∈ I.component G F ∧ DifferentiableOn ℂ g U ∧ ∀ x ∈ U, f x = T (g x)

/-- Membership in the bounded-holomorphic composition ideal `(I ∘ H^∞)(U, F)`
(`label{comp-ideal}`): `f = postcomp T g` for a complex Banach space `G`, `T ∈ I(G, F)`, and
`g ∈ H^∞(U, G)`. -/
def compBoundedHolomorphicMem (I : ContinuousLinearMap.OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : Prop :=
  ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : CompleteSpace G)
    (T : G →L[ℂ] F) (g : boundedHolomorphicFunctions G U),
    T ∈ I.component G F ∧ f = postcomp T g

/-- Factorization infimum norm `‖f‖_{I ∘ H^∞} = inf { ‖T‖_I * ‖g‖_∞ : f = T ∘ g }`
(`label{comp-ideal}`). -/
def compBoundedHolomorphicNorm (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : ℝ :=
  sInf {r : ℝ | ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G)
    (_ : CompleteSpace G) (T : G →L[ℂ] F) (hT : T ∈ I.component G F)
    (g : boundedHolomorphicFunctions G U),
    f = postcomp T g ∧ r = I.opNorm ⟨T, hT⟩ * ‖g‖}

/-! ### Section 2: Linearization Theorem for `I ∘ H^∞` -/

/-- Theorem 2.4 (, first part): `f ∈ (I ∘ H^∞)(U, F)` iff its Mujica linearization
`linearization f` belongs to `I(G^∞(U), F)`. -/
theorem mem_compBoundedHolomorphicIdeal_iff_linearization_mem
    (I : ContinuousLinearMap.OperatorIdeal.{u})
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    compBoundedHolomorphicMem I f ↔
      linearization (U := U) f ∈ I.component (geometricPredual U) F := by
  refine ⟨?_, fun hTf ↦ ⟨geometricPredual U, inferInstance, inferInstance, inferInstance,
    linearization (U := U) f, mujicaMap U, hTf, (postcomp_linearization_mujicaMap f).symm⟩⟩
  rintro ⟨G, _, _, _, T, g, hT, rfl⟩
  rw [linearization_postcomp]
  exact I.comp_right_mem (linearization (U := U) g) hT

/-- Theorem 2.4 (, second part): for a normed operator ideal `I`, the composition
norm `‖f‖_{I ∘ H^∞}` equals `‖T_f‖_I` and is attained at Mujica's factorization `T_f ∘ g_U`. -/
theorem compBoundedHolomorphicNorm_eq_opNorm_linearization
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u})
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : compBoundedHolomorphicMem I.toOperatorIdeal f) :
    compBoundedHolomorphicNorm I f =
      I.opNorm ⟨linearization (U := U) f,
        (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf⟩ := by
  have hTf := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf
  set S : Set ℝ := {r : ℝ | ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G)
    (_ : CompleteSpace G) (T : G →L[ℂ] F) (hT : T ∈ I.component G F)
    (g : boundedHolomorphicFunctions G U),
    f = postcomp T g ∧ r = I.opNorm ⟨T, hT⟩ * ‖g‖}
  have hne : S.Nonempty := by
    refine ⟨I.opNorm ⟨linearization (U := U) f, hTf⟩ * ‖mujicaMap U‖,
      geometricPredual U, inferInstance, inferInstance, inferInstance,
      linearization (U := U) f, hTf, mujicaMap U,
      (postcomp_linearization_mujicaMap f).symm, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, _, _, _, T, hT, g, _, rfl⟩
    exact mul_nonneg (I.opNorm_nonneg ⟨T, hT⟩) (norm_nonneg g)
  refine le_antisymm ?_ ?_
  · have hmem : I.opNorm ⟨linearization (U := U) f, hTf⟩ * ‖mujicaMap U‖ ∈ S :=
      ⟨geometricPredual U, inferInstance, inferInstance, inferInstance,
        linearization (U := U) f, hTf, mujicaMap U,
        (postcomp_linearization_mujicaMap f).symm, rfl⟩
    calc sInf S ≤ I.opNorm ⟨linearization (U := U) f, hTf⟩ * ‖mujicaMap U‖ :=
          csInf_le hbdd hmem
      _ ≤ I.opNorm ⟨linearization (U := U) f, hTf⟩ * 1 :=
          mul_le_mul_of_nonneg_left (norm_mujicaMap_le U)
            (I.opNorm_nonneg ⟨linearization (U := U) f, hTf⟩)
      _ = I.opNorm ⟨linearization (U := U) f, hTf⟩ := mul_one _
  · refine le_csInf hne ?_
    rintro _ ⟨G, _, _, _, T, hT, g, rfl, rfl⟩
    have hcomp_eq : (⟨linearization (U := U) (postcomp T g), hTf⟩ : I.component _ F) =
        ⟨T.comp (linearization (U := U) g),
          I.comp_right_mem (linearization (U := U) g) hT⟩ := by
      ext1; exact linearization_postcomp T g
    rw [hcomp_eq]
    have hop_le :
        I.opNorm ⟨T.comp (linearization (U := U) g), I.comp_right_mem _ hT⟩ ≤
          ‖ContinuousLinearMap.id ℂ F‖ * I.opNorm ⟨T, hT⟩ * ‖linearization (U := U) g‖ := by
      simpa using I.opNorm_comp_le (ContinuousLinearMap.id ℂ F) ⟨T, hT⟩ (linearization (U := U) g)
    calc I.opNorm ⟨T.comp (linearization (U := U) g), I.comp_right_mem _ hT⟩
        ≤ ‖ContinuousLinearMap.id ℂ F‖ * I.opNorm ⟨T, hT⟩ * ‖linearization (U := U) g‖ := hop_le
      _ ≤ 1 * I.opNorm ⟨T, hT⟩ * ‖g‖ := by
          rw [norm_linearization]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (I.opNorm_nonneg _))
            (norm_nonneg g)
      _ = I.opNorm ⟨T, hT⟩ * ‖g‖ := by ring

/-- Theorem 2.4 (, infimum attainment): for `f ∈ (I ∘ H^∞)(U, F)`, Mujica's
factorization `f = T_f ∘ g_U` attains `‖f‖_{I ∘ H^∞} = ‖T_f‖_I * ‖g_U‖_∞`. -/
theorem compBoundedHolomorphicNorm_attained_mujica
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u})
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : compBoundedHolomorphicMem I.toOperatorIdeal f) :
    postcomp (linearization (U := U) f) (mujicaMap U) = f ∧
      compBoundedHolomorphicNorm I f =
        I.opNorm ⟨linearization (U := U) f,
          (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf⟩ *
          ‖mujicaMap U‖ := by
  refine ⟨postcomp_linearization_mujicaMap f, ?_⟩
  by_cases hU : (U : Set E).Nonempty
  · rw [norm_mujicaMap_of_nonempty hU, mul_one]
    exact compBoundedHolomorphicNorm_eq_opNorm_linearization I hf
  · have hTf := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf
    have hlin0 : linearization (U := U) f = (0 : geometricPredual U →L[ℂ] F) :=
      (eq_linearization_of_comp_mujicaMap f fun x ↦ False.elim (hU ⟨x.1, x.2⟩)).symm
    have hzero : (⟨linearization (U := U) f, hTf⟩ : I.component (geometricPredual U) F) = 0 :=
      Subtype.ext hlin0
    have hL : compBoundedHolomorphicNorm I f = 0 :=
      (compBoundedHolomorphicNorm_eq_opNorm_linearization I hf).trans
        ((congrArg (I.opNorm (E := geometricPredual U) (F := F)) hzero).trans
          (I.opNorm_zero (E := geometricPredual U) (F := F)))
    have hmul : compBoundedHolomorphicNorm I f =
        compBoundedHolomorphicNorm I f * ‖mujicaMap U‖ :=
      hL.trans ((congrArg (· * ‖mujicaMap U‖) hL).trans (zero_mul ‖mujicaMap U‖)).symm
    exact hmul.trans
      (congrArg (· * ‖mujicaMap U‖) (compBoundedHolomorphicNorm_eq_opNorm_linearization I hf))

/-- Corollary 2.5 (, ideal part): for any operator ideal `I`, `I ∘ H^∞` is a
bounded-holomorphic ideal. -/
def compBoundedHolomorphicIdeal (I : ContinuousLinearMap.OperatorIdeal.{u}) :
    BoundedHolomorphicIdeal.{u} where
  component E F _ _ _ _ _ _ U :=
    { carrier := {f : boundedHolomorphicFunctions F U | compBoundedHolomorphicMem I f}
      zero_mem' := by
        change compBoundedHolomorphicMem I (0 : boundedHolomorphicFunctions F U)
        rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem, linearization_zero]
        exact I.zero_mem
      add_mem' {f₁ f₂} hf₁ hf₂ := by
        change compBoundedHolomorphicMem I (f₁ + f₂)
        rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem, linearization_add]
        exact I.add_mem
          ((mem_compBoundedHolomorphicIdeal_iff_linearization_mem I f₁).1 hf₁)
          ((mem_compBoundedHolomorphicIdeal_iff_linearization_mem I f₂).1 hf₂)
      smul_mem' c {f} hf := by
        change compBoundedHolomorphicMem I (c • f)
        rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem, linearization_smul]
        exact I.smul_mem c
          ((mem_compBoundedHolomorphicIdeal_iff_linearization_mem I f).1 hf) }
  smulLeft_mem E F _ _ _ _ _ _ U g y := by
    let φ : StrongDual ℂ (ULift.{u} ℂ) :=
      { toLinearMap :=
          { toFun z := z.down
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        cont := continuous_uliftDown }
    let uliftUp : ℂ →L[ℂ] ULift.{u} ℂ :=
      LinearMap.mkContinuous
        { toFun c := ⟨c⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        1 fun c ↦ by simp
    let g' : boundedHolomorphicFunctions (ULift.{u} ℂ) U := postcomp uliftUp g
    refine ⟨ULift.{u} ℂ, inferInstance, inferInstance, inferInstance,
      φ.smulRight y, g', I.smulRight_mem φ y, ?_⟩
    ext z
    simp [smulLeft_apply, BoundedHolomorphicFunctions.postcomp_apply, g', φ, uliftUp]
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S f {h} hh hUV hf := by
    rcases hf with ⟨G₁, _, _, _, T, g, hT, rfl⟩
    refine ⟨G₁, inferInstance, inferInstance, inferInstance,
      S.comp T, compHolomorphic h hh hUV g, I.comp_left_mem S hT, ?_⟩
    ext z
    simp [BoundedHolomorphicFunctions.postcomp_apply, compHolomorphic_apply]

/-- Membership in `(I ∘ H^∞)(U, F)` unfolds to `compBoundedHolomorphicMem I f`. -/
@[simp, grind =] theorem mem_compBoundedHolomorphicIdeal_iff
    {I : ContinuousLinearMap.OperatorIdeal.{u}} {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} :
    f ∈ (compBoundedHolomorphicIdeal I).component E F U ↔ compBoundedHolomorphicMem I f :=
  Iff.rfl

/-- Linear equivalence `(I ∘ H^∞)(U, F) ≃ₗ[ℂ] I(G^∞(U), F)` induced by `f ↦ T_f`. -/
def compBoundedHolomorphicLinearEquiv (I : ContinuousLinearMap.OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E) :
    (compBoundedHolomorphicIdeal I).component E F U ≃ₗ[ℂ] I.component (geometricPredual U) F where
  toFun f := ⟨linearization (U := U) f.1,
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I f.1).1 f.2⟩
  map_add' f₁ f₂ := by ext1; exact linearization_add f₁.1 f₂.1
  map_smul' c f := by ext1; exact linearization_smul c f.1
  invFun T := ⟨postcomp T.1 (mujicaMap U),
    ⟨geometricPredual U, inferInstance, inferInstance, inferInstance,
      T.1, mujicaMap U, T.2, rfl⟩⟩
  left_inv f := by ext1; exact postcomp_linearization_mujicaMap f.1
  right_inv T := by
    ext1
    exact (eq_linearization_of_comp_mujicaMap (postcomp T.1 (mujicaMap U)) fun x ↦ by
      rw [BoundedHolomorphicFunctions.postcomp_apply]).symm

/-- Corollary 2.5 (, closedness): if `I` is a closed operator ideal, then
`I ∘ H^∞` is a closed bounded-holomorphic ideal. -/
theorem compBoundedHolomorphicIdeal_isClosed {I : ContinuousLinearMap.OperatorIdeal.{u}}
    (hI : I.IsClosed) : (compBoundedHolomorphicIdeal I).IsClosed := by
  intro E F _ _ _ _ _ _ U
  have hpre : ((compBoundedHolomorphicIdeal I).component E F U :
      Set (boundedHolomorphicFunctions F U)) =
      (linearizationEquiv U F).toHomeomorph ⁻¹'
        (I.component (geometricPredual U) F : Set (geometricPredual U →L[ℂ] F)) := by
    ext f
    simp only [SetLike.mem_coe, Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph,
      linearizationEquiv_apply]
    exact mem_compBoundedHolomorphicIdeal_iff_linearization_mem I f
  rw [hpre]
  exact (hI (geometricPredual U) F).preimage (linearizationEquiv U F).continuous

/-- Triangle inequality for `compBoundedHolomorphicNorm`. -/
theorem compBoundedHolomorphicNorm_add_le
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    {f₁ f₂ : boundedHolomorphicFunctions F U}
    (hf₁ : compBoundedHolomorphicMem I.toOperatorIdeal f₁)
    (hf₂ : compBoundedHolomorphicMem I.toOperatorIdeal f₂)
    (hf₁₂ : compBoundedHolomorphicMem I.toOperatorIdeal (f₁ + f₂)) :
    compBoundedHolomorphicNorm I (f₁ + f₂) ≤
      compBoundedHolomorphicNorm I f₁ + compBoundedHolomorphicNorm I f₂ := by
  have h₁ := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f₁).1 hf₁
  have h₂ := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f₂).1 hf₂
  have h₁₂ := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal _).1 hf₁₂
  have hsum : (⟨linearization (U := U) (f₁ + f₂), h₁₂⟩ : I.component (geometricPredual U) F) =
      ⟨linearization (U := U) f₁, h₁⟩ + ⟨linearization (U := U) f₂, h₂⟩ :=
    Subtype.ext (linearization_add f₁ f₂)
  calc compBoundedHolomorphicNorm I (f₁ + f₂)
      = I.opNorm (E := geometricPredual U) (F := F) ⟨linearization (U := U) (f₁ + f₂), h₁₂⟩ :=
        compBoundedHolomorphicNorm_eq_opNorm_linearization I hf₁₂
    _ = I.opNorm (E := geometricPredual U) (F := F)
          (⟨linearization (U := U) f₁, h₁⟩ + ⟨linearization (U := U) f₂, h₂⟩) :=
        congrArg (I.opNorm (E := geometricPredual U) (F := F)) hsum
    _ ≤ I.opNorm (E := geometricPredual U) (F := F) ⟨linearization (U := U) f₁, h₁⟩ +
          I.opNorm (E := geometricPredual U) (F := F) ⟨linearization (U := U) f₂, h₂⟩ :=
        I.opNorm_add_le (E := geometricPredual U) (F := F)
          ⟨linearization (U := U) f₁, h₁⟩ ⟨linearization (U := U) f₂, h₂⟩
    _ = compBoundedHolomorphicNorm I f₁ + compBoundedHolomorphicNorm I f₂ :=
        congrArg₂ ((· + ·) : ℝ → ℝ → ℝ)
          (compBoundedHolomorphicNorm_eq_opNorm_linearization I hf₁).symm
          (compBoundedHolomorphicNorm_eq_opNorm_linearization I hf₂).symm

/-- Absolute homogeneity for `compBoundedHolomorphicNorm`. -/
theorem compBoundedHolomorphicNorm_smul
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (c : ℂ) {f : boundedHolomorphicFunctions F U}
    (hf : compBoundedHolomorphicMem I.toOperatorIdeal f)
    (hcf : compBoundedHolomorphicMem I.toOperatorIdeal (c • f)) :
    compBoundedHolomorphicNorm I (c • f) = ‖c‖ * compBoundedHolomorphicNorm I f := by
  have hf' := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf
  have hcf' := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal _).1 hcf
  have heqf := compBoundedHolomorphicNorm_eq_opNorm_linearization I hf
  have heqcf := compBoundedHolomorphicNorm_eq_opNorm_linearization I hcf
  rw [heqf, heqcf]
  have hsm : (⟨linearization (U := U) (c • f), hcf'⟩ : I.component (geometricPredual U) F) =
      c • ⟨linearization (U := U) f, hf'⟩ :=
    Subtype.ext (linearization_smul c f)
  exact (congrArg (I.opNorm (E := geometricPredual U) (F := F)) hsm).trans
    (I.opNorm_smul (E := geometricPredual U) (F := F) c ⟨linearization (U := U) f, hf'⟩)

/-- Supremum norm is dominated by `compBoundedHolomorphicNorm`. -/
theorem norm_le_compBoundedHolomorphicNorm
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    {f : boundedHolomorphicFunctions F U}
    (hf : compBoundedHolomorphicMem I.toOperatorIdeal f) :
    ‖f‖ ≤ compBoundedHolomorphicNorm I f := by
  have hTf := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf
  have heq := compBoundedHolomorphicNorm_eq_opNorm_linearization I hf
  calc ‖f‖ = ‖linearization (U := U) f‖ := (norm_linearization f).symm
    _ ≤ I.opNorm (E := geometricPredual U) (F := F) ⟨linearization (U := U) f, hTf⟩ :=
        I.norm_le_opNorm (E := geometricPredual U) (F := F) ⟨linearization (U := U) f, hTf⟩
    _ = compBoundedHolomorphicNorm I f := heq.symm

/-- Norm of rank-one bounded holomorphic mappings in `I ∘ H^∞`. -/
theorem compBoundedHolomorphicNorm_smulLeft
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) (E F : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
    (g : boundedHolomorphicFunctions ℂ U) (y : F) :
    compBoundedHolomorphicNorm I (smulLeft g y) = ‖g‖ * ‖y‖ := by
  have hmem := (compBoundedHolomorphicIdeal I.toOperatorIdeal).smulLeft_mem E F U g y
  refine le_antisymm ?_ ?_
  · let φ : StrongDual ℂ (ULift.{u} ℂ) :=
      { toLinearMap :=
          { toFun z := z.down
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        cont := continuous_uliftDown }
    let uliftUp : ℂ →L[ℂ] ULift.{u} ℂ :=
      LinearMap.mkContinuous
        { toFun c := ⟨c⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        1 fun c ↦ by simp
    let g' : boundedHolomorphicFunctions (ULift.{u} ℂ) U := postcomp uliftUp g
    have hfac : smulLeft g y = postcomp (φ.smulRight y) g' := by
      ext z; simp [smulLeft_apply, BoundedHolomorphicFunctions.postcomp_apply, g', φ, uliftUp]
    have h_id_mem : φ.smulRight y ∈ I.component (ULift.{u} ℂ) F := I.smulRight_mem φ y
    have hg'_norm : ‖g'‖ ≤ ‖g‖ := by
      refine (norm_postcomp_apply_le uliftUp g).trans ?_
      have h1 : ‖uliftUp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      exact mul_le_of_le_one_left (norm_nonneg g) h1
    have hφ_norm : ‖φ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [φ]
    have hsInf : compBoundedHolomorphicNorm I (smulLeft g y) ≤
        I.opNorm ⟨φ.smulRight y, h_id_mem⟩ * ‖g'‖ := by
      refine csInf_le ⟨0, ?_⟩ ⟨ULift.{u} ℂ, inferInstance, inferInstance, inferInstance,
        φ.smulRight y, h_id_mem, g', hfac, rfl⟩
      rintro _ ⟨G, _, _, _, T, hT, g'', _, rfl⟩
      exact mul_nonneg (I.opNorm_nonneg ⟨T, hT⟩) (norm_nonneg g'')
    have hop : I.opNorm ⟨φ.smulRight y, h_id_mem⟩ = ‖φ‖ * ‖y‖ := I.opNorm_smulRight φ y
    calc compBoundedHolomorphicNorm I (smulLeft g y)
        ≤ (‖φ‖ * ‖y‖) * ‖g'‖ := hop ▸ hsInf
      _ ≤ (1 * ‖y‖) * ‖g‖ := by gcongr
      _ = ‖g‖ * ‖y‖ := by ring
  · have hTf := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal _).1 hmem
    have heq := compBoundedHolomorphicNorm_eq_opNorm_linearization I hmem
    calc ‖g‖ * ‖y‖ = ‖smulLeft g y‖ := (norm_smulLeft g y).symm
      _ = ‖linearization (U := U) (smulLeft g y)‖ := (norm_linearization (smulLeft g y)).symm
      _ ≤ I.opNorm (E := geometricPredual U) (F := F)
            ⟨linearization (U := U) (smulLeft g y), hTf⟩ :=
          I.norm_le_opNorm (E := geometricPredual U) (F := F)
            ⟨linearization (U := U) (smulLeft g y), hTf⟩
      _ = compBoundedHolomorphicNorm I (smulLeft g y) := heq.symm

/-- Ideal norm submultiplicativity for `compBoundedHolomorphicNorm`. -/
theorem compBoundedHolomorphicNorm_comp_le
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Opens H} {U : Opens E} (S : F →L[ℂ] G) {f : boundedHolomorphicFunctions F U}
    (hf : compBoundedHolomorphicMem I.toOperatorIdeal f)
    {h : H → E} (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (hmem : compBoundedHolomorphicMem I.toOperatorIdeal (postcomp S (compHolomorphic h hh hUV f))) :
    compBoundedHolomorphicNorm I (postcomp S (compHolomorphic h hh hUV f)) ≤
      ‖S‖ * compBoundedHolomorphicNorm I f := by
  have hTf := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal f).1 hf
  have hTcomp :=
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal _).1 hmem
  have heqf := compBoundedHolomorphicNorm_eq_opNorm_linearization I hf
  have heqmem := compBoundedHolomorphicNorm_eq_opNorm_linearization I hmem
  rw [heqf, heqmem]
  have hcomp_mem : S.comp ((linearization (U := U) f).comp (predualMap h hh hUV)) ∈
      I.component (geometricPredual V) G :=
    I.comp_mem (H := geometricPredual V) (E := geometricPredual U) (F := F) (G := G)
      S (linearization (U := U) f) (predualMap h hh hUV) hTf
  have hlin : (⟨linearization (U := V) (postcomp S (compHolomorphic h hh hUV f)), hTcomp⟩ :
      I.component (geometricPredual V) G) =
      ⟨S.comp ((linearization (U := U) f).comp (predualMap h hh hUV)), hcomp_mem⟩ :=
    Subtype.ext ((linearization_postcomp S _).trans
      (congrArg S.comp (linearization_compHolomorphic h hh hUV f)))
  calc I.opNorm (E := geometricPredual V) (F := G)
          ⟨linearization (U := V) (postcomp S (compHolomorphic h hh hUV f)), hTcomp⟩
      = I.opNorm (E := geometricPredual V) (F := G)
          ⟨S.comp ((linearization (U := U) f).comp (predualMap h hh hUV)), hcomp_mem⟩ :=
        congrArg (I.opNorm (E := geometricPredual V) (F := G)) hlin
    _ ≤ ‖S‖ * I.opNorm (E := geometricPredual U) (F := F)
          ⟨linearization (U := U) f, hTf⟩ * ‖predualMap h hh hUV‖ :=
        I.opNorm_comp_le (H := geometricPredual V) (E := geometricPredual U) (F := F) (G := G)
          S ⟨linearization (U := U) f, hTf⟩ (predualMap h hh hUV)
    _ ≤ ‖S‖ * I.opNorm (E := geometricPredual U) (F := F)
          ⟨linearization (U := U) f, hTf⟩ :=
        mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg S)
            (I.opNorm_nonneg (E := geometricPredual U) (F := F) ⟨linearization (U := U) f, hTf⟩))
          (norm_predualMap_le h hh hUV)

/-- Corollary 2.5 (, normed ideal): if `I` is a normed operator ideal, then
`I ∘ H^∞` is a normed bounded-holomorphic ideal under `compBoundedHolomorphicNorm I`. -/
def compNormedBoundedHolomorphicIdeal (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) :
    NormedBoundedHolomorphicIdeal.{u} where
  toBoundedHolomorphicIdeal := compBoundedHolomorphicIdeal I.toOperatorIdeal
  idealNorm f := compBoundedHolomorphicNorm I f.1
  idealNorm_add_le f₁ f₂ := compBoundedHolomorphicNorm_add_le I f₁.2 f₂.2 (f₁ + f₂).2
  idealNorm_smul c f := compBoundedHolomorphicNorm_smul I c f.2 (c • f).2
  norm_le_idealNorm f := norm_le_compBoundedHolomorphicNorm I f.2
  idealNorm_smulLeft := compBoundedHolomorphicNorm_smulLeft I
  idealNorm_comp_le S f _ hh hUV :=
    compBoundedHolomorphicNorm_comp_le I S f.2 hh hUV
      ((compBoundedHolomorphicIdeal I.toOperatorIdeal).comp_mem S f.1 hh hUV f.2)

/-- Theorem 2.4 (, isometric isomorphism): for a normed operator ideal `I`,
`f ↦ T_f` is an isometric isomorphism `(I ∘ H^∞)(U, F) ≃ₗᵢ[ℂ] I(G^∞(U), F)`. -/
def compBoundedHolomorphicLinearIsometryEquiv
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E) :
    (compNormedBoundedHolomorphicIdeal I).Carrier E F U ≃ₗᵢ[ℂ]
      I.Carrier (geometricPredual U) F where
  toLinearEquiv :=
    { toFun f :=
        have hf : compBoundedHolomorphicMem I.toOperatorIdeal f.toBoundedHolomorphic :=
          f.mem_component
        ⟨linearization (U := U) f.toBoundedHolomorphic,
          (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal
            f.toBoundedHolomorphic).1 hf⟩
      map_add' f₁ f₂ := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        (linearization_add f₁.toBoundedHolomorphic f₂.toBoundedHolomorphic)
      map_smul' c f := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        (linearization_smul c f.toBoundedHolomorphic)
      invFun T :=
        have hinv : compBoundedHolomorphicMem I.toOperatorIdeal
            (postcomp T.toContinuousLinearMap (mujicaMap U)) :=
          ⟨geometricPredual U, inferInstance, inferInstance, inferInstance,
            T.toContinuousLinearMap, mujicaMap U, T.mem_component, rfl⟩
        ⟨postcomp T.toContinuousLinearMap (mujicaMap U), hinv⟩
      left_inv f := NormedBoundedHolomorphicIdeal.Carrier.ext
        (postcomp_linearization_mujicaMap f.toBoundedHolomorphic)
      right_inv T := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        ((eq_linearization_of_comp_mujicaMap
          (postcomp T.toContinuousLinearMap (mujicaMap U)) fun x ↦ by
            rw [BoundedHolomorphicFunctions.postcomp_apply]).symm) }
  norm_map' f := by
    have hf : compBoundedHolomorphicMem I.toOperatorIdeal f.toBoundedHolomorphic :=
      f.mem_component
    dsimp only [LinearEquiv.coe_mk]
    calc I.opNorm ⟨linearization (U := U) f.toBoundedHolomorphic,
          (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal
            f.toBoundedHolomorphic).1 hf⟩
        = compBoundedHolomorphicNorm I f.toBoundedHolomorphic :=
          (compBoundedHolomorphicNorm_eq_opNorm_linearization I hf).symm
      _ = ‖f‖ := rfl

@[simp] theorem compBoundedHolomorphicLinearIsometryEquiv_apply
    {I : ContinuousLinearMap.NormedOperatorIdeal.{u}} {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f : (compNormedBoundedHolomorphicIdeal I).Carrier E F U) :
    compBoundedHolomorphicLinearIsometryEquiv I U f =
      ⟨linearization (U := U) f.toBoundedHolomorphic,
        (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.toOperatorIdeal
          f.toBoundedHolomorphic).1 f.mem_component⟩ := rfl

/-- Corollary 2.5 (, Banach ideal): if `I` is a Banach operator ideal, then
`I ∘ H^∞` is a Banach bounded-holomorphic ideal. -/
def compBanachBoundedHolomorphicIdeal (I : ContinuousLinearMap.BanachOperatorIdeal.{u}) :
    BanachBoundedHolomorphicIdeal.{u} where
  toNormedBoundedHolomorphicIdeal := compNormedBoundedHolomorphicIdeal I.toNormedOperatorIdeal
  completeSpace E F _ _ _ _ _ _ U := by
    have hcomp : CompleteSpace (I.toNormedOperatorIdeal.Carrier (geometricPredual U) F) :=
      I.completeSpace (geometricPredual U) F
    let e := compBoundedHolomorphicLinearIsometryEquiv (F := F) I.toNormedOperatorIdeal U
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e.symm T, ?_⟩
    have hlim := (e.symm.continuous.tendsto T).comp hT
    have hinv : (fun n ↦ e.symm (e (u n))) = u := funext fun n ↦ e.symm_apply_apply (u n)
    simpa only [Function.comp_def, hinv] using hlim

/-! ### Section 2: Comparison and Saturation Properties (Proposition 2.6) -/

/-- Proposition 2.6(1): if `(I ∘ H^∞)(U, F) ≤ (J ∘ H^∞)(U, F)`, then
`I(G^∞(U), F) ≤ J(G^∞(U), F)`. -/
theorem component_le_of_compBoundedHolomorphicIdeal_le
    {I J : ContinuousLinearMap.OperatorIdeal.{u}}
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
    (h : (compBoundedHolomorphicIdeal I).component E F U ≤
      (compBoundedHolomorphicIdeal J).component E F U) :
    I.component (geometricPredual U) F ≤ J.component (geometricPredual U) F := by
  intro T hT
  have hf : postcomp T (mujicaMap U) ∈ (compBoundedHolomorphicIdeal I).component E F U :=
    ⟨geometricPredual U, inferInstance, inferInstance, inferInstance, T, mujicaMap U, hT, rfl⟩
  have hJ := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem J _).1 (h hf)
  have heq : linearization (U := U) (postcomp T (mujicaMap U)) = T :=
    (eq_linearization_of_comp_mujicaMap (postcomp T (mujicaMap U)) fun x ↦ by
      rw [BoundedHolomorphicFunctions.postcomp_apply]).symm
  rwa [heq] at hJ

/-- Proposition 2.6(2): if `(I ∘ H^∞)(U, F) = ⊤`, then `I(G^∞(U), F) = ⊤`. -/
theorem component_eq_top_of_compBoundedHolomorphicIdeal_eq_top
    {I : ContinuousLinearMap.OperatorIdeal.{u}}
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
    (h : (compBoundedHolomorphicIdeal I).component E F U = ⊤) :
    I.component (geometricPredual U) F = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [Submodule.eq_top_iff'] at h
  have hf : postcomp T (mujicaMap U) ∈ (compBoundedHolomorphicIdeal I).component E F U := h _
  have hI := (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I _).1 hf
  have heq : linearization (U := U) (postcomp T (mujicaMap U)) = T :=
    (eq_linearization_of_comp_mujicaMap (postcomp T (mujicaMap U)) fun x ↦ by
      rw [BoundedHolomorphicFunctions.postcomp_apply]).symm
  rwa [heq] at hI

/-- Proposition 2.6(3): if `id_F ∈ I(F, F)`, then `(I ∘ H^∞)(U, F) = ⊤`. -/
theorem compBoundedHolomorphicIdeal_eq_top_of_id_mem
    {I : ContinuousLinearMap.OperatorIdeal.{u}}
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
    (hid : ContinuousLinearMap.id ℂ F ∈ I.component F F) :
    (compBoundedHolomorphicIdeal I).component E F U = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨F, inferInstance, inferInstance, inferInstance, ContinuousLinearMap.id ℂ F, f, hid, ?_⟩
  ext z
  simp

/-- Unconditional non-degenerate witness: on the open unit disc
`U = ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩`, the identity map `idDisc` is nonzero with
`‖idDisc‖ = 1`, belongs to `(K ∘ H^∞)(U, ℂ)`, and satisfies `‖idDisc‖_{K ∘ H^∞} = 1`. -/
theorem compBoundedHolomorphicIdeal_nonvacuity_witness :
    let U : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
    let idDisc : boundedHolomorphicFunctions ℂ U :=
      BoundedHolomorphicFunctions.of U id differentiableOn_id 1
        (fun _ hz ↦ (mem_ball_zero_iff.1 hz).le)
    idDisc ≠ 0 ∧
      ‖idDisc‖ = 1 ∧
      compBoundedHolomorphicMem ContinuousLinearMap.compactIdeal.{0} idDisc ∧
      compBoundedHolomorphicNorm
        ContinuousLinearMap.compactBanachIdeal.{0}.toNormedOperatorIdeal idDisc = 1 := by
  intro U idDisc
  have hnorm_le : ‖idDisc‖ ≤ 1 := by
    rw [← Submodule.norm_coe]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun z ↦ ?_
    rw [BoundedHolomorphicFunctions.of_apply, id_eq]
    exact (mem_ball_zero_iff.1 z.2).le
  have hnorm_ge : 1 ≤ ‖idDisc‖ := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    have hdiv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    set r : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hr_pos : 0 < r := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      linarith
    have hr_lt : r < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hrU : (r : ℂ) ∈ U := by
      rw [Opens.mem_mk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      exact hr_lt
    have hle : r ≤ ‖idDisc‖ := by
      calc r = ‖(r : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ = ‖(idDisc : U →ᵇ ℂ) ⟨(r : ℂ), hrU⟩‖ := by
            rw [BoundedHolomorphicFunctions.of_apply, id_eq]
        _ ≤ ‖(idDisc : U →ᵇ ℂ)‖ :=
            BoundedContinuousFunction.norm_coe_le_norm _ _
        _ = ‖idDisc‖ := Submodule.norm_coe idDisc
    linarith
  have hnorm : ‖idDisc‖ = 1 := le_antisymm hnorm_le hnorm_ge
  have hne : idDisc ≠ 0 := by
    intro h0
    have hnorm0 : ‖idDisc‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hsmul : smulLeft idDisc (1 : ℂ) = idDisc := by
    ext z
    simp [smulLeft_apply]
  have hmem : compBoundedHolomorphicMem ContinuousLinearMap.compactIdeal.{0} idDisc := by
    rw [← hsmul]
    exact (compBoundedHolomorphicIdeal ContinuousLinearMap.compactIdeal.{0}).smulLeft_mem
      ℂ ℂ U idDisc (1 : ℂ)
  have hcompNorm : compBoundedHolomorphicNorm
      ContinuousLinearMap.compactBanachIdeal.{0}.toNormedOperatorIdeal idDisc = 1 := by
    rw [← hsmul, compBoundedHolomorphicNorm_smulLeft, hnorm, norm_one, mul_one]
  exact ⟨hne, hnorm, hmem, hcompNorm⟩

end Papers.arxiv_2209_02956

end
