module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Ahmad,
   "Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators",
   arXiv:2210.04043 (v1), https://arxiv.org/abs/2210.04043. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04043.CircleExample
public import Papers.arxiv_2210_04043.InducedGENEO

/-!
# Compactification of Spaces of Group Equivariant Non-Expansive Operators

This module formalizes the second half of Subsection 4.4 (, `lines 1034–1199`) of
Faraz Ahmad, *Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive
Operators*, `arXiv:2210.04043v1`, culminating in the main compactification theorem for
collectionwise surjective spaces of GENEOs and its instantiation on the non-compact rational
unit-interval GENEO family `PerceptionPair.ratAffineGENEOSpace`.

## Main declarations

- **Collectionwise surjectivity and non-expansivity of $T$ and $\hat{T}$ (`lines 1036–1064`)**:
  `GENEO.IsCollectionwiseSurjective`, `GENEO.isCollectionwiseSurjective_iff_iUnion`,
  `GENEO.lipschitzWith_one_of_isCollectionwiseSurjective`,
  `GENEO.isCollectionwiseSurjective_extendedSpace`, `GENEO.lipschitzWith_one_extendHom`,
  `GENEO.lipschitzWith_one_semiCompactHom`.
- **Closure-extended homomorphism $\overline{\hat{T}} : \overline{\hat{G}} \to \overline{\hat{H}}$
  (`lines 1066–1119`)**:
  `GENEO.compactifyHomFun`, `GENEO.compactifyHomFun_restrict`,
  `GENEO.lipschitzWith_one_compactifyHomFun`, `GENEO.tendsto_compactifyHomFun`,
  `GENEO.compactifyHomFun_unique`, `GENEO.compactifyHomFun_toCompactificationGroup`,
  `GENEO.compactifyHom`, `GENEO.compactifyHom_toCompactificationGroup`,
  `GENEO.lipschitzWith_one_compactifyHom`.
- **$\overline{\hat{T}}$-equivariance, $\mathcal{F}_3$, and $\mathrm{cl}(\mathcal{F}_3)$
  (`lines 1123–1176`)**:
  `GENEO.isGEO_semiCompactExtend_compactifyHom`, `GENEO.compactify`, `GENEO.isometry_compactify`,
  `GENEO.compactifiedImageSpace`, `GENEO.semiCompactToCompactifiedIso`,
  `GENEO.toCompactifiedImageSpace`, `GENEO.isometry_toCompactifiedImageSpace`,
  `GENEO.toCompactifiedImageSpaceIso`, `GENEO.comm_compactifiedImageSpace`,
  `GENEO.compactifiedSpace`, `GENEO.isCompact_compactifiedSpace`,
  `GENEO.compactSpace_compactifiedSpace`, `GENEO.toCompactifiedSpace`,
  `GENEO.isometry_toCompactifiedSpace`, `GENEO.denseRange_toCompactifiedSpace`.
- **Definition and Main Theorem on compactification of GENEO spaces (`lines 1180–1199`)**:
  `GENEO.CompactificationEmbedding`, `GENEO.IsCompactification`,
  `GENEO.isCompactification_iff_exists`, `GENEO.compactificationEmbedding`,
  `GENEO.isCompactification_compactifiedSpace`, `GENEO.exists_compactification`.
- **Intended-domain instantiation on `ratAffineGENEOSpace`**:
  `PerceptionPair.isCollectionwiseSurjective_ratAffineGENEOSpace`,
  `PerceptionPair.ratAffineGENEOSpace_compactification_witness`.

## Source correspondence

Corresponds to Subsection 4.4 (, `lines 1034–1199`) of `arXiv:2210.04043v1`:
- Definition 6 (`lines 1036–1038`), , , ,
  , , , ,
  , Definition 7 (`lines 1180–1182`; note that the second printed
  `(\Phi^*, G^*)` in line 1181 is a typographical slip for the codomain pair `(\Psi^*, H^*)` as
  introduced in lines 370–373, 1180, and 1196–1197), and the Main Theorem (`lines 1192–1198`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04043

noncomputable section

open Filter Function Set UniformSpace
open scoped ENNReal NNReal Topology UniformConvergence lp

universe u v u' v'

namespace GENEO

/-! ### 1. Collectionwise Surjectivity and Non-Expansivity of $T$ and $\hat{T}$ -/

section CollectionwiseSurjective

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
  {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}

/-- A space $\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ of GENEOs
$(F, T) : (\Phi, G) \to (\Psi, H)$ is collectionwise surjective if for every $\psi \in \Psi$ there
exist $F \in \mathcal{F}$ and $\varphi \in \Phi$ such that $F(\varphi) = \psi$. -/
def IsCollectionwiseSurjective (𝓕 : Set (GENEO P Q T)) : Prop :=
  ∀ ψ : Q.Signals, ∃ F ∈ 𝓕, ∃ φ : P.Signals, F φ = ψ

/-- Explicit definition of `GENEO.IsCollectionwiseSurjective`. -/
theorem isCollectionwiseSurjective_def (𝓕 : Set (GENEO P Q T)) :
    IsCollectionwiseSurjective 𝓕 = (∀ ψ : Q.Signals, ∃ F ∈ 𝓕, ∃ φ : P.Signals, F φ = ψ) := rfl

@[simp, grind =]
theorem isCollectionwiseSurjective_iff {𝓕 : Set (GENEO P Q T)} :
    IsCollectionwiseSurjective 𝓕 ↔ ∀ ψ : Q.Signals, ∃ F ∈ 𝓕, ∃ φ : P.Signals, F φ = ψ :=
  Iff.rfl

/-- Set-union characterization $\bigcup_{F \in \mathcal{F}} F(\Phi) = \Psi$ of
`GENEO.IsCollectionwiseSurjective`. -/
theorem isCollectionwiseSurjective_iff_iUnion {𝓕 : Set (GENEO P Q T)} :
    IsCollectionwiseSurjective 𝓕 ↔ (⋃ F ∈ 𝓕, Set.range ⇑F) = Set.univ := by
  simp [IsCollectionwiseSurjective, Set.eq_univ_iff_forall]

private lemma edist_groupSpace_eq_iSup {Z : Type*} [Nonempty Z] (R : PerceptionPair Z)
    (a b : R.GroupSpace) :
    edist a b = ⨆ φ : R.Signals, edist (R.act φ a) (R.act φ b) := by
  rw [Subtype.edist_eq, PerceptionPair.edist_autSpace_eq, PerceptionPair.autEDist_def,
    iSup_subtype']
  rfl

/-- If a space $\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ of GENEOs
$(F, T) : (\Phi, G) \to (\Psi, H)$ is collectionwise surjective, then the reference group
homomorphism $T : G \to H$ is non-expansive (`1`-Lipschitz with respect to $D_{\mathrm{Aut}}$). -/
theorem lipschitzWith_one_of_isCollectionwiseSurjective {𝓕 : Set (GENEO P Q T)}
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    LipschitzWith 1 T := by
  intro a b
  rw [ENNReal.coe_one, one_mul, edist_groupSpace_eq_iSup, edist_groupSpace_eq_iSup]
  refine iSup_le fun ψ ↦ ?_
  obtain ⟨F, _, φ, rfl⟩ := h𝓕 ψ
  rw [← F.map_act φ a, ← F.map_act φ b]
  exact (F.edist_map_le _ _).trans
    (le_iSup (fun φ' : P.Signals ↦ edist (P.act φ' a) (P.act φ' b)) φ)

/-- Real-valued $D_{\mathrm{Aut}}$ non-expansivity of $T$ under `IsCollectionwiseSurjective 𝓕` when
`P.Domain` and `Q.Domain` are bounded metric spaces. -/
theorem dist_hom_le_of_isCollectionwiseSurjective
    [PerceptionPair.IsSignalMetric P.signals] [BoundedSpace P.Domain]
    [PerceptionPair.IsSignalMetric Q.signals] [BoundedSpace Q.Domain]
    {𝓕 : Set (GENEO P Q T)} (h𝓕 : IsCollectionwiseSurjective 𝓕) (a b : P.GroupSpace) :
    dist (T a) (T b) ≤ dist a b := by
  simpa only [NNReal.coe_one, one_mul] using
    (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕).dist_le_mul a b

/-- Whenever $\mathcal{F}$ is collectionwise surjective, the induced space $\mathcal{F}_1$ on
$(\hat{\Phi}, \hat{G}) \to (\hat{\Psi}, \hat{H})$ is also collectionwise surjective. -/
theorem isCollectionwiseSurjective_extendedSpace
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    {𝓕 : Set (GENEO P Q T)} (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    IsCollectionwiseSurjective (extendedSpace 𝓕) := by
  intro ψh
  obtain ⟨ψ, rfl⟩ := Q.toExtendedSignals.surjective ψh
  obtain ⟨F, hF, φ, rfl⟩ := h𝓕 ψ
  exact ⟨F.extend, ⟨F, hF, rfl⟩, P.toExtendedSignals φ, F.extend_toExtendedSignals φ⟩

/-- When $\mathcal{F}$ is collectionwise surjective, the induced group homomorphism
$\hat{T} : \hat{G} \to \hat{H}$ (`extendHom P Q T`) is non-expansive (`1`-Lipschitz). -/
theorem lipschitzWith_one_extendHom
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    {𝓕 : Set (GENEO P Q T)} (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    LipschitzWith 1 (extendHom P Q T) :=
  lipschitzWith_one_of_isCollectionwiseSurjective (isCollectionwiseSurjective_extendedSpace h𝓕)

/-- Non-expansivity of `semiCompactHom P Q T` whenever `T` is `1`-Lipschitz. -/
theorem lipschitzWith_one_semiCompactHom_of_lipschitz
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    (hT : LipschitzWith 1 T) :
    LipschitzWith 1 (semiCompactHom P Q T) := by
  intro a b
  obtain ⟨a₀, rfl⟩ := P.extendedToSemiCompactGroup.surjective a
  obtain ⟨b₀, rfl⟩ := P.extendedToSemiCompactGroup.surjective b
  rw [semiCompactHom_extendedToSemiCompactGroup, semiCompactHom_extendedToSemiCompactGroup,
    Q.isometry_extendedToSemiCompactGroup.edist_eq,
    P.isometry_extendedToSemiCompactGroup.edist_eq]
  obtain ⟨g₁, rfl⟩ := P.toExtendedGroup_surjective a₀
  obtain ⟨g₂, rfl⟩ := P.toExtendedGroup_surjective b₀
  rw [extendHom_toExtendedGroup, extendHom_toExtendedGroup, Q.isometry_toExtendedGroup.edist_eq,
    P.isometry_toExtendedGroup.edist_eq]
  exact hT g₁ g₂

/-- When $\mathcal{F}$ is collectionwise surjective, `semiCompactHom P Q T` is non-expansive. -/
theorem lipschitzWith_one_semiCompactHom
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    {𝓕 : Set (GENEO P Q T)} (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    LipschitzWith 1 (semiCompactHom P Q T) :=
  lipschitzWith_one_semiCompactHom_of_lipschitz
    (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕)

end CollectionwiseSurjective

/-! ### 2. Closure-Extended Homomorphism $\overline{\hat{T}} : \overline{\hat{G}} \to
\overline{\hat{H}}$ -/

section ExtendedHomomorphism

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
  {P : PerceptionPair X} {Q : PerceptionPair Y}
  [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]

/-- When `Q.signals` is totally bounded, $\overline{\hat{H}}$ (`Q.compactification.GroupSpace`) is
a complete uniform space. -/
theorem completeSpace_compactification_groupSpace (hΨ : TotallyBounded Q.signals) :
    CompleteSpace Q.compactification.GroupSpace := by
  have : CompactSpace Q.compactification.GroupSpace :=
    Q.compactSpace_compactification_groupSpace hΨ
  exact completeSpace_of_isComplete_univ isCompact_univ.isComplete

variable (P Q) in
/-- Underlying map $\overline{\hat{T}} : \overline{\hat{G}} \to \overline{\hat{H}}$ extending
$\hat{T} : \hat{G} \to \hat{H}$ along the dense isometric inclusion
$\hat{G} \hookrightarrow \overline{\hat{G}}$. -/
def compactifyHomFun (T : P.GroupSpace →* Q.GroupSpace) :
    P.compactification.GroupSpace → Q.compactification.GroupSpace :=
  (P.isometry_semiCompactToCompactificationGroup.isUniformInducing.isDenseInducing
    P.denseRange_semiCompactToCompactificationGroup).extend
    (⇑Q.semiCompactToCompactificationGroup ∘ ⇑(semiCompactHom P Q T))

/-- Explicit definition of `GENEO.compactifyHomFun`. -/
theorem compactifyHomFun_def (T : P.GroupSpace →* Q.GroupSpace) :
    compactifyHomFun P Q T =
      (P.isometry_semiCompactToCompactificationGroup.isUniformInducing.isDenseInducing
        P.denseRange_semiCompactToCompactificationGroup).extend
        (⇑Q.semiCompactToCompactificationGroup ∘ ⇑(semiCompactHom P Q T)) := rfl

private lemma lipschitzWith_one_targetHom {T : P.GroupSpace →* Q.GroupSpace}
    (hT : LipschitzWith 1 T) :
    LipschitzWith 1 (⇑Q.semiCompactToCompactificationGroup ∘ ⇑(semiCompactHom P Q T)) := by
  have h := Q.isometry_semiCompactToCompactificationGroup.lipschitzWith.comp
    (lipschitzWith_one_semiCompactHom_of_lipschitz hT)
  simpa using h

/-- Restriction identity $\overline{\hat{T}}|_{\hat{G}} = \hat{T}$ when `Q.signals` is totally
bounded and `T` is non-expansive. -/
theorem compactifyHomFun_restrict {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T)
    (gh : P.semiCompactPair.GroupSpace) :
    compactifyHomFun P Q T (P.semiCompactToCompactificationGroup gh) =
      Q.semiCompactToCompactificationGroup (semiCompactHom P Q T gh) := by
  have : CompleteSpace Q.compactification.GroupSpace :=
    completeSpace_compactification_groupSpace hΨ
  rw [compactifyHomFun_def]
  exact uniformly_extend_of_ind P.isometry_semiCompactToCompactificationGroup.isUniformInducing
    P.denseRange_semiCompactToCompactificationGroup
    (lipschitzWith_one_targetHom hT).uniformContinuous gh

/-- Continuity of $\overline{\hat{T}}$ on $\overline{\hat{G}}$ when `Q.signals` is totally bounded
and `T` is non-expansive. -/
theorem continuous_compactifyHomFun {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T) :
    Continuous (compactifyHomFun P Q T) := by
  have : CompleteSpace Q.compactification.GroupSpace :=
    completeSpace_compactification_groupSpace hΨ
  rw [compactifyHomFun_def]
  exact (uniformContinuous_uniformly_extend
    P.isometry_semiCompactToCompactificationGroup.isUniformInducing
    P.denseRange_semiCompactToCompactificationGroup
    (lipschitzWith_one_targetHom hT).uniformContinuous).continuous

private lemma lipschitzWith_one_of_denseRange {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {i : α → β} {g : β → γ}
    (hi_iso : Isometry i) (hi_dense : DenseRange i) (hg_cont : Continuous g)
    (hbound : ∀ u v : α, edist (g (i u)) (g (i v)) ≤ edist u v) :
    LipschitzWith 1 g := by
  intro a b
  rw [ENNReal.coe_one, one_mul]
  have hd : DenseRange (Prod.map i i) := hi_dense.prodMap hi_dense
  have hclosed : IsClosed {p : β × β | edist (g p.1) (g p.2) ≤ edist p.1 p.2} :=
    isClosed_le (continuous_edist.comp (hg_cont.prodMap hg_cont)) continuous_edist
  have hsub : Set.range (Prod.map i i) ⊆
      {p : β × β | edist (g p.1) (g p.2) ≤ edist p.1 p.2} := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change edist (g (i u)) (g (i v)) ≤ edist (i u) (i v)
    rw [hi_iso.edist_eq]
    exact hbound u v
  exact hclosed.closure_subset_iff.mpr hsub (hd (a, b))

/-- Non-expansiveness (`1`-Lipschitzness) of $\overline{\hat{T}} : \overline{\hat{G}} \to
\overline{\hat{H}}$. -/
theorem lipschitzWith_one_compactifyHomFun {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T) :
    LipschitzWith 1 (compactifyHomFun P Q T) :=
  lipschitzWith_one_of_denseRange P.isometry_semiCompactToCompactificationGroup
    P.denseRange_semiCompactToCompactificationGroup (continuous_compactifyHomFun hΨ hT) fun u v ↦ by
      rw [compactifyHomFun_restrict hΨ hT u, compactifyHomFun_restrict hΨ hT v]
      simpa only [ENNReal.coe_one, one_mul, Function.comp_apply] using
        lipschitzWith_one_targetHom hT u v

/-- Sequential characterization $\overline{\hat{T}}(\lim_{n \to \infty} \hat{g}_n) =
\lim_{n \to \infty} \hat{T}(\hat{g}_n)$ for any sequence in $\hat{G}$ converging to
$\overline{g} \in \overline{\hat{G}}$. -/
theorem tendsto_compactifyHomFun {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T)
    {u : ℕ → P.semiCompactPair.GroupSpace} {gbar : P.compactification.GroupSpace}
    (hu : Tendsto (fun n ↦ P.semiCompactToCompactificationGroup (u n)) atTop (𝓝 gbar)) :
    Tendsto (fun n ↦ Q.semiCompactToCompactificationGroup (semiCompactHom P Q T (u n))) atTop
      (𝓝 (compactifyHomFun P Q T gbar)) :=
  (((continuous_compactifyHomFun hΨ hT).tendsto gbar).comp hu).congr fun n ↦
    compactifyHomFun_restrict hΨ hT (u n)

/-- Uniqueness of $\overline{\hat{T}}$: any continuous map $S : \overline{\hat{G}} \to
\overline{\hat{H}}$ agreeing with $\hat{T}$ on $\hat{G}$ equals `compactifyHomFun P Q T`. -/
theorem compactifyHomFun_unique {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals)
    {S : P.compactification.GroupSpace → Q.compactification.GroupSpace} (hS : Continuous S)
    (hST : ∀ gh : P.semiCompactPair.GroupSpace,
      S (P.semiCompactToCompactificationGroup gh) =
        Q.semiCompactToCompactificationGroup (semiCompactHom P Q T gh)) :
    S = compactifyHomFun P Q T := by
  have : CompleteSpace Q.compactification.GroupSpace :=
    completeSpace_compactification_groupSpace hΨ
  rw [compactifyHomFun_def]
  exact (uniformly_extend_unique P.isometry_semiCompactToCompactificationGroup.isUniformInducing
    P.denseRange_semiCompactToCompactificationGroup hST hS).symm

/-- Natural commutativity $k_2 \circ T = \overline{\hat{T}} \circ k_1$. -/
theorem compactifyHomFun_toCompactificationGroup {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T) (g : P.GroupSpace) :
    compactifyHomFun P Q T (P.toCompactificationGroup g) = Q.toCompactificationGroup (T g) := by
  rw [P.toCompactificationGroup_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
    compactifyHomFun_restrict hΨ hT]
  change Q.semiCompactToCompactificationGroup
      (semiCompactHom P Q T (P.extendedToSemiCompactGroup (P.toExtendedGroup g))) = _
  rw [semiCompactHom_extendedToSemiCompactGroup, extendHom_toExtendedGroup]
  rfl

/-- Identity preservation $\overline{\hat{T}}(1) = 1$. -/
theorem compactifyHomFun_one {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T) :
    compactifyHomFun P Q T 1 = 1 := by
  simpa only [map_one] using compactifyHomFun_restrict hΨ hT 1

/-- Multiplicativity $\overline{\hat{T}}(\overline{a}\overline{b}) =
\overline{\hat{T}}(\overline{a})\overline{\hat{T}}(\overline{b})$ proved by continuity of group
multiplication in the topological groups $\overline{\hat{G}}$ and $\overline{\hat{H}}$. -/
theorem compactifyHomFun_mul {T : P.GroupSpace →* Q.GroupSpace}
    (hΨ : TotallyBounded Q.signals) (hT : LipschitzWith 1 T)
    (a b : P.compactification.GroupSpace) :
    compactifyHomFun P Q T (a * b) =
      compactifyHomFun P Q T a * compactifyHomFun P Q T b := by
  let incl := P.semiCompactToCompactificationGroup
  have hd : DenseRange (Prod.map incl incl) :=
    P.denseRange_semiCompactToCompactificationGroup.prodMap
      P.denseRange_semiCompactToCompactificationGroup
  have hcont : Continuous (compactifyHomFun P Q T) := continuous_compactifyHomFun hΨ hT
  have hclosed : IsClosed {p : P.compactification.GroupSpace × P.compactification.GroupSpace |
      compactifyHomFun P Q T (p.1 * p.2) =
        compactifyHomFun P Q T p.1 * compactifyHomFun P Q T p.2} :=
    isClosed_eq (hcont.comp continuous_mul)
      ((hcont.comp continuous_fst).mul (hcont.comp continuous_snd))
  have hsub : Set.range (Prod.map incl incl) ⊆
      {p : P.compactification.GroupSpace × P.compactification.GroupSpace |
        compactifyHomFun P Q T (p.1 * p.2) =
          compactifyHomFun P Q T p.1 * compactifyHomFun P Q T p.2} := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change compactifyHomFun P Q T (incl u * incl v) =
      compactifyHomFun P Q T (incl u) * compactifyHomFun P Q T (incl v)
    rw [← map_mul incl, compactifyHomFun_restrict hΨ hT (u * v),
      compactifyHomFun_restrict hΨ hT u, compactifyHomFun_restrict hΨ hT v, map_mul, map_mul]
  exact hclosed.closure_subset_iff.mpr hsub (hd (a, b))

/-- Bundled group homomorphism $\overline{\hat{T}} : \overline{\hat{G}} \to \overline{\hat{H}}$
associated with a collectionwise surjective space
$\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ when $\Psi$ is totally bounded. -/
def compactifyHom {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    P.compactification.GroupSpace →* Q.compactification.GroupSpace where
  toFun := compactifyHomFun P Q T
  map_one' := compactifyHomFun_one hΨ (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕)
  map_mul' := compactifyHomFun_mul hΨ (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕)

/-- Explicit underlying function of `GENEO.compactifyHom`. -/
theorem coe_compactifyHom {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    ⇑(compactifyHom hΨ h𝓕) = compactifyHomFun P Q T := rfl

@[simp, grind =]
theorem compactifyHom_restrict {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕)
    (gh : P.semiCompactPair.GroupSpace) :
    compactifyHom hΨ h𝓕 (P.semiCompactToCompactificationGroup gh) =
      Q.semiCompactToCompactificationGroup (semiCompactHom P Q T gh) :=
  compactifyHomFun_restrict hΨ (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕) gh

/-- Commutativity $k_2 \circ T = \overline{\hat{T}} \circ k_1$ along `toCompactificationGroup`. -/
@[simp, grind =]
theorem compactifyHom_toCompactificationGroup {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) (g : P.GroupSpace) :
    compactifyHom hΨ h𝓕 (P.toCompactificationGroup g) = Q.toCompactificationGroup (T g) :=
  compactifyHomFun_toCompactificationGroup hΨ
    (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕) g

/-- Non-expansivity of `GENEO.compactifyHom`. -/
theorem lipschitzWith_one_compactifyHom {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    LipschitzWith 1 (compactifyHom hΨ h𝓕) :=
  lipschitzWith_one_compactifyHomFun hΨ (lipschitzWith_one_of_isCollectionwiseSurjective h𝓕)

end ExtendedHomomorphism

/-! ### 3. $\overline{\hat{T}}$-Equivariance, $\mathcal{F}_3$, and Compactness of
$\mathrm{cl}(\mathcal{F}_3)$ -/

section GENEOCompactification

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
  {P : PerceptionPair X} {Q : PerceptionPair Y}
  [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]

/-- Every closure-extended operator $\overline{\hat{F}} : \overline{\hat{\Phi}} \to
\overline{\hat{\Psi}}$ is equivariant with respect to $\overline{\hat{T}} : \overline{\hat{G}} \to
\overline{\hat{H}}$. -/
theorem isGEO_semiCompactExtend_compactifyHom {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : GENEO P Q T) :
    PerceptionPair.IsGEO P.compactification Q.compactification (compactifyHom hΨ h𝓕)
      ⇑F.semiCompactExtend := by
  intro φbar gbar
  have hactP : Continuous (fun g : P.compactification.GroupSpace ↦
      P.compactification.act φbar g) :=
    P.compactification.continuous_act.comp (Continuous.prodMk_right φbar)
  have hactQ : Continuous (fun h : Q.compactification.GroupSpace ↦
      Q.compactification.act (F.semiCompactExtend φbar) h) :=
    Q.compactification.continuous_act.comp (Continuous.prodMk_right (F.semiCompactExtend φbar))
  have hF_cont : Continuous ⇑F.semiCompactExtend := F.semiCompactExtend.lipschitz.continuous
  have hT_cont : Continuous ⇑(compactifyHom hΨ h𝓕) :=
    (lipschitzWith_one_compactifyHom hΨ h𝓕).continuous
  have hclosed : IsClosed {g : P.compactification.GroupSpace |
      F.semiCompactExtend (P.compactification.act φbar g) =
        Q.compactification.act (F.semiCompactExtend φbar) (compactifyHom hΨ h𝓕 g)} :=
    isClosed_eq (hF_cont.comp hactP) (hactQ.comp hT_cont)
  have hsub : Set.range P.semiCompactToCompactificationGroup ⊆
      {g : P.compactification.GroupSpace |
        F.semiCompactExtend (P.compactification.act φbar g) =
          Q.compactification.act (F.semiCompactExtend φbar) (compactifyHom hΨ h𝓕 g)} := by
    rintro _ ⟨gh, rfl⟩
    change F.semiCompactExtend
        (P.compactification.act φbar (P.semiCompactToCompactificationGroup gh)) =
      Q.compactification.act (F.semiCompactExtend φbar)
        (compactifyHom hΨ h𝓕 (P.semiCompactToCompactificationGroup gh))
    rw [compactifyHom_restrict hΨ h𝓕 gh]
    exact F.semiCompactExtend.map_act φbar gh
  exact hclosed.closure_subset_iff.mpr hsub
    (P.denseRange_semiCompactToCompactificationGroup gbar)

/-- Bundled GENEO $(\overline{\hat{F}}, \overline{\hat{T}}) :
(\overline{\hat{\Phi}}, \overline{\hat{G}}) \to (\overline{\hat{\Psi}}, \overline{\hat{H}})$
associated with $F \in \mathcal{F}_T^{\mathrm{all}}$. -/
def compactify {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : GENEO P Q T) :
    GENEO P.compactification Q.compactification (compactifyHom hΨ h𝓕) where
  toFun := ⇑F.semiCompactExtend
  equivariant := isGEO_semiCompactExtend_compactifyHom hΨ h𝓕 F
  lipschitz := F.semiCompactExtend.lipschitz

@[simp, grind =]
theorem coe_compactify {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : GENEO P Q T) :
    ⇑(F.compactify hΨ h𝓕) = ⇑F.semiCompactExtend := rfl

/-- `F ↦ F.compactify hΨ h𝓕` preserves extended uniform operator distances identically. -/
theorem isometry_compactify {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    Isometry (compactify hΨ h𝓕 :
      GENEO P Q T → GENEO P.compactification Q.compactification (compactifyHom hΨ h𝓕)) :=
  fun F₁ F₂ ↦ isometry_semiCompactExtend F₁ F₂

/-- The space $\mathcal{F}_3 := \{(\overline{\hat{F}}, \overline{\hat{T}}) \mid F \in \mathcal{F}\}
\subseteq \mathcal{F}^{\mathrm{all}}_{\overline{\hat{T}}}$. -/
def compactifiedImageSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    Set (GENEO P.compactification Q.compactification (compactifyHom hΨ h𝓕)) :=
  compactify hΨ h𝓕 '' 𝓕

/-- Explicit definition of `GENEO.compactifiedImageSpace`. -/
theorem compactifiedImageSpace_def {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    compactifiedImageSpace hΨ h𝓕 = compactify hΨ h𝓕 '' 𝓕 := rfl

/-- Isometric re-indexing equivalence $\mathcal{F}_2 \simeq_{\mathrm{iso}} \mathcal{F}_3$
witnessing that $D^2_{\mathrm{GENEO}}$ and $D^3_{\mathrm{GENEO}}$ depend only on the underlying
maps $\overline{\hat{\Phi}} \to \overline{\hat{\Psi}}$. -/
def semiCompactToCompactifiedIso {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    ↥(semiCompactSpace 𝓕) ≃ᵢ ↥(compactifiedImageSpace hΨ h𝓕) :=
  let fwd : ↥(semiCompactSpace 𝓕) → ↥(compactifiedImageSpace hΨ h𝓕) := fun G ↦
    ⟨{ toFun := ⇑G.1
       equivariant := by
         have hG' : G.1 ∈ semiCompactExtend '' 𝓕 := semiCompactSpace_eq_image 𝓕 ▸ G.2
         obtain ⟨F, _, hFG⟩ := hG'
         have hcoe : ⇑G.1 = ⇑F.semiCompactExtend := congrArg DFunLike.coe hFG.symm
         rw [hcoe]
         exact isGEO_semiCompactExtend_compactifyHom hΨ h𝓕 F
       lipschitz := G.1.lipschitz },
     by
       have hG' : G.1 ∈ semiCompactExtend '' 𝓕 := semiCompactSpace_eq_image 𝓕 ▸ G.2
       obtain ⟨F, hF, hFG⟩ := hG'
       exact ⟨F, hF, GENEO.ext (funext fun ψ ↦ DFunLike.congr_fun hFG ψ)⟩⟩
  have hiso : Isometry fwd := fun _ _ ↦ rfl
  have hsurj : Function.Surjective fwd := by
    rintro ⟨_, F, hF, rfl⟩
    refine ⟨⟨F.semiCompactExtend, ?_⟩, rfl⟩
    rw [semiCompactSpace_eq_image]
    exact ⟨F, hF, rfl⟩
  { toEquiv := Equiv.ofBijective fwd ⟨hiso.injective, hsurj⟩
    isometry_toFun := hiso }

/-- The canonical correspondence $f = f_2 \circ f_1 : \mathcal{F} \to \mathcal{F}_3$ sending
$F \in \mathcal{F}$ to $(\overline{\hat{F}}, \overline{\hat{T}}) \in \mathcal{F}_3$. -/
def toCompactifiedImageSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : ↥𝓕) :
    ↥(compactifiedImageSpace hΨ h𝓕) :=
  ⟨F.1.compactify hΨ h𝓕, ⟨F.1, F.2, rfl⟩⟩

@[simp, grind =]
theorem coe_toCompactifiedImageSpace {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : ↥𝓕) :
    (toCompactifiedImageSpace hΨ h𝓕 F).1 = F.1.compactify hΨ h𝓕 := rfl

/-- `toCompactifiedImageSpace` agrees with composing $f_1 : \mathcal{F} \to \mathcal{F}_1$,
$f_2 : \mathcal{F}_1 \to \mathcal{F}_2$, and the identity re-indexing $\mathcal{F}_2 \to
\mathcal{F}_3$. -/
theorem toCompactifiedImageSpace_eq_comp {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : ↥𝓕) :
    toCompactifiedImageSpace hΨ h𝓕 F =
      semiCompactToCompactifiedIso hΨ h𝓕 (toSemiCompactSpace 𝓕 (toExtendedSpace 𝓕 F)) := by
  apply Subtype.ext
  apply GENEO.ext
  funext ψ
  change F.1.semiCompactExtend ψ = (toSemiCompactSpace 𝓕 (toExtendedSpace 𝓕 F)).1 ψ
  rw [coe_toSemiCompactSpace, coe_toExtendedSpace, semiCompactExtend_def]

/-- The correspondence $f = f_2 \circ f_1 : \mathcal{F} \to \mathcal{F}_3$ is an isometry. -/
theorem isometry_toCompactifiedImageSpace {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    Isometry (toCompactifiedImageSpace hΨ h𝓕) :=
  fun F₁ F₂ ↦ isometry_compactify hΨ h𝓕 F₁.1 F₂.1

/-- Bijectivity of $f : \mathcal{F} \to \mathcal{F}_3$. -/
theorem bijective_toCompactifiedImageSpace {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    Function.Bijective (toCompactifiedImageSpace hΨ h𝓕) :=
  ⟨(isometry_toCompactifiedImageSpace hΨ h𝓕).injective,
    by rintro ⟨_, F, hF, rfl⟩; exact ⟨⟨F, hF⟩, rfl⟩⟩

/-- Isometric equivalence $f : \mathcal{F} \simeq_{\mathrm{iso}} \mathcal{F}_3$. -/
def toCompactifiedImageSpaceIso {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    ↥𝓕 ≃ᵢ ↥(compactifiedImageSpace hΨ h𝓕) where
  toEquiv := Equiv.ofBijective (toCompactifiedImageSpace hΨ h𝓕)
    (bijective_toCompactifiedImageSpace hΨ h𝓕)
  isometry_toFun := isometry_toCompactifiedImageSpace hΨ h𝓕

/-- Pointwise commutativity $\overline{\hat{F}}(\hat{\varphi}) = \widehat{F(\varphi)}$ for every
$\varphi \in \Phi$. -/
@[simp, grind =]
theorem compactify_toCompactificationSignals {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : GENEO P Q T) (φ : P.Signals) :
    (F.compactify hΨ h𝓕) (P.toCompactificationSignals φ) =
      Q.toCompactificationSignals (F φ) :=
  toCompactificationSignals_apply_semiCompactExtend F φ

/-- Function-composition form $i_2 \circ F = f(F) \circ i_1$ for every $F \in \mathcal{F}$. -/
theorem comm_compactifiedImageSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : ↥𝓕) :
    Q.toCompactificationSignals ∘ ⇑F.1 =
      ⇑(toCompactifiedImageSpace hΨ h𝓕 F).1 ∘ P.toCompactificationSignals := by
  funext φ
  exact (compactify_toCompactificationSignals hΨ h𝓕 F.1 φ).symm

/-- When $\Phi$ and $\Psi$ are totally bounded, the ambient space
$\mathcal{F}^{\mathrm{all}}_{\overline{\hat{T}}}$ of all GENEOs with respect to
$\overline{\hat{T}}$ is compact. -/
theorem compactSpace_allCompactifiedGENEO {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΦ : TotallyBounded P.signals) (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    CompactSpace (GENEO P.compactification Q.compactification (compactifyHom hΨ h𝓕)) := by
  have : CompactSpace P.compactification.Signals := P.compactSpace_closedExtendedSignals hΦ
  have : CompactSpace Q.compactification.Signals := Q.compactSpace_closedExtendedSignals hΨ
  exact inferInstance

/-- The compactified operator space $\mathrm{cl}(\mathcal{F}_3) \subseteq
\mathcal{F}^{\mathrm{all}}_{\overline{\hat{T}}}$. -/
def compactifiedSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    Set (GENEO P.compactification Q.compactification (compactifyHom hΨ h𝓕)) :=
  closure (compactifiedImageSpace hΨ h𝓕)

/-- Explicit definition of `GENEO.compactifiedSpace`. -/
theorem compactifiedSpace_def {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    compactifiedSpace hΨ h𝓕 = closure (compactifiedImageSpace hΨ h𝓕) := rfl

/-- The closure $\mathrm{cl}(\mathcal{F}_3)$ in $\mathcal{F}^{\mathrm{all}}_{\overline{\hat{T}}}$
is compact whenever $\Phi$ and $\Psi$ are totally bounded. -/
theorem isCompact_compactifiedSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΦ : TotallyBounded P.signals) (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    _root_.IsCompact (compactifiedSpace hΨ h𝓕) := by
  have : CompactSpace (GENEO P.compactification Q.compactification (compactifyHom hΨ h𝓕)) :=
    compactSpace_allCompactifiedGENEO hΦ hΨ h𝓕
  exact isClosed_closure.isCompact

/-- Typeclass compactness of `↥(compactifiedSpace hΨ h𝓕)`. -/
theorem compactSpace_compactifiedSpace {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΦ : TotallyBounded P.signals) (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    CompactSpace ↥(compactifiedSpace hΨ h𝓕) :=
  isCompact_iff_compactSpace.mp (isCompact_compactifiedSpace hΦ hΨ h𝓕)

/-- Canonical dense isometric embedding $f : \mathcal{F} \to \mathrm{cl}(\mathcal{F}_3)$ into the
compactified space of GENEOs. -/
def toCompactifiedSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : ↥𝓕) :
    ↥(compactifiedSpace hΨ h𝓕) :=
  Set.inclusion subset_closure (toCompactifiedImageSpace hΨ h𝓕 F)

@[simp, grind =]
theorem coe_toCompactifiedSpace {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΨ : TotallyBounded Q.signals) (h𝓕 : IsCollectionwiseSurjective 𝓕) (F : ↥𝓕) :
    (toCompactifiedSpace hΨ h𝓕 F).1 = F.1.compactify hΨ h𝓕 := rfl

/-- `toCompactifiedSpace` is an isometry. -/
theorem isometry_toCompactifiedSpace {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    Isometry (toCompactifiedSpace hΨ h𝓕) :=
  fun F₁ F₂ ↦ isometry_compactify hΨ h𝓕 F₁.1 F₂.1

/-- `toCompactifiedSpace` has dense range in $\mathrm{cl}(\mathcal{F}_3)$. -/
theorem denseRange_toCompactifiedSpace {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)} (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    DenseRange (toCompactifiedSpace hΨ h𝓕) := by
  intro ⟨G, hG⟩
  rw [mem_closure_iff]
  rintro U hU hGU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  obtain ⟨_, hV', ⟨F, hF, rfl⟩⟩ := mem_closure_iff.mp hG V hV hGU
  exact ⟨toCompactifiedSpace hΨ h𝓕 ⟨F, hF⟩, hV', ⟨⟨F, hF⟩, rfl⟩⟩

end GENEOCompactification

/-! ### 4. Definition and Main Theorem on Compactification of Spaces of GENEOs -/

section MainTheorem

/-- Bundled compactification embedding of a space
$\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ of GENEOs
$(F, T) : (\Phi, G) \to (\Psi, H)$ into a compact space
$\mathcal{F}^* \subseteq \mathcal{F}_{T^*}^{\mathrm{all}}$ of GENEOs
$(F^*, T^*) : (\Phi^*, G^*) \to (\Psi^*, H^*)$, consisting of compactifications
$(j_1, i_1, k_1) : (\Phi, G) \hookrightarrow (\Phi^*, G^*)$ and
$(j_2, i_2, k_2) : (\Psi, H) \hookrightarrow (\Psi^*, H^*)$ together with a dense isometric
embedding $f : \mathcal{F} \to \mathcal{F}^*$ satisfying $i_2 \circ F = f(F) \circ i_1$ for all
$F \in \mathcal{F}$ and $k_2 \circ T = T^* \circ k_1$. -/
structure CompactificationEmbedding {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    (𝓕 : Set (GENEO P Q T))
    {X_star : Type u'} {Y_star : Type v'} [Nonempty X_star] [Nonempty Y_star]
    {P_star : PerceptionPair X_star} {Q_star : PerceptionPair Y_star}
    {T_star : P_star.GroupSpace →* Q_star.GroupSpace}
    (𝓕_star : Set (GENEO P_star Q_star T_star)) where
  /-- Compactification embedding $(j_1, i_1, k_1)$ of $(\Phi, G)$ into $(\Phi^*, G^*)$. -/
  sourcePair : P.CompactificationEmbedding P_star
  /-- Compactification embedding $(j_2, i_2, k_2)$ of $(\Psi, H)$ into $(\Psi^*, H^*)$. -/
  targetPair : Q.CompactificationEmbedding Q_star
  /-- Compactness of the target GENEO space $\mathcal{F}^*$. -/
  compact_space : CompactSpace ↥𝓕_star
  /-- Embedding $f : \mathcal{F} \to \mathcal{F}^*$. -/
  f : ↥𝓕 → ↥𝓕_star
  /-- Distance preservation of $f$. -/
  isometry_f : Isometry f
  /-- Density of $f(\mathcal{F})$ in $\mathcal{F}^*$. -/
  denseRange_f : DenseRange f
  /-- Operator commutativity $i_2 \circ F = f(F) \circ i_1$ for every $F \in \mathcal{F}$. -/
  comm_operator : ∀ (F : ↥𝓕) (φ : P.Signals),
    targetPair.i (F.1 φ) = (f F).1 (sourcePair.i φ)
  /-- Homomorphism commutativity $k_2 \circ T = T^* \circ k_1$. -/
  comm_hom : ∀ g : P.GroupSpace, targetPair.k (T g) = T_star (sourcePair.k g)

/-- A space $\mathcal{F}^* \subseteq \mathcal{F}_{T^*}^{\mathrm{all}}$ of GENEOs
$(F^*, T^*) : (\Phi^*, G^*) \to (\Psi^*, H^*)$ is a compactification of
$\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ if there exists a bundled
`GENEO.CompactificationEmbedding 𝓕 𝓕_star`. -/
def IsCompactification {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    (𝓕 : Set (GENEO P Q T))
    {X_star : Type u'} {Y_star : Type v'} [Nonempty X_star] [Nonempty Y_star]
    {P_star : PerceptionPair X_star} {Q_star : PerceptionPair Y_star}
    {T_star : P_star.GroupSpace →* Q_star.GroupSpace}
    (𝓕_star : Set (GENEO P_star Q_star T_star)) : Prop :=
  Nonempty (CompactificationEmbedding 𝓕 𝓕_star)

/-- Explicit definition of `GENEO.IsCompactification`. -/
theorem isCompactification_def {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    (𝓕 : Set (GENEO P Q T))
    {X_star : Type u'} {Y_star : Type v'} [Nonempty X_star] [Nonempty Y_star]
    {P_star : PerceptionPair X_star} {Q_star : PerceptionPair Y_star}
    {T_star : P_star.GroupSpace →* Q_star.GroupSpace}
    (𝓕_star : Set (GENEO P_star Q_star T_star)) :
    IsCompactification 𝓕 𝓕_star = Nonempty (CompactificationEmbedding 𝓕 𝓕_star) := rfl

@[simp, grind =]
theorem isCompactification_iff {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)}
    {X_star : Type u'} {Y_star : Type v'} [Nonempty X_star] [Nonempty Y_star]
    {P_star : PerceptionPair X_star} {Q_star : PerceptionPair Y_star}
    {T_star : P_star.GroupSpace →* Q_star.GroupSpace}
    {𝓕_star : Set (GENEO P_star Q_star T_star)} :
    IsCompactification 𝓕 𝓕_star ↔ Nonempty (CompactificationEmbedding 𝓕 𝓕_star) := Iff.rfl

/-- Unbundled equivalence characterization of `GENEO.IsCompactification` in terms of compact
perception pairs, `_root_.IsCompact 𝓕_star`, and compatible dense isometric embeddings
$(j_1, i_1, k_1)$, $(j_2, i_2, k_2)$, and $f$. -/
theorem isCompactification_iff_exists {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    {𝓕 : Set (GENEO P Q T)}
    {X_star : Type u'} {Y_star : Type v'} [Nonempty X_star] [Nonempty Y_star]
    {P_star : PerceptionPair X_star} {Q_star : PerceptionPair Y_star}
    {T_star : P_star.GroupSpace →* Q_star.GroupSpace}
    {𝓕_star : Set (GENEO P_star Q_star T_star)} :
    IsCompactification 𝓕 𝓕_star ↔
      _root_.IsCompact 𝓕_star ∧ P_star.IsCompact ∧ Q_star.IsCompact ∧
        ∃ (E₁ : P.DenseIsometricEmbedding P_star) (E₂ : Q.DenseIsometricEmbedding Q_star)
          (f : ↥𝓕 → ↥𝓕_star),
          Isometry f ∧ DenseRange f ∧
          (∀ (F : ↥𝓕) (φ : P.Signals), E₂.i (F.1 φ) = (f F).1 (E₁.i φ)) ∧
          (∀ g : P.GroupSpace, E₂.k (T g) = T_star (E₁.k g)) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨isCompact_iff_compactSpace.mpr C.compact_space,
      C.sourcePair.isCompact_target, C.targetPair.isCompact_target,
      C.sourcePair.toDenseIsometricEmbedding, C.targetPair.toDenseIsometricEmbedding,
      C.f, C.isometry_f, C.denseRange_f, C.comm_operator, C.comm_hom⟩
  · rintro ⟨hF_comp, hP_comp, hQ_comp, E₁, E₂, f, hf_iso, hf_dense, hcomm_op, hcomm_hom⟩
    exact ⟨{
      sourcePair := { E₁ with
        compact_signals := hP_comp.1
        compact_group := hP_comp.2.1
        compact_domain := hP_comp.2.2 }
      targetPair := { E₂ with
        compact_signals := hQ_comp.1
        compact_group := hQ_comp.2.1
        compact_domain := hQ_comp.2.2 }
      compact_space := isCompact_iff_compactSpace.mp hF_comp
      f := f
      isometry_f := hf_iso
      denseRange_f := hf_dense
      comm_operator := hcomm_op
      comm_hom := hcomm_hom }⟩

/-- Canonical `GENEO.CompactificationEmbedding` embedding a collectionwise surjective GENEO space
$\mathcal{F}$ into $\mathrm{cl}(\mathcal{F}_3)$ (`compactifiedSpace hΨ h𝓕`) whenever $\Phi$ and
$\Psi$ are totally bounded and endow $X$ and $Y$ with metric structures. -/
def compactificationEmbedding {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y}
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΦ : TotallyBounded P.signals) (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    CompactificationEmbedding 𝓕 (compactifiedSpace hΨ h𝓕) where
  sourcePair := P.compactificationEmbedding hΦ
  targetPair := Q.compactificationEmbedding hΨ
  compact_space := compactSpace_compactifiedSpace hΦ hΨ h𝓕
  f := toCompactifiedSpace hΨ h𝓕
  isometry_f := isometry_toCompactifiedSpace hΨ h𝓕
  denseRange_f := denseRange_toCompactifiedSpace hΨ h𝓕
  comm_operator F φ := (compactify_toCompactificationSignals hΨ h𝓕 F.1 φ).symm
  comm_hom g := (compactifyHom_toCompactificationGroup hΨ h𝓕 g).symm

/-- Constructive form of the main compactification theorem: for any collectionwise surjective space
$\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ of GENEOs $(F, T) : (\Phi, G) \to (\Psi, H)$
whose signal sets $\Phi$ and $\Psi$ are totally bounded and endow $X$ and $Y$ with metric
structures, $\mathrm{cl}(\mathcal{F}_3)$ (`compactifiedSpace hΨ h𝓕`) is a compactification of
$\mathcal{F}$. -/
theorem isCompactification_compactifiedSpace {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y}
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΦ : TotallyBounded P.signals) (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    IsCompactification 𝓕 (compactifiedSpace hΨ h𝓕) :=
  ⟨compactificationEmbedding hΦ hΨ h𝓕⟩

/-- Every collectionwise surjective space $\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ of
GENEOs $(F, T) : (\Phi, G) \to (\Psi, H)$ admits a compactification $\mathcal{F}^*$, provided the
signal sets $\Phi$ and $\Psi$ are totally bounded and endow $X$ and $Y$ with metric structures. -/
theorem exists_compactification {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y}
    [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]
    {T : P.GroupSpace →* Q.GroupSpace} {𝓕 : Set (GENEO P Q T)}
    (hΦ : TotallyBounded P.signals) (hΨ : TotallyBounded Q.signals)
    (h𝓕 : IsCollectionwiseSurjective 𝓕) :
    ∃ (X_star : Type u) (Y_star : Type v) (_ : Nonempty X_star) (_ : Nonempty Y_star)
      (P_star : PerceptionPair X_star) (Q_star : PerceptionPair Y_star)
      (T_star : P_star.GroupSpace →* Q_star.GroupSpace)
      (𝓕_star : Set (GENEO P_star Q_star T_star)),
      IsCompactification 𝓕 𝓕_star :=
  ⟨P.CompletionDomain, Q.CompletionDomain, inferInstance, inferInstance,
    P.compactification, Q.compactification, compactifyHom hΨ h𝓕, compactifiedSpace hΨ h𝓕,
    isCompactification_compactifiedSpace hΦ hΨ h𝓕⟩

end MainTheorem

end GENEO

/-! ### 5. Intended-Domain Non-Vacuity Witness on $\mathbb{Q} \cap [0, 1]$ -/

namespace PerceptionPair

/-- Verification that `ratAffineGENEOSpace` on the incomplete rational interval
$\mathbb{Q} \cap [0, 1]$ satisfies `GENEO.IsCollectionwiseSurjective`. -/
theorem isCollectionwiseSurjective_ratAffineGENEOSpace :
    GENEO.IsCollectionwiseSurjective ratAffineGENEOSpace :=
  ratAffineGENEOSpace_covers

/-- Joint intended-domain verification of the main GENEO compactification theorem on
`ratIntervalPair` ($\mathbb{Q} \cap [0, 1]$): the domain is incomplete, the signal space is totally
bounded and metric-inducing, the affine-reflection family `ratAffineGENEOSpace` is infinite,
non-compact, and collectionwise surjective, and `GENEO.compactifiedSpace` furnishes a genuine
compactification of `ratAffineGENEOSpace`. -/
theorem ratAffineGENEOSpace_compactification_witness :
    ¬ CompleteSpace ratIntervalPair.Domain ∧
      TotallyBounded ratIntervalPair.signals ∧
      Infinite ↥ratAffineGENEOSpace ∧
      ¬ _root_.IsCompact ratAffineGENEOSpace ∧
      GENEO.IsCollectionwiseSurjective ratAffineGENEOSpace ∧
      GENEO.IsCompactification ratAffineGENEOSpace
        (GENEO.compactifiedSpace totallyBounded_ratIntervalLipSignals
          isCollectionwiseSurjective_ratAffineGENEOSpace) :=
  ⟨not_completeSpace_ratIntervalDomain,
    totallyBounded_ratIntervalLipSignals,
    instInfiniteRatAffineGENEOSpace,
    not_isCompact_ratAffineGENEOSpace,
    isCollectionwiseSurjective_ratAffineGENEOSpace,
    GENEO.isCompactification_compactifiedSpace
      totallyBounded_ratIntervalLipSignals
      totallyBounded_ratIntervalLipSignals
      isCollectionwiseSurjective_ratAffineGENEOSpace⟩

end PerceptionPair

end

end Papers.arxiv_2210_04043
