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

public import Papers.arxiv_2210_04043.PerceptionCompactification

/-!
# Induced GENEOs on Metric Completions and Signal Closures

This module formalizes Subsection 4.3 ( / , `lines 822–905`) and
the first half of Subsection 4.4 (, `lines 956–1031`) of Faraz Ahmad,
*Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators*,
`arXiv:2210.04043v1`.

Given perception pairs $P = (\Phi, G)$ on $X$ and $Q = (\Psi, H)$ on $Y$ whose signal spaces endow
$X$ and $Y$ with metric structures, together with a group homomorphism $T : G \to H$:
1. We lift $T$ to the induced group homomorphism $\hat{T} : \hat{G} \to \hat{H}$
   (`GENEO.extendHom`) and lift each GENEO $(F, T) : (\Phi, G) \to (\Psi, H)$ to the induced GENEO
   $(\hat{F}, \hat{T}) : (\hat{\Phi}, \hat{G}) \to (\hat{\Psi}, \hat{H})$ (`GENEO.extend`), proving
   injectivity preservation, isometricity of $f_1 : \mathcal{F} \to \mathcal{F}_1$
   (`GENEO.toExtendedSpaceIso`), and the natural commutativity identities $i_2 \circ F =
   f_1(F) \circ i_1$ and $k_2 \circ T = \hat{T} \circ k_1$.
2. Using unique non-expansive extension to topological closures (`LipschitzWith.closureExtend`), we
   extend each $(\hat{F}, \hat{T})$ to a GENEO
   $(\overline{\hat{F}}, \hat{T}) : (\overline{\hat{\Phi}}, \hat{G}) \to
   (\overline{\hat{\Psi}}, \hat{H})$ (`GENEO.closureLift`, `GENEO.semiCompactExtend`), proving
   sequential convergence, isometricity of $f_2 : \mathcal{F}_1 \to \mathcal{F}_2$
   (`GENEO.toSemiCompactSpaceIso`), and commutativity $i_2 \circ F = (f_2 \circ f_1(F)) \circ i_1$.

## Main declarations

- **Subsection 4.3 ( — Induced GENEOs on $(\hat{\Phi}, \hat{G})$)**:
  `GENEO.extendHom`, `GENEO.extendHom_toExtendedGroup`, `GENEO.extendFun`, `GENEO.isGEO_extendFun`,
  `GENEO.lipschitzWith_one_extendFun`, `GENEO.isGENEO_extendFun`, `GENEO.extend`,
  `GENEO.injective_extend_iff`, `GENEO.isometry_extend`, `GENEO.dist_extend`,
  `GENEO.extendedSpace`, `GENEO.toExtendedSpace`, `GENEO.isometry_toExtendedSpace`,
  `GENEO.toExtendedSpaceIso`, `GENEO.comm_extendedSpace`.
- **Subsection 4.4 Part 1 (, `lines 956–1031` — Closure Extension to
  $(\overline{\hat{\Phi}}, \hat{G})$)**:
  `PerceptionPair.instCompleteSpaceClosedExtendedSignals`,
  `PerceptionPair.instCompleteSpaceSemiCompactPairSignals`, `GENEO.semiCompactHom`,
  `GENEO.closureLiftFun`, `GENEO.closureLiftFun_restrict`, `GENEO.tendsto_closureLiftFun`,
  `GENEO.closureLiftFun_unique`, `GENEO.isGEO_closureLiftFun`,
  `GENEO.lipschitzWith_one_closureLiftFun`, `GENEO.closureLift`, `GENEO.semiCompactExtend`,
  `GENEO.isometry_closureLift`, `GENEO.dist_closureLift`, `GENEO.semiCompactSpace`,
  `GENEO.toSemiCompactSpace`, `GENEO.isometry_toSemiCompactSpace`,
  `GENEO.toSemiCompactSpaceIso`, `GENEO.toCompactificationSignals_apply_semiCompactExtend`,
  `GENEO.comm_semiCompactSpace`.

## Source correspondence

Corresponds to `CompConjec01.tex` (`arXiv:2210.04043v1`):
- Subsubsection 4.3.1 (, `lines 829–905`): Remark (`lines 835–837`),
  , , .
- Subsection 4.4 (, `lines 956–1031`): , ,
  .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04043

noncomputable section

open Filter Function Set UniformSpace
open scoped ENNReal NNReal Topology UniformConvergence lp

universe u v

namespace PerceptionPair

/-- For any perception pair $P$ with `[IsSignalMetric P.signals]`, the closed extended signal space
$\overline{\hat{\Phi}}$ (`↥P.closedExtendedSignals`) is a complete metric space as a closed subset
of the Banach space $\ell^\infty(\hat{X}, \mathbb{R})$. -/
instance instCompleteSpaceClosedExtendedSignals {X : Type u} [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] : CompleteSpace ↥P.closedExtendedSignals :=
  P.isClosed_closedExtendedSignals.completeSpace_coe

/-- Completeness of `P.semiCompactPair.Signals` ($\overline{\hat{\Phi}}$). -/
instance instCompleteSpaceSemiCompactPairSignals {X : Type u} [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] : CompleteSpace P.semiCompactPair.Signals :=
  P.isClosed_closedExtendedSignals.completeSpace_coe

/-- Completeness of `P.compactification.Signals` ($\overline{\hat{\Phi}}$). -/
instance instCompleteSpaceCompactificationSignals {X : Type u} [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] : CompleteSpace P.compactification.Signals :=
  P.isClosed_closedExtendedSignals.completeSpace_coe

/-- When `P.Signals` is bounded, the isometric extended signal space `P.extendedPair.Signals` is
also a bounded metric space. -/
instance instBoundedSpaceExtendedPairSignals {X : Type u} [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] [BoundedSpace P.Signals] :
    BoundedSpace P.extendedPair.Signals := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace P.Signals›
  exact Metric.boundedSpace_iff.mpr ⟨C, fun a b ↦ by
    have ha : P.toExtendedSignals (P.toExtendedSignals.symm a) = a :=
      P.toExtendedSignals.apply_symm_apply a
    have hb : P.toExtendedSignals (P.toExtendedSignals.symm b) = b :=
      P.toExtendedSignals.apply_symm_apply b
    calc dist a b = dist (P.toExtendedSignals.symm a) (P.toExtendedSignals.symm b) :=
          (P.toExtendedSignals.symm.dist_eq a b).symm
      _ ≤ C := hC _ _⟩

/-- When `P.Signals` is bounded, the closure `P.semiCompactPair.Signals`
($\overline{\hat{\Phi}}$) is also a bounded metric space. -/
instance instBoundedSpaceSemiCompactPairSignals {X : Type u} [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] [BoundedSpace P.Signals] :
    BoundedSpace P.semiCompactPair.Signals := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp
    (inferInstance : BoundedSpace P.extendedPair.Signals)
  have hb_ext : Bornology.IsBounded P.extendedSignals :=
    Metric.isBounded_iff.mpr ⟨C, fun a ha b hb ↦ hC ⟨a, ha⟩ ⟨b, hb⟩⟩
  obtain ⟨C', hC'⟩ := Metric.isBounded_iff.mp hb_ext.closure
  exact Metric.boundedSpace_iff.mpr ⟨C', fun a b ↦ hC' a.2 b.2⟩

/-- When `P.Signals` is bounded, `P.compactification.Signals` is also a bounded metric space. -/
instance instBoundedSpaceCompactificationSignals {X : Type u} [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] [BoundedSpace P.Signals] :
    BoundedSpace P.compactification.Signals :=
  P.instBoundedSpaceSemiCompactPairSignals

end PerceptionPair

namespace GENEO

/-! ### 1. Subsubsection 4.3.1 ( — Induced GENEOs on $(\hat{\Phi}, \hat{G})$) -/

section InducedExtended

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
  {P : PerceptionPair X} {Q : PerceptionPair Y}
  [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]

variable (P Q) in
/-- Induced group homomorphism $\hat{T} : \hat{G} \to \hat{H}$ defined by
$\hat{T}(\hat{g}) := \widehat{T(g)}$ along the group isomorphism $G \simeq^* \hat{G}$. -/
def extendHom (T : P.GroupSpace →* Q.GroupSpace) :
    P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace :=
  Q.toExtendedGroup.comp (T.comp P.extendedGroupMulEquiv.symm.toMonoidHom)

/-- Explicit definition of `GENEO.extendHom`. -/
theorem extendHom_def (T : P.GroupSpace →* Q.GroupSpace) :
    extendHom P Q T =
      Q.toExtendedGroup.comp (T.comp P.extendedGroupMulEquiv.symm.toMonoidHom) := rfl

@[simp, grind =]
theorem extendHom_toExtendedGroup (T : P.GroupSpace →* Q.GroupSpace) (g : P.GroupSpace) :
    extendHom P Q T (P.toExtendedGroup g) = Q.toExtendedGroup (T g) := by
  change Q.toExtendedGroup (T (P.extendedGroupMulEquiv.symm (P.extendedGroupMulEquiv g))) = _
  rw [MulEquiv.symm_apply_apply]

/-- Function-composition form $k_2 \circ T = \hat{T} \circ k_1$ of `extendHom_toExtendedGroup`. -/
theorem extendHom_comp_toExtendedGroup (T : P.GroupSpace →* Q.GroupSpace) :
    ⇑(extendHom P Q T) ∘ ⇑P.toExtendedGroup = ⇑Q.toExtendedGroup ∘ ⇑T := by
  funext g
  exact extendHom_toExtendedGroup T g

/-- Underlying induced map $\hat{F} : \hat{\Phi} \to \hat{\Psi}$ defined by
$\hat{F}(\hat{\varphi}) := \widehat{F(\varphi)}$ for $(F, T) : (\Phi, G) \to (\Psi, H)$. -/
def extendFun {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    P.extendedPair.Signals → Q.extendedPair.Signals :=
  fun φh ↦ Q.toExtendedSignals (F (P.toExtendedSignals.symm φh))

/-- Explicit definition of `GENEO.extendFun`. -/
theorem extendFun_def {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T)
    (φh : P.extendedPair.Signals) :
    extendFun F φh = Q.toExtendedSignals (F (P.toExtendedSignals.symm φh)) := rfl

@[simp, grind =]
theorem extendFun_toExtendedSignals {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T)
    (φ : P.Signals) :
    extendFun F (P.toExtendedSignals φ) = Q.toExtendedSignals (F φ) := by
  change Q.toExtendedSignals (F (P.toExtendedSignals.symm (P.toExtendedSignals φ))) = _
  rw [P.toExtendedSignals.symm_apply_apply]

/-- Equivariance of $\hat{F} : \hat{\Phi} \to \hat{\Psi}$ with respect to
$\hat{T} : \hat{G} \to \hat{H}$. -/
theorem isGEO_extendFun {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    PerceptionPair.IsGEO P.extendedPair Q.extendedPair (extendHom P Q T) (extendFun F) := by
  intro φh gh
  obtain ⟨φ, rfl⟩ := P.toExtendedSignals.surjective φh
  obtain ⟨g, rfl⟩ := P.toExtendedGroup_surjective gh
  rw [P.act_extendedPair_toExtendedSignals, extendFun_toExtendedSignals, F.map_act,
    extendHom_toExtendedGroup, extendFun_toExtendedSignals, Q.act_extendedPair_toExtendedSignals]

/-- Non-expansiveness (`1`-Lipschitzness) of $\hat{F} : \hat{\Phi} \to \hat{\Psi}$. -/
theorem lipschitzWith_one_extendFun {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    LipschitzWith 1 (extendFun F) := by
  intro φ₁ φ₂
  rw [ENNReal.coe_one, one_mul, extendFun_def, extendFun_def]
  change edist (Q.toExtendedSignals (F (P.toExtendedSignals.symm φ₁)))
      (Q.toExtendedSignals (F (P.toExtendedSignals.symm φ₂))) ≤ edist φ₁ φ₂
  rw [Q.toExtendedSignals.edist_eq]
  exact (F.edist_map_le _ _).trans_eq (P.toExtendedSignals.symm.edist_eq φ₁ φ₂)

/-- Every GENEO $(F, T) : (\Phi, G) \to (\Psi, H)$ induces a GENEO
$\hat{F} : \hat{\Phi} \to \hat{\Psi}$ with respect to $\hat{T} : \hat{G} \to \hat{H}$. -/
theorem isGENEO_extendFun {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    PerceptionPair.IsGENEO P.extendedPair Q.extendedPair (extendHom P Q T) (extendFun F) :=
  ⟨isGEO_extendFun F, lipschitzWith_one_extendFun F⟩

/-- Bundled induced GENEO $(\hat{F}, \hat{T}) : (\hat{\Phi}, \hat{G}) \to (\hat{\Psi}, \hat{H})$
associated with $(F, T) : (\Phi, G) \to (\Psi, H)$. -/
def extend {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    GENEO P.extendedPair Q.extendedPair (extendHom P Q T) where
  toFun := extendFun F
  equivariant := isGEO_extendFun F
  lipschitz := lipschitzWith_one_extendFun F

/-- Explicit underlying function of `GENEO.extend`. -/
theorem coe_extend {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    ⇑F.extend = extendFun F := rfl

@[simp, grind =]
theorem extend_toExtendedSignals {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T)
    (φ : P.Signals) :
    F.extend (P.toExtendedSignals φ) = Q.toExtendedSignals (F φ) :=
  extendFun_toExtendedSignals F φ

/-- Underlying `ℓ^∞` signal of `F.extend (P.toExtendedSignals φ)`. -/
theorem coe_extend_toExtendedSignals {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T)
    (φ : P.Signals) :
    ((F.extend (P.toExtendedSignals φ)).1 : ℓ^∞(Q.CompletionDomain, ℝ)) =
      Q.extendSignal (F φ) := by
  rw [extend_toExtendedSignals, Q.coe_toExtendedSignals]

/-- The induced GENEO $\hat{F} : \hat{\Phi} \to \hat{\Psi}$ is injective if and only if
$F : \Phi \to \Psi$ is injective. -/
theorem injective_extend_iff {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    Function.Injective F.extend ↔ Function.Injective F := by
  constructor
  · intro h φ₁ φ₂ hφ
    have hext : F.extend (P.toExtendedSignals φ₁) = F.extend (P.toExtendedSignals φ₂) := by
      rw [extend_toExtendedSignals, extend_toExtendedSignals, hφ]
    exact P.toExtendedSignals.injective (h hext)
  · intro h φ₁ φ₂ hφ
    obtain ⟨ψ₁, rfl⟩ := P.toExtendedSignals.surjective φ₁
    obtain ⟨ψ₂, rfl⟩ := P.toExtendedSignals.surjective φ₂
    rw [extend_toExtendedSignals, extend_toExtendedSignals] at hφ
    exact congrArg P.toExtendedSignals (h (Q.toExtendedSignals.injective hφ))

/-- Extending GENEOs $F \mapsto \hat{F}$ preserves extended uniform operator distances identically.
-/
theorem isometry_extend {T : P.GroupSpace →* Q.GroupSpace} :
    Isometry (extend : GENEO P Q T → GENEO P.extendedPair Q.extendedPair (extendHom P Q T)) := by
  intro F₁ F₂
  rw [edist_eq_iSup, edist_eq_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φh ↦ ?_
    obtain ⟨φ, rfl⟩ := P.toExtendedSignals.surjective φh
    change edist (F₁.extend (P.toExtendedSignals φ)) (F₂.extend (P.toExtendedSignals φ)) ≤ _
    rw [extend_toExtendedSignals, extend_toExtendedSignals]
    exact (Q.toExtendedSignals.edist_eq (F₁ φ) (F₂ φ)).trans_le
      (le_iSup (fun ψ : P.Signals ↦ edist (F₁ ψ) (F₂ ψ)) φ)
  · refine iSup_le fun φ ↦ ?_
    have hle := le_iSup (fun φh : P.extendedPair.Signals ↦ edist (F₁.extend φh) (F₂.extend φh))
      (P.toExtendedSignals φ)
    change edist (F₁.extend (P.toExtendedSignals φ)) (F₂.extend (P.toExtendedSignals φ)) ≤ _ at hle
    rw [extend_toExtendedSignals, extend_toExtendedSignals] at hle
    exact (Q.toExtendedSignals.edist_eq (F₁ φ) (F₂ φ)).symm.trans_le hle

/-- When `P.Signals` is bounded, extending GENEOs $F \mapsto \hat{F}$ preserves the finite operator
metric $D_{\mathrm{GENEO}}$ identically. -/
@[simp, grind =]
theorem dist_extend {T : P.GroupSpace →* Q.GroupSpace} [BoundedSpace P.Signals]
    (F₁ F₂ : GENEO P Q T) :
    dist F₁.extend F₂.extend = dist F₁ F₂ :=
  isometry_extend.dist_eq F₁ F₂

/-- The space $\mathcal{F}_1 := \{\hat{F} : \hat{\Phi} \to \hat{\Psi} \mid F \in \mathcal{F}\}$ of
induced GENEOs associated with $\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$. -/
def extendedSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    Set (GENEO P.extendedPair Q.extendedPair (extendHom P Q T)) :=
  extend '' 𝓕

/-- Explicit definition of `GENEO.extendedSpace`. -/
theorem extendedSpace_def {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    extendedSpace 𝓕 = extend '' 𝓕 := rfl

/-- The canonical correspondence $f_1 : \mathcal{F} \to \mathcal{F}_1$ sending $F \in \mathcal{F}$
to $\hat{F} \in \mathcal{F}_1$. -/
def toExtendedSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) (F : ↥𝓕) :
    ↥(extendedSpace 𝓕) :=
  ⟨F.1.extend, ⟨F.1, F.2, rfl⟩⟩

@[simp, grind =]
theorem coe_toExtendedSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T))
    (F : ↥𝓕) :
    (toExtendedSpace 𝓕 F).1 = F.1.extend := rfl

/-- The correspondence $f_1 : \mathcal{F} \to \mathcal{F}_1$ (`toExtendedSpace 𝓕`) is an isometry
with respect to $D_{\mathrm{GENEO}}$ and $D^1_{\mathrm{GENEO}}$. -/
theorem isometry_toExtendedSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    Isometry (toExtendedSpace 𝓕) :=
  fun F₁ F₂ ↦ isometry_extend F₁.1 F₂.1

/-- The correspondence $f_1 : \mathcal{F} \to \mathcal{F}_1$ (`toExtendedSpace 𝓕`) is bijective. -/
theorem bijective_toExtendedSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    Function.Bijective (toExtendedSpace 𝓕) :=
  ⟨(isometry_toExtendedSpace 𝓕).injective,
    by rintro ⟨_, F, hF, rfl⟩; exact ⟨⟨F, hF⟩, rfl⟩⟩

/-- Isometric equivalence $f_1 : \mathcal{F} \simeq_{\mathrm{iso}} \mathcal{F}_1$ between a space
$\mathcal{F}$ of GENEOs and its induced space $\mathcal{F}_1$ on $(\hat{\Phi}, \hat{G})$. -/
def toExtendedSpaceIso {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    ↥𝓕 ≃ᵢ ↥(extendedSpace 𝓕) where
  toEquiv := Equiv.ofBijective (toExtendedSpace 𝓕) (bijective_toExtendedSpace 𝓕)
  isometry_toFun := isometry_toExtendedSpace 𝓕

@[simp, grind =]
theorem toExtendedSpaceIso_apply {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T))
    (F : ↥𝓕) :
    toExtendedSpaceIso 𝓕 F = toExtendedSpace 𝓕 F := rfl

/-- Natural commutativity conditions $i_2 \circ F = f_1(F) \circ i_1$ for all $F \in \mathcal{F}$
and $k_2 \circ T = \hat{T} \circ k_1$. -/
theorem comm_extendedSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    (∀ F : ↥𝓕, ⇑Q.toExtendedSignals ∘ ⇑F.1 =
      ⇑(toExtendedSpace 𝓕 F).1 ∘ ⇑P.toExtendedSignals) ∧
      ⇑Q.toExtendedGroup ∘ ⇑T = ⇑(extendHom P Q T) ∘ ⇑P.toExtendedGroup := by
  refine ⟨fun F ↦ ?_, (extendHom_comp_toExtendedGroup T).symm⟩
  funext φ
  exact (extend_toExtendedSignals F.1 φ).symm

end InducedExtended

/-! ### 2. Subsection 4.4 Part 1 ( — Closure-Extended GENEOs $\overline{\hat{F}}$) -/

section SemiCompactExtension

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
  {P : PerceptionPair X} {Q : PerceptionPair Y}
  [PerceptionPair.IsSignalMetric P.signals] [PerceptionPair.IsSignalMetric Q.signals]

variable (P Q) in
/-- Transport of the induced homomorphism $\hat{T} : \hat{G} \to \hat{H}$ along the canonical
identifications `extendedPair.GroupSpace ≃* semiCompactPair.GroupSpace`. -/
def semiCompactHom (T : P.GroupSpace →* Q.GroupSpace) :
    P.semiCompactPair.GroupSpace →* Q.semiCompactPair.GroupSpace :=
  Q.extendedToSemiCompactGroup.toMonoidHom.comp
    ((extendHom P Q T).comp P.extendedToSemiCompactGroup.symm.toMonoidHom)

/-- Explicit definition of `GENEO.semiCompactHom`. -/
theorem semiCompactHom_def (T : P.GroupSpace →* Q.GroupSpace) :
    semiCompactHom P Q T =
      Q.extendedToSemiCompactGroup.toMonoidHom.comp
        ((extendHom P Q T).comp P.extendedToSemiCompactGroup.symm.toMonoidHom) := rfl

@[simp, grind =]
theorem semiCompactHom_extendedToSemiCompactGroup (T : P.GroupSpace →* Q.GroupSpace)
    (gh : P.extendedPair.GroupSpace) :
    semiCompactHom P Q T (P.extendedToSemiCompactGroup gh) =
      Q.extendedToSemiCompactGroup (extendHom P Q T gh) := by
  simp [semiCompactHom]

/-- Viewing $F_1 : \hat{\Phi} \to \hat{\Psi}$ as taking values in $\overline{\hat{\Psi}}$
(`Q.semiCompactPair.Signals`) preserves `1`-Lipschitzness. -/
theorem lipschitzWith_one_toSemiCompactSignals
    {T₁ : P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair T₁) :
    LipschitzWith 1 (fun φh : ↥P.extendedSignals ↦
      (⟨(F₁ φh).1, Q.extendedSignals_subset_closedExtendedSignals (F₁ φh).2⟩ :
        Q.semiCompactPair.Signals)) :=
  fun φ₁ φ₂ ↦ F₁.lipschitz φ₁ φ₂

/-- Unique non-expansive closure extension $\overline{\hat{F}} : \overline{\hat{\Phi}} \to
\overline{\hat{\Psi}}$ of an operator $F_1 : \hat{\Phi} \to \hat{\Psi}$ in
$\mathcal{F}^{\mathrm{all},1}_{\hat{T}}$. -/
def closureLiftFun {T₁ : P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair T₁) :
    P.semiCompactPair.Signals → Q.semiCompactPair.Signals :=
  (lipschitzWith_one_toSemiCompactSignals F₁).closureExtend

/-- Restriction identity $\overline{\hat{F}}|_{\hat{\Phi}} = \hat{F}$ on extended signals
$\hat{\varphi} \in \hat{\Phi}$. -/
@[simp, grind =]
theorem closureLiftFun_restrict {T₁ : P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair T₁)
    (φh : ℓ^∞(P.CompletionDomain, ℝ)) (hφ : φh ∈ P.extendedSignals) :
    closureLiftFun F₁ ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩ =
      ⟨(F₁ ⟨φh, hφ⟩).1,
        Q.extendedSignals_subset_closedExtendedSignals (F₁ ⟨φh, hφ⟩).2⟩ :=
  (lipschitzWith_one_toSemiCompactSignals F₁).closureExtend_restrict φh hφ

/-- Sequential characterization $\overline{\hat{F}}(\lim_{n \to \infty} \hat{\varphi}_n) =
\lim_{n \to \infty} \hat{F}(\hat{\varphi}_n)$ for any sequence in $\hat{\Phi}$ converging in the
uniform norm to $\overline{\varphi} \in \overline{\hat{\Phi}}$. -/
theorem tendsto_closureLiftFun {T₁ : P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair T₁)
    {u : ℕ → P.extendedPair.Signals} {φbar : P.semiCompactPair.Signals}
    (hu : Tendsto (fun n ↦ (u n : ℓ^∞(P.CompletionDomain, ℝ))) atTop
      (𝓝 (φbar : ℓ^∞(P.CompletionDomain, ℝ)))) :
    Tendsto (fun n ↦ (⟨(F₁ (u n)).1,
      Q.extendedSignals_subset_closedExtendedSignals (F₁ (u n)).2⟩ :
        Q.semiCompactPair.Signals)) atTop (𝓝 (closureLiftFun F₁ φbar)) :=
  (lipschitzWith_one_toSemiCompactSignals F₁).tendsto_closureExtend hu

/-- Uniqueness of `closureLiftFun`: any continuous map $G : \overline{\hat{\Phi}} \to
\overline{\hat{\Psi}}$ agreeing with $F_1$ on $\hat{\Phi}$ equals `closureLiftFun F₁`. -/
theorem closureLiftFun_unique {T₁ : P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair T₁)
    {G : P.semiCompactPair.Signals → Q.semiCompactPair.Signals} (hG : Continuous G)
    (hGF : ∀ φh (hφ : φh ∈ P.extendedSignals),
      G ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩ =
        ⟨(F₁ ⟨φh, hφ⟩).1,
          Q.extendedSignals_subset_closedExtendedSignals (F₁ ⟨φh, hφ⟩).2⟩) :
    G = closureLiftFun F₁ :=
  (lipschitzWith_one_toSemiCompactSignals F₁).closureExtend_unique hG hGF

/-- Non-expansiveness (`1`-Lipschitzness) of $\overline{\hat{F}} : \overline{\hat{\Phi}} \to
\overline{\hat{\Psi}}$. -/
theorem lipschitzWith_one_closureLiftFun
    {T₁ : P.extendedPair.GroupSpace →* Q.extendedPair.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair T₁) :
    LipschitzWith 1 (closureLiftFun F₁) :=
  (lipschitzWith_one_toSemiCompactSignals F₁).lipschitzWith_closureExtend

/-- Equivariance of $\overline{\hat{F}} : \overline{\hat{\Phi}} \to \overline{\hat{\Psi}}$ with
respect to $\hat{T} : \hat{G} \to \hat{H}$. -/
theorem isGEO_closureLiftFun {T : P.GroupSpace →* Q.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair (extendHom P Q T)) :
    PerceptionPair.IsGEO P.semiCompactPair Q.semiCompactPair (semiCompactHom P Q T)
      (closureLiftFun F₁) := by
  intro φbar gh
  obtain ⟨gh₀, rfl⟩ := P.extendedToSemiCompactGroup.surjective gh
  let g_act : P.semiCompactPair.Signals → P.semiCompactPair.Signals :=
    fun ψ ↦ P.semiCompactPair.act ψ (P.extendedToSemiCompactGroup gh₀)
  let h_act : Q.semiCompactPair.Signals → Q.semiCompactPair.Signals :=
    fun ψ ↦ Q.semiCompactPair.act ψ (semiCompactHom P Q T (P.extendedToSemiCompactGroup gh₀))
  have hg_cont : Continuous g_act :=
    (Isometry.of_dist_eq fun a b ↦ P.semiCompactPair.dist_act_act a b _).continuous
  have hh_cont : Continuous h_act :=
    (Isometry.of_dist_eq fun a b ↦ Q.semiCompactPair.dist_act_act a b _).continuous
  have hF_cont : Continuous (closureLiftFun F₁) := (lipschitzWith_one_closureLiftFun F₁).continuous
  have hclosed : IsClosed {ψ : P.semiCompactPair.Signals |
      closureLiftFun F₁ (g_act ψ) = h_act (closureLiftFun F₁ ψ)} :=
    isClosed_eq (hF_cont.comp hg_cont) (hh_cont.comp hF_cont)
  have hsub : Set.range (Set.inclusion (subset_closure (s := P.extendedSignals))) ⊆
      {ψ : P.semiCompactPair.Signals |
        closureLiftFun F₁ (g_act ψ) = h_act (closureLiftFun F₁ ψ)} := by
    rintro _ ⟨⟨φh, hφ⟩, rfl⟩
    change closureLiftFun F₁
        (P.semiCompactPair.act ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩
          (P.extendedToSemiCompactGroup gh₀)) =
      Q.semiCompactPair.act
        (closureLiftFun F₁ ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩)
        (semiCompactHom P Q T (P.extendedToSemiCompactGroup gh₀))
    have hact_mem : PerceptionPair.compRight φh (P.extendedPair.groupPerm gh₀) ∈
        P.extendedSignals :=
      (P.extendedPair.act ⟨φh, hφ⟩ gh₀).2
    have hact_eq : P.semiCompactPair.act ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩
        (P.extendedToSemiCompactGroup gh₀) =
        ⟨PerceptionPair.compRight φh (P.extendedPair.groupPerm gh₀),
          P.extendedSignals_subset_closedExtendedSignals hact_mem⟩ := rfl
    rw [hact_eq, closureLiftFun_restrict F₁ _ hact_mem, closureLiftFun_restrict F₁ φh hφ,
      semiCompactHom_extendedToSemiCompactGroup]
    apply Subtype.ext
    change (F₁ (P.extendedPair.act ⟨φh, hφ⟩ gh₀)).1 =
      (Q.extendedPair.act (F₁ ⟨φh, hφ⟩) (extendHom P Q T gh₀)).1
    exact congrArg Subtype.val (F₁.map_act ⟨φh, hφ⟩ gh₀)
  exact hclosed.closure_subset_iff.mpr hsub
    (Set.denseRange_inclusion_subset_closure P.extendedSignals φbar)

/-- Bundled closure-extended GENEO $(\overline{\hat{F}}, \hat{T}) :
(\overline{\hat{\Phi}}, \hat{G}) \to (\overline{\hat{\Psi}}, \hat{H})$ induced from
$F_1 \in \mathcal{F}^{\mathrm{all}, 1}_{\hat{T}}$. -/
def closureLift {T : P.GroupSpace →* Q.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair (extendHom P Q T)) :
    GENEO P.semiCompactPair Q.semiCompactPair (semiCompactHom P Q T) where
  toFun := closureLiftFun F₁
  equivariant := isGEO_closureLiftFun F₁
  lipschitz := lipschitzWith_one_closureLiftFun F₁

/-- Explicit underlying function of `GENEO.closureLift`. -/
theorem coe_closureLift {T : P.GroupSpace →* Q.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair (extendHom P Q T)) :
    ⇑F₁.closureLift = closureLiftFun F₁ := rfl

@[simp, grind =]
theorem closureLift_restrict {T : P.GroupSpace →* Q.GroupSpace}
    (F₁ : GENEO P.extendedPair Q.extendedPair (extendHom P Q T))
    (φh : ℓ^∞(P.CompletionDomain, ℝ)) (hφ : φh ∈ P.extendedSignals) :
    F₁.closureLift ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩ =
      ⟨(F₁ ⟨φh, hφ⟩).1,
        Q.extendedSignals_subset_closedExtendedSignals (F₁ ⟨φh, hφ⟩).2⟩ :=
  closureLiftFun_restrict F₁ φh hφ

/-- Direct composite GENEO $(\overline{\hat{F}}, \hat{T}) :
(\overline{\hat{\Phi}}, \hat{G}) \to (\overline{\hat{\Psi}}, \hat{H})$ associated with a GENEO
$(F, T) : (\Phi, G) \to (\Psi, H)$. -/
def semiCompactExtend {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    GENEO P.semiCompactPair Q.semiCompactPair (semiCompactHom P Q T) :=
  F.extend.closureLift

/-- Explicit definition of `GENEO.semiCompactExtend`. -/
theorem semiCompactExtend_def {T : P.GroupSpace →* Q.GroupSpace} (F : GENEO P Q T) :
    F.semiCompactExtend = F.extend.closureLift := rfl

/-- Extending GENEOs from $\hat{\Phi}$ to $\overline{\hat{\Phi}}$ preserves extended uniform
operator distances identically. -/
theorem isometry_closureLift {T : P.GroupSpace →* Q.GroupSpace} :
    Isometry (closureLift :
      GENEO P.extendedPair Q.extendedPair (extendHom P Q T) →
        GENEO P.semiCompactPair Q.semiCompactPair (semiCompactHom P Q T)) := by
  intro F₁ F₂
  refine le_antisymm ?_ ?_
  · rw [edist_eq_iSup]
    refine iSup_le fun ψ ↦ ?_
    have hdist_cont : Continuous (fun w : P.semiCompactPair.Signals ↦
        dist (F₁.closureLift w) (F₂.closureLift w)) :=
      F₁.closureLift.lipschitz.continuous.dist F₂.closureLift.lipschitz.continuous
    have hed_cont : Continuous (fun w : P.semiCompactPair.Signals ↦
        edist (F₁.closureLift w) (F₂.closureLift w)) :=
      (ENNReal.continuous_ofReal.comp hdist_cont).congr fun _ ↦ (edist_dist _ _).symm
    have hclosed : IsClosed {w : P.semiCompactPair.Signals |
        edist (F₁.closureLift w) (F₂.closureLift w) ≤ edist F₁ F₂} :=
      isClosed_le hed_cont continuous_const
    have hsub : Set.range (Set.inclusion (subset_closure (s := P.extendedSignals))) ⊆
        {w : P.semiCompactPair.Signals |
          edist (F₁.closureLift w) (F₂.closureLift w) ≤ edist F₁ F₂} := by
      rintro _ ⟨⟨φh, hφ⟩, rfl⟩
      change edist (F₁.closureLift ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩)
          (F₂.closureLift ⟨φh, P.extendedSignals_subset_closedExtendedSignals hφ⟩) ≤ edist F₁ F₂
      rw [closureLift_restrict F₁ φh hφ, closureLift_restrict F₂ φh hφ]
      exact edist_apply_le_edist F₁ F₂ ⟨φh, hφ⟩
    exact hclosed.closure_subset_iff.mpr hsub
      (Set.denseRange_inclusion_subset_closure P.extendedSignals ψ)
  · rw [edist_eq_iSup]
    refine iSup_le fun φh ↦ ?_
    have hle := edist_apply_le_edist F₁.closureLift F₂.closureLift
      ⟨φh.1, P.extendedSignals_subset_closedExtendedSignals φh.2⟩
    rwa [closureLift_restrict F₁ φh.1 φh.2, closureLift_restrict F₂ φh.1 φh.2] at hle

/-- When `P.Signals` is bounded, `closureLift` preserves the finite operator distance
$D^1_{\mathrm{GENEO}} = D^2_{\mathrm{GENEO}}$. -/
@[simp, grind =]
theorem dist_closureLift {T : P.GroupSpace →* Q.GroupSpace} [BoundedSpace P.Signals]
    (F₁ F₂ : GENEO P.extendedPair Q.extendedPair (extendHom P Q T)) :
    dist F₁.closureLift F₂.closureLift = dist F₁ F₂ :=
  isometry_closureLift.dist_eq F₁ F₂

/-- Composite map $F \mapsto \overline{\hat{F}}$ (`semiCompactExtend`) is an isometry. -/
theorem isometry_semiCompactExtend {T : P.GroupSpace →* Q.GroupSpace} :
    Isometry (semiCompactExtend :
      GENEO P Q T → GENEO P.semiCompactPair Q.semiCompactPair (semiCompactHom P Q T)) :=
  isometry_closureLift.comp isometry_extend

/-- The space $\mathcal{F}_2 := \{\overline{\hat{F}} : \overline{\hat{\Phi}} \to
\overline{\hat{\Psi}} \mid F \in \mathcal{F}\}$ of closure-extended GENEOs on
$(\overline{\hat{\Phi}}, \hat{G})$. -/
def semiCompactSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    Set (GENEO P.semiCompactPair Q.semiCompactPair (semiCompactHom P Q T)) :=
  closureLift '' extendedSpace 𝓕

/-- `GENEO.semiCompactSpace 𝓕` coincides with `semiCompactExtend '' 𝓕`. -/
theorem semiCompactSpace_eq_image {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    semiCompactSpace 𝓕 = semiCompactExtend '' 𝓕 := by
  rw [semiCompactSpace, extendedSpace, image_image]
  rfl

/-- The correspondence $f_2 : \mathcal{F}_1 \to \mathcal{F}_2$ sending $\hat{F} \in \mathcal{F}_1$
to $\overline{\hat{F}} \in \mathcal{F}_2$. -/
def toSemiCompactSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T))
    (F₁ : ↥(extendedSpace 𝓕)) : ↥(semiCompactSpace 𝓕) :=
  ⟨F₁.1.closureLift, ⟨F₁.1, F₁.2, rfl⟩⟩

@[simp, grind =]
theorem coe_toSemiCompactSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T))
    (F₁ : ↥(extendedSpace 𝓕)) :
    (toSemiCompactSpace 𝓕 F₁).1 = F₁.1.closureLift := rfl

/-- The correspondence $f_2 : \mathcal{F}_1 \to \mathcal{F}_2$ (`toSemiCompactSpace 𝓕`) is an
isometry with respect to $D^1_{\mathrm{GENEO}}$ and $D^2_{\mathrm{GENEO}}$. -/
theorem isometry_toSemiCompactSpace {T : P.GroupSpace →* Q.GroupSpace}
    (𝓕 : Set (GENEO P Q T)) :
    Isometry (toSemiCompactSpace 𝓕) :=
  fun F₁ F₂ ↦ isometry_closureLift F₁.1 F₂.1

/-- The correspondence $f_2 : \mathcal{F}_1 \to \mathcal{F}_2$ (`toSemiCompactSpace 𝓕`) is
bijective. -/
theorem bijective_toSemiCompactSpace {T : P.GroupSpace →* Q.GroupSpace}
    (𝓕 : Set (GENEO P Q T)) :
    Function.Bijective (toSemiCompactSpace 𝓕) :=
  ⟨(isometry_toSemiCompactSpace 𝓕).injective,
    by rintro ⟨_, F₁, hF₁, rfl⟩; exact ⟨⟨F₁, hF₁⟩, rfl⟩⟩

/-- Isometric equivalence $f_2 : \mathcal{F}_1 \simeq_{\mathrm{iso}} \mathcal{F}_2$ between
$\mathcal{F}_1$ and $\mathcal{F}_2$. -/
def toSemiCompactSpaceIso {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T)) :
    ↥(extendedSpace 𝓕) ≃ᵢ ↥(semiCompactSpace 𝓕) where
  toEquiv := Equiv.ofBijective (toSemiCompactSpace 𝓕) (bijective_toSemiCompactSpace 𝓕)
  isometry_toFun := isometry_toSemiCompactSpace 𝓕

@[simp, grind =]
theorem toSemiCompactSpaceIso_apply {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T))
    (F₁ : ↥(extendedSpace 𝓕)) :
    toSemiCompactSpaceIso 𝓕 F₁ = toSemiCompactSpace 𝓕 F₁ := rfl

/-- Commutativity $\overline{\hat{F}}(\hat{\varphi}) = \widehat{F(\varphi)}$ for every
$\varphi \in \Phi$ along `toCompactificationSignals`. -/
@[simp, grind =]
theorem toCompactificationSignals_apply_semiCompactExtend {T : P.GroupSpace →* Q.GroupSpace}
    (F : GENEO P Q T) (φ : P.Signals) :
    F.semiCompactExtend (P.toCompactificationSignals φ) =
      Q.toCompactificationSignals (F φ) := by
  rw [semiCompactExtend_def]
  change F.extend.closureLift
      ⟨P.extendSignal φ, P.extendedSignals_subset_closedExtendedSignals ⟨φ, rfl⟩⟩ = _
  rw [closureLift_restrict F.extend (P.extendSignal φ) ⟨φ, rfl⟩]
  apply Subtype.ext
  exact F.coe_extend_toExtendedSignals φ

/-- Natural commutativity $i_2 \circ F = (f_2 \circ f_1(F)) \circ i_1$ for every
$F \in \mathcal{F}$. -/
theorem comm_semiCompactSpace {T : P.GroupSpace →* Q.GroupSpace} (𝓕 : Set (GENEO P Q T))
    (F : ↥𝓕) :
    Q.toCompactificationSignals ∘ ⇑F.1 =
      ⇑(toSemiCompactSpace 𝓕 (toExtendedSpace 𝓕 F)).1 ∘ P.toCompactificationSignals := by
  funext φ
  exact (toCompactificationSignals_apply_semiCompactExtend F.1 φ).symm

end SemiCompactExtension

end GENEO

end

end Papers.arxiv_2210_04043
