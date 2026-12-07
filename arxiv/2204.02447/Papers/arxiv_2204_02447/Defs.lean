module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri,
   "Aperiodic subshifts of finite type on groups which are not finitely generated",
   arXiv:2204.02447 (v2; Proc. Amer. Math. Soc. 151 (2023), 3539-3543,
   https://doi.org/10.1090/proc/16379), https://arxiv.org/abs/2204.02447.
   Original paper copyright (c) 2022 Sebastián Barbieri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.Coset.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subshifts of Finite Type on Groups and Coset Decomposition (`arXiv:2204.02447`, Part 1)

This module formalizes the foundational definitions and Proposition 1 of
Sebastián Barbieri, *Aperiodic subshifts of finite type on groups which are not finitely
generated* (`arXiv:2204.02447v3`, *Proc. Amer. Math. Soc.* 151 (2023), 3539–3543):

- The left shift action `(leftShift g x) h = x (g⁻¹ * h)` (`Papers.arxiv_2204_02447.leftShift`)
  of a group `G` on the configuration space `G → A`, matching the paper's formula
  $(gx)(h) = x(g^{-1}h)$.
- Local-rule subshifts of finite type (`Papers.arxiv_2204_02447.sftOfRules F L`,
  `Papers.arxiv_2204_02447.IsSFT X`) defined by a finite window `F : Finset G` and a set of
  allowed local patterns `L : Set (F → A)` via
  `x ∈ sftOfRules F L ↔ ∀ g : G, restrictWindow F (leftShift g x) ∈ L`, together with
  subgroup-window transport (`Papers.arxiv_2204_02447.embedWindow`,
  `Papers.arxiv_2204_02447.embedLocalRules`,
  `Papers.arxiv_2204_02447.restrictWindowToSubgroup`,
  `Papers.arxiv_2204_02447.restrictLocalRulesToSubgroup`) and an equivalence bridge to
  canonical multiplicative subshifts of finite type
  (`SymbolicDynamics.FullShift.MulSubshift.IsOfFiniteType`).
- Strong aperiodicity (`Papers.arxiv_2204_02447.IsStronglyAperiodic X`): freeness of
  `leftShift` on `X` (`∀ x ∈ X, ∀ g : G, leftShift g x = x → g = 1`), and explicit proof of the
  paper's introductory fact
  (`Papers.arxiv_2204_02447.not_isStronglyAperiodic_of_nonempty_sft_multiplicative_int`) that
  $\mathbb{Z}$ admits no nonempty strongly aperiodic SFT.
- **Proposition 1 (`Papers.arxiv_2204_02447.mem_sftOfRules_iff_forall_coset`)**:
  for any subgroup `H ≤ G`, finite window `F : Finset H`, local rules `L : Set (F → A)`, and family
  `(g_i)_{i ∈ I}` of left coset representatives of `H` in `G`, a configuration `x : G → A` lies in
  the $G$-SFT defined by `L` if and only if for every `i : I`, its coset slice
  `fun h : H ↦ x (g_i * h)` lies in the $H$-SFT defined by `L`.

## Main declarations

- `Papers.arxiv_2204_02447.leftShift`: left shift action `(leftShift g x) h = x (g⁻¹ * h)`.
- `Papers.arxiv_2204_02447.restrictWindow`: restriction of `x : G → A` to `(F : Finset G) → A`.
- `Papers.arxiv_2204_02447.sftOfRules`: SFT on `G` defined by window `F : Finset G` and allowed
  patterns `L : Set (F → A)`.
- `Papers.arxiv_2204_02447.IsSFT`: predicate asserting that `X : Set (G → A)` is a subshift of
  finite type.
- `Papers.arxiv_2204_02447.IsStronglyAperiodic`: freeness of `leftShift` on `X : Set (G → A)`.
- `Papers.arxiv_2204_02447.AdmitsNonemptyStronglyAperiodicSFT`: group property asserting the
  existence of a finite alphabet `A` and a nonempty strongly aperiodic SFT `X ⊆ G → A`.
- `Papers.arxiv_2204_02447.isSFT_coe_of_mulSubshift_isOfFiniteType`,
  `Papers.arxiv_2204_02447.exists_mulSubshift_isOfFiniteType_of_isSFT`,
  `Papers.arxiv_2204_02447.isStronglyAperiodic_iff_mulShift`: canonical bridge between
  `Papers.arxiv_2204_02447.IsSFT` / `IsStronglyAperiodic` and
  `SymbolicDynamics.FullShift.MulSubshift`.
- `Papers.arxiv_2204_02447.IsLeftCosetTransversal`: predicate asserting that `g : I → G` is a
  complete set of left coset representatives of `H ≤ G` (`∀ u : G, ∃ i : I, ∃ h : H, u = g i * h`).
- `Papers.arxiv_2204_02447.mem_sftOfRules_iff_forall_coset`: Proposition 1.
- `Papers.arxiv_2204_02447.nonempty_sftOfRules_subgroup_iff`: corollary that the $G$-SFT and
  $H$-SFT defined by `L ⊆ A^F` (`F ⊆ H`) are simultaneously nonempty.
- `Papers.arxiv_2204_02447.not_admitsNonemptyStronglyAperiodicSFT_multiplicative_int`:
  $\mathbb{Z}$ admits no nonempty strongly aperiodic SFT (introductory graph-cycle argument,
  line 197).

## Source correspondence

All references are to `CountableAperiodic.tex`
(`arXiv:2204.02447v3`):
- Lines 188–196 (left shift action, SFTs via allowed local patterns $L \subseteq A^F$, strong
  aperiodicity): `leftShift`, `sftOfRules`, `IsSFT`, `IsStronglyAperiodic`,
  `AdmitsNonemptyStronglyAperiodicSFT`.
- Line 197 (failure of nonempty SA SFTs on $G = \mathbb{Z}$):
  `not_isStronglyAperiodic_of_nonempty_sft_multiplicative_int`,
  `not_admitsNonemptyStronglyAperiodicSFT_multiplicative_int`.
- Lines 223–229 (Proposition 1): `IsLeftCosetTransversal`,
  `IsExactLeftCosetTransversal`, `embedWindow`, `embedLocalRules`,
  `mem_sftOfRules_iff_forall_coset`, `nonempty_sftOfRules_subgroup_iff`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2204_02447

/-! ### 1. Left Shift Action and Local-Rule Subshifts of Finite Type -/

section WindowRestriction

variable {G A : Type*}

/-- Restriction of a configuration `x : G → A` to a finite window `F : Finset G`. -/
@[expose] def restrictWindow (F : Finset G) (x : G → A) : F → A :=
  fun f ↦ x f.1

/-- Definitional expansion of `Papers.arxiv_2204_02447.restrictWindow`. -/
theorem restrictWindow_def (F : Finset G) (x : G → A) :
    restrictWindow F x = fun f ↦ x f.1 := rfl

@[simp, grind =]
theorem restrictWindow_apply (F : Finset G) (x : G → A) (f : F) :
    restrictWindow F x f = x f.1 := rfl

end WindowRestriction

section BasicDefs

variable {G A : Type*} [Group G]

/-- The **left shift action** of a group `G` on configurations `G → A`, defined by
`(leftShift g x) h = x (g⁻¹ * h)`. -/
@[expose] def leftShift (g : G) (x : G → A) : G → A :=
  fun h ↦ x (g⁻¹ * h)

/-- Definitional expansion of `Papers.arxiv_2204_02447.leftShift`. -/
theorem leftShift_def (g : G) (x : G → A) :
    leftShift g x = fun h ↦ x (g⁻¹ * h) := rfl

@[simp, grind =]
theorem leftShift_apply (g : G) (x : G → A) (h : G) :
    leftShift g x h = x (g⁻¹ * h) := rfl

@[simp]
theorem leftShift_one (x : G → A) : leftShift (1 : G) x = x := by
  funext h
  simp [leftShift]

/-- `leftShift` is a left group action:
`leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x)`. -/
theorem leftShift_mul (g₁ g₂ : G) (x : G → A) :
    leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x) := by
  funext h
  simp [leftShift, mul_inv_rev, mul_assoc]

@[simp]
theorem leftShift_inv_cancel (g : G) (x : G → A) :
    leftShift g⁻¹ (leftShift g x) = x := by
  rw [← leftShift_mul, inv_mul_cancel, leftShift_one]

@[simp]
theorem leftShift_cancel_inv (g : G) (x : G → A) :
    leftShift g (leftShift g⁻¹ x) = x := by
  rw [← leftShift_mul, mul_inv_cancel, leftShift_one]

/-- Iterating `leftShift g` `n` times (`n : ℕ`) coincides with `leftShift (g ^ n)`. -/
theorem leftShift_pow (g : G) (n : ℕ) (x : G → A) :
    leftShift (g ^ n) x = (leftShift g)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', leftShift_mul, ih, Function.iterate_succ_apply']

/-- If `leftShift g x = x`, then `leftShift (g ^ n) x = x` for every `n : ℕ`. -/
theorem leftShift_pow_eq_of_eq {g : G} {x : G → A} (h : leftShift g x = x) (n : ℕ) :
    leftShift (g ^ n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', leftShift_mul, ih, h]

/-- If `leftShift g x = x`, then `leftShift (g ^ m) x = x` for every `m : ℤ`. -/
theorem leftShift_zpow_eq_of_eq {g : G} {x : G → A} (h : leftShift g x = x) (m : ℤ) :
    leftShift (g ^ m) x = x := by
  cases m with
  | ofNat n =>
    simpa using leftShift_pow_eq_of_eq h n
  | negSucc n =>
    have hinv : leftShift g⁻¹ x = x := by
      have h1 := congrArg (leftShift g⁻¹) h
      rwa [leftShift_inv_cancel, eq_comm] at h1
    have hpow := leftShift_pow_eq_of_eq hinv (n + 1)
    have hz : g ^ Int.negSucc n = g⁻¹ ^ (n + 1) := by
      rw [zpow_negSucc, inv_pow]
    rwa [hz]

/-- The **subshift of finite type** (SFT) on `G` defined by a finite window `F : Finset G` and a
set of allowed local patterns `L : Set (F → A)`:
`x ∈ sftOfRules F L` iff for every `g : G`, the restriction of `leftShift g x` to `F` lies in
`L`. -/
@[expose] def sftOfRules (F : Finset G) (L : Set (F → A)) : Set (G → A) :=
  {x : G → A | ∀ g : G, restrictWindow F (leftShift g x) ∈ L}

/-- Definitional expansion of `Papers.arxiv_2204_02447.sftOfRules`. -/
theorem sftOfRules_def (F : Finset G) (L : Set (F → A)) :
    sftOfRules F L = {x : G → A | ∀ g : G, restrictWindow F (leftShift g x) ∈ L} := rfl

@[simp, grind =]
theorem mem_sftOfRules_iff {F : Finset G} {L : Set (F → A)} {x : G → A} :
    x ∈ sftOfRules F L ↔ ∀ g : G, restrictWindow F (leftShift g x) ∈ L := Iff.rfl

/-- Equivalent characterization of `mem_sftOfRules_iff` via right-shifts of window coordinates
`fun f : F ↦ x (g * f.1) ∈ L` for all `g : G`. -/
theorem mem_sftOfRules_iff_mul {F : Finset G} {L : Set (F → A)} {x : G → A} :
    x ∈ sftOfRules F L ↔ ∀ g : G, (fun f : F ↦ x (g * f.1)) ∈ L := by
  rw [mem_sftOfRules_iff]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · have hg := h g⁻¹
    have heq : restrictWindow F (leftShift g⁻¹ x) = fun f : F ↦ x (g * f.1) := by
      funext f; simp [restrictWindow, leftShift]
    rwa [heq] at hg
  · have hg := h g⁻¹
    have heq : restrictWindow F (leftShift g x) = fun f : F ↦ x (g⁻¹ * f.1) := by
      funext f; simp [restrictWindow, leftShift]
    rwa [heq]

/-- Every SFT `sftOfRules F L` is invariant under `leftShift t` for all `t : G`. -/
theorem leftShift_mem_sftOfRules {F : Finset G} {L : Set (F → A)} {x : G → A}
    (hx : x ∈ sftOfRules F L) (t : G) : leftShift t x ∈ sftOfRules F L := by
  rw [mem_sftOfRules_iff] at hx ⊢
  intro g
  rw [← leftShift_mul]
  exact hx (g * t)

/-- A subset `X : Set (G → A)` is a **subshift of finite type** (`IsSFT X`) if there exist a
finite window `F : Finset G` and a local rule set `L : Set (F → A)` such that
`X = sftOfRules F L`. -/
@[expose] def IsSFT (X : Set (G → A)) : Prop :=
  ∃ (F : Finset G) (L : Set (F → A)), X = sftOfRules F L

/-- Definitional expansion of `Papers.arxiv_2204_02447.IsSFT`. -/
theorem isSFT_def (X : Set (G → A)) :
    IsSFT X = ∃ (F : Finset G) (L : Set (F → A)), X = sftOfRules F L := rfl

@[simp, grind =]
theorem isSFT_iff {X : Set (G → A)} :
    IsSFT X ↔ ∃ (F : Finset G) (L : Set (F → A)), X = sftOfRules F L := Iff.rfl

/-- Every SFT is invariant under `leftShift`. -/
theorem IsSFT.leftShift_mem {X : Set (G → A)} (hX : IsSFT X) {x : G → A} (hx : x ∈ X) (t : G) :
    leftShift t x ∈ X := by
  rcases hX with ⟨F, L, rfl⟩
  exact leftShift_mem_sftOfRules hx t

/-- A subset `X : Set (G → A)` is **strongly aperiodic** (`IsStronglyAperiodic X`) if the left
shift action on `X` is free: for every `x ∈ X` and `g : G`, `leftShift g x = x` implies `g = 1`. -/
@[expose] def IsStronglyAperiodic (X : Set (G → A)) : Prop :=
  ∀ x ∈ X, ∀ g : G, leftShift g x = x → g = 1

/-- Definitional expansion of `Papers.arxiv_2204_02447.IsStronglyAperiodic`. -/
theorem isStronglyAperiodic_def (X : Set (G → A)) :
    IsStronglyAperiodic X = ∀ x ∈ X, ∀ g : G, leftShift g x = x → g = 1 := rfl

@[simp, grind =]
theorem isStronglyAperiodic_iff {X : Set (G → A)} :
    IsStronglyAperiodic X ↔ ∀ x ∈ X, ∀ g : G, leftShift g x = x → g = 1 := Iff.rfl

/-- The empty configuration set is vacuously strongly aperiodic. -/
theorem isStronglyAperiodic_empty : IsStronglyAperiodic (∅ : Set (G → A)) :=
  fun _ hx ↦ hx.elim

end BasicDefs

section GroupProperty

/-- A group `G` **admits a nonempty strongly aperiodic SFT** if there exist a finite alphabet `A`
and a nonempty subset `X : Set (G → A)` that is both an SFT (`IsSFT X`) and strongly aperiodic
(`IsStronglyAperiodic X`). -/
@[expose] def AdmitsNonemptyStronglyAperiodicSFT (G : Type*) [Group G] : Prop :=
  ∃ (A : Type) (_ : Finite A) (X : Set (G → A)),
    X.Nonempty ∧ IsSFT X ∧ IsStronglyAperiodic X

/-- Definitional expansion of `Papers.arxiv_2204_02447.AdmitsNonemptyStronglyAperiodicSFT`. -/
theorem admitsNonemptyStronglyAperiodicSFT_def (G : Type*) [Group G] :
    AdmitsNonemptyStronglyAperiodicSFT G =
      ∃ (A : Type) (_ : Finite A) (X : Set (G → A)),
        X.Nonempty ∧ IsSFT X ∧ IsStronglyAperiodic X := rfl

@[simp, grind =]
theorem admitsNonemptyStronglyAperiodicSFT_iff {G : Type*} [Group G] :
    AdmitsNonemptyStronglyAperiodicSFT G ↔
      ∃ (A : Type) (_ : Finite A) (X : Set (G → A)),
        X.Nonempty ∧ IsSFT X ∧ IsStronglyAperiodic X := Iff.rfl

end GroupProperty

/-! ### 2. Subgroup Window Transport and Proposition 1 -/

section CosetDecomposition

variable {G A : Type*} [Group G]

/-- Embed a finite window `F : Finset H` of a subgroup `H : Subgroup G` into `G` as a `Finset G`. -/
@[expose] def embedWindow (H : Subgroup G) (F : Finset H) : Finset G :=
  F.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `Papers.arxiv_2204_02447.embedWindow`. -/
theorem embedWindow_def (H : Subgroup G) (F : Finset H) :
    embedWindow H F = F.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

@[simp, grind =]
theorem mem_embedWindow_iff {H : Subgroup G} {F : Finset H} {g : G} :
    g ∈ embedWindow H F ↔ ∃ h : H, h ∈ F ∧ h.1 = g := by
  simp [embedWindow]

/-- Every element of `embedWindow H F` belongs to the subgroup `H`. -/
theorem mem_subgroup_of_mem_embedWindow {H : Subgroup G} {F : Finset H}
    (f : embedWindow H F) : f.1 ∈ H := by
  rcases mem_embedWindow_iff.mp f.2 with ⟨h, _, heq⟩
  exact heq ▸ h.2

/-- Viewing an element of `embedWindow H F` in `H` recovers a member of `F`. -/
theorem mk_mem_of_mem_embedWindow {H : Subgroup G} {F : Finset H}
    (f : embedWindow H F) : (⟨f.1, mem_subgroup_of_mem_embedWindow f⟩ : H) ∈ F := by
  rcases mem_embedWindow_iff.mp f.2 with ⟨h, hhF, heq⟩
  have hsub : (⟨f.1, mem_subgroup_of_mem_embedWindow f⟩ : H) = h := Subtype.ext heq.symm
  rwa [hsub]

/-- Canonical equivalence between patterns on `F : Finset H` and patterns on `embedWindow H F`. -/
@[expose] def embedLocalRulesEquiv (H : Subgroup G) (F : Finset H) :
    (F → A) ≃ (embedWindow H F → A) where
  toFun w f := w ⟨⟨f.1, mem_subgroup_of_mem_embedWindow f⟩, mk_mem_of_mem_embedWindow f⟩
  invFun w f := w ⟨f.1.1, mem_embedWindow_iff.mpr ⟨f.1, f.2, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `Papers.arxiv_2204_02447.embedLocalRulesEquiv`. -/
theorem embedLocalRulesEquiv_def (H : Subgroup G) (F : Finset H) :
    (embedLocalRulesEquiv H F : (F → A) ≃ (embedWindow H F → A)) =
      { toFun := fun w f ↦
          w ⟨⟨f.1, mem_subgroup_of_mem_embedWindow f⟩, mk_mem_of_mem_embedWindow f⟩
        invFun := fun w f ↦ w ⟨f.1.1, mem_embedWindow_iff.mpr ⟨f.1, f.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem embedLocalRulesEquiv_apply (H : Subgroup G) (F : Finset H) (w : F → A)
    (f : embedWindow H F) :
    embedLocalRulesEquiv H F w f =
      w ⟨⟨f.1, mem_subgroup_of_mem_embedWindow f⟩, mk_mem_of_mem_embedWindow f⟩ := rfl

@[simp, grind =]
theorem embedLocalRulesEquiv_symm_apply (H : Subgroup G) (F : Finset H)
    (w : embedWindow H F → A) (f : F) :
    (embedLocalRulesEquiv H F).symm w f =
      w ⟨f.1.1, mem_embedWindow_iff.mpr ⟨f.1, f.2, rfl⟩⟩ := rfl

/-- Transport a set of local rules `L : Set (F → A)` on `H` to `embedWindow H F : Finset G`. -/
@[expose] def embedLocalRules (H : Subgroup G) (F : Finset H) (L : Set (F → A)) :
    Set (embedWindow H F → A) :=
  embedLocalRulesEquiv H F '' L

/-- Definitional expansion of `Papers.arxiv_2204_02447.embedLocalRules`. -/
theorem embedLocalRules_def (H : Subgroup G) (F : Finset H) (L : Set (F → A)) :
    embedLocalRules H F L = embedLocalRulesEquiv H F '' L := rfl

@[simp, grind =]
theorem mem_embedLocalRules_iff {H : Subgroup G} {F : Finset H} {L : Set (F → A)}
    {w : embedWindow H F → A} :
    w ∈ embedLocalRules H F L ↔ (embedLocalRulesEquiv H F).symm w ∈ L := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro hw
    exact ⟨(embedLocalRulesEquiv H F).symm w, hw, (embedLocalRulesEquiv H F).apply_symm_apply w⟩

/-- Membership of a shifted window restriction in `embedLocalRules H F L`. -/
@[grind =]
theorem restrictWindow_mem_embedLocalRules_iff {H : Subgroup G} {F : Finset H}
    {L : Set (F → A)} {x : G → A} {g : G} :
    restrictWindow (embedWindow H F) (leftShift g x) ∈ embedLocalRules H F L ↔
      (fun f : F ↦ x (g⁻¹ * f.1.1)) ∈ L := by
  rw [mem_embedLocalRules_iff]
  rfl

/-- Membership in the lifted SFT `sftOfRules (embedWindow H F) (embedLocalRules H F L)`. -/
@[grind =]
theorem mem_sftOfRules_embedLocalRules_iff {H : Subgroup G} {F : Finset H} {L : Set (F → A)}
    {x : G → A} :
    x ∈ sftOfRules (embedWindow H F) (embedLocalRules H F L) ↔
      ∀ g : G, (fun f : F ↦ x (g⁻¹ * f.1.1)) ∈ L := by
  simp only [mem_sftOfRules_iff, restrictWindow_mem_embedLocalRules_iff]

/-- Embedding `f : F ↪ H` induced by `(F : Set G) ⊆ H`. -/
@[expose] def subgroupWindowEmbedding (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H) :
    F ↪ H where
  toFun f := ⟨f.1, hFH f.2⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : H → G) h)

/-- Definitional expansion of `Papers.arxiv_2204_02447.subgroupWindowEmbedding`. -/
theorem subgroupWindowEmbedding_def (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H) :
    subgroupWindowEmbedding H F hFH =
      ⟨fun f ↦ ⟨f.1, hFH f.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)⟩ := rfl

@[simp, grind =]
theorem subgroupWindowEmbedding_apply (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H)
    (f : F) :
    subgroupWindowEmbedding H F hFH f = ⟨f.1, hFH f.2⟩ := rfl

/-- When a finite window `F : Finset G` satisfies `(F : Set G) ⊆ H`, restrict `F` to a
`Finset H`. -/
@[expose] def restrictWindowToSubgroup (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H) :
    Finset H :=
  F.attach.map (subgroupWindowEmbedding H F hFH)

/-- Definitional expansion of `Papers.arxiv_2204_02447.restrictWindowToSubgroup`. -/
theorem restrictWindowToSubgroup_def (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H) :
    restrictWindowToSubgroup H F hFH = F.attach.map (subgroupWindowEmbedding H F hFH) := rfl

@[simp]
theorem mem_restrictWindowToSubgroup_iff {H : Subgroup G} {F : Finset G}
    {hFH : (F : Set G) ⊆ H} {h : H} :
    h ∈ restrictWindowToSubgroup H F hFH ↔ h.1 ∈ F := by
  simp only [restrictWindowToSubgroup, Finset.mem_map, Finset.mem_attach, true_and,
    subgroupWindowEmbedding_apply]
  constructor
  · rintro ⟨f, hf⟩
    have hv : f.1 = h.1 := congrArg (Subtype.val : H → G) hf
    exact hv ▸ f.2
  · intro hf
    exact ⟨⟨h.1, hf⟩, rfl⟩

@[simp]
theorem embedWindow_restrictWindowToSubgroup (H : Subgroup G) (F : Finset G)
    (hFH : (F : Set G) ⊆ H) :
    embedWindow H (restrictWindowToSubgroup H F hFH) = F := by
  ext g
  simp only [mem_embedWindow_iff, mem_restrictWindowToSubgroup_iff]
  exact ⟨fun ⟨h, hf, heq⟩ ↦ heq ▸ hf, fun hg ↦ ⟨⟨g, hFH hg⟩, hg, rfl⟩⟩

/-- Transport local rules `L : Set (F → A)` with `(F : Set G) ⊆ H` down to
`restrictWindowToSubgroup H F hFH : Finset H`. -/
@[expose] def restrictLocalRulesToSubgroup (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H)
    (L : Set (F → A)) : Set (restrictWindowToSubgroup H F hFH → A) :=
  {w | (fun f : F ↦ w ⟨subgroupWindowEmbedding H F hFH f,
    Finset.mem_map_of_mem (subgroupWindowEmbedding H F hFH) (Finset.mem_attach F f)⟩) ∈ L}

/-- Definitional expansion of `Papers.arxiv_2204_02447.restrictLocalRulesToSubgroup`. -/
theorem restrictLocalRulesToSubgroup_def (H : Subgroup G) (F : Finset G) (hFH : (F : Set G) ⊆ H)
    (L : Set (F → A)) :
    restrictLocalRulesToSubgroup H F hFH L =
      {w | (fun f : F ↦ w ⟨subgroupWindowEmbedding H F hFH f,
        Finset.mem_map_of_mem (subgroupWindowEmbedding H F hFH) (Finset.mem_attach F f)⟩) ∈ L} :=
  rfl

@[simp, grind =]
theorem mem_restrictLocalRulesToSubgroup_iff {H : Subgroup G} {F : Finset G}
    {hFH : (F : Set G) ⊆ H} {L : Set (F → A)} {w : restrictWindowToSubgroup H F hFH → A} :
    w ∈ restrictLocalRulesToSubgroup H F hFH L ↔
      (fun f : F ↦ w ⟨subgroupWindowEmbedding H F hFH f,
        Finset.mem_map_of_mem (subgroupWindowEmbedding H F hFH) (Finset.mem_attach F f)⟩) ∈ L :=
  Iff.rfl

@[simp]
theorem sftOfRules_embed_restrictLocalRulesToSubgroup (H : Subgroup G) (F : Finset G)
    (hFH : (F : Set G) ⊆ H) (L : Set (F → A)) :
    sftOfRules (embedWindow H (restrictWindowToSubgroup H F hFH))
      (embedLocalRules H (restrictWindowToSubgroup H F hFH)
        (restrictLocalRulesToSubgroup H F hFH L)) = sftOfRules F L := by
  ext x
  rw [mem_sftOfRules_embedLocalRules_iff, mem_sftOfRules_iff]
  rfl

/-- A family `g : I → G` is a **complete set of left coset representatives** of `H ≤ G` if every
element of `G` lies in `g i * H` for at least one `i : I`. -/
@[expose] def IsLeftCosetTransversal (H : Subgroup G) {I : Type*} (g : I → G) : Prop :=
  ∀ u : G, ∃ i : I, ∃ v : H, u = g i * v.1

/-- Definitional expansion of `Papers.arxiv_2204_02447.IsLeftCosetTransversal`. -/
theorem isLeftCosetTransversal_def (H : Subgroup G) {I : Type*} (g : I → G) :
    IsLeftCosetTransversal H g = ∀ u : G, ∃ i : I, ∃ v : H, u = g i * v.1 := rfl

@[simp, grind =]
theorem isLeftCosetTransversal_iff {H : Subgroup G} {I : Type*} {g : I → G} :
    IsLeftCosetTransversal H g ↔ ∀ u : G, ∃ i : I, ∃ v : H, u = g i * v.1 := Iff.rfl

/-- Exact (bijective) left coset transversal: every `u : G` lies in `g i * H` for a **unique**
`i : I`. -/
@[expose] def IsExactLeftCosetTransversal (H : Subgroup G) {I : Type*} (g : I → G) : Prop :=
  (∀ u : G, ∃ i : I, ∃ v : H, u = g i * v.1) ∧
    ∀ i₁ i₂ : I, ∀ v₁ v₂ : H, g i₁ * v₁.1 = g i₂ * v₂.1 → i₁ = i₂

/-- Definitional expansion of `Papers.arxiv_2204_02447.IsExactLeftCosetTransversal`. -/
theorem isExactLeftCosetTransversal_def (H : Subgroup G) {I : Type*} (g : I → G) :
    IsExactLeftCosetTransversal H g =
      ((∀ u : G, ∃ i : I, ∃ v : H, u = g i * v.1) ∧
        ∀ i₁ i₂ : I, ∀ v₁ v₂ : H, g i₁ * v₁.1 = g i₂ * v₂.1 → i₁ = i₂) := rfl

@[simp, grind =]
theorem isExactLeftCosetTransversal_iff {H : Subgroup G} {I : Type*} {g : I → G} :
    IsExactLeftCosetTransversal H g ↔
      (∀ u : G, ∃ i : I, ∃ v : H, u = g i * v.1) ∧
        ∀ i₁ i₂ : I, ∀ v₁ v₂ : H, g i₁ * v₁.1 = g i₂ * v₂.1 → i₁ = i₂ := Iff.rfl

/-- Every exact left coset transversal is a left coset transversal. -/
theorem IsExactLeftCosetTransversal.isLeftCosetTransversal {H : Subgroup G} {I : Type*}
    {g : I → G} (hg : IsExactLeftCosetTransversal H g) : IsLeftCosetTransversal H g :=
  hg.1

/-- Canonical exact left coset transversal `(Quotient.out : G ⧸ H → G)` of `H` in `G`. -/
theorem isExactLeftCosetTransversal_quotientOut (H : Subgroup G) :
    IsExactLeftCosetTransversal H (Quotient.out : G ⧸ H → G) := by
  refine ⟨fun u ↦ ?_, fun i₁ i₂ v₁ v₂ heq ↦ ?_⟩
  · let i : G ⧸ H := QuotientGroup.mk u
    have hrel : (Quotient.out i)⁻¹ * u ∈ H :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq i))
    exact ⟨i, ⟨(Quotient.out i)⁻¹ * u, hrel⟩, by simp⟩
  · have hrel : (Quotient.out i₁)⁻¹ * Quotient.out i₂ ∈ H := by
      have h : (Quotient.out i₁)⁻¹ * Quotient.out i₂ = v₁.1 * v₂.1⁻¹ := by
        calc
          (Quotient.out i₁)⁻¹ * Quotient.out i₂
            = (Quotient.out i₁)⁻¹ * (Quotient.out i₂ * v₂.1) * v₂.1⁻¹ := by group
          _ = (Quotient.out i₁)⁻¹ * (Quotient.out i₁ * v₁.1) * v₂.1⁻¹ := by rw [heq]
          _ = v₁.1 * v₂.1⁻¹ := by group
      rw [h]
      exact H.mul_mem v₁.2 (H.inv_mem v₂.2)
    have hmk : (QuotientGroup.mk (Quotient.out i₁) : G ⧸ H) =
        QuotientGroup.mk (Quotient.out i₂) :=
      Quotient.sound (QuotientGroup.leftRel_apply.mpr hrel)
    simpa using hmk

/-- Coset-slice characterization of subgroup-window SFTs: let `H ≤ G`, let `F : Finset H`, let
`L : Set (F → A)`, and let `X = sftOfRules (embedWindow H F) (embedLocalRules H F L)` and
`Y = sftOfRules F L` be the SFTs defined by `L` on `G` and `H` respectively. For any left coset
transversal `(g_i)_{i ∈ I}` of `H` in `G`, a configuration `x : G → A` belongs to `X` if and
only if for every `i : I`, the coset slice `fun h : H ↦ x (g i * h.1)` belongs to `Y`. -/
theorem mem_sftOfRules_iff_forall_coset (H : Subgroup G) (F : Finset H) (L : Set (F → A))
    {I : Type*} {g : I → G} (hg : IsLeftCosetTransversal H g) (x : G → A) :
    x ∈ sftOfRules (embedWindow H F) (embedLocalRules H F L) ↔
      ∀ i : I, (fun h : H ↦ x (g i * h.1)) ∈ sftOfRules F L := by
  rw [mem_sftOfRules_embedLocalRules_iff]
  constructor
  · intro hx i
    rw [mem_sftOfRules_iff]
    intro u
    have heq : restrictWindow F (leftShift u (fun h : H ↦ x (g i * h.1))) =
        fun f : F ↦ x ((u.1 * (g i)⁻¹)⁻¹ * f.1.1) := by
      funext f
      simp [restrictWindow, leftShift, mul_assoc]
    rw [heq]
    exact hx (u.1 * (g i)⁻¹)
  · intro hy w
    rcases hg w⁻¹ with ⟨i, v, hw⟩
    have hv := mem_sftOfRules_iff.mp (hy i) v⁻¹
    have heq : (fun f : F ↦ x (w⁻¹ * f.1.1)) =
        restrictWindow F (leftShift v⁻¹ (fun h : H ↦ x (g i * h.1))) := by
      funext f
      simp [restrictWindow, leftShift, hw, mul_assoc]
    rwa [heq]

/-- Gluing independent configurations `y : I → (H → A)` across an exact left coset transversal
`(g_i)_{i ∈ I}` produces a configuration `x : G → A` satisfying `x (g i * h) = y i h`. -/
@[expose] noncomputable def glueCosetConfigs {H : Subgroup G} {I : Type*} {g : I → G}
    (hg : IsExactLeftCosetTransversal H g) (y : I → (H → A)) (u : G) : A :=
  let p : I × H := Classical.choose (show ∃ p : I × H, u = g p.1 * p.2.1 from by
    rcases hg.1 u with ⟨i, v, hu⟩
    exact ⟨⟨i, v⟩, hu⟩)
  y p.1 p.2

/-- Definitional expansion of `Papers.arxiv_2204_02447.glueCosetConfigs`. -/
theorem glueCosetConfigs_def {H : Subgroup G} {I : Type*} {g : I → G}
    (hg : IsExactLeftCosetTransversal H g) (y : I → (H → A)) (u : G) :
    glueCosetConfigs hg y u =
      let p : I × H := Classical.choose (show ∃ p : I × H, u = g p.1 * p.2.1 from by
        rcases hg.1 u with ⟨i, v, hu⟩
        exact ⟨⟨i, v⟩, hu⟩)
      y p.1 p.2 := rfl

@[simp]
theorem glueCosetConfigs_apply {H : Subgroup G} {I : Type*} {g : I → G}
    (hg : IsExactLeftCosetTransversal H g) (y : I → (H → A)) (i : I) (h : H) :
    glueCosetConfigs hg y (g i * h.1) = y i h := by
  unfold glueCosetConfigs
  dsimp only
  have hex : ∃ p : I × H, g i * h.1 = g p.1 * p.2.1 := ⟨⟨i, h⟩, rfl⟩
  set p := Classical.choose hex
  have hp : g i * h.1 = g p.1 * p.2.1 := Classical.choose_spec hex
  have hi : i = p.1 := hg.2 i p.1 h p.2 hp
  have hg_eq : g p.1 = g i := congrArg g hi.symm
  rw [hg_eq] at hp
  have hh : h = p.2 := Subtype.ext (mul_left_cancel hp)
  have hp_eq : p = (i, h) := Prod.ext hi.symm hh.symm
  rw [hp_eq]

/-- Nonemptiness equivalence: for `H ≤ G`, `F : Finset H`, and `L : Set (F → A)`, the $G$-SFT
defined by `L` is nonempty if and only if the $H$-SFT defined by `L` is nonempty. -/
theorem nonempty_sftOfRules_subgroup_iff (H : Subgroup G) (F : Finset H) (L : Set (F → A)) :
    (sftOfRules (embedWindow H F) (embedLocalRules H F L)).Nonempty ↔
      (sftOfRules F L).Nonempty := by
  have hg := isExactLeftCosetTransversal_quotientOut H
  constructor
  · rintro ⟨x, hx⟩
    have hy := (mem_sftOfRules_iff_forall_coset H F L hg.isLeftCosetTransversal x).mp hx
    let i₀ : G ⧸ H := QuotientGroup.mk 1
    exact ⟨fun h ↦ x (Quotient.out i₀ * h.1), hy i₀⟩
  · rintro ⟨y₀, hy₀⟩
    refine ⟨glueCosetConfigs hg (fun _ ↦ y₀), ?_⟩
    rw [mem_sftOfRules_iff_forall_coset H F L hg.isLeftCosetTransversal]
    intro i
    simpa using hy₀

end CosetDecomposition

/-! ### 3. Nonexistence of Nonempty Strongly Aperiodic SFTs on $\mathbb{Z}$ (Line 197) -/

section IntegerFailure

/-- Over any finite alphabet `A`, no nonempty subshift of finite type on `Multiplicative ℤ` is
strongly aperiodic: by pigeonhole on finite words along an orbit, every configuration in a
nonempty SFT yields a periodic configuration in the same SFT. -/
theorem not_isStronglyAperiodic_of_nonempty_sft_multiplicative_int {A : Type*} [Finite A]
    {X : Set (Multiplicative ℤ → A)} (hne : X.Nonempty) (hSFT : IsSFT X) :
    ¬ IsStronglyAperiodic X := by
  rcases hSFT with ⟨F, L, rfl⟩
  rcases hne with ⟨x₀, hx₀⟩
  intro hSA
  let R : ℕ := F.sup fun f ↦ (Multiplicative.toAdd f).natAbs
  have hF_bd : ∀ f ∈ F, -((R : ℕ) : ℤ) ≤ Multiplicative.toAdd f ∧
      Multiplicative.toAdd f ≤ R := by
    intro f hf
    have hle : (Multiplicative.toAdd f).natAbs ≤ R :=
      Finset.le_sup (f := fun f ↦ (Multiplicative.toAdd f).natAbs) hf
    omega
  let W : ℕ := 2 * R + 1
  let blockAt : ℕ → (Fin W → A) := fun k j ↦
    x₀ (Multiplicative.ofAdd (((k * W : ℕ) : ℤ) - (R : ℤ) + (j.1 : ℤ)))
  classical
  have := Fintype.ofFinite A
  obtain ⟨k₁, k₂, hklt, hblk_eq⟩ : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ blockAt k₁ = blockAt k₂ := by
    let blockFin : Fin (Fintype.card (Fin W → A) + 1) → (Fin W → A) := fun k ↦ blockAt k.1
    have hnotinj : ¬ Function.Injective blockFin := by
      intro hinj
      have hle := Fintype.card_le_of_injective blockFin hinj
      simp only [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨a, b, hab, hne_ab⟩
    have hne_val : a.1 ≠ b.1 := fun h ↦ hne_ab (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨a.1, b.1, hlt, hab⟩
    · exact ⟨b.1, a.1, hgt, hab.symm⟩
  let c₁ : ℤ := ((k₁ * W : ℕ) : ℤ)
  let c₂ : ℤ := ((k₂ * W : ℕ) : ℤ)
  let p : ℤ := c₂ - c₁
  have hp_ge_W : (W : ℤ) ≤ p := by
    have hk_le : k₁ + 1 ≤ k₂ := hklt
    have hmul : k₁ * W + W ≤ k₂ * W := by
      calc
        k₁ * W + W = (k₁ + 1) * W := (Nat.succ_mul k₁ W).symm
        _ ≤ k₂ * W := Nat.mul_le_mul_right W hk_le
    have hcast : ((k₁ * W : ℕ) : ℤ) + (W : ℤ) ≤ ((k₂ * W : ℕ) : ℤ) := by exact_mod_cast hmul
    dsimp only [p, c₁, c₂]
    omega
  have hp_pos : 0 < p := by omega
  have hblk_coord : ∀ j : ℕ, j < W →
      x₀ (Multiplicative.ofAdd (c₁ - (R : ℤ) + (j : ℤ))) =
        x₀ (Multiplicative.ofAdd (c₂ - (R : ℤ) + (j : ℤ))) := by
    intro j hj
    exact congrFun hblk_eq ⟨j, hj⟩
  let xPer : Multiplicative ℤ → A := fun g ↦
    x₀ (Multiplicative.ofAdd ((c₁ - (R : ℤ)) +
      (Multiplicative.toAdd g - (c₁ - (R : ℤ))) % p))
  have hxPer_per : leftShift (Multiplicative.ofAdd p) xPer = xPer := by
    funext g
    simp only [leftShift_apply, xPer]
    have hmod :
        (Multiplicative.toAdd ((Multiplicative.ofAdd p)⁻¹ * g) - (c₁ - (R : ℤ))) % p =
          (Multiplicative.toAdd g - (c₁ - (R : ℤ))) % p := by
      have h1 : Multiplicative.toAdd ((Multiplicative.ofAdd p)⁻¹ * g) =
          Multiplicative.toAdd g - p := by
        change -p + Multiplicative.toAdd g = Multiplicative.toAdd g - p
        ring
      rw [h1]
      have h2 : Multiplicative.toAdd g - p - (c₁ - (R : ℤ)) =
          (Multiplicative.toAdd g - (c₁ - (R : ℤ))) + (-1) * p := by ring
      rw [h2, Int.add_mul_emod_self_right]
    rw [hmod]
  have hxPer_mem : xPer ∈ sftOfRules F L := by
    rw [mem_sftOfRules_iff_mul]
    intro g
    let u : ℤ := Multiplicative.toAdd g
    let m : ℤ := (u - c₁) % p
    have hm0 : 0 ≤ m := Int.emod_nonneg _ (ne_of_gt hp_pos)
    have hmp : m < p := Int.emod_lt_of_pos _ hp_pos
    have hx0_rule := (mem_sftOfRules_iff_mul.mp hx₀) (Multiplicative.ofAdd (c₁ + m))
    have hpat_eq : (fun f : F ↦ xPer (g * f.1)) =
        fun f : F ↦ x₀ (Multiplicative.ofAdd (c₁ + m) * f.1) := by
      funext f
      have hf := hF_bd f.1 f.2
      have hmul1 : Multiplicative.toAdd (g * f.1) = u + Multiplicative.toAdd f.1 := rfl
      have hmul2 : Multiplicative.ofAdd (c₁ + m) * f.1 =
          Multiplicative.ofAdd (c₁ + m + Multiplicative.toAdd f.1) :=
        Multiplicative.toAdd.injective rfl
      rw [hmul2]
      dsimp only [xPer]
      rw [hmul1]
      have hcong : (u + Multiplicative.toAdd f.1 - (c₁ - (R : ℤ))) % p =
          (m + (R : ℤ) + Multiplicative.toAdd f.1) % p := by
        have hdiv : u - c₁ = m + ((u - c₁) / p) * p := by
          change u - c₁ = (u - c₁) % p + ((u - c₁) / p) * p
          have h := Int.emod_add_mul_ediv (u - c₁) p
          linarith
        have hrel : u + Multiplicative.toAdd f.1 - (c₁ - (R : ℤ)) =
            (m + (R : ℤ) + Multiplicative.toAdd f.1) + ((u - c₁) / p) * p := by
          linarith
        rw [hrel, Int.add_mul_emod_self_right]
      rw [hcong]
      set s : ℤ := m + (R : ℤ) + Multiplicative.toAdd f.1
      have hs0 : 0 ≤ s := by omega
      by_cases hlt_p : s < p
      · rw [Int.emod_eq_of_lt hs0 hlt_p]
        congr 2
        omega
      · have hs_ge : p ≤ s := by omega
        have hs_sub_lt_W : s - p < W := by omega
        have hs_sub_lt_p : s - p < p := lt_of_lt_of_le hs_sub_lt_W hp_ge_W
        have hmod_s : s % p = s - p := by
          calc
            s % p = ((s - p) + 1 * p) % p := by congr 1; ring
            _ = (s - p) % p := Int.add_mul_emod_self_right _ _ _
            _ = s - p := Int.emod_eq_of_lt (by omega) hs_sub_lt_p
        rw [hmod_s]
        let j : ℕ := (s - p).toNat
        have hj_lt : j < W := by omega
        have hj_cast : (j : ℤ) = s - p := Int.toNat_of_nonneg (by omega)
        have h1 : c₁ - (R : ℤ) + (s - p) = c₁ - (R : ℤ) + (j : ℤ) := by omega
        have h2 : c₁ + m + Multiplicative.toAdd f.1 = c₂ - (R : ℤ) + (j : ℤ) := by omega
        rw [h1, h2]
        exact hblk_coord j hj_lt
    rw [hpat_eq]
    exact hx0_rule
  have h1 := hSA xPer hxPer_mem (Multiplicative.ofAdd p) hxPer_per
  have hp0 : p = 0 := congrArg Multiplicative.toAdd h1
  omega

/-- The infinite cyclic group `Multiplicative ℤ` does not admit any nonempty strongly aperiodic
subshift of finite type. -/
theorem not_admitsNonemptyStronglyAperiodicSFT_multiplicative_int :
    ¬ AdmitsNonemptyStronglyAperiodicSFT (Multiplicative ℤ) := by
  rintro ⟨A, _, X, hne, hSFT, hSA⟩
  exact not_isStronglyAperiodic_of_nonempty_sft_multiplicative_int hne hSFT hSA

end IntegerFailure

/-! ### 4. Bridge to Canonical `SymbolicDynamics.FullShift.MulSubshift` -/

section MulSubshiftBridge

/-- Over any group `G`, Barbieri's left shift `leftShift g` coincides with Mathlib's
`SymbolicDynamics.FullShift.mulShift g⁻¹`. -/
theorem leftShift_eq_mulShift_inv {G A : Type*} [Group G] (g : G) (x : G → A) :
    leftShift g x = SymbolicDynamics.FullShift.mulShift g⁻¹ x := rfl

/-- Over any group `G`, strong aperiodicity with respect to `leftShift` is equivalent to freeness
of `SymbolicDynamics.FullShift.mulShift`. -/
theorem isStronglyAperiodic_iff_mulShift {G A : Type*} [Group G] (X : Set (G → A)) :
    IsStronglyAperiodic X ↔
      ∀ x ∈ X, ∀ g : G, SymbolicDynamics.FullShift.mulShift g x = x → g = 1 := by
  refine ⟨fun h x hx g hg ↦ ?_, fun h x hx g hg ↦ ?_⟩
  · have hleft : leftShift g⁻¹ x = x := by
      simpa [leftShift_eq_mulShift_inv] using hg
    exact inv_eq_one.mp (h x hx g⁻¹ hleft)
  · have hmul : SymbolicDynamics.FullShift.mulShift g⁻¹ x = x := hg
    exact inv_eq_one.mp (h x hx g⁻¹ hmul)

/-- Any canonical `SymbolicDynamics.FullShift.MulSubshift` of finite type over a discrete inhabited
alphabet and group `G` defines an SFT in the sense of `Papers.arxiv_2204_02447.IsSFT`. -/
theorem isSFT_coe_of_mulSubshift_isOfFiniteType {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    {X : SymbolicDynamics.FullShift.MulSubshift A G} (hX : X.IsOfFiniteType) :
    IsSFT (X : Set (G → A)) := by
  rcases hX.exists_hasWindow with ⟨W, F, hFW, rfl⟩
  let L : Set (W → A) :=
    {w | ∀ p, (hp : p ∈ F) → ∃ h : G, ∃ hh : h ∈ p.support, w ⟨h, hFW p hp hh⟩ ≠ p.config h}
  refine ⟨W, L, ?_⟩
  ext x
  rw [SetLike.mem_coe, SymbolicDynamics.FullShift.MulSubshift.mem_ofForbidden_iff,
    mem_sftOfRules_iff_mul]
  constructor
  · intro hx g p hp
    have hnot : ¬ p.mulOccursInAt x g := hx p hp g
    rw [SymbolicDynamics.FullShift.Pattern.mulOccursInAt_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨h, hh, hne⟩
    exact ⟨h, hh, hne⟩
  · intro hx p hp g hoc
    rcases hx g p hp with ⟨h, hh, hne⟩
    exact hne (SymbolicDynamics.FullShift.Pattern.mulOccursInAt_iff.mp hoc h hh)

/-- Over a finite discrete inhabited alphabet and group `G`, every `IsSFT` set is the underlying
configuration set of a canonical `SymbolicDynamics.FullShift.MulSubshift` of finite type. -/
theorem exists_mulSubshift_isOfFiniteType_of_isSFT {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A] {X : Set (G → A)}
    (hX : IsSFT X) :
    ∃ Y : SymbolicDynamics.FullShift.MulSubshift A G, Y.IsOfFiniteType ∧ (Y : Set (G → A)) = X := by
  classical
  rcases hX with ⟨W, L, rfl⟩
  let Fpat : Set (SymbolicDynamics.FullShift.Pattern A G) :=
    {p | p.support = W ∧ (fun f : W ↦ p.config f.1) ∉ L}
  let Y : SymbolicDynamics.FullShift.MulSubshift A G :=
    SymbolicDynamics.FullShift.MulSubshift.ofForbidden Fpat
  have hwin : Y.HasWindow W := ⟨Fpat, fun _ hp ↦ hp.1.le, rfl⟩
  refine ⟨Y, hwin.isOfFiniteType, ?_⟩
  ext x
  rw [SetLike.mem_coe, SymbolicDynamics.FullShift.MulSubshift.mem_ofForbidden_iff,
    mem_sftOfRules_iff_mul]
  constructor
  · intro hx g
    by_contra hg
    let p : SymbolicDynamics.FullShift.Pattern A G :=
      SymbolicDynamics.FullShift.Pattern.fromConfig
        (SymbolicDynamics.FullShift.mulShift g x) W
    have hp_supp : p.support = W :=
      SymbolicDynamics.FullShift.Pattern.fromConfig_support _ _
    have hp_notL : (fun f : W ↦ p.config f.1) ∉ L := by
      have heq : (fun f : W ↦ p.config f.1) = fun f : W ↦ x (g * f.1) := by
        funext f
        rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ _ f.2,
          SymbolicDynamics.FullShift.mulShift_apply]
      rwa [heq]
    have hp_mem : p ∈ Fpat := ⟨hp_supp, hp_notL⟩
    have hoc : p.mulOccursInAt x g := by
      rw [SymbolicDynamics.FullShift.Pattern.mulOccursInAt_iff]
      intro h hh
      rw [hp_supp] at hh
      rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ _ hh,
        SymbolicDynamics.FullShift.mulShift_apply]
    exact hx p hp_mem g hoc
  · intro hx p ⟨hp_supp, hp_notL⟩ g hoc
    rw [SymbolicDynamics.FullShift.Pattern.mulOccursInAt_iff] at hoc
    have heq : (fun f : W ↦ p.config f.1) = fun f : W ↦ x (g * f.1) := by
      funext f
      exact (hoc f.1 (hp_supp.symm ▸ f.2)).symm
    exact hp_notL (heq ▸ hx g)

end MulSubshiftBridge

end Papers.arxiv_2204_02447
