module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Union

/-!
# Types and Polynomial Functors for `S₁⁻`, `RS₁⁻`, and `RS₁.₁⁻`

This module formalizes Sections 2, 3.1, and 4.1 of Danner and Royer,
*General Ramified Recurrence and Polynomial-time Completeness* (`arXiv:2205.10348`).

## Main definitions

- `NormTy`, `PolyF`: normal ground types and simple polynomial functors (`§2`, `§3.1`).
- `RTy`: ramified ground types with normal and safe base types (`§4.1`, Figure `f:Rsmi:rev`).
- `S1Ty`, `RS1Ty`: level-0 and level-1 types of `S₁⁻` and `RS₁⁻`/`RS₁.₁⁻`.
- `NormTy.isSequential`, `NormTy.isHSeq`, `NormTy.isBranching`: sequential, hereditarily
  sequential, and branching types (Definition `d:sequential`, `ms.tex:806-824`).
- `NormTy.isInhabited`: inhabitedness test excluding empty inductive data types (`ms.tex:752-762`).
- `NormTy.subTypes`: finite closure `T_γ` of vertex types occurring in type-`γ` values
  (Lemma `l:rep:size:bnd`, `ms.tex:2420-2422`).
- Standard types `tyBool`, `tyNat`, `tyTree`, `tyList`, `tyString`, `tyVertex`, `tyVtg`, and an
  injective prefix-free bitstring encoding `NormTy.encodeBits` (`⌜γ⌝`, `ms.tex:2359-2376`).
-/

public section

namespace Papers.arxiv_2205_10348

mutual
  /-- Normal ground types of `S₁⁻` (and normal ground types of `RS₁⁻`). -/
  inductive NormTy : Type
    /-- The unit type `unit`. -/
    | unit : NormTy
    /-- An inductive data type `μ P`, the least fixed point of polynomial functor `P`. -/
    | mu : PolyF → NormTy
    /-- Coproduct type `γ₁ + γ₂`. -/
    | sum : NormTy → NormTy → NormTy
    /-- Product type `γ₁ × γ₂`. -/
    | prod : NormTy → NormTy → NormTy
    deriving DecidableEq, Repr

  /-- Simple polynomial functors over normal ground types (`§2`, `§3.1`). -/
  inductive PolyF : Type
    /-- The identity functor `Id`. -/
    | id : PolyF
    /-- The constant functor `C_γ` for a normal ground type `γ`. -/
    | const : NormTy → PolyF
    /-- Coproduct of polynomial functors `P₁ + P₂`. -/
    | sum : PolyF → PolyF → PolyF
    /-- Product of polynomial functors `P₁ × P₂`. -/
    | prod : PolyF → PolyF → PolyF
    deriving DecidableEq, Repr
end

/-- Ramified ground types of `RS₁⁻` and `RS₁.₁⁻` (`§4.1`, Figure `f:Rsmi:rev`). -/
inductive RTy : Type
  /-- Normal unit type `unit`. -/
  | normUnit : RTy
  /-- Safe unit type `unit^S`. -/
  | safeUnit : RTy
  /-- Normal inductive data type `μ P`. -/
  | normMu : PolyF → RTy
  /-- Safe inductive data type `(μ P)^S`. -/
  | safeMu : PolyF → RTy
  /-- Coproduct of ramified ground types. -/
  | sum : RTy → RTy → RTy
  /-- Product of ramified ground types. -/
  | prod : RTy → RTy → RTy
  deriving DecidableEq, Repr

/-- Level-0 and level-1 types of `S₁⁻` (`T ::= G | G → G`, `ms.tex:725`). -/
inductive S1Ty : Type
  /-- Ground (level-0) type `γ`. -/
  | ground : NormTy → S1Ty
  /-- First-order function (level-1) type `γ₁ → γ₀`. -/
  | arrow : NormTy → NormTy → S1Ty
  deriving DecidableEq, Repr

/-- Level-0 and level-1 types of `RS₁⁻` and `RS₁.₁⁻`. -/
inductive RS1Ty : Type
  /-- Ground (level-0) ramified type `γ`. -/
  | ground : RTy → RS1Ty
  /-- First-order function (level-1) type `γ₁ → γ₀`. -/
  | arrow : RTy → RTy → RS1Ty
  deriving DecidableEq, Repr

/-- Embed a normal ground type into `RTy` with all base types normal. -/
@[expose] def RTy.ofNorm : NormTy → RTy
  | .unit => .normUnit
  | .mu P => .normMu P
  | .sum t₁ t₂ => .sum (RTy.ofNorm t₁) (RTy.ofNorm t₂)
  | .prod t₁ t₂ => .prod (RTy.ofNorm t₁) (RTy.ofNorm t₂)

/-- Strip all safe superscripts from an `RTy`, yielding the underlying normal type `γ^N`. -/
@[expose] def RTy.toNorm : RTy → NormTy
  | .normUnit => .unit
  | .safeUnit => .unit
  | .normMu P => .mu P
  | .safeMu P => .mu P
  | .sum g₁ g₂ => .sum (RTy.toNorm g₁) (RTy.toNorm g₂)
  | .prod g₁ g₂ => .prod (RTy.toNorm g₁) (RTy.toNorm g₂)

/-- Mark every constituent base type safe, yielding `γ^S` (`ms.tex:1541-1548`). -/
@[expose] def RTy.toSafe : RTy → RTy
  | .normUnit => .safeUnit
  | .safeUnit => .safeUnit
  | .normMu P => .safeMu P
  | .safeMu P => .safeMu P
  | .sum g₁ g₂ => .sum (RTy.toSafe g₁) (RTy.toSafe g₂)
  | .prod g₁ g₂ => .prod (RTy.toSafe g₁) (RTy.toSafe g₂)

/-- Normal version `γ^N` as a ramified type. -/
@[expose] def RTy.toNormRTy (g : RTy) : RTy :=
  RTy.ofNorm g.toNorm

/-- A ramified ground type is normal iff every constituent base type is normal (`ms.tex:1550`). -/
@[expose] def RTy.isNormal : RTy → Bool
  | .normUnit => true
  | .safeUnit => false
  | .normMu _ => true
  | .safeMu _ => false
  | .sum g₁ g₂ => RTy.isNormal g₁ && RTy.isNormal g₂
  | .prod g₁ g₂ => RTy.isNormal g₁ && RTy.isNormal g₂

/-- A ramified ground type is safe iff every constituent base type is safe (`ms.tex:1550`). -/
@[expose] def RTy.isSafe : RTy → Bool
  | .normUnit => false
  | .safeUnit => true
  | .normMu _ => false
  | .safeMu _ => true
  | .sum g₁ g₂ => RTy.isSafe g₁ && RTy.isSafe g₂
  | .prod g₁ g₂ => RTy.isSafe g₁ && RTy.isSafe g₂

/-- A ramified ground type is mixed iff it is neither normal nor safe (`ms.tex:1552`). -/
@[expose] def RTy.isMixed (g : RTy) : Bool :=
  !g.isNormal && !g.isSafe

@[simp] theorem RTy.toNorm_ofNorm : ∀ t : NormTy, (RTy.ofNorm t).toNorm = t
  | .unit => rfl
  | .mu _ => rfl
  | .sum t₁ t₂ => by simp [ofNorm, toNorm, toNorm_ofNorm t₁, toNorm_ofNorm t₂]
  | .prod t₁ t₂ => by simp [ofNorm, toNorm, toNorm_ofNorm t₁, toNorm_ofNorm t₂]

@[simp] theorem RTy.isNormal_ofNorm : ∀ t : NormTy, (RTy.ofNorm t).isNormal = true
  | .unit => rfl
  | .mu _ => rfl
  | .sum t₁ t₂ => by simp [ofNorm, isNormal, isNormal_ofNorm t₁, isNormal_ofNorm t₂]
  | .prod t₁ t₂ => by simp [ofNorm, isNormal, isNormal_ofNorm t₁, isNormal_ofNorm t₂]

@[simp] theorem RTy.isSafe_ofNorm : ∀ t : NormTy, (RTy.ofNorm t).isSafe = false
  | .unit => rfl
  | .mu _ => rfl
  | .sum t₁ _ => by simp [ofNorm, isSafe, isSafe_ofNorm t₁]
  | .prod t₁ _ => by simp [ofNorm, isSafe, isSafe_ofNorm t₁]

@[simp] theorem RTy.isSafe_toSafe (g : RTy) : g.toSafe.isSafe = true := by
  induction g with
  | normUnit | safeUnit | normMu _ | safeMu _ => rfl
  | sum g₁ g₂ ih₁ ih₂ => simp [toSafe, isSafe, ih₁, ih₂]
  | prod g₁ g₂ ih₁ ih₂ => simp [toSafe, isSafe, ih₁, ih₂]

@[simp] theorem RTy.isNormal_toSafe (g : RTy) : g.toSafe.isNormal = false := by
  induction g with
  | normUnit | safeUnit | normMu _ | safeMu _ => rfl
  | sum g₁ g₂ ih₁ _ => simp [toSafe, isNormal, ih₁]
  | prod g₁ g₂ ih₁ _ => simp [toSafe, isNormal, ih₁]

@[simp] theorem RTy.toSafe_toSafe (g : RTy) : g.toSafe.toSafe = g.toSafe := by
  induction g with
  | normUnit | safeUnit | normMu _ | safeMu _ => rfl
  | sum g₁ g₂ ih₁ ih₂ => simp [toSafe, ih₁, ih₂]
  | prod g₁ g₂ ih₁ ih₂ => simp [toSafe, ih₁, ih₂]

@[simp] theorem RTy.toNorm_toSafe (g : RTy) : g.toSafe.toNorm = g.toNorm := by
  induction g with
  | normUnit | safeUnit | normMu _ | safeMu _ => rfl
  | sum g₁ g₂ ih₁ ih₂ => simp [toSafe, toNorm, ih₁, ih₂]
  | prod g₁ g₂ ih₁ ih₂ => simp [toSafe, toNorm, ih₁, ih₂]

/-- No ramified ground type is simultaneously normal and safe. -/
theorem RTy.not_isNormal_and_isSafe (g : RTy) : ¬(g.isNormal = true ∧ g.isSafe = true) := by
  induction g with
  | normUnit | safeUnit | normMu _ | safeMu _ => simp [isNormal, isSafe]
  | sum g₁ g₂ ih₁ _ =>
    rintro ⟨hn, hs⟩
    simp only [isNormal, isSafe, Bool.and_eq_true] at hn hs
    exact ih₁ ⟨hn.1, hs.1⟩
  | prod g₁ g₂ ih₁ _ =>
    rintro ⟨hn, hs⟩
    simp only [isNormal, isSafe, Bool.and_eq_true] at hn hs
    exact ih₁ ⟨hn.1, hs.1⟩

/-- If `g` is normal, then `RTy.ofNorm g.toNorm = g`. -/
theorem RTy.ofNorm_toNorm_of_isNormal {g : RTy} (h : g.isNormal = true) :
    RTy.ofNorm g.toNorm = g := by
  induction g with
  | normUnit => rfl
  | safeUnit => simp [isNormal] at h
  | normMu _ => rfl
  | safeMu _ => simp [isNormal] at h
  | sum g₁ g₂ ih₁ ih₂ =>
    simp only [isNormal, Bool.and_eq_true] at h
    simp [toNorm, ofNorm, ih₁ h.1, ih₂ h.2]
  | prod g₁ g₂ ih₁ ih₂ =>
    simp only [isNormal, Bool.and_eq_true] at h
    simp [toNorm, ofNorm, ih₁ h.1, ih₂ h.2]

/-- If `g` is safe, then `g.toSafe = g`. -/
theorem RTy.toSafe_of_isSafe {g : RTy} (h : g.isSafe = true) : g.toSafe = g := by
  induction g with
  | normUnit => simp [isSafe] at h
  | safeUnit => rfl
  | normMu _ => simp [isSafe] at h
  | safeMu _ => rfl
  | sum g₁ g₂ ih₁ ih₂ =>
    simp only [isSafe, Bool.and_eq_true] at h
    simp [toSafe, ih₁ h.1, ih₂ h.2]
  | prod g₁ g₂ ih₁ ih₂ =>
    simp only [isSafe, Bool.and_eq_true] at h
    simp [toSafe, ih₁ h.1, ih₂ h.2]

/-- Apply a polynomial functor `P` to a normal ground type `γ`, yielding `P(γ)`. -/
@[expose] def PolyF.applyNorm : PolyF → NormTy → NormTy
  | .id, x => x
  | .const t, _ => t
  | .sum P₁ P₂, x => .sum (PolyF.applyNorm P₁ x) (PolyF.applyNorm P₂ x)
  | .prod P₁ P₂, x => .prod (PolyF.applyNorm P₁ x) (PolyF.applyNorm P₂ x)

/-- Apply a polynomial functor `P` to a ramified ground type `γ`, keeping constant slots normal. -/
@[expose] def PolyF.applyRTy : PolyF → RTy → RTy
  | .id, x => x
  | .const t, _ => RTy.ofNorm t
  | .sum P₁ P₂, x => .sum (PolyF.applyRTy P₁ x) (PolyF.applyRTy P₂ x)
  | .prod P₁ P₂, x => .prod (PolyF.applyRTy P₁ x) (PolyF.applyRTy P₂ x)

@[simp] theorem PolyF.toNorm_applyRTy : ∀ (P : PolyF) (g : RTy),
    (P.applyRTy g).toNorm = P.applyNorm g.toNorm
  | .id, _ => rfl
  | .const t, _ => by simp [applyRTy, applyNorm]
  | .sum P₁ P₂, g => by
    simp [applyRTy, applyNorm, RTy.toNorm, toNorm_applyRTy P₁ g, toNorm_applyRTy P₂ g]
  | .prod P₁ P₂, g => by
    simp [applyRTy, applyNorm, RTy.toNorm, toNorm_applyRTy P₁ g, toNorm_applyRTy P₂ g]

@[simp] theorem PolyF.ofNorm_applyNorm : ∀ (P : PolyF) (t : NormTy),
    RTy.ofNorm (P.applyNorm t) = P.applyRTy (RTy.ofNorm t)
  | .id, _ => rfl
  | .const _, _ => rfl
  | .sum P₁ P₂, t => by
    simp [applyNorm, applyRTy, RTy.ofNorm, ofNorm_applyNorm P₁ t, ofNorm_applyNorm P₂ t]
  | .prod P₁ P₂, t => by
    simp [applyNorm, applyRTy, RTy.ofNorm, ofNorm_applyNorm P₁ t, ofNorm_applyNorm P₂ t]

/-- The degree of a polynomial functor `P` as a polynomial in its argument `Id` (`ms.tex:657`). -/
@[expose] def PolyF.degree : PolyF → ℕ
  | .id => 1
  | .const _ => 0
  | .sum P₁ P₂ => max (PolyF.degree P₁) (PolyF.degree P₂)
  | .prod P₁ P₂ => PolyF.degree P₁ + PolyF.degree P₂

/-- If a polynomial functor has degree `0`, then `P(g)` is normal regardless of `g`. -/
theorem PolyF.isNormal_applyRTy_of_degree_zero : ∀ {P : PolyF},
    P.degree = 0 → ∀ g : RTy, (P.applyRTy g).isNormal = true
  | .id, hP, _ => by simp [degree] at hP
  | .const t, _, _ => by simp [applyRTy]
  | .sum P₁ P₂, hP, g => by
    simp only [degree, Nat.max_eq_zero_iff] at hP
    simp [applyRTy, RTy.isNormal, isNormal_applyRTy_of_degree_zero hP.1 g,
      isNormal_applyRTy_of_degree_zero hP.2 g]
  | .prod P₁ P₂, hP, g => by
    simp only [degree, Nat.add_eq_zero_iff] at hP
    simp [applyRTy, RTy.isNormal, isNormal_applyRTy_of_degree_zero hP.1 g,
      isNormal_applyRTy_of_degree_zero hP.2 g]

/-- Base-case inhabitedness test `P(∅) ≠ ∅` for a polynomial functor (`ms.tex:754-762`). -/
@[expose] def PolyF.inhabitedStep : PolyF → Bool
  | .id => false
  | .const _ => true
  | .sum P₁ P₂ => PolyF.inhabitedStep P₁ || PolyF.inhabitedStep P₂
  | .prod P₁ P₂ => PolyF.inhabitedStep P₁ && PolyF.inhabitedStep P₂

mutual
  /-- A normal ground type is inhabited iff every `μ P` inside it satisfies `P(∅) ≠ ∅`. -/
  @[expose] def NormTy.isInhabited : NormTy → Bool
    | .unit => true
    | .mu P => P.inhabitedStep && PolyF.constsInhabited P
    | .sum t₁ t₂ => NormTy.isInhabited t₁ && NormTy.isInhabited t₂
    | .prod t₁ t₂ => NormTy.isInhabited t₁ && NormTy.isInhabited t₂

  /-- Every constant type occurring inside a polynomial functor `P` is inhabited. -/
  @[expose] def PolyF.constsInhabited : PolyF → Bool
    | .id => true
    | .const t => NormTy.isInhabited t
    | .sum P₁ P₂ => PolyF.constsInhabited P₁ && PolyF.constsInhabited P₂
    | .prod P₁ P₂ => PolyF.constsInhabited P₁ && PolyF.constsInhabited P₂
end

/-- Inhabitedness of `P(t)` when `P`'s constants and `t` are inhabited. -/
theorem PolyF.isInhabited_applyNorm : ∀ {P : PolyF} {t : NormTy},
    P.constsInhabited = true → t.isInhabited = true → (P.applyNorm t).isInhabited = true
  | .id, _, _, ht => ht
  | .const _, _, hP, _ => hP
  | .sum P₁ P₂, t, hP, ht => by
    simp only [constsInhabited, Bool.and_eq_true] at hP
    simp [applyNorm, NormTy.isInhabited, isInhabited_applyNorm hP.1 ht,
      isInhabited_applyNorm hP.2 ht]
  | .prod P₁ P₂, t, hP, ht => by
    simp only [constsInhabited, Bool.and_eq_true] at hP
    simp [applyNorm, NormTy.isInhabited, isInhabited_applyNorm hP.1 ht,
      isInhabited_applyNorm hP.2 ht]

/-- Sequential normal ground type (Definition `d:sequential`(a), `ms.tex:809-816`). -/
@[expose] def NormTy.isSequential : NormTy → Bool
  | .unit => true
  | .mu P => decide (P.degree ≤ 1)
  | .sum t₁ t₂ => NormTy.isSequential t₁ && NormTy.isSequential t₂
  | .prod t₁ t₂ => NormTy.isSequential t₁ && NormTy.isSequential t₂

mutual
  /-- Hereditarily sequential normal ground type (Definition `d:sequential`(b), `ms.tex:817-820`):
  every polynomial functor occurring within `γ` has degree at most `1`. -/
  @[expose] def NormTy.isHSeq : NormTy → Bool
    | .unit => true
    | .mu P => decide (P.degree ≤ 1) && PolyF.constsHSeq P
    | .sum t₁ t₂ => NormTy.isHSeq t₁ && NormTy.isHSeq t₂
    | .prod t₁ t₂ => NormTy.isHSeq t₁ && NormTy.isHSeq t₂

  /-- Every constant type occurring within `P` is hereditarily sequential. -/
  @[expose] def PolyF.constsHSeq : PolyF → Bool
    | .id => true
    | .const t => NormTy.isHSeq t
    | .sum P₁ P₂ => PolyF.constsHSeq P₁ && PolyF.constsHSeq P₂
    | .prod P₁ P₂ => PolyF.constsHSeq P₁ && PolyF.constsHSeq P₂
end

/-- Branching normal ground type (Definition `d:sequential`(c), `ms.tex:821-822`). -/
@[expose] def NormTy.isBranching (t : NormTy) : Bool :=
  !t.isSequential

/-- Every hereditarily sequential type is sequential. -/
theorem NormTy.isSequential_of_isHSeq : ∀ {t : NormTy}, t.isHSeq = true → t.isSequential = true
  | .unit, _ => rfl
  | .mu _, h => by
    simp only [isHSeq, Bool.and_eq_true] at h
    exact h.1
  | .sum t₁ t₂, h => by
    simp only [isHSeq, Bool.and_eq_true] at h
    simp [isSequential, isSequential_of_isHSeq h.1, isSequential_of_isHSeq h.2]
  | .prod t₁ t₂, h => by
    simp only [isHSeq, Bool.and_eq_true] at h
    simp [isSequential, isSequential_of_isHSeq h.1, isSequential_of_isHSeq h.2]

/-- Sequentiality lifted to ramified ground types via `toNorm`. -/
@[expose] def RTy.isSequential (g : RTy) : Bool := g.toNorm.isSequential

/-- Hereditary sequentiality lifted to ramified ground types via `toNorm`. -/
@[expose] def RTy.isHSeq (g : RTy) : Bool := g.toNorm.isHSeq

/-- Branching lifted to ramified ground types via `toNorm`. -/
@[expose] def RTy.isBranching (g : RTy) : Bool := g.toNorm.isBranching

/-- Inhabitedness lifted to ramified ground types via `toNorm`. -/
@[expose] def RTy.isInhabited (g : RTy) : Bool := g.toNorm.isInhabited

/-- Structural non-constructor size of a type (`structSize` upper-bounds the number of non-`μ`
vertices reachable from a root of type `γ` without crossing a `c_{μP}` constructor). -/
@[expose] def NormTy.structSize : NormTy → ℕ
  | .unit => 1
  | .mu _ => 1
  | .sum t₁ t₂ => 1 + max (NormTy.structSize t₁) (NormTy.structSize t₂)
  | .prod t₁ t₂ => 1 + NormTy.structSize t₁ + NormTy.structSize t₂

mutual
  /-- Finite set of all ground types that can label vertices in a value term graph of type `γ`
  (`T_γ` in Lemma `l:rep:size:bnd`, `ms.tex:2420-2422`). -/
  def NormTy.subTypes : NormTy → Finset NormTy
    | .unit => {.unit}
    | .mu P => insert (.mu P) (PolyF.unfoldSubTypes P (.mu P))
    | .sum t₁ t₂ => insert (.sum t₁ t₂) (NormTy.subTypes t₁ ∪ NormTy.subTypes t₂)
    | .prod t₁ t₂ => insert (.prod t₁ t₂) (NormTy.subTypes t₁ ∪ NormTy.subTypes t₂)

  /-- Subtypes arising along the spine of `P(x)` down to `x` and constant types. -/
  def PolyF.unfoldSubTypes : PolyF → NormTy → Finset NormTy
    | .id, x => {x}
    | .const t, _ => NormTy.subTypes t
    | .sum P₁ P₂, x =>
      insert (.sum (P₁.applyNorm x) (P₂.applyNorm x))
        (PolyF.unfoldSubTypes P₁ x ∪ PolyF.unfoldSubTypes P₂ x)
    | .prod P₁ P₂, x =>
      insert (.prod (P₁.applyNorm x) (P₂.applyNorm x))
        (PolyF.unfoldSubTypes P₁ x ∪ PolyF.unfoldSubTypes P₂ x)
end

/-- Every type belongs to its own `subTypes`. -/
theorem NormTy.mem_subTypes_self (t : NormTy) : t ∈ t.subTypes := by
  cases t <;> simp [subTypes]

/-- `P.applyNorm x` belongs to `P.unfoldSubTypes x`. -/
theorem PolyF.applyNorm_mem_unfoldSubTypes (P : PolyF) (x : NormTy) :
    P.applyNorm x ∈ P.unfoldSubTypes x := by
  cases P with
  | id => simp [applyNorm, unfoldSubTypes]
  | const t => exact t.mem_subTypes_self
  | sum P₁ P₂ => simp [applyNorm, unfoldSubTypes]
  | prod P₁ P₂ => simp [applyNorm, unfoldSubTypes]

/-- Transitivity of `subTypes`: if `s ∈ t.subTypes`, then `s.subTypes ⊆ t.subTypes`. -/
theorem NormTy.subTypes_subset_of_mem {t s : NormTy} (hs : s ∈ t.subTypes) :
    s.subTypes ⊆ t.subTypes := by
  have hmain : ∀ t : NormTy, ∀ s ∈ t.subTypes, s.subTypes ⊆ t.subTypes := by
    intro t
    refine NormTy.rec
      (motive_1 := fun t => ∀ s ∈ t.subTypes, s.subTypes ⊆ t.subTypes)
      (motive_2 := fun P => ∀ x s, s ∈ P.unfoldSubTypes x →
        s.subTypes ⊆ x.subTypes ∪ P.unfoldSubTypes x)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    · intro s hs
      simp only [subTypes, Finset.mem_singleton] at hs
      subst hs
      exact Finset.Subset.rfl
    · intro P ihP s hs
      simp only [subTypes, Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact Finset.Subset.rfl
      · have hsub := ihP (.mu P) s hs
        intro u hu
        have hu' := hsub hu
        simp only [Finset.mem_union] at hu'
        rcases hu' with hu' | hu'
        · exact hu'
        · simp [subTypes, hu']
    · intro t₁ t₂ ih₁ ih₂ s hs
      simp only [subTypes, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h₁ | h₂
      · exact Finset.Subset.rfl
      · exact Finset.Subset.trans (ih₁ s h₁)
          (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
      · exact Finset.Subset.trans (ih₂ s h₂)
          (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))
    · intro t₁ t₂ ih₁ ih₂ s hs
      simp only [subTypes, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h₁ | h₂
      · exact Finset.Subset.rfl
      · exact Finset.Subset.trans (ih₁ s h₁)
          (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
      · exact Finset.Subset.trans (ih₂ s h₂)
          (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))
    · intro x s hs
      simp only [PolyF.unfoldSubTypes, Finset.mem_singleton] at hs
      subst hs
      exact Finset.subset_union_left
    · intro c ihc x s hs
      exact Finset.Subset.trans (ihc s hs) Finset.subset_union_right
    · intro P₁ P₂ ih₁ ih₂ x s hs
      simp only [PolyF.unfoldSubTypes, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h₁ | h₂
      · intro u hu
        simp only [subTypes, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with rfl | hu₁ | hu₂
        · simp [PolyF.unfoldSubTypes]
        · have := ih₁ x (P₁.applyNorm x) (P₁.applyNorm_mem_unfoldSubTypes x) hu₁
          simp only [Finset.mem_union] at this ⊢
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
        · have := ih₂ x (P₂.applyNorm x) (P₂.applyNorm_mem_unfoldSubTypes x) hu₂
          simp only [Finset.mem_union] at this ⊢
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
      · intro u hu
        have := ih₁ x s h₁ hu
        simp only [Finset.mem_union] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
      · intro u hu
        have := ih₂ x s h₂ hu
        simp only [Finset.mem_union] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
    · intro P₁ P₂ ih₁ ih₂ x s hs
      simp only [PolyF.unfoldSubTypes, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h₁ | h₂
      · intro u hu
        simp only [subTypes, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with rfl | hu₁ | hu₂
        · simp [PolyF.unfoldSubTypes]
        · have := ih₁ x (P₁.applyNorm x) (P₁.applyNorm_mem_unfoldSubTypes x) hu₁
          simp only [Finset.mem_union] at this ⊢
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
        · have := ih₂ x (P₂.applyNorm x) (P₂.applyNorm_mem_unfoldSubTypes x) hu₂
          simp only [Finset.mem_union] at this ⊢
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
      · intro u hu
        have := ih₁ x s h₁ hu
        simp only [Finset.mem_union] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
      · intro u hu
        have := ih₂ x s h₂ hu
        simp only [Finset.mem_union] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [PolyF.unfoldSubTypes, h])
  exact hmain t s hs

/-- If `γ₁ + γ₂ ∈ t.subTypes`, then `γ₁ ∈ t.subTypes`. -/
theorem NormTy.mem_subTypes_sum_left {t g₁ g₂ : NormTy} (h : NormTy.sum g₁ g₂ ∈ t.subTypes) :
    g₁ ∈ t.subTypes :=
  subTypes_subset_of_mem h (by simp [subTypes, mem_subTypes_self])

/-- If `γ₁ + γ₂ ∈ t.subTypes`, then `γ₂ ∈ t.subTypes`. -/
theorem NormTy.mem_subTypes_sum_right {t g₁ g₂ : NormTy} (h : NormTy.sum g₁ g₂ ∈ t.subTypes) :
    g₂ ∈ t.subTypes :=
  subTypes_subset_of_mem h (by simp [subTypes, mem_subTypes_self])

/-- If `γ₁ × γ₂ ∈ t.subTypes`, then `γ₁ ∈ t.subTypes`. -/
theorem NormTy.mem_subTypes_prod_left {t g₁ g₂ : NormTy} (h : NormTy.prod g₁ g₂ ∈ t.subTypes) :
    g₁ ∈ t.subTypes :=
  subTypes_subset_of_mem h (by simp [subTypes, mem_subTypes_self])

/-- If `γ₁ × γ₂ ∈ t.subTypes`, then `γ₂ ∈ t.subTypes`. -/
theorem NormTy.mem_subTypes_prod_right {t g₁ g₂ : NormTy} (h : NormTy.prod g₁ g₂ ∈ t.subTypes) :
    g₂ ∈ t.subTypes :=
  subTypes_subset_of_mem h (by simp [subTypes, mem_subTypes_self])

/-- If `μ P ∈ t.subTypes`, then `P(μ P) ∈ t.subTypes`. -/
theorem NormTy.mem_subTypes_mu_unfold {t : NormTy} {P : PolyF}
    (h : NormTy.mu P ∈ t.subTypes) : P.applyNorm (.mu P) ∈ t.subTypes :=
  subTypes_subset_of_mem h (by simp [subTypes, PolyF.applyNorm_mem_unfoldSubTypes])

/-! ### Standard types and prefix-free type encoding `⌜γ⌝` -/

/-- Boolean/bit type `unit + unit`. -/
@[expose] def tyBool : NormTy := .sum .unit .unit

/-- Polynomial functor `C_unit + Id` for unary natural numbers `nat`. -/
@[expose] def polyNat : PolyF := .sum (.const .unit) .id

/-- Unary natural number type `nat = μ (C_unit + Id)` (`ms.tex:776-778`). -/
@[expose] def tyNat : NormTy := .mu polyNat

/-- Polynomial functor `C_unit + Id × Id` for binary trees `tree`. -/
@[expose] def polyTree : PolyF := .sum (.const .unit) (.prod .id .id)

/-- Binary tree type `tree = μ (C_unit + Id × Id)` (`ms.tex:780-782`). -/
@[expose] def tyTree : NormTy := .mu polyTree

/-- Polynomial functor `C_unit + C_γ × Id` for lists `list_γ`. -/
@[expose] def polyList (g : NormTy) : PolyF := .sum (.const .unit) (.prod (.const g) .id)

/-- List type `list_γ = μ (C_unit + C_γ × Id)` (`ms.tex:784-786`). -/
@[expose] def tyList (g : NormTy) : NormTy := .mu (polyList g)

/-- Binary string type `string = list_bool` (`ms.tex:2201`, `ms.tex:2359`). -/
@[expose] def tyString : NormTy := tyList tyBool

/-- Underlying sum type for serialized VTG vertices (`ms.tex:2366-2372`):
`VERT_() | VERT_{ι₁}(string × nat) | VERT_{ι₂}(string × nat) | VERT_{(,)}(string × nat × nat)
 | VERT_μ(string × nat)`. -/
@[expose] def tyVertexBody : NormTy :=
  .sum .unit
    (.sum (.prod tyString tyNat)
      (.sum (.prod tyString tyNat)
        (.sum (.prod tyString (.prod tyNat tyNat))
          (.prod tyString tyNat))))

/-- Serialized vertex datatype `vertex = μ (C_{tyVertexBody})` (`ms.tex:2366-2372`). -/
@[expose] def tyVertex : NormTy := .mu (.const tyVertexBody)

/-- Hereditarily sequential type `vtg = list_vertex` for serialized VTGs (`ms.tex:2364`). -/
@[expose] def tyVtg : NormTy := tyList tyVertex

@[simp] theorem isInhabited_tyBool : tyBool.isInhabited = true := by
  simp [tyBool, NormTy.isInhabited]

@[simp] theorem isInhabited_tyNat : tyNat.isInhabited = true := by
  simp [tyNat, polyNat, NormTy.isInhabited, PolyF.inhabitedStep, PolyF.constsInhabited]

@[simp] theorem isInhabited_tyTree : tyTree.isInhabited = true := by
  simp [tyTree, polyTree, NormTy.isInhabited, PolyF.inhabitedStep, PolyF.constsInhabited]

@[simp] theorem isInhabited_tyString : tyString.isInhabited = true := by
  simp [tyString, tyList, polyList, tyBool, NormTy.isInhabited, PolyF.inhabitedStep,
    PolyF.constsInhabited]

@[simp] theorem isInhabited_tyVertex : tyVertex.isInhabited = true := by
  simp [tyVertex, tyVertexBody, NormTy.isInhabited, PolyF.inhabitedStep, PolyF.constsInhabited]

@[simp] theorem isInhabited_tyVtg : tyVtg.isInhabited = true := by
  simp [tyVtg, tyList, polyList, NormTy.isInhabited, PolyF.inhabitedStep, PolyF.constsInhabited]

@[simp] theorem isHSeq_tyBool : tyBool.isHSeq = true := by
  simp [tyBool, NormTy.isHSeq]

@[simp] theorem isHSeq_tyNat : tyNat.isHSeq = true := by
  simp [tyNat, polyNat, NormTy.isHSeq, PolyF.degree, PolyF.constsHSeq]

@[simp] theorem isBranching_tyTree : tyTree.isBranching = true := by
  simp [tyTree, polyTree, NormTy.isBranching, NormTy.isSequential, PolyF.degree]

@[simp] theorem isHSeq_tyString : tyString.isHSeq = true := by
  simp [tyString, tyList, polyList, NormTy.isHSeq, PolyF.degree, PolyF.constsHSeq]

@[simp] theorem isHSeq_tyVertex : tyVertex.isHSeq = true := by
  simp [tyVertex, tyVertexBody, NormTy.isHSeq, PolyF.degree, PolyF.constsHSeq]

@[simp] theorem isHSeq_tyVtg : tyVtg.isHSeq = true := by
  simp [tyVtg, tyList, polyList, NormTy.isHSeq, PolyF.degree, PolyF.constsHSeq]

mutual
  /-- Prefix-free binary string encoding `⌜γ⌝` of a normal ground type (`ms.tex:2359-2361`). -/
  @[expose] def NormTy.encodeBits : NormTy → List Bool
    | .unit => [false, false]
    | .mu P => [false, true] ++ PolyF.encodeBits P
    | .sum t₁ t₂ => [true, false] ++ NormTy.encodeBits t₁ ++ NormTy.encodeBits t₂
    | .prod t₁ t₂ => [true, true] ++ NormTy.encodeBits t₁ ++ NormTy.encodeBits t₂

  /-- Prefix-free binary string encoding of a polynomial functor. -/
  @[expose] def PolyF.encodeBits : PolyF → List Bool
    | .id => [false, false]
    | .const t => [false, true] ++ NormTy.encodeBits t
    | .sum P₁ P₂ => [true, false] ++ PolyF.encodeBits P₁ ++ PolyF.encodeBits P₂
    | .prod P₁ P₂ => [true, true] ++ PolyF.encodeBits P₁ ++ PolyF.encodeBits P₂
end

/-- Prefix-freeness of `NormTy.encodeBits` and `PolyF.encodeBits` (implies injectivity). -/
theorem NormTy.encodeBits_prefix_injective :
    (∀ (t₁ t₂ : NormTy) (r₁ r₂ : List Bool),
      t₁.encodeBits ++ r₁ = t₂.encodeBits ++ r₂ → t₁ = t₂ ∧ r₁ = r₂) ∧
    (∀ (P₁ P₂ : PolyF) (r₁ r₂ : List Bool),
      P₁.encodeBits ++ r₁ = P₂.encodeBits ++ r₂ → P₁ = P₂ ∧ r₁ = r₂) := by
  refine ⟨?_, ?_⟩
  · intro t₁
    refine NormTy.rec
      (motive_1 := fun t₁ => ∀ (t₂ : NormTy) (r₁ r₂ : List Bool),
        t₁.encodeBits ++ r₁ = t₂.encodeBits ++ r₂ → t₁ = t₂ ∧ r₁ = r₂)
      (motive_2 := fun P₁ => ∀ (P₂ : PolyF) (r₁ r₂ : List Bool),
        P₁.encodeBits ++ r₁ = P₂.encodeBits ++ r₂ → P₁ = P₂ ∧ r₁ = r₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t₁
    · intro t₂ r₁ r₂ h
      cases t₂ with
      | unit =>
        simp only [encodeBits, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        exact ⟨rfl, h⟩
      | _ => simp [encodeBits] at h
    · intro P₁ ihP t₂ r₁ r₂ h
      cases t₂ with
      | mu P₂ =>
        simp only [encodeBits, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        obtain ⟨rfl, hr⟩ := ihP P₂ r₁ r₂ h
        exact ⟨rfl, hr⟩
      | _ => simp [encodeBits] at h
    · intro a₁ b₁ iha ihb t₂ r₁ r₂ h
      cases t₂ with
      | sum a₂ b₂ =>
        simp only [encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := iha a₂ (b₁.encodeBits ++ r₁) (b₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihb b₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [encodeBits] at h
    · intro a₁ b₁ iha ihb t₂ r₁ r₂ h
      cases t₂ with
      | prod a₂ b₂ =>
        simp only [encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := iha a₂ (b₁.encodeBits ++ r₁) (b₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihb b₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [encodeBits] at h
    · intro P₂ r₁ r₂ h
      cases P₂ with
      | id =>
        simp only [PolyF.encodeBits, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at h
        exact ⟨rfl, h⟩
      | _ => simp [PolyF.encodeBits] at h
    · intro t₁ iht P₂ r₁ r₂ h
      cases P₂ with
      | const t₂ =>
        simp only [PolyF.encodeBits, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, hr⟩ := iht t₂ r₁ r₂ h
        exact ⟨rfl, hr⟩
      | _ => simp [PolyF.encodeBits] at h
    · intro P₁ Q₁ ihP ihQ P₂ r₁ r₂ h
      cases P₂ with
      | sum P₂ Q₂ =>
        simp only [PolyF.encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := ihP P₂ (Q₁.encodeBits ++ r₁) (Q₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihQ Q₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [PolyF.encodeBits] at h
    · intro P₁ Q₁ ihP ihQ P₂ r₁ r₂ h
      cases P₂ with
      | prod P₂ Q₂ =>
        simp only [PolyF.encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := ihP P₂ (Q₁.encodeBits ++ r₁) (Q₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihQ Q₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [PolyF.encodeBits] at h
  · intro P₁
    refine PolyF.rec
      (motive_1 := fun t₁ => ∀ (t₂ : NormTy) (r₁ r₂ : List Bool),
        t₁.encodeBits ++ r₁ = t₂.encodeBits ++ r₂ → t₁ = t₂ ∧ r₁ = r₂)
      (motive_2 := fun P₁ => ∀ (P₂ : PolyF) (r₁ r₂ : List Bool),
        P₁.encodeBits ++ r₁ = P₂.encodeBits ++ r₂ → P₁ = P₂ ∧ r₁ = r₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P₁
    · intro t₂ r₁ r₂ h
      cases t₂ with
      | unit =>
        simp only [encodeBits, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        exact ⟨rfl, h⟩
      | _ => simp [encodeBits] at h
    · intro P₁ ihP t₂ r₁ r₂ h
      cases t₂ with
      | mu P₂ =>
        simp only [encodeBits, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        obtain ⟨rfl, hr⟩ := ihP P₂ r₁ r₂ h
        exact ⟨rfl, hr⟩
      | _ => simp [encodeBits] at h
    · intro a₁ b₁ iha ihb t₂ r₁ r₂ h
      cases t₂ with
      | sum a₂ b₂ =>
        simp only [encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := iha a₂ (b₁.encodeBits ++ r₁) (b₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihb b₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [encodeBits] at h
    · intro a₁ b₁ iha ihb t₂ r₁ r₂ h
      cases t₂ with
      | prod a₂ b₂ =>
        simp only [encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := iha a₂ (b₁.encodeBits ++ r₁) (b₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihb b₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [encodeBits] at h
    · intro P₂ r₁ r₂ h
      cases P₂ with
      | id =>
        simp only [PolyF.encodeBits, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at h
        exact ⟨rfl, h⟩
      | _ => simp [PolyF.encodeBits] at h
    · intro t₁ iht P₂ r₁ r₂ h
      cases P₂ with
      | const t₂ =>
        simp only [PolyF.encodeBits, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, hr⟩ := iht t₂ r₁ r₂ h
        exact ⟨rfl, hr⟩
      | _ => simp [PolyF.encodeBits] at h
    · intro P₁ Q₁ ihP ihQ P₂ r₁ r₂ h
      cases P₂ with
      | sum P₂ Q₂ =>
        simp only [PolyF.encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := ihP P₂ (Q₁.encodeBits ++ r₁) (Q₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihQ Q₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [PolyF.encodeBits] at h
    · intro P₁ Q₁ ihP ihQ P₂ r₁ r₂ h
      cases P₂ with
      | prod P₂ Q₂ =>
        simp only [PolyF.encodeBits, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := ihP P₂ (Q₁.encodeBits ++ r₁) (Q₂.encodeBits ++ r₂) h
        obtain ⟨rfl, hr⟩ := ihQ Q₂ r₁ r₂ h'
        exact ⟨rfl, hr⟩
      | _ => simp [PolyF.encodeBits] at h

/-- `NormTy.encodeBits` is injective (`⌜γ₁⌝ = ⌜γ₂⌝ → γ₁ = γ₂`). -/
theorem NormTy.encodeBits_injective : Function.Injective NormTy.encodeBits := by
  intro t₁ t₂ h
  have h' : t₁.encodeBits ++ [] = t₂.encodeBits ++ [] := by simpa using h
  exact (encodeBits_prefix_injective.1 t₁ t₂ [] [] h').1

/-! ### Constructor Equations and Semantic API -/

/-- `RTy.ofNorm` on `.unit`. -/
@[simp] theorem RTy.ofNorm_unit : RTy.ofNorm .unit = .normUnit := rfl
/-- `RTy.ofNorm` on `.mu P`. -/
@[simp] theorem RTy.ofNorm_mu (P : PolyF) : RTy.ofNorm (.mu P) = .normMu P := rfl
/-- `RTy.ofNorm` on `.sum a b`. -/
@[simp] theorem RTy.ofNorm_sum (a b : NormTy) :
    RTy.ofNorm (.sum a b) = .sum (RTy.ofNorm a) (RTy.ofNorm b) := rfl
/-- `RTy.ofNorm` on `.prod a b`. -/
@[simp] theorem RTy.ofNorm_prod (a b : NormTy) :
    RTy.ofNorm (.prod a b) = .prod (RTy.ofNorm a) (RTy.ofNorm b) := rfl

/-- `RTy.toNorm` on `.normUnit`. -/
@[simp] theorem RTy.toNorm_normUnit : RTy.normUnit.toNorm = .unit := rfl
/-- `RTy.toNorm` on `.safeUnit`. -/
@[simp] theorem RTy.toNorm_safeUnit : RTy.safeUnit.toNorm = .unit := rfl
/-- `RTy.toNorm` on `.normMu P`. -/
@[simp] theorem RTy.toNorm_normMu (P : PolyF) : (RTy.normMu P).toNorm = .mu P := rfl
/-- `RTy.toNorm` on `.safeMu P`. -/
@[simp] theorem RTy.toNorm_safeMu (P : PolyF) : (RTy.safeMu P).toNorm = .mu P := rfl
/-- `RTy.toNorm` on `.sum a b`. -/
@[simp] theorem RTy.toNorm_sum (a b : RTy) : (RTy.sum a b).toNorm = .sum a.toNorm b.toNorm := rfl
/-- `RTy.toNorm` on `.prod a b`. -/
@[simp] theorem RTy.toNorm_prod (a b : RTy) : (RTy.prod a b).toNorm = .prod a.toNorm b.toNorm := rfl

/-- `RTy.toSafe` on `.normUnit`. -/
@[simp] theorem RTy.toSafe_normUnit : RTy.normUnit.toSafe = .safeUnit := rfl
/-- `RTy.toSafe` on `.safeUnit`. -/
@[simp] theorem RTy.toSafe_safeUnit : RTy.safeUnit.toSafe = .safeUnit := rfl
/-- `RTy.toSafe` on `.normMu P`. -/
@[simp] theorem RTy.toSafe_normMu (P : PolyF) : (RTy.normMu P).toSafe = .safeMu P := rfl
/-- `RTy.toSafe` on `.safeMu P`. -/
@[simp] theorem RTy.toSafe_safeMu (P : PolyF) : (RTy.safeMu P).toSafe = .safeMu P := rfl
/-- `RTy.toSafe` on `.sum a b`. -/
@[simp] theorem RTy.toSafe_sum (a b : RTy) : (RTy.sum a b).toSafe = .sum a.toSafe b.toSafe := rfl
/-- `RTy.toSafe` on `.prod a b`. -/
@[simp] theorem RTy.toSafe_prod (a b : RTy) :
    (RTy.prod a b).toSafe = .prod a.toSafe b.toSafe := rfl

/-- `RTy.toNormRTy` on `RTy.ofNorm t`. -/
@[simp] theorem RTy.toNormRTy_ofNorm (t : NormTy) : (RTy.ofNorm t).toNormRTy = RTy.ofNorm t := by
  simp [RTy.toNormRTy]
/-- `RTy.toNormRTy` on `g.toSafe`. -/
@[simp] theorem RTy.toNormRTy_toSafe (g : RTy) : g.toSafe.toNormRTy = g.toNormRTy := by
  simp [RTy.toNormRTy]
/-- `RTy.toNormRTy` on `.normUnit`. -/
@[simp] theorem RTy.toNormRTy_normUnit : RTy.normUnit.toNormRTy = .normUnit := rfl
/-- `RTy.toNormRTy` on `.safeUnit`. -/
@[simp] theorem RTy.toNormRTy_safeUnit : RTy.safeUnit.toNormRTy = .normUnit := rfl
/-- `RTy.toNormRTy` on `.normMu P`. -/
@[simp] theorem RTy.toNormRTy_normMu (P : PolyF) : (RTy.normMu P).toNormRTy = .normMu P := rfl
/-- `RTy.toNormRTy` on `.safeMu P`. -/
@[simp] theorem RTy.toNormRTy_safeMu (P : PolyF) : (RTy.safeMu P).toNormRTy = .normMu P := rfl
/-- `RTy.toNormRTy` on `.sum a b`. -/
@[simp] theorem RTy.toNormRTy_sum (a b : RTy) :
    (RTy.sum a b).toNormRTy = .sum a.toNormRTy b.toNormRTy := rfl
/-- `RTy.toNormRTy` on `.prod a b`. -/
@[simp] theorem RTy.toNormRTy_prod (a b : RTy) :
    (RTy.prod a b).toNormRTy = .prod a.toNormRTy b.toNormRTy := rfl
/-- Semantic characterization of `RTy.toNormRTy`. -/
theorem RTy.toNormRTy_eq_ofNorm (g : RTy) : g.toNormRTy = RTy.ofNorm g.toNorm := rfl

/-- `RTy.isNormal` on `.normUnit`. -/
@[simp] theorem RTy.isNormal_normUnit : RTy.normUnit.isNormal = true := rfl
/-- `RTy.isNormal` on `.safeUnit`. -/
@[simp] theorem RTy.isNormal_safeUnit : RTy.safeUnit.isNormal = false := rfl
/-- `RTy.isNormal` on `.normMu P`. -/
@[simp] theorem RTy.isNormal_normMu (P : PolyF) : (RTy.normMu P).isNormal = true := rfl
/-- `RTy.isNormal` on `.safeMu P`. -/
@[simp] theorem RTy.isNormal_safeMu (P : PolyF) : (RTy.safeMu P).isNormal = false := rfl
/-- `RTy.isNormal` on `.sum a b`. -/
@[simp] theorem RTy.isNormal_sum (a b : RTy) :
    (RTy.sum a b).isNormal = (a.isNormal && b.isNormal) := rfl
/-- `RTy.isNormal` on `.prod a b`. -/
@[simp] theorem RTy.isNormal_prod (a b : RTy) :
    (RTy.prod a b).isNormal = (a.isNormal && b.isNormal) := rfl

/-- `RTy.isSafe` on `.normUnit`. -/
@[simp] theorem RTy.isSafe_normUnit : RTy.normUnit.isSafe = false := rfl
/-- `RTy.isSafe` on `.safeUnit`. -/
@[simp] theorem RTy.isSafe_safeUnit : RTy.safeUnit.isSafe = true := rfl
/-- `RTy.isSafe` on `.normMu P`. -/
@[simp] theorem RTy.isSafe_normMu (P : PolyF) : (RTy.normMu P).isSafe = false := rfl
/-- `RTy.isSafe` on `.safeMu P`. -/
@[simp] theorem RTy.isSafe_safeMu (P : PolyF) : (RTy.safeMu P).isSafe = true := rfl
/-- `RTy.isSafe` on `.sum a b`. -/
@[simp] theorem RTy.isSafe_sum (a b : RTy) :
    (RTy.sum a b).isSafe = (a.isSafe && b.isSafe) := rfl
/-- `RTy.isSafe` on `.prod a b`. -/
@[simp] theorem RTy.isSafe_prod (a b : RTy) :
    (RTy.prod a b).isSafe = (a.isSafe && b.isSafe) := rfl

/-- `RTy.isInhabited` on `.normUnit`. -/
@[simp] theorem RTy.isInhabited_normUnit : RTy.normUnit.isInhabited = true := rfl
/-- `RTy.isInhabited` on `.safeUnit`. -/
@[simp] theorem RTy.isInhabited_safeUnit : RTy.safeUnit.isInhabited = true := rfl
/-- `RTy.isInhabited` on `.normMu P`. -/
@[simp] theorem RTy.isInhabited_normMu (P : PolyF) :
    (RTy.normMu P).isInhabited = (NormTy.mu P).isInhabited := rfl
/-- `RTy.isInhabited` on `.safeMu P`. -/
@[simp] theorem RTy.isInhabited_safeMu (P : PolyF) :
    (RTy.safeMu P).isInhabited = (NormTy.mu P).isInhabited := rfl
/-- `RTy.isInhabited` on `.sum a b`. -/
@[simp] theorem RTy.isInhabited_sum (a b : RTy) :
    (RTy.sum a b).isInhabited = (a.isInhabited && b.isInhabited) := rfl
/-- `RTy.isInhabited` on `.prod a b`. -/
@[simp] theorem RTy.isInhabited_prod (a b : RTy) :
    (RTy.prod a b).isInhabited = (a.isInhabited && b.isInhabited) := rfl
/-- `RTy.isInhabited` on `RTy.ofNorm t`. -/
@[simp] theorem RTy.isInhabited_ofNorm (t : NormTy) :
    (RTy.ofNorm t).isInhabited = t.isInhabited := by
  simp [RTy.isInhabited]
/-- `RTy.isInhabited` on `g.toSafe`. -/
@[simp] theorem RTy.isInhabited_toSafe (g : RTy) : g.toSafe.isInhabited = g.isInhabited := by
  simp [RTy.isInhabited]
/-- Semantic characterization of `RTy.isInhabited`. -/
theorem RTy.isInhabited_eq_toNorm (g : RTy) : g.isInhabited = g.toNorm.isInhabited := rfl

/-- `PolyF.applyNorm` on `.id`. -/
@[simp] theorem PolyF.applyNorm_id (t : NormTy) : PolyF.id.applyNorm t = t := rfl
/-- `PolyF.applyNorm` on `.const A`. -/
@[simp] theorem PolyF.applyNorm_const (A t : NormTy) : (PolyF.const A).applyNorm t = A := rfl
/-- `PolyF.applyNorm` on `.sum F₁ F₂`. -/
@[simp] theorem PolyF.applyNorm_sum (F₁ F₂ : PolyF) (t : NormTy) :
    (PolyF.sum F₁ F₂).applyNorm t = .sum (F₁.applyNorm t) (F₂.applyNorm t) := rfl
/-- `PolyF.applyNorm` on `.prod F₁ F₂`. -/
@[simp] theorem PolyF.applyNorm_prod (F₁ F₂ : PolyF) (t : NormTy) :
    (PolyF.prod F₁ F₂).applyNorm t = .prod (F₁.applyNorm t) (F₂.applyNorm t) := rfl

/-- `PolyF.applyRTy` on `.id`. -/
@[simp] theorem PolyF.applyRTy_id (g : RTy) : PolyF.id.applyRTy g = g := rfl
/-- `PolyF.applyRTy` on `.const A`. -/
@[simp] theorem PolyF.applyRTy_const (A : NormTy) (g : RTy) :
    (PolyF.const A).applyRTy g = RTy.ofNorm A := rfl
/-- `PolyF.applyRTy` on `.sum F₁ F₂`. -/
@[simp] theorem PolyF.applyRTy_sum (F₁ F₂ : PolyF) (g : RTy) :
    (PolyF.sum F₁ F₂).applyRTy g = .sum (F₁.applyRTy g) (F₂.applyRTy g) := rfl
/-- `PolyF.applyRTy` on `.prod F₁ F₂`. -/
@[simp] theorem PolyF.applyRTy_prod (F₁ F₂ : PolyF) (g : RTy) :
    (PolyF.prod F₁ F₂).applyRTy g = .prod (F₁.applyRTy g) (F₂.applyRTy g) := rfl

/-- `PolyF.degree` on `.id`. -/
@[simp] theorem PolyF.degree_id : PolyF.id.degree = 1 := rfl
/-- `PolyF.degree` on `.const A`. -/
@[simp] theorem PolyF.degree_const (A : NormTy) : (PolyF.const A).degree = 0 := rfl
/-- `PolyF.degree` on `.sum F₁ F₂`. -/
@[simp] theorem PolyF.degree_sum (F₁ F₂ : PolyF) :
    (PolyF.sum F₁ F₂).degree = max F₁.degree F₂.degree := rfl
/-- `PolyF.degree` on `.prod F₁ F₂`. -/
@[simp] theorem PolyF.degree_prod (F₁ F₂ : PolyF) :
    (PolyF.prod F₁ F₂).degree = F₁.degree + F₂.degree := rfl

/-- `PolyF.inhabitedStep` on `.id`. -/
@[simp] theorem PolyF.inhabitedStep_id : PolyF.id.inhabitedStep = false := rfl
/-- `PolyF.inhabitedStep` on `.const A`. -/
@[simp] theorem PolyF.inhabitedStep_const (A : NormTy) :
    (PolyF.const A).inhabitedStep = true := rfl
/-- `PolyF.inhabitedStep` on `.sum F₁ F₂`. -/
@[simp] theorem PolyF.inhabitedStep_sum (F₁ F₂ : PolyF) :
    (PolyF.sum F₁ F₂).inhabitedStep = (F₁.inhabitedStep || F₂.inhabitedStep) := rfl
/-- `PolyF.inhabitedStep` on `.prod F₁ F₂`. -/
@[simp] theorem PolyF.inhabitedStep_prod (F₁ F₂ : PolyF) :
    (PolyF.prod F₁ F₂).inhabitedStep = (F₁.inhabitedStep && F₂.inhabitedStep) := rfl

/-- `NormTy.structSize` on `.unit`. -/
@[simp] theorem NormTy.structSize_unit : NormTy.unit.structSize = 1 := rfl
/-- `NormTy.structSize` on `.mu P`. -/
@[simp] theorem NormTy.structSize_mu (P : PolyF) :
    (NormTy.mu P).structSize = 1 := rfl
/-- `NormTy.structSize` on `.sum a b`. -/
@[simp] theorem NormTy.structSize_sum (a b : NormTy) :
    (NormTy.sum a b).structSize = 1 + max a.structSize b.structSize := rfl
/-- `NormTy.structSize` on `.prod a b`. -/
@[simp] theorem NormTy.structSize_prod (a b : NormTy) :
    (NormTy.prod a b).structSize = 1 + a.structSize + b.structSize := rfl

/-- Semantic equation for `polyNat.applyNorm`. -/
theorem polyNat_applyNorm (t : NormTy) : polyNat.applyNorm t = .sum .unit t := rfl
/-- Semantic equation for `polyNat.applyRTy`. -/
theorem polyNat_applyRTy (g : RTy) : polyNat.applyRTy g = .sum .normUnit g := rfl
/-- Semantic equation for `tyNat`. -/
theorem tyNat_eq_mu : tyNat = .mu polyNat := rfl
/-- Semantic equation for `polyList.applyNorm`. -/
theorem polyList_applyNorm (g t : NormTy) :
    (polyList g).applyNorm t = .sum .unit (.prod g t) := rfl
/-- Semantic equation for `polyList.applyRTy`. -/
theorem polyList_applyRTy (g : NormTy) (r : RTy) :
    (polyList g).applyRTy r = .sum .normUnit (.prod (RTy.ofNorm g) r) := rfl
/-- Semantic equation for `tyList`. -/
theorem tyList_eq_mu (g : NormTy) : tyList g = .mu (polyList g) := rfl
/-- Semantic equation for `tyVtg`. -/
theorem tyVtg_eq_tyList : tyVtg = tyList tyVertex := rfl

end Papers.arxiv_2205_10348
