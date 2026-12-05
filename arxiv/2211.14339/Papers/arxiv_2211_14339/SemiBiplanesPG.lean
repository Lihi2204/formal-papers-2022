module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.ProjectiveSpace
public import Papers.arxiv_2211_14339.SemiBiplanes

import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.Domination.EdgeDomination

/-!
# Hughes–Leonard–Wilson Involution Quotients of `PG(2, F)`

Formalizes the general Hughes–Leonard–Wilson involution quotient construction on `PG(2, F)` and
divisible semi-biplane criteria needed for Section 6.3.2 of
*Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 1061–1075), together with
shared projective coordinate helpers used across Cases 1–3 (elations, homologies, and Baer
involutions).

## Main declarations

- **Orthogonal point–line equivalence**: `Papers.arxiv_2211_14339.lineOfPoint`,
  `Papers.arxiv_2211_14339.mem_lineOfPoint_iff`,
  `Papers.arxiv_2211_14339.mem_lineOfPoint_comm`.
- **Involution quotients of `PG(2, F)`**: `Papers.arxiv_2211_14339.ProjPlaneInvolution`,
  `Papers.arxiv_2211_14339.InvolutionOrbitPoint`,
  `Papers.arxiv_2211_14339.InvolutionOrbitLine`,
  `Papers.arxiv_2211_14339.projPlaneInvolutionOfSemilinear`,
  `Papers.arxiv_2211_14339.natCard_quotient_freeInvolution`.
- **Invariance and semi-biplane criteria**: `Papers.arxiv_2211_14339.iso_edgeDominationNumber_eq`,
  `Papers.arxiv_2211_14339.iso_isSemiBiplane_iff`,
  `Papers.arxiv_2211_14339.iso_isDivisibleSemiBiplane_iff`,
  `Papers.arxiv_2211_14339.isDivisibleSemiBiplane_of_selfDual_proj`.

## Source correspondence

Corresponds to `main.tex`, Section 6.3.2 (lines 1061–1075).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Projective-Plane Line Equivalence and General Involution Quotients -/

section InvolutionQuotient

/-- Equivalence between points and lines of `PG(2, F)` induced by `projPolarity F 2`. -/
noncomputable def lineOfPoint (F : Type*) [Field F] : ProjPoint F 2 ≃ ProjLine F :=
  (projPolarity F 2 (by decide)).pointEquiv.trans Dual.ofDual

/-- Incidence with `lineOfPoint F (Projectivization.mk F b hb)` is dot-product orthogonality. -/
@[simp]
lemma mem_lineOfPoint_iff {F : Type*} [Field F] {a b : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Projectivization.mk F a ha ∈ lineOfPoint F (Projectivization.mk F b hb) ↔
      ∑ i : Fin 3, a i * b i = 0 :=
  polarityAdj_projPolarity_iff (by decide : 1 ≤ 2) ha hb

/-- Point-line incidence via `lineOfPoint F` is symmetric in the two projective points. -/
lemma mem_lineOfPoint_comm {F : Type*} [Field F] {p q : ProjPoint F 2} :
    p ∈ lineOfPoint F q ↔ q ∈ lineOfPoint F p :=
  (isPolarity_projPolarity F 2 (by decide)).polarityAdj_comm

/-- An incidence-preserving involution of `PG(2, F)`. -/
@[ext]
structure ProjPlaneInvolution (F : Type*) [Field F] where
  /-- Point permutation on `ProjPoint F 2`. -/
  pointMap : Equiv.Perm (ProjPoint F 2)
  /-- Line permutation on `ProjLine F`. -/
  lineMap : Equiv.Perm (ProjLine F)
  /-- `pointMap` is an involution. -/
  pointMap_invol : ∀ p : ProjPoint F 2, pointMap (pointMap p) = p
  /-- `lineMap` is an involution. -/
  lineMap_invol : ∀ l : ProjLine F, lineMap (lineMap l) = l
  /-- `pointMap` and `lineMap` preserve and reflect point-line incidence. -/
  mem_iff : ∀ {p : ProjPoint F 2} {l : ProjLine F}, pointMap p ∈ lineMap l ↔ p ∈ l

/-- Orbit setoid identifying `x` and `f x` on non-fixed elements `{x : α // f x ≠ x}` for an
involution `f`. -/
def involSubtypeSetoid {α : Type*} (f : α → α) (hf : ∀ x, f (f x) = x) :
    Setoid {x : α // f x ≠ x} where
  r x y := y.1 = x.1 ∨ y.1 = f x.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {x y} h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, hf]))
      trans := fun {x y z} hxy hyz ↦ by
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (hyz.trans hxy)
        · exact Or.inr (by rw [hyz, hxy])
        · exact Or.inr (hyz.trans hxy)
        · exact Or.inl (by rw [hyz, hxy, hf]) }

/-- Setoid identifying non-fixed points `p` and `φ.pointMap p` of a `ProjPlaneInvolution`. -/
def involutionPointSetoid {F : Type*} [Field F] (φ : ProjPlaneInvolution F) :
    Setoid {p : ProjPoint F 2 // φ.pointMap p ≠ p} :=
  involSubtypeSetoid φ.pointMap φ.pointMap_invol

/-- Setoid identifying non-fixed lines `l` and `φ.lineMap l` of a `ProjPlaneInvolution`. -/
def involutionLineSetoid {F : Type*} [Field F] (φ : ProjPlaneInvolution F) :
    Setoid {l : ProjLine F // φ.lineMap l ≠ l} :=
  involSubtypeSetoid φ.lineMap φ.lineMap_invol

/-- Point carrier of the Hughes–Leonard–Wilson involution quotient of `PG(2, F)` for `φ`. -/
@[ext]
structure InvolutionOrbitPoint {F : Type*} [Field F] (φ : ProjPlaneInvolution F) where
  /-- Underlying `φ`-orbit of a non-fixed projective point. -/
  toQuot : Quotient (involutionPointSetoid φ)

/-- Block carrier of the Hughes–Leonard–Wilson involution quotient of `PG(2, F)` for `φ`. -/
@[ext]
structure InvolutionOrbitLine {F : Type*} [Field F] (φ : ProjPlaneInvolution F) where
  /-- Underlying `φ`-orbit of a non-fixed projective line. -/
  toQuot : Quotient (involutionLineSetoid φ)

/-- Finiteness of `InvolutionOrbitPoint φ` over a finite field. -/
instance instFiniteInvolutionOrbitPoint {F : Type*} [Field F] [Finite F]
    (φ : ProjPlaneInvolution F) : Finite (InvolutionOrbitPoint φ) :=
  Finite.of_surjective (fun p ↦ ⟨⟦p⟧⟩) fun ⟨q⟩ ↦
    Quotient.ind (motive := fun q ↦ ∃ p, (⟨⟦p⟧⟩ : InvolutionOrbitPoint φ) = ⟨q⟩)
      (fun p ↦ ⟨p, rfl⟩) q

/-- Finiteness of `InvolutionOrbitLine φ` over a finite field. -/
instance instFiniteInvolutionOrbitLine {F : Type*} [Field F] [Finite F]
    (φ : ProjPlaneInvolution F) : Finite (InvolutionOrbitLine φ) :=
  Finite.of_surjective (fun l ↦ ⟨⟦l⟧⟩) fun ⟨q⟩ ↦
    Quotient.ind (motive := fun q ↦ ∃ l, (⟨⟦l⟧⟩ : InvolutionOrbitLine φ) = ⟨q⟩)
      (fun l ↦ ⟨l, rfl⟩) q

/-- Classical `Fintype` instance on `InvolutionOrbitPoint φ`. -/
noncomputable instance instFintypeInvolutionOrbitPoint {F : Type*} [Field F] [Finite F]
    (φ : ProjPlaneInvolution F) : Fintype (InvolutionOrbitPoint φ) := Fintype.ofFinite _

/-- Classical `Fintype` instance on `InvolutionOrbitLine φ`. -/
noncomputable instance instFintypeInvolutionOrbitLine {F : Type*} [Field F] [Finite F]
    (φ : ProjPlaneInvolution F) : Fintype (InvolutionOrbitLine φ) := Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `InvolutionOrbitPoint φ`. -/
noncomputable instance instDecidableEqInvolutionOrbitPoint {F : Type*} [Field F]
    (φ : ProjPlaneInvolution F) : DecidableEq (InvolutionOrbitPoint φ) := Classical.decEq _

/-- Classical `DecidableEq` instance on `InvolutionOrbitLine φ`. -/
noncomputable instance instDecidableEqInvolutionOrbitLine {F : Type*} [Field F]
    (φ : ProjPlaneInvolution F) : DecidableEq (InvolutionOrbitLine φ) := Classical.decEq _

/-- Point-block incidence in the Hughes–Leonard–Wilson quotient: `{p, φ p} ∈ {l, φ l}` iff
`p ∈ l ∨ φ p ∈ l`. -/
instance instMembershipInvolutionOrbit {F : Type*} [Field F] (φ : ProjPlaneInvolution F) :
    Membership (InvolutionOrbitPoint φ) (InvolutionOrbitLine φ) where
  mem l p := Quotient.liftOn₂ p.toQuot l.toQuot
    (fun p₀ l₀ ↦ p₀.1 ∈ l₀.1 ∨ φ.pointMap p₀.1 ∈ l₀.1)
    (fun p₁ l₁ p₂ l₂ hp hl ↦ propext (by
      have hpt : (p₁.1 ∈ l₁.1 ∨ φ.pointMap p₁.1 ∈ l₁.1) ↔
          (p₂.1 ∈ l₁.1 ∨ φ.pointMap p₂.1 ∈ l₁.1) := by
        rcases hp with hp | hp
        · rw [hp]
        · rw [hp, φ.pointMap_invol, or_comm]
      refine hpt.trans ?_
      rcases hl with hl | hl
      · rw [hl]
      · rw [hl]
        have h1 : p₂.1 ∈ φ.lineMap l₁.1 ↔ φ.pointMap p₂.1 ∈ l₁.1 := by
          simpa only [φ.pointMap_invol] using (φ.mem_iff (p := φ.pointMap p₂.1) (l := l₁.1))
        rw [h1, φ.mem_iff, or_comm]))

/-- Classical decidability of incidence in the involution quotient. -/
noncomputable instance instDecidableMemInvolutionOrbit {F : Type*} [Field F]
    (φ : ProjPlaneInvolution F) (p : InvolutionOrbitPoint φ) (l : InvolutionOrbitLine φ) :
    Decidable (p ∈ l) := Classical.propDecidable _

/-- Explicit incidence criterion on quotient representatives in `InvolutionOrbitPoint`/`Line`. -/
@[simp]
lemma mem_involutionOrbitLine_mk_iff {F : Type*} [Field F] (φ : ProjPlaneInvolution F)
    (p : {p : ProjPoint F 2 // φ.pointMap p ≠ p})
    (l : {l : ProjLine F // φ.lineMap l ≠ l}) :
    (⟨⟦p⟧⟩ : InvolutionOrbitPoint φ) ∈ (⟨⟦l⟧⟩ : InvolutionOrbitLine φ) ↔
      p.1 ∈ l.1 ∨ φ.pointMap p.1 ∈ l.1 := Iff.rfl

/-- Construct a `ProjPlaneInvolution F` from involutive `σ`-semilinear maps `T` (on points) and
`Tdual` (on dual line coordinates) satisfying `∑ i, T v i * Tdual b i = σ (∑ i, v i * b i)`. -/
noncomputable def projPlaneInvolutionOfSemilinear {F : Type*} [Field F]
    (σ : F →+* F) (T Tdual : (Fin 3 → F) →ₛₗ[σ] (Fin 3 → F))
    (hT : ∀ v, T (T v) = v) (hTdual : ∀ b, Tdual (Tdual b) = b)
    (hdot : ∀ v b, (∑ i : Fin 3, T v i * Tdual b i) = σ (∑ i : Fin 3, v i * b i)) :
    ProjPlaneInvolution F :=
  let hT_inj : Function.Injective T := Function.Involutive.injective hT
  let hTdual_inj : Function.Injective Tdual := Function.Involutive.injective hTdual
  let pFun : ProjPoint F 2 → ProjPoint F 2 := Projectivization.map T hT_inj
  let qFun : ProjPoint F 2 → ProjPoint F 2 := Projectivization.map Tdual hTdual_inj
  have hp_invol : ∀ p : ProjPoint F 2, pFun (pFun p) = p := fun p ↦ by
    induction p using Projectivization.ind with | h v hv =>
    simp only [pFun, Projectivization.map_mk]; congr 1; exact hT v
  have hq_invol : ∀ q : ProjPoint F 2, qFun (qFun q) = q := fun q ↦ by
    induction q using Projectivization.ind with | h b hb =>
    simp only [qFun, Projectivization.map_mk]; congr 1; exact hTdual b
  { pointMap := ⟨pFun, pFun, hp_invol, hp_invol⟩
    lineMap :=
      { toFun := fun l ↦ lineOfPoint F (qFun ((lineOfPoint F).symm l))
        invFun := fun l ↦ lineOfPoint F (qFun ((lineOfPoint F).symm l))
        left_inv := fun l ↦ by
          dsimp only
          rw [(lineOfPoint F).symm_apply_apply, hq_invol, (lineOfPoint F).apply_symm_apply]
        right_inv := fun l ↦ by
          dsimp only
          rw [(lineOfPoint F).symm_apply_apply, hq_invol, (lineOfPoint F).apply_symm_apply] }
    pointMap_invol := hp_invol
    lineMap_invol := fun l ↦ by
      change lineOfPoint F (qFun ((lineOfPoint F).symm
        (lineOfPoint F (qFun ((lineOfPoint F).symm l))))) = l
      rw [(lineOfPoint F).symm_apply_apply, hq_invol, (lineOfPoint F).apply_symm_apply]
    mem_iff := fun {p l} ↦ by
      obtain ⟨q, rfl⟩ := (lineOfPoint F).surjective l
      induction p using Projectivization.ind with | h v hv =>
      induction q using Projectivization.ind with | h b hb =>
      have hTv : T v ≠ 0 := map_zero T ▸ hT_inj.ne hv
      have hTb : Tdual b ≠ 0 := map_zero Tdual ▸ hTdual_inj.ne hb
      have hl : lineOfPoint F (qFun ((lineOfPoint F).symm
          (lineOfPoint F (Projectivization.mk F b hb)))) =
          lineOfPoint F (Projectivization.mk F (Tdual b) hTb) := by
        rw [(lineOfPoint F).symm_apply_apply]; rfl
      have hp : pFun (Projectivization.mk F v hv) = Projectivization.mk F (T v) hTv := rfl
      change pFun (Projectivization.mk F v hv) ∈
          lineOfPoint F (qFun ((lineOfPoint F).symm (lineOfPoint F (Projectivization.mk F b hb))))
        ↔ Projectivization.mk F v hv ∈ lineOfPoint F (Projectivization.mk F b hb)
      rw [hp, hl, mem_lineOfPoint_iff hTv hTb, mem_lineOfPoint_iff hv hb, hdot]
      exact map_eq_zero σ }

/-- Point action of `projPlaneInvolutionOfSemilinear` on `Projectivization.mk`. -/
@[simp]
lemma projPlaneInvolutionOfSemilinear_pointMap_mk {F : Type*} [Field F]
    (σ : F →+* F) (T Tdual : (Fin 3 → F) →ₛₗ[σ] (Fin 3 → F))
    (hT : ∀ v, T (T v) = v) (hTdual : ∀ b, Tdual (Tdual b) = b)
    (hdot : ∀ v b, (∑ i : Fin 3, T v i * Tdual b i) = σ (∑ i : Fin 3, v i * b i))
    {v : Fin 3 → F} (hv : v ≠ 0) :
    (projPlaneInvolutionOfSemilinear σ T Tdual hT hTdual hdot).pointMap
        (Projectivization.mk F v hv) =
      Projectivization.mk F (T v) (map_zero T ▸ (Function.Involutive.injective hT).ne hv) := rfl

/-- Line action of `projPlaneInvolutionOfSemilinear` on `lineOfPoint F (Projectivization.mk ...)`.
-/
@[simp]
lemma projPlaneInvolutionOfSemilinear_lineMap_lineOfPoint {F : Type*} [Field F]
    (σ : F →+* F) (T Tdual : (Fin 3 → F) →ₛₗ[σ] (Fin 3 → F))
    (hT : ∀ v, T (T v) = v) (hTdual : ∀ b, Tdual (Tdual b) = b)
    (hdot : ∀ v b, (∑ i : Fin 3, T v i * Tdual b i) = σ (∑ i : Fin 3, v i * b i))
    {b : Fin 3 → F} (hb : b ≠ 0) :
    (projPlaneInvolutionOfSemilinear σ T Tdual hT hTdual hdot).lineMap
        (lineOfPoint F (Projectivization.mk F b hb)) =
      lineOfPoint F (Projectivization.mk F (Tdual b)
        (map_zero Tdual ▸ (Function.Involutive.injective hTdual).ne hb)) := by
  change lineOfPoint F (Projectivization.map Tdual (Function.Involutive.injective hTdual)
    ((lineOfPoint F).symm (lineOfPoint F (Projectivization.mk F b hb)))) = _
  rw [(lineOfPoint F).symm_apply_apply, Projectivization.map_mk]

/-- Generic `2`-to-`1` orbit cardinality identity: `2 * Nat.card (Quotient s) = Nat.card β`. -/
theorem natCard_quotient_freeInvolution {β : Type*} (s : Setoid β) (f : β → β)
    (hf_ne : ∀ x, f x ≠ x) (hs : ∀ x y, s.r x y ↔ y = x ∨ y = f x) :
    2 * Nat.card (Quotient s) = Nat.card β := by
  classical
  let e : Quotient s × Bool ≃ β :=
    { toFun := fun (q, b) ↦ if b then f q.out else q.out
      invFun := fun x ↦ (⟦x⟧, decide (x ≠ (⟦x⟧ : Quotient s).out))
      left_inv := fun (q, b) ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Quotient.out_eq, ne_eq, not_true_eq_false,
            decide_false]
        · have hmk : (⟦f q.out⟧ : Quotient s) = q :=
            (Quotient.sound ((hs q.out (f q.out)).mpr (Or.inr rfl))).symm.trans q.out_eq
          dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hmk]
          exact Prod.ext rfl (decide_eq_true (hf_ne q.out))
      right_inv := fun x ↦ by
        dsimp only
        by_cases hx : x = (⟦x⟧ : Quotient s).out
        · have hdec : decide (x ≠ (⟦x⟧ : Quotient s).out) = false :=
            decide_eq_false (not_ne_iff.mpr hx)
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hx.symm
        · have hdec : decide (x ≠ (⟦x⟧ : Quotient s).out) = true := decide_eq_true hx
          rw [hdec]; simp only [↓reduceIte]
          rcases (hs _ _).mp (Quotient.mk_out x) with h | h
          · exact absurd h hx
          · exact h.symm }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    mul_comm]

/-- Incidence isomorphisms preserve `edgeDominationNumber`. -/
theorem iso_edgeDominationNumber_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [Finite P₁] [Finite L₁] [Finite P₂] [Finite L₂] (e : Iso P₁ L₁ P₂ L₂) :
    edgeDominationNumber P₁ L₁ = edgeDominationNumber P₂ L₂ :=
  e.leviGraphIso.edgeDominationNumber_eq

/-- Being a semi-biplane of order `(v, k)` is invariant under `Configuration.Iso`. -/
theorem iso_isSemiBiplane_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {v k : ℕ} (e : Iso P₁ L₁ P₂ L₂) :
    IsSemiBiplane P₁ L₁ v k ↔ IsSemiBiplane P₂ L₂ v k := by
  rw [isSemiBiplane_iff, isSemiBiplane_iff, e.isSymmetricIncidenceType_iff]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ e.leviGraphIso.connected_iff))
  · constructor <;> intro h p₁ p₂ hne
    · rw [← e.symm.pairLineCount_eq p₁ p₂]; exact h (e.pointEquiv.symm.injective.ne hne)
    · rw [← e.pairLineCount_eq p₁ p₂]; exact h (e.pointEquiv.injective.ne hne)
  · constructor <;> intro h l₁ l₂ hne
    · rw [← e.symm.blockInterCount_eq l₁ l₂]; exact h (e.lineEquiv.symm.injective.ne hne)
    · rw [← e.blockInterCount_eq l₁ l₂]; exact h (e.lineEquiv.injective.ne hne)

/-- Being a divisible semi-biplane of order `(v, k)` is invariant under `Configuration.Iso`. -/
theorem iso_isDivisibleSemiBiplane_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {v k : ℕ} (e : Iso P₁ L₁ P₂ L₂) :
    IsDivisibleSemiBiplane P₁ L₁ v k ↔ IsDivisibleSemiBiplane P₂ L₂ v k := by
  rw [isDivisibleSemiBiplane_iff, isDivisibleSemiBiplane_iff, iso_isSemiBiplane_iff e]
  refine and_congr Iff.rfl ?_
  have hnc : ∀ p q : P₁,
      nonCollinearRel P₂ L₂ (e.pointEquiv p) (e.pointEquiv q) ↔ nonCollinearRel P₁ L₁ p q :=
    fun p q ↦ by
      rw [nonCollinearRel_iff, nonCollinearRel_iff, collinearityGraph_adj_iff,
        collinearityGraph_adj_iff, e.pointEquiv.injective.ne_iff]
      refine not_congr (and_congr Iff.rfl ⟨?_, ?_⟩)
      · rintro ⟨l₂, hp, hq⟩
        exact ⟨e.lineEquiv.symm l₂, e.pointEquiv_mem_iff.mp hp, e.pointEquiv_mem_iff.mp hq⟩
      · rintro ⟨l₁, hp, hq⟩
        exact ⟨e.lineEquiv l₁, e.mem_iff.mpr hp, e.mem_iff.mpr hq⟩
  constructor <;> intro heqv
  · refine Equivalence.mk (fun p ↦ by
        obtain ⟨p₀, rfl⟩ := e.pointEquiv.surjective p; exact (hnc p₀ p₀).mpr (heqv.refl _))
      (fun {p q} h ↦ by
        obtain ⟨p₀, rfl⟩ := e.pointEquiv.surjective p; obtain ⟨q₀, rfl⟩ := e.pointEquiv.surjective q
        exact (hnc q₀ p₀).mpr (heqv.symm ((hnc p₀ q₀).mp h)))
      (fun {p q r} hpq hqr ↦ by
        obtain ⟨p₀, rfl⟩ := e.pointEquiv.surjective p; obtain ⟨q₀, rfl⟩ := e.pointEquiv.surjective q
        obtain ⟨r₀, rfl⟩ := e.pointEquiv.surjective r
        exact (hnc p₀ r₀).mpr (heqv.trans ((hnc p₀ q₀).mp hpq) ((hnc q₀ r₀).mp hqr)))
  · refine Equivalence.mk (fun p ↦ (hnc p p).mp (heqv.refl _))
      (fun {p q} h ↦ (hnc q p).mp (heqv.symm ((hnc p q).mpr h)))
      (fun {p q r} hpq hqr ↦ (hnc p r).mp (heqv.trans ((hnc p q).mpr hpq) ((hnc q r).mpr hqr)))

/-- Build `IsDivisibleSemiBiplane P L v k` for a self-dual configuration (`d : P ≃ L` with
`p ∈ d q ↔ q ∈ d p`) whose pair-line counts satisfy `pairLineCount L p₁ p₂ = 0` iff
`proj p₁ = proj p₂` (and `2` otherwise). -/
lemma isDivisibleSemiBiplane_of_selfDual_proj {P L α : Type*} [Membership P L]
    (d : P ≃ L) (hd : ∀ p q : P, p ∈ d q ↔ q ∈ d p) (proj : P → α) {v k : ℕ} (hk : 0 < k)
    (hcard : Nat.card P = v) (hfin_p : ∀ p : P, Finite {l : L // p ∈ l})
    (hdeg_p : ∀ p : P, lineCount L p = k)
    (hfin_pair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → Finite {l : L // p₁ ∈ l ∧ p₂ ∈ l})
    (hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ →
      pairLineCount L p₁ p₂ = @ite _ (proj p₁ = proj p₂) (Classical.propDecidable _) 0 2)
    (hex : ∃ p₁ p₂ : P, proj p₁ ≠ proj p₂) :
    IsDivisibleSemiBiplane P L v k := by
  classical
  have hpt_equiv : ∀ q : P, {p : P // p ∈ d q} ≃ {l : L // q ∈ l} := fun q ↦
    ⟨fun p ↦ ⟨d p.1, (hd q p.1).mpr p.2⟩,
      fun l ↦ ⟨d.symm l.1, (hd (d.symm l.1) q).mpr (by rw [d.apply_symm_apply]; exact l.2)⟩,
      fun p ↦ Subtype.ext (d.symm_apply_apply p.1), fun l ↦ Subtype.ext (d.apply_symm_apply l.1)⟩
  have hinter_equiv : ∀ q₁ q₂ : P,
      {p : P // p ∈ d q₁ ∧ p ∈ d q₂} ≃ {l : L // q₁ ∈ l ∧ q₂ ∈ l} := fun q₁ q₂ ↦
    ⟨fun p ↦ ⟨d p.1, (hd q₁ p.1).mpr p.2.1, (hd q₂ p.1).mpr p.2.2⟩,
      fun l ↦ ⟨d.symm l.1, (hd (d.symm l.1) q₁).mpr (by rw [d.apply_symm_apply]; exact l.2.1),
        (hd (d.symm l.1) q₂).mpr (by rw [d.apply_symm_apply]; exact l.2.2)⟩,
      fun p ↦ Subtype.ext (d.symm_apply_apply p.1), fun l ↦ Subtype.ext (d.apply_symm_apply l.1)⟩
  have hpair02 : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ →
      pairLineCount L p₁ p₂ = 0 ∨ pairLineCount L p₁ p₂ = 2 := fun hne ↦ by
    rw [hpair hne]; split_ifs <;> simp
  have hpair_le : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ 2 := fun hne ↦ by
    rcases hpair02 hne with h | h <;> omega
  have hinter_eq : ∀ q₁ q₂ : P, blockInterCount P (d q₁) (d q₂) = pairLineCount L q₁ q₂ :=
    fun q₁ q₂ ↦ by
      rw [blockInterCount_def, pairLineCount_def]; exact Nat.card_congr (hinter_equiv q₁ q₂)
  obtain ⟨q₀, q₁, h01⟩ := hex
  have hq01 : q₀ ≠ q₁ := fun h ↦ h01 (congrArg proj h)
  have hq2 : pairLineCount L q₀ q₁ = 2 := by
    rw [hpair hq01, ite_eq_right_iff.mpr fun h ↦ absurd h h01]
  have hcol : ∀ p₁ p₂ : P, (collinearityGraph P L).Adj p₁ p₂ ↔ proj p₁ ≠ proj p₂ := by
    intro p₁ p₂; constructor
    · rintro ⟨hne, l, h1, h2⟩ hp
      have hfin := hfin_pair hne
      have hpos : 0 < pairLineCount L p₁ p₂ := by
        rw [pairLineCount_def]; exact @Nat.card_pos _ ⟨⟨l, h1, h2⟩⟩ hfin
      rw [hpair hne, ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hpos; simp at hpos
    · intro hp
      have hne : p₁ ≠ p₂ := fun h ↦ hp (congrArg proj h)
      have hpos : 0 < Nat.card {l : L // p₁ ∈ l ∧ p₂ ∈ l} := by
        rw [← pairLineCount_def, hpair hne, ite_eq_right_iff.mpr fun h ↦ absurd h hp]; decide
      obtain ⟨⟨l, h1, h2⟩⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨hne, l, h1, h2⟩
  have hconn : (Configuration.leviGraph P L).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl q₀, fun w ↦ ?_⟩
    have hreach : ∀ p : P, (Configuration.leviGraph P L).Reachable (Sum.inl q₀) (Sum.inl p) := by
      intro p
      by_cases hp : proj p = proj q₀
      · obtain ⟨_, l₁, h0l₁, h1l₁⟩ := (hcol q₀ q₁).mpr h01
        obtain ⟨_, l₂, h1l₂, hpl₂⟩ := (hcol q₁ p).mpr (by rw [hp]; exact h01.symm)
        exact ((Adj.reachable (leviGraph_adj_inl_inr.mpr h0l₁)).trans
          (Adj.reachable (leviGraph_adj_inr_inl.mpr h1l₁))).trans
          ((Adj.reachable (leviGraph_adj_inl_inr.mpr h1l₂)).trans
            (Adj.reachable (leviGraph_adj_inr_inl.mpr hpl₂)))
      · obtain ⟨_, l, h0l, hpl⟩ := (hcol q₀ p).mpr (Ne.symm hp)
        exact (Adj.reachable (leviGraph_adj_inl_inr.mpr h0l)).trans
          (Adj.reachable (leviGraph_adj_inr_inl.mpr hpl))
    rcases w with p | l
    · exact hreach p
    · obtain ⟨q, rfl⟩ := d.surjective l
      have hpos : 0 < Nat.card {l' : L // q ∈ l'} := by
        rw [← lineCount, hdeg_p q]; exact hk
      have hfin := hfin_p q
      obtain ⟨⟨l', hl'⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact (hreach (d.symm l')).trans (Adj.reachable (leviGraph_adj_inl_inr.mpr
        ((hd (d.symm l') q).mpr (by rw [d.apply_symm_apply]; exact hl'))))
  have hist : IsSymmetricIncidenceType P L v k 2 :=
    { card_points := hcard
      card_lines := (Nat.card_congr d.symm).trans hcard
      isTactical :=
        { finite_linesThrough := hfin_p, lineCount_eq := hdeg_p
          finite_pointsOn := fun l ↦ by
            obtain ⟨q, rfl⟩ := d.surjective l; exact Finite.of_equiv _ (hpt_equiv q).symm
          pointCount_eq := fun l ↦ by
            obtain ⟨q, rfl⟩ := d.surjective l
            rw [pointCount, Nat.card_congr (hpt_equiv q), ← lineCount, hdeg_p q] }
      lam_pos := by decide
      pairLineCount_le := hpair_le
      exists_pairLineCount_eq := ⟨q₀, q₁, hq01, hq2⟩
      blockInterCount_le := fun {l₁ l₂} hne ↦ by
        obtain ⟨a, rfl⟩ := d.surjective l₁; obtain ⟨b, rfl⟩ := d.surjective l₂
        rw [hinter_eq]; exact hpair_le (fun h ↦ hne (congrArg d h))
      exists_blockInterCount_eq := ⟨d q₀, d q₁, d.injective.ne hq01, (hinter_eq q₀ q₁).trans hq2⟩ }
  have heqv : ∀ p₁ p₂ : P, nonCollinearRel P L p₁ p₂ ↔ proj p₁ = proj p₂ := fun p₁ p₂ ↦ by
    rw [nonCollinearRel_iff, hcol, not_not]
  exact isDivisibleSemiBiplane_iff.mpr ⟨isSemiBiplane_iff.mpr ⟨hist, hpair02, fun {l₁ l₂} hne ↦ by
    obtain ⟨a, rfl⟩ := d.surjective l₁; obtain ⟨b, rfl⟩ := d.surjective l₂
    rw [hinter_eq]; exact hpair02 (fun h ↦ hne (congrArg d h)), hconn⟩,
    ⟨fun p ↦ (heqv p p).mpr rfl, fun h ↦ (heqv _ _).mpr ((heqv _ _).mp h).symm,
      fun h₁ h₂ ↦ (heqv _ _).mpr (((heqv _ _).mp h₁).trans ((heqv _ _).mp h₂))⟩⟩

/-- Coordinate ratio equality between two homogeneous representatives of the same point in
`PG(2, F)`. -/
lemma proj_rep_div_eq {F : Type*} [Field F] {v w : Fin 3 → F}
    {hv : v ≠ 0} {hw : w ≠ 0} (hmk : Projectivization.mk F v hv = Projectivization.mk F w hw)
    (i₀ j : Fin 3) : v j / v i₀ = w j / w i₀ := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk
  have hj := congrFun hu j; have hi := congrFun hu i₀; dsimp at hj hi
  rw [← hj, ← hi, Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ u.ne_zero]

/-- Coordinate ratio identity for `Projectivization.mk F v hv`'s chosen representative `.rep`. -/
lemma proj_rep_div_mk {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) (i₀ j : Fin 3) :
    (Projectivization.mk F v hv).rep j / (Projectivization.mk F v hv).rep i₀ = v j / v i₀ :=
  proj_rep_div_eq (Projectivization.mk_rep _) i₀ j

/-- Projective equality criterion when `w` is obtained by normalizing `v` by `v i₀ ≠ 0`. -/
lemma proj_mk_div_eq {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0)
    {i₀ : Fin 3} (hi₀ : v i₀ ≠ 0) {w : Fin 3 → F} (hw : w ≠ 0) (hdiv : ∀ j, w j = v j / v i₀) :
    Projectivization.mk F w hw = Projectivization.mk F v hv := by
  rw [Projectivization.mk_eq_mk_iff F]; refine ⟨(Units.mk0 (v i₀) hi₀)⁻¹, ?_⟩
  ext j
  rw [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul,
    hdiv j, div_eq_inv_mul]

/-- Prime-field vector-space dimension `Module.finrank (ZMod p) F` when `|F| = p ^ h`. -/
lemma finrank_zmod_of_fintypeCard_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] (hF : Fintype.card F = p ^ h) :
    Module.finrank (ZMod p) F = h := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [ZMod.card, hF] at hcard
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm

/-- Nonzero witness for `![1, a, b] : Fin 3 → F`. -/
lemma mk_fin3_0_ne_zero {F : Type*} [Field F] (a b : F) :
    (![1, a, b] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)

/-- Nonzero witness for `![a, b, 1] : Fin 3 → F`. -/
lemma mk_fin3_2_ne_zero {F : Type*} [Field F] (a b : F) :
    (![a, b, 1] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)

end InvolutionQuotient

end Papers.arxiv_2211_14339

end
