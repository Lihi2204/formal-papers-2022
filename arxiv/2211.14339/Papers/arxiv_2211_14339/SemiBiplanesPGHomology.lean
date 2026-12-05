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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.ProjectiveSpace
public import Papers.arxiv_2211_14339.SemiBiplanes
public import Papers.arxiv_2211_14339.SemiBiplanesPG

import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.Domination.EdgeDomination
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14339.SymmetricMatching

/-!
# Divisible Semi-Biplanes from Homologies in `PG(2, q^2)`

Formalizes Case 2 of Section 6.3.2 of *Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 1134–1188):

1. The canonical homology involution `(x₀, x₁, x₂) ↦ (-x₀, x₁, x₂)` on `PG(2, F)` in odd
   characteristic, its coordinate model `(HomologyPoint F, HomologyBlock F)`, and the explicit
   incidence isomorphism `homologySBP_iso`.
2. Proof that the homology quotient is a divisible semi-biplane of order `((|F| ^ 2 - 1) / 2, |F|)`
   (`isDivisibleSemiBiplane_homology`, `isDivisibleSemiBiplane_homologyInvolution`).
3. Two-sided edge domination bounds for `PG(2, q^2)` with odd `q ≥ 11`:
   `(q ^ 4 - 1) / 2 - (q ^ 4 - 1) / (2 * q + 1) ≤ γ_e(D) ≤ (q ^ 4 - 1) / 2 - q * (q ^ 2 - 1) / 4`
   (`edgeDominationNumber_homologyInvolution_bounds`).

## Main declarations

- **Homology involution and coordinate model**:
  `Papers.arxiv_2211_14339.homologyInvolution`, `Papers.arxiv_2211_14339.homologyVecSetoid`,
  `Papers.arxiv_2211_14339.HomologyPoint`, `Papers.arxiv_2211_14339.HomologyBlock`,
  `Papers.arxiv_2211_14339.homologySBP_iso`.
- **Divisible semi-biplane verification and edge domination bounds**:
  `Papers.arxiv_2211_14339.isDivisibleSemiBiplane_homology`,
  `Papers.arxiv_2211_14339.isDivisibleSemiBiplane_homologyInvolution`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_homologyInvolution_bounds`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_homologyInvolution_bounds_galoisField_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 6.3.2 Case 2 (lines 1134–1188).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Case 2: Homologies in `PG(2, q ^ 2)` (`q` Odd) -/

section HomologySemiBiplane

/-- Linear map `(x₀, x₁, x₂) ↦ (-x₀, x₁, x₂)` on `Fin 3 → F` defining the homology involution. -/
def homologyLinearMap (F : Type*) [Field F] : (Fin 3 → F) →ₗ[F] (Fin 3 → F) where
  toFun v := ![-v 0, v 1, v 2]
  map_add' u v := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  map_smul' c v := by
    ext i; fin_cases i
    · simp
    · simp
    · simp

/-- Involution property of `homologyLinearMap F`. -/
lemma homologyLinearMap_invol {F : Type*} [Field F] (v : Fin 3 → F) :
    homologyLinearMap F (homologyLinearMap F v) = v := by
  ext i; fin_cases i <;> simp [homologyLinearMap]

/-- Preservation of the bilinear dot pairing under `homologyLinearMap F`. -/
lemma homologyLinearMap_dot {F : Type*} [Field F] (v b : Fin 3 → F) :
    (∑ i : Fin 3, homologyLinearMap F v i * homologyLinearMap F b i) =
      RingHom.id F (∑ i : Fin 3, v i * b i) := by
  simp only [RingHom.id_apply, Fin.sum_univ_three, homologyLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The canonical homology involution `(x₀, x₁, x₂) ↦ (-x₀, x₁, x₂)` on `PG(2, F)`. -/
noncomputable def homologyInvolution (F : Type*) [Field F] : ProjPlaneInvolution F :=
  projPlaneInvolutionOfSemilinear (RingHom.id F) (homologyLinearMap F) (homologyLinearMap F)
    homologyLinearMap_invol homologyLinearMap_invol homologyLinearMap_dot

/-- Point action of `homologyInvolution F` on homogeneous representatives. -/
@[simp]
lemma homologyInvolution_pointMap_mk {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) :
    (homologyInvolution F).pointMap (Projectivization.mk F v hv) =
      Projectivization.mk F (homologyLinearMap F v)
        (map_zero (homologyLinearMap F) ▸
          (Function.Involutive.injective homologyLinearMap_invol).ne hv) :=
  rfl

/-- Line action of `homologyInvolution F` on `lineOfPoint F (Projectivization.mk ...)`. -/
@[simp]
lemma homologyInvolution_lineMap_lineOfPoint {F : Type*} [Field F] {b : Fin 3 → F} (hb : b ≠ 0) :
    (homologyInvolution F).lineMap (lineOfPoint F (Projectivization.mk F b hb)) =
      lineOfPoint F (Projectivization.mk F (homologyLinearMap F b)
        (map_zero (homologyLinearMap F) ▸
          (Function.Involutive.injective homologyLinearMap_invol).ne hb)) :=
  projPlaneInvolutionOfSemilinear_lineMap_lineOfPoint _ _ _ _ _ _ hb

/-- Non-fixed homogeneous points under `homologyLinearMap F` when `(2 : F) ≠ 0`. -/
lemma homology_nonfixed_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {v : Fin 3 → F} (hv : v ≠ 0) :
    Projectivization.mk F (homologyLinearMap F v)
        (map_zero (homologyLinearMap F) ▸
          (Function.Involutive.injective homologyLinearMap_invol).ne hv) ≠
        Projectivization.mk F v hv ↔ v 0 ≠ 0 ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0) := by
  rw [ne_eq, Projectivization.mk_eq_mk_iff F]
  constructor
  · intro hne
    refine ⟨fun hv0 ↦ hne ⟨1, by ext i; fin_cases i <;> simp [homologyLinearMap, hv0]⟩, ?_⟩
    by_contra h12; push Not at h12
    exact hne ⟨-1, by ext i; fin_cases i <;> simp [homologyLinearMap, h12.1, h12.2]⟩
  · rintro ⟨hv0, h12⟩ ⟨c, hc⟩
    have hc0 : (c : F) * v 0 = -v 0 := by
      simpa [homologyLinearMap, Units.smul_def, smul_eq_mul] using congrFun hc 0
    have hcm : (c : F) = -1 := mul_right_cancel₀ hv0 (hc0.trans (neg_one_mul (v 0)).symm)
    have htwo : ∀ x : F, (c : F) * x = x → x = 0 := fun x hx ↦ by
      rw [hcm, neg_one_mul] at hx
      have h2x : (2 : F) * x = 0 := by
        calc (2 : F) * x = x + x := two_mul x
          _ = x - (-x) := by rw [sub_neg_eq_add]
          _ = 0 := by rw [hx, sub_self]
      exact (mul_eq_zero.mp h2x).resolve_left h2
    rcases h12 with hv1 | hv2
    · exact hv1 (htwo (v 1) (by
        simpa [homologyLinearMap, Units.smul_def, smul_eq_mul] using congrFun hc 1))
    · exact hv2 (htwo (v 2) (by
        simpa [homologyLinearMap, Units.smul_def, smul_eq_mul] using congrFun hc 2))

/-- Non-fixed points under `homologyInvolution F` when `(2 : F) ≠ 0`. -/
lemma homology_point_nonfixed_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {v : Fin 3 → F} (hv : v ≠ 0) :
    (homologyInvolution F).pointMap (Projectivization.mk F v hv) ≠ Projectivization.mk F v hv ↔
      v 0 ≠ 0 ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0) := homology_nonfixed_iff h2 hv

/-- Non-fixed lines under `homologyInvolution F` when `(2 : F) ≠ 0`. -/
lemma homology_line_nonfixed_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {b : Fin 3 → F} (hb : b ≠ 0) :
    (homologyInvolution F).lineMap (lineOfPoint F (Projectivization.mk F b hb)) ≠
        lineOfPoint F (Projectivization.mk F b hb) ↔ b 0 ≠ 0 ∧ (b 1 ≠ 0 ∨ b 2 ≠ 0) := by
  rw [homologyInvolution_lineMap_lineOfPoint, ne_eq, (lineOfPoint F).injective.eq_iff]
  exact homology_nonfixed_iff h2 hb

/-- Setoid on `{ v : F × F // v ≠ 0 }` identifying `v` with `-v`. -/
def homologyVecSetoid (F : Type*) [Field F] : Setoid {v : F × F // v ≠ 0} where
  r u v := v.1 = u.1 ∨ v.1 = -u.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {u v} h ↦ h.elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr (by rw [h, neg_neg]))
      trans := fun {u v w} huv hvw ↦ by
        rcases huv with huv | huv <;> rcases hvw with hvw | hvw
        · exact Or.inl (hvw.trans huv)
        · exact Or.inr (by rw [hvw, huv])
        · exact Or.inr (hvw.trans huv)
        · exact Or.inl (by rw [hvw, huv, neg_neg]) }

/-- Coordinate model of points of the homology semi-biplane over `F`: orbits `{(x₁, x₂),
(-x₁, -x₂)}` in `(F × F) \ {(0, 0)}`. -/
@[ext]
structure HomologyPoint (F : Type*) [Field F] where
  /-- Underlying `homologyVecSetoid F`-equivalence class. -/
  toQuot : Quotient (homologyVecSetoid F)

/-- Coordinate model of blocks of the homology semi-biplane over `F`: orbits `{(a, b), (-a, -b)}`
in `(F × F) \ {(0, 0)}`. -/
@[ext]
structure HomologyBlock (F : Type*) [Field F] where
  /-- Underlying `homologyVecSetoid F`-equivalence class. -/
  toQuot : Quotient (homologyVecSetoid F)

/-- Finiteness of `HomologyPoint F` when `F` is finite. -/
instance instFiniteHomologyPoint {F : Type*} [Field F] [Finite F] : Finite (HomologyPoint F) :=
  Finite.of_surjective (fun p ↦ ⟨⟦p⟧⟩) fun ⟨q⟩ ↦
    Quotient.ind (motive := fun q ↦ ∃ p, (⟨⟦p⟧⟩ : HomologyPoint F) = ⟨q⟩) (fun p ↦ ⟨p, rfl⟩) q

/-- Finiteness of `HomologyBlock F` when `F` is finite. -/
instance instFiniteHomologyBlock {F : Type*} [Field F] [Finite F] : Finite (HomologyBlock F) :=
  Finite.of_surjective (fun l ↦ ⟨⟦l⟧⟩) fun ⟨q⟩ ↦
    Quotient.ind (motive := fun q ↦ ∃ l, (⟨⟦l⟧⟩ : HomologyBlock F) = ⟨q⟩) (fun l ↦ ⟨l, rfl⟩) q

/-- Classical `Fintype` instance on `HomologyPoint F`. -/
noncomputable instance instFintypeHomologyPoint {F : Type*} [Field F] [Finite F] :
    Fintype (HomologyPoint F) := Fintype.ofFinite _

/-- Classical `Fintype` instance on `HomologyBlock F`. -/
noncomputable instance instFintypeHomologyBlock {F : Type*} [Field F] [Finite F] :
    Fintype (HomologyBlock F) := Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `HomologyPoint F`. -/
noncomputable instance instDecidableEqHomologyPoint {F : Type*} [Field F] :
    DecidableEq (HomologyPoint F) := Classical.decEq _

/-- Classical `DecidableEq` instance on `HomologyBlock F`. -/
noncomputable instance instDecidableEqHomologyBlock {F : Type*} [Field F] :
    DecidableEq (HomologyBlock F) := Classical.decEq _

/-- Point-block incidence in the homology coordinate model:
`[(x₁, x₂)] ∈ [(a, b)]` iff `a * x₁ + b * x₂ = 1 ∨ a * x₁ + b * x₂ = -1`. -/
instance instMembershipHomology {F : Type*} [Field F] :
    Membership (HomologyPoint F) (HomologyBlock F) where
  mem l p := Quotient.liftOn₂ p.toQuot l.toQuot
    (fun p₀ l₀ ↦ l₀.1.1 * p₀.1.1 + l₀.1.2 * p₀.1.2 = 1 ∨
      l₀.1.1 * p₀.1.1 + l₀.1.2 * p₀.1.2 = -1)
    (fun p₁ l₁ p₂ l₂ hp hl ↦ propext (by
      have flip : ∀ z : F, (-z = 1 ∨ -z = -1) ↔ (z = 1 ∨ z = -1) := fun z ↦ by
        rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
      have h1 : (l₁.1.1 * p₁.1.1 + l₁.1.2 * p₁.1.2 = 1 ∨
          l₁.1.1 * p₁.1.1 + l₁.1.2 * p₁.1.2 = -1) ↔
          (l₁.1.1 * p₂.1.1 + l₁.1.2 * p₂.1.2 = 1 ∨
          l₁.1.1 * p₂.1.1 + l₁.1.2 * p₂.1.2 = -1) := by
        rcases hp with hp | hp
        · rw [hp]
        · rw [hp]
          simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, flip]
      refine h1.trans ?_
      rcases hl with hl | hl
      · rw [hl]
      · rw [hl]
        simp only [Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add, flip]))

/-- Classical decidability of incidence in the homology coordinate model. -/
noncomputable instance instDecidableMemHomology {F : Type*} [Field F]
    (p : HomologyPoint F) (l : HomologyBlock F) : Decidable (p ∈ l) := Classical.propDecidable _

/-- Explicit incidence criterion for `HomologyPoint F` and `HomologyBlock F`. -/
@[simp]
lemma mem_homologyBlock_mk_iff {F : Type*} [Field F] (x l : {v : F × F // v ≠ 0}) :
    (⟨⟦x⟧⟩ : HomologyPoint F) ∈ (⟨⟦l⟧⟩ : HomologyBlock F) ↔
      l.1.1 * x.1.1 + l.1.2 * x.1.2 = 1 ∨ l.1.1 * x.1.1 + l.1.2 * x.1.2 = -1 := Iff.rfl

/-- Nonzero witness for `(v 1 / v 0, v 2 / v 0)` when `v 0 ≠ 0` and `(v 1 ≠ 0 ∨ v 2 ≠ 0)`. -/
lemma homology_vec_ne_of_div {F : Type*} [Field F] {v : Fin 3 → F}
    (hv0 : v 0 ≠ 0) (h12 : v 1 ≠ 0 ∨ v 2 ≠ 0) : (v 1 / v 0, v 2 / v 0) ≠ 0 := fun h ↦ by
  rcases h12 with hv1 | hv2
  · exact hv1 (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hv0)
  · exact hv2 (div_eq_zero_iff.mp (congrArg Prod.snd h) |>.resolve_right hv0)

/-- Explicit equivalence between the `PG(2, F)` homology point orbits and `HomologyPoint F`. -/
noncomputable def homologyPointEquiv (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    InvolutionOrbitPoint (homologyInvolution F) ≃ HomologyPoint F where
  toFun p := Quotient.liftOn p.toQuot
    (fun q ↦ (⟨⟦⟨(q.1.rep 1 / q.1.rep 0, q.1.rep 2 / q.1.rep 0),
      have hq := (homology_point_nonfixed_iff h2 q.1.rep_ne_zero).mp
        (by simpa only [Projectivization.mk_rep] using q.2)
      homology_vec_ne_of_div hq.1 hq.2⟩⟧⟩ : HomologyPoint F))
    (fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hrel ↦ by
      have hv₁ : q₁.rep 0 ≠ 0 ∧ (q₁.rep 1 ≠ 0 ∨ q₁.rep 2 ≠ 0) := by
        rw [← homology_point_nonfixed_iff h2 q₁.rep_ne_zero, Projectivization.mk_rep]; exact hq₁
      dsimp only; congr 1; apply Quotient.sound
      rcases hrel with h | h
      · have hmk : Projectivization.mk F q₂.rep q₂.rep_ne_zero =
            Projectivization.mk F q₁.rep q₁.rep_ne_zero := by
          simpa only [Projectivization.mk_rep] using h
        left; exact Prod.ext (proj_rep_div_eq hmk 0 1) (proj_rep_div_eq hmk 0 2)
      · have hne : homologyLinearMap F q₁.rep ≠ 0 :=
          map_zero (homologyLinearMap F) ▸
            (Function.Involutive.injective homologyLinearMap_invol).ne q₁.rep_ne_zero
        have hmk : Projectivization.mk F q₂.rep q₂.rep_ne_zero =
            Projectivization.mk F (homologyLinearMap F q₁.rep) hne := by
          rw [Projectivization.mk_rep]
          change q₂ = (homologyInvolution F).pointMap q₁ at h
          rw [h]; nth_rw 1 [← Projectivization.mk_rep q₁]; rfl
        right; refine Prod.ext ?_ ?_
        · dsimp only; rw [Prod.fst_neg, proj_rep_div_eq hmk 0 1]
          simp [homologyLinearMap, div_neg]
        · dsimp only; rw [Prod.snd_neg, proj_rep_div_eq hmk 0 2]
          simp [homologyLinearMap, div_neg])
  invFun p := Quotient.liftOn p.toQuot
    (fun v ↦ (⟨⟦⟨Projectivization.mk F ![1, v.1.1, v.1.2] (mk_fin3_0_ne_zero v.1.1 v.1.2),
      (homology_point_nonfixed_iff h2 _).mpr ⟨by simp, by
        by_contra h12
        exact v.2 (Prod.ext
          (not_not.mp fun h ↦ h12 (Or.inl h))
          (not_not.mp fun h ↦ h12 (Or.inr h)))⟩⟩⟧⟩ :
      InvolutionOrbitPoint (homologyInvolution F)))
    (fun v₁ v₂ hrel ↦ by
      congr 1; apply Quotient.sound
      rcases hrel with h | h
      · left; dsimp only; congr 1
        have h1 := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
        ext i; fin_cases i <;> simp [h1, h2']
      · right
        change Projectivization.mk F ![1, v₂.1.1, v₂.1.2] _ =
          Projectivization.mk F (homologyLinearMap F ![1, v₁.1.1, v₁.1.2]) _
        rw [Projectivization.mk_eq_mk_iff F]; refine ⟨-1, ?_⟩
        have h1 := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
        ext i; fin_cases i <;> simp [homologyLinearMap, h1, h2'])
  left_inv p := by
    obtain ⟨q⟩ := p; induction q using Quotient.ind with | _ r =>
    rcases r with ⟨r, hr⟩; induction r using Projectivization.ind with | h v hv =>
    have hv' := (homology_point_nonfixed_iff h2 hv).mp hr
    simp only [Quotient.liftOn_mk]
    refine InvolutionOrbitPoint.ext (Quotient.sound (Or.inl ?_))
    dsimp only
    have h1 := proj_rep_div_mk hv 0 1
    have h2' := proj_rep_div_mk hv 0 2
    exact (proj_mk_div_eq hv hv'.1 _ fun j ↦ by
      fin_cases j <;> simp [h1, h2', div_self hv'.1]).symm
  right_inv p := by
    obtain ⟨q⟩ := p; induction q using Quotient.ind with | _ v =>
    simp only [Quotient.liftOn_mk]
    refine HomologyPoint.ext (Quotient.sound (Or.inl ?_))
    dsimp only
    rw [proj_rep_div_mk (mk_fin3_0_ne_zero v.1.1 v.1.2) 0 1,
      proj_rep_div_mk (mk_fin3_0_ne_zero v.1.1 v.1.2) 0 2]
    ext <;> simp

/-- Point-line orbit duality equivalence for `homologyInvolution F` induced by `lineOfPoint F`. -/
noncomputable def homologyLineToPoint (F : Type*) [Field F] :
    InvolutionOrbitLine (homologyInvolution F) ≃ InvolutionOrbitPoint (homologyInvolution F) where
  toFun l := Quotient.liftOn l.toQuot
    (fun q ↦ (⟨⟦⟨(lineOfPoint F).symm q.1, fun h ↦ q.2 (by
      have hmap : ∀ p : ProjPoint F 2,
          (homologyInvolution F).lineMap (lineOfPoint F p) =
            lineOfPoint F ((homologyInvolution F).pointMap p) := fun p ↦ by
        induction p using Projectivization.ind with | h b hb =>
        rw [homologyInvolution_lineMap_lineOfPoint, homologyInvolution_pointMap_mk]
      have h1 := congrArg (lineOfPoint F) h
      rw [← hmap, (lineOfPoint F).apply_symm_apply] at h1; exact h1)⟩⟧⟩ :
      InvolutionOrbitPoint (homologyInvolution F)))
    (fun l₁ l₂ hrel ↦ by
      congr 1; apply Quotient.sound
      rcases hrel with h | h
      · left; exact (lineOfPoint F).symm.congr_arg h
      · right; apply (lineOfPoint F).injective; rw [(lineOfPoint F).apply_symm_apply]
        have hmap : ∀ p : ProjPoint F 2,
            lineOfPoint F ((homologyInvolution F).pointMap p) =
              (homologyInvolution F).lineMap (lineOfPoint F p) := fun p ↦ by
          induction p using Projectivization.ind with | h b hb =>
          rw [homologyInvolution_lineMap_lineOfPoint, homologyInvolution_pointMap_mk]
        rw [hmap, (lineOfPoint F).apply_symm_apply]; exact h)
  invFun p := Quotient.liftOn p.toQuot
    (fun q ↦ (⟨⟦⟨lineOfPoint F q.1, fun h ↦ q.2 (by
      apply (lineOfPoint F).injective
      have hmap : ∀ p : ProjPoint F 2,
          lineOfPoint F ((homologyInvolution F).pointMap p) =
            (homologyInvolution F).lineMap (lineOfPoint F p) := fun p ↦ by
        induction p using Projectivization.ind with | h b hb =>
        rw [homologyInvolution_lineMap_lineOfPoint, homologyInvolution_pointMap_mk]
      rw [hmap]; exact h)⟩⟧⟩ : InvolutionOrbitLine (homologyInvolution F)))
    (fun p₁ p₂ hrel ↦ by
      congr 1; apply Quotient.sound
      rcases hrel with h | h
      · left; exact congrArg (lineOfPoint F) h
      · right; dsimp only; rw [h]
        induction p₁.1 using Projectivization.ind with | h b hb =>
        rw [homologyInvolution_lineMap_lineOfPoint, homologyInvolution_pointMap_mk])
  left_inv l := by
    obtain ⟨q⟩ := l; induction q using Quotient.ind with | _ r =>
    simp only [Quotient.liftOn_mk]
    refine InvolutionOrbitLine.ext (Quotient.sound (Or.inl ?_))
    exact ((lineOfPoint F).apply_symm_apply r.1).symm
  right_inv p := by
    obtain ⟨q⟩ := p; induction q using Quotient.ind with | _ r =>
    simp only [Quotient.liftOn_mk]
    refine InvolutionOrbitPoint.ext (Quotient.sound (Or.inl ?_))
    exact ((lineOfPoint F).symm_apply_apply r.1).symm

/-- Canonical point-to-block bijection on the homology coordinate model `(HomologyPoint F,
HomologyBlock F)`. -/
def homologySelfDual {F : Type*} [Field F] : HomologyPoint F ≃ HomologyBlock F :=
  ⟨fun p ↦ ⟨p.toQuot⟩, fun l ↦ ⟨l.toQuot⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit incidence isomorphism between the `PG(2, F)` homology quotient and the coordinate
model `(HomologyPoint F, HomologyBlock F)` when `(2 : F) ≠ 0`. -/
noncomputable def homologySBP_iso (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    Iso (InvolutionOrbitPoint (homologyInvolution F))
        (InvolutionOrbitLine (homologyInvolution F))
        (HomologyPoint F) (HomologyBlock F) where
  pointEquiv := homologyPointEquiv F h2
  lineEquiv := (homologyLineToPoint F).trans ((homologyPointEquiv F h2).trans homologySelfDual)
  mem_iff' {p l} := by
    obtain ⟨p₀, rfl⟩ := (homologyPointEquiv F h2).symm.surjective p
    obtain ⟨l₀, rfl⟩ := ((homologyLineToPoint F).trans
      ((homologyPointEquiv F h2).trans homologySelfDual)).symm.surjective l
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    obtain ⟨p₁⟩ := p₀; obtain ⟨l₁⟩ := l₀
    induction p₁ using Quotient.ind with | _ x =>
    induction l₁ using Quotient.ind with | _ a =>
    simp only [homologySelfDual, homologyPointEquiv, homologyLineToPoint, Equiv.symm_trans_apply,
      Equiv.coe_fn_symm_mk, Quotient.liftOn_mk, mem_involutionOrbitLine_mk_iff]
    rw [homologyInvolution_pointMap_mk, mem_lineOfPoint_iff, mem_lineOfPoint_iff]
    simp only [Fin.sum_univ_three, homologyLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
    have h1 : 1 + x.1.1 * a.1.1 + x.1.2 * a.1.2 = 0 ↔
        a.1.1 * x.1.1 + a.1.2 * x.1.2 = -1 := ⟨fun h ↦ by linear_combination h,
      fun h ↦ by linear_combination h⟩
    have h2' : -1 + x.1.1 * a.1.1 + x.1.2 * a.1.2 = 0 ↔
        a.1.1 * x.1.1 + a.1.2 * x.1.2 = 1 := ⟨fun h ↦ by linear_combination h,
      fun h ↦ by linear_combination h⟩
    rw [h1, h2', or_comm]; rfl

private lemma homology_neg_ne_self {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (v : {v : F × F // v ≠ 0}) : (-v.1 : F × F) ≠ v.1 := fun h ↦ by
  have h0 : ∀ x : F, -x = x → x = 0 := fun x hx ↦ by
    have h2x : (2 : F) * x = 0 := by
      calc (2 : F) * x = x + x := two_mul x
        _ = x + -x := by rw [hx]
        _ = 0 := add_neg_cancel x
    exact (mul_eq_zero.mp h2x).resolve_left h2
  exact v.2 (Prod.ext (h0 v.1.1 (congrArg Prod.fst h)) (h0 v.1.2 (congrArg Prod.snd h)))

private lemma homology_det_eq_zero_iff {F : Type*} [Field F] (u v : {v : F × F // v ≠ 0}) :
    u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0 ↔
      Projectivization.mk F ![u.1.1, u.1.2]
          (fun h ↦ u.2 (Prod.ext (congrFun h 0) (congrFun h 1))) =
        Projectivization.mk F ![v.1.1, v.1.2]
          (fun h ↦ v.2 (Prod.ext (congrFun h 0) (congrFun h 1))) := by
  rw [Projectivization.mk_eq_mk_iff F]
  constructor
  · intro hdet
    by_cases hu0 : u.1.1 = 0
    · have hu1 : u.1.2 ≠ 0 := fun h ↦ u.2 (Prod.ext hu0 h)
      have hv0 : v.1.1 = 0 := (mul_eq_zero.mp (by simpa [hu0] using hdet)).resolve_left hu1
      have hv1 : v.1.2 ≠ 0 := fun h ↦ v.2 (Prod.ext hv0 h)
      refine ⟨Units.mk0 (u.1.2 / v.1.2) (div_ne_zero hu1 hv1), ?_⟩
      ext i; fin_cases i <;> simp [hu0, hv0, div_mul_cancel₀ _ hv1]
    · have hv0 : v.1.1 ≠ 0 := fun h ↦
        v.2 (Prod.ext h ((mul_eq_zero.mp (by simpa [h] using hdet)).resolve_left hu0))
      refine ⟨Units.mk0 (u.1.1 / v.1.1) (div_ne_zero hu0 hv0), ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [Fin.mk_one, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        apply mul_right_cancel₀ hv0
        calc (u.1.1 / v.1.1) * v.1.2 * v.1.1 = u.1.1 * v.1.2 := by field_simp
          _ = u.1.2 * v.1.1 := sub_eq_zero.mp hdet
  · rintro ⟨c, hc⟩
    have hc0 : (c : F) * v.1.1 = u.1.1 := by
      simpa [Units.smul_def, smul_eq_mul] using congrFun hc 0
    have hc1 : (c : F) * v.1.2 = u.1.2 := by
      simpa [Units.smul_def, smul_eq_mul] using congrFun hc 1
    rw [← hc0, ← hc1]; ring

private lemma homology_pairLineCount_eq {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {u v : {v : F × F // v ≠ 0}} (hne : (⟨⟦u⟧⟩ : HomologyPoint F) ≠ ⟨⟦v⟧⟩) :
    pairLineCount (HomologyBlock F) ⟨⟦u⟧⟩ ⟨⟦v⟧⟩ =
      if u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0 then 0 else 2 := by
  split_ifs with hdet
  · have hEmpty : IsEmpty {l : HomologyBlock F //
        (⟨⟦u⟧⟩ : HomologyPoint F) ∈ l ∧ (⟨⟦v⟧⟩ : HomologyPoint F) ∈ l} := by
      refine ⟨fun ⟨⟨lq⟩, h1, h2'⟩ ↦ ?_⟩
      induction lq using Quotient.ind with | _ a =>
      rw [mem_homologyBlock_mk_iff] at h1 h2'
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp
        ((homology_det_eq_zero_iff v u).mp (by linear_combination -hdet))
      have hv1 : v.1.1 = (c : F) * u.1.1 := by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun hc 0).symm
      have hv2 : v.1.2 = (c : F) * u.1.2 := by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun hc 1).symm
      have hdot : a.1.1 * v.1.1 + a.1.2 * v.1.2 = (c : F) * (a.1.1 * u.1.1 + a.1.2 * u.1.2) := by
        rw [hv1, hv2]; ring
      have hc1 : (c : F) = 1 ∨ (c : F) = -1 := by
        rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
        · left; simpa [h1, h2'] using hdot.symm
        · right; simpa [h1, h2'] using hdot.symm
        · right; rw [h1, h2'] at hdot; linear_combination hdot
        · left; rw [h1, h2'] at hdot; linear_combination hdot
      apply hne; congr 1; apply Quotient.sound
      exact hc1.imp (fun hc1 ↦ Prod.ext (by simp [hv1, hc1]) (by simp [hv2, hc1]))
        (fun hc1 ↦ Prod.ext (by simp [hv1, hc1]) (by simp [hv2, hc1]))
    rw [pairLineCount_def]; exact Nat.card_eq_zero.mpr (Or.inl hEmpty)
  · let mkSol : F → F → F × F := fun r s ↦
      ((r * v.1.2 - s * u.1.2) / (u.1.1 * v.1.2 - u.1.2 * v.1.1),
       (u.1.1 * s - v.1.1 * r) / (u.1.1 * v.1.2 - u.1.2 * v.1.1))
    have hsol_dot : ∀ r s, (mkSol r s).1 * u.1.1 + (mkSol r s).2 * u.1.2 = r ∧
        (mkSol r s).1 * v.1.1 + (mkSol r s).2 * v.1.2 = s := fun r s ↦ by
      dsimp only [mkSol]; constructor <;>
        (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring)
    have hsol_ne : ∀ s, mkSol 1 s ≠ 0 := fun s h ↦ by
      have := (hsol_dot 1 s).1; rw [h] at this; simp at this
    let mkBl : Bool → {l : HomologyBlock F //
        (⟨⟦u⟧⟩ : HomologyPoint F) ∈ l ∧ (⟨⟦v⟧⟩ : HomologyPoint F) ∈ l}
      | false => ⟨⟨⟦⟨mkSol 1 1, hsol_ne 1⟩⟧⟩, Or.inl (hsol_dot 1 1).1, Or.inl (hsol_dot 1 1).2⟩
      | true => ⟨⟨⟦⟨mkSol 1 (-1), hsol_ne (-1)⟩⟧⟩,
          Or.inl (hsol_dot 1 (-1)).1, Or.inr (hsol_dot 1 (-1)).2⟩
    have hmk_ne : (⟨⟦⟨mkSol 1 1, hsol_ne 1⟩⟧⟩ : HomologyBlock F) ≠
        ⟨⟦⟨mkSol 1 (-1), hsol_ne (-1)⟩⟧⟩ := fun heq ↦ by
      rcases Quotient.exact (HomologyBlock.ext_iff.mp heq) with h | h
      · have hdot := congrArg (fun a : F × F ↦ a.1 * v.1.1 + a.2 * v.1.2) h
        dsimp at hdot; rw [(hsol_dot 1 1).2, (hsol_dot 1 (-1)).2] at hdot
        exact h2 (by linear_combination -hdot)
      · have hdot := congrArg (fun a : F × F ↦ a.1 * u.1.1 + a.2 * u.1.2) h
        dsimp at hdot; rw [(hsol_dot 1 (-1)).1] at hdot
        have h1 : -((mkSol 1 1).1 * u.1.1 + (mkSol 1 1).2 * u.1.2) = 1 :=
          calc -((mkSol 1 1).1 * u.1.1 + (mkSol 1 1).2 * u.1.2)
            _ = -(mkSol 1 1).1 * u.1.1 + -(mkSol 1 1).2 * u.1.2 := by ring
            _ = 1 := hdot.symm
        rw [(hsol_dot 1 1).1] at h1; exact h2 (by linear_combination -h1)
    have hsol_uniq : ∀ (a : F × F) (r s : F),
        a.1 * u.1.1 + a.2 * u.1.2 = r → a.1 * v.1.1 + a.2 * v.1.2 = s → a = mkSol r s := by
      intro a r s ha hb; ext <;> dsimp [mkSol] <;> apply eq_div_of_mul_eq hdet
      · linear_combination v.1.2 * ha - u.1.2 * hb
      · linear_combination u.1.1 * hb - v.1.1 * ha
    have e : Bool ≃ {l : HomologyBlock F //
        (⟨⟦u⟧⟩ : HomologyPoint F) ∈ l ∧ (⟨⟦v⟧⟩ : HomologyPoint F) ∈ l} :=
      { toFun := mkBl
        invFun := fun l ↦ decide (l.1 = ⟨⟦⟨mkSol 1 (-1), hsol_ne (-1)⟩⟧⟩)
        left_inv := fun b ↦ by cases b <;> simp [mkBl, hmk_ne]
        right_inv := fun ⟨⟨lq⟩, hu, hv⟩ ↦ by
          induction lq using Quotient.ind with | _ a =>
          rw [mem_homologyBlock_mk_iff] at hu hv
          have ha_eq : ∃ s : F, (s = 1 ∨ s = -1) ∧
              (⟨⟦a⟧⟩ : HomologyBlock F) = ⟨⟦⟨mkSol 1 s, hsol_ne s⟩⟧⟩ := by
            rcases hu with hu | hu
            · rcases hv with hv | hv
              · refine ⟨1, Or.inl rfl, ?_⟩
                congr 1; apply Quotient.sound; left; exact (hsol_uniq a.1 1 1 hu hv).symm
              · refine ⟨-1, Or.inr rfl, ?_⟩
                congr 1; apply Quotient.sound; left; exact (hsol_uniq a.1 1 (-1) hu hv).symm
            · have ha1 : (-a.1).1 * u.1.1 + (-a.1).2 * u.1.2 = 1 := by
                simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination -hu
              rcases hv with hv | hv
              · refine ⟨-1, Or.inr rfl, ?_⟩
                congr 1; apply Quotient.sound; right
                exact (hsol_uniq (-a.1) 1 (-1) ha1 (by
                  simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination -hv)).symm
              · refine ⟨1, Or.inl rfl, ?_⟩
                congr 1; apply Quotient.sound; right
                exact (hsol_uniq (-a.1) 1 1 ha1 (by
                  simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination -hv)).symm
          obtain ⟨s, rfl | rfl, hs⟩ := ha_eq
          · simp only [hs, hmk_ne, decide_false, mkBl]
          · simp only [hs, decide_true, mkBl] }
    rw [pairLineCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The homology coordinate model `(HomologyPoint F, HomologyBlock F)` is a divisible
semi-biplane of order `((|F| ^ 2 - 1) / 2, |F|)` whenever `F` is a finite field with `(2 : F) ≠ 0`.
-/
theorem isDivisibleSemiBiplane_homology (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    IsDivisibleSemiBiplane (HomologyPoint F) (HomologyBlock F)
      ((Fintype.card F ^ 2 - 1) / 2) (Fintype.card F) := by
  classical
  have hcard : Nat.card (HomologyPoint F) = (Fintype.card F ^ 2 - 1) / 2 := by
    have he : HomologyPoint F ≃ Quotient (homologyVecSetoid F) :=
      ⟨HomologyPoint.toQuot, HomologyPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2card := natCard_quotient_freeInvolution (homologyVecSetoid F)
      (fun v ↦ ⟨-v.1, neg_ne_zero.mpr v.2⟩)
      (fun v h ↦ homology_neg_ne_self h2 v (congrArg Subtype.val h))
      (fun _ _ ↦ ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h)),
        fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h))⟩)
    have hsub : Nat.card {v : F × F // v ≠ 0} = Fintype.card F ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_prod, ← sq]
    rw [← Nat.card_congr he, hsub] at h2card; omega
  have hlineEquiv : ∀ x : {v : F × F // v ≠ 0},
      F ≃ {l : HomologyBlock F // (⟨⟦x⟧⟩ : HomologyPoint F) ∈ l} := fun x ↦ by
    let u : F × F := if x.1.1 ≠ 0 then ((x.1.1)⁻¹, 0) else (0, (x.1.2)⁻¹)
    have hu : u.1 * x.1.1 + u.2 * x.1.2 = 1 := by
      dsimp only [u]; split_ifs with hx0
      · simp [inv_mul_cancel₀ hx0]
      · simp [inv_mul_cancel₀ (fun h ↦ x.2 (Prod.ext (not_not.mp hx0) h))]
    let w : F × F := (-x.1.2, x.1.1)
    have hw : w.1 * x.1.1 + w.2 * x.1.2 = 0 := by dsimp [w]; ring
    have hmem : ∀ t : F, (u + t • w).1 * x.1.1 + (u + t • w).2 * x.1.2 = 1 := fun t ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination hu + t * hw
    have hne : ∀ t : F, u + t • w ≠ 0 := fun t h ↦ by
      have := hmem t; rw [h] at this; simp at this
    let val : F × F → F := fun v ↦
      if v.1 * x.1.1 + v.2 * x.1.2 = 1 then v.2 * u.1 - v.1 * u.2
      else if v.1 * x.1.1 + v.2 * x.1.2 = -1 then (-v).2 * u.1 - (-v).1 * u.2 else 0
    have hval_neg : ∀ v : F × F, val (-v) = val v := fun v ↦ by
      dsimp only [val]
      have hdot : (-v).1 * x.1.1 + (-v).2 * x.1.2 = -(v.1 * x.1.1 + v.2 * x.1.2) := by
        simp only [Prod.fst_neg, Prod.snd_neg]; ring
      rw [hdot]; by_cases h1 : v.1 * x.1.1 + v.2 * x.1.2 = 1
      · have hn1' : (-1 : F) ≠ 1 := fun hc ↦ h2 (by linear_combination -hc)
        simp only [h1, hn1', ↓reduceIte, neg_neg]
      · by_cases hm1 : v.1 * x.1.1 + v.2 * x.1.2 = -1
        · have hn1' : (-1 : F) ≠ 1 := fun hc ↦ h2 (by linear_combination -hc)
          simp only [hm1, neg_neg, hn1', ↓reduceIte, Prod.fst_neg, Prod.snd_neg]
        · have hn1 : -(v.1 * x.1.1 + v.2 * x.1.2) ≠ 1 := fun hc ↦ hm1 (by linear_combination -hc)
          have hnm1 : -(v.1 * x.1.1 + v.2 * x.1.2) ≠ -1 := fun hc ↦ h1 (by linear_combination -hc)
          simp only [h1, hm1, hn1, hnm1, ↓reduceIte]
    have hval_resp : ∀ a b : {v : F × F // v ≠ 0}, (homologyVecSetoid F).r a b →
        val a.1 = val b.1 := fun a b h ↦ by
      rcases h with h | h
      · rw [h]
      · rw [h, hval_neg]
    exact
      { toFun := fun t ↦ ⟨⟨⟦⟨u + t • w, hne t⟩⟧⟩, Or.inl (hmem t)⟩
        invFun := fun l ↦ Quotient.liftOn l.1.toQuot (fun a ↦ val a.1) hval_resp
        left_inv := fun t ↦ by
          dsimp only; rw [Quotient.liftOn_mk]; dsimp only [val]; simp only [hmem t, ↓reduceIte]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, w]
          linear_combination t * hu
        right_inv := fun ⟨⟨lq⟩, hl⟩ ↦ by
          induction lq using Quotient.ind with | _ a =>
          rw [mem_homologyBlock_mk_iff] at hl
          dsimp only; rw [Quotient.liftOn_mk]; dsimp only [val]
          by_cases ha1 : a.1.1 * x.1.1 + a.1.2 * x.1.2 = 1
          · simp only [ha1, ↓reduceIte]
            refine Subtype.ext (HomologyBlock.ext (Quotient.sound (Or.inl ?_)))
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w]
              linear_combination u.1 * ha1 - a.1.1 * hu
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, w]
              linear_combination u.2 * ha1 - a.1.2 * hu
          · have ha_neg1 : a.1.1 * x.1.1 + a.1.2 * x.1.2 = -1 := hl.resolve_left ha1
            have hn1' : (-1 : F) ≠ 1 := fun hc ↦ h2 (by linear_combination -hc)
            simp only [ha_neg1, hn1', ↓reduceIte]
            refine Subtype.ext (HomologyBlock.ext (Quotient.sound (Or.inr ?_)))
            ext
            · simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.smul_fst, smul_eq_mul, w]
              linear_combination u.1 * ha_neg1 - a.1.1 * hu
            · simp only [Prod.fst_neg, Prod.snd_neg, Prod.snd_add, Prod.smul_snd, smul_eq_mul, w]
              linear_combination u.2 * ha_neg1 - a.1.2 * hu }
  let projOf : HomologyPoint F → ProjPoint F 1 := fun p ↦ Quotient.liftOn p.toQuot
    (fun v ↦ Projectivization.mk F ![v.1.1, v.1.2]
      (fun h ↦ v.2 (Prod.ext (congrFun h 0) (congrFun h 1))))
    (fun u v h ↦ by
      rw [Projectivization.mk_eq_mk_iff F]
      rcases h with h | h
      · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [h]
      · refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [h])
  refine isDivisibleSemiBiplane_of_selfDual_proj (homologySelfDual (F := F))
    (fun ⟨p₀⟩ ⟨q₀⟩ ↦ by
      induction p₀ using Quotient.ind with | _ u =>
      induction q₀ using Quotient.ind with | _ v =>
      simp only [homologySelfDual, Equiv.coe_fn_mk, mem_homologyBlock_mk_iff]
      rw [show v.1.1 * u.1.1 + v.1.2 * u.1.2 = u.1.1 * v.1.1 + u.1.2 * v.1.2 by ring])
    projOf Fintype.card_pos hcard (fun _ ↦ inferInstance) (fun ⟨q⟩ ↦ by
      induction q using Quotient.ind with | _ x =>
      rw [lineCount, ← Nat.card_congr (hlineEquiv x), Nat.card_eq_fintype_card])
    (fun _ ↦ inferInstance) (fun {p₁ p₂} hne ↦ by
      obtain ⟨q₁⟩ := p₁; obtain ⟨q₂⟩ := p₂
      induction q₁ using Quotient.ind with | _ u =>
      induction q₂ using Quotient.ind with | _ v =>
      rw [homology_pairLineCount_eq h2 hne]
      by_cases h : projOf ⟨⟦u⟧⟩ = projOf ⟨⟦v⟧⟩
      · have hdet : u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0 := (homology_det_eq_zero_iff u v).mpr h
        simp [hdet, h]
      · have hdet : u.1.1 * v.1.2 - u.1.2 * v.1.1 ≠ 0 := fun hd ↦
          h ((homology_det_eq_zero_iff u v).mp hd)
        simp [hdet, h])
    ⟨⟨⟦⟨(1, 0), by simp⟩⟧⟩, ⟨⟦⟨(0, 1), by simp⟩⟧⟩, fun h ↦ by
      have := (homology_det_eq_zero_iff ⟨(1, 0), by simp⟩ ⟨(0, 1), by simp⟩).mpr h
      simp at this⟩

/-- The Hughes–Leonard–Wilson homology quotient of `PG(2, F)` for a finite field `F` with
`(2 : F) ≠ 0` is a divisible semi-biplane of order `((|F| ^ 2 - 1) / 2, |F|)`. -/
theorem isDivisibleSemiBiplane_homologyInvolution (F : Type*) [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) :
    IsDivisibleSemiBiplane (InvolutionOrbitPoint (homologyInvolution F))
      (InvolutionOrbitLine (homologyInvolution F))
      ((Fintype.card F ^ 2 - 1) / 2) (Fintype.card F) :=
  (iso_isDivisibleSemiBiplane_iff (homologySBP_iso F h2)).mpr (isDivisibleSemiBiplane_homology F h2)

/-- **Edge-domination bounds for homology semi-biplanes**: for an odd prime power `q ≥ 11` and a
finite field `F` of cardinality `q ^ 2`, the edge domination number `γ_e(D)` of the
`sbp((q ^ 4 - 1) / 2, q ^ 2)` arising from a homology in `PG(2, q ^ 2)` satisfies
`(q ^ 4 - 1) / 2 - (q ^ 4 - 1) / (2 * q + 1) ≤ γ_e(D) ≤ (q ^ 4 - 1) / 2 - q * (q ^ 2 - 1) / 4`. -/
theorem edgeDominationNumber_homologyInvolution_bounds (F : Type*) [Field F] [Fintype F]
    {q : ℕ} (hq_odd : Odd q) (hq11 : 11 ≤ q) (hF : Fintype.card F = q ^ 2) :
    let γ : ℝ := (edgeDominationNumber (InvolutionOrbitPoint (homologyInvolution F))
      (InvolutionOrbitLine (homologyInvolution F)) : ℝ)
    ((q : ℝ) ^ 4 - 1) / 2 - ((q : ℝ) ^ 4 - 1) / (2 * (q : ℝ) + 1) ≤ γ ∧
      γ ≤ ((q : ℝ) ^ 4 - 1) / 2 - (q : ℝ) * ((q : ℝ) ^ 2 - 1) / 4 := by
  classical
  dsimp only
  obtain ⟨p, hr_char, m, hp_prime, hcard_p⟩ := FiniteField.card' F
  obtain ⟨k, -, hq_pk⟩ := (Nat.dvd_prime_pow hp_prime).mp
    (hcard_p ▸ hF ▸ dvd_pow_self q two_ne_zero)
  have hm_eq : (m : ℕ) = 2 * k := Nat.pow_right_injective hp_prime.two_le (by
    dsimp only; rw [← hcard_p, hF, hq_pk, ← pow_mul, mul_comm])
  have hk1 : 1 ≤ k := by
    by_contra hk0; have : k = 0 := by omega
    rw [this, pow_zero] at hq_pk; omega
  have hp2 : p ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hq_odd
    (hq_pk ▸ h ▸ Even.pow_of_ne_zero even_two (by omega))
  have h2F : (2 : F) ≠ 0 := fun h20 ↦
    hp2 (le_antisymm (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp h20))
      hp_prime.two_le)
  have : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hdim : Module.finrank (ZMod p) F = 2 * k :=
    finrank_zmod_of_fintypeCard_eq_prime_pow (hcard_p.trans (congrArg (p ^ ·) hm_eq))
  have hv_eq_q : (Fintype.card F ^ 2 - 1) / 2 = (q ^ 4 - 1) / 2 := by
    rw [hF, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  have hdvd_v : 2 ∣ q ^ 4 - 1 :=
    (Nat.even_sub (Nat.one_le_pow 4 q (by omega))).mpr (by simp [hq_odd.pow]) |>.two_dvd
  have hv_real : (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) ^ 4 - 1) / 2 := by
    rw [hv_eq_q]
    have h1 : (1 : ℕ) ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    have h2 : (2 : ℝ) * (((q ^ 4 - 1) / 2 : ℕ) : ℝ) = (q : ℝ) ^ 4 - 1 := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd_v)
    linarith only [h2]
  have hlower : ((q : ℝ) ^ 4 - 1) / 2 - ((q : ℝ) ^ 4 - 1) / (2 * (q : ℝ) + 1) ≤
      (edgeDominationNumber (InvolutionOrbitPoint (homologyInvolution F))
        (InvolutionOrbitLine (homologyInvolution F)) : ℝ) := by
    have := isDivisibleSemiBiplane_homologyInvolution F h2F
    have hb := edgeDominationNumber_ge_of_isDivisibleSemiBiplane
      (P := InvolutionOrbitPoint (homologyInvolution F))
      (L := InvolutionOrbitLine (homologyInvolution F))
      (v := (Fintype.card F ^ 2 - 1) / 2) (k := Fintype.card F)
    rw [hv_real, hF] at hb
    rw [show Real.sqrt ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) by
      push_cast; exact Real.sqrt_sq (by positivity)] at hb
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have h11r : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq11
    have hq2r : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [h1]
    have hq4_nn : 0 ≤ (q : ℝ) ^ 4 - 1 := by nlinarith only [hq2r]
    have hcmp : ((q : ℝ) ^ 4 - 1) / 2 / ((q : ℝ) + 1) ≤ ((q : ℝ) ^ 4 - 1) / (2 * (q : ℝ) + 1) := by
      rw [div_div, show (2 : ℝ) * ((q : ℝ) + 1) = 2 * (q : ℝ) + 2 by ring]
      exact div_le_div_of_nonneg_left hq4_nn (by linarith only [h1]) (by linarith only [h1])
    linarith only [hb, hcmp]
  refine ⟨hlower, ?_⟩
  rw [iso_edgeDominationNumber_eq (homologySBP_iso F h2F)]
  let K : IntermediateField (ZMod p) F := IntermediateField.frobeniusPow (ZMod p) F k
  have hk_dvd : k ∣ Module.finrank (ZMod p) F := ⟨2, by omega⟩
  have hK_card : Nat.card K = q := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hk_dvd, Nat.card_zmod, hq_pk]
  have hmem_K : ∀ x : F, x ∈ K ↔ x ^ q = x := fun x ↦ by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod, hq_pk]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hF]
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [Nat.one_le_pow 2 q (by omega), show 1 ≤ q by omega]; ring
  let ζ : Fˣ := g ^ (q - 1)
  have hord_ζ : orderOf ζ = q + 1 := by
    rw [orderOf_pow, hord_g, hfac, Nat.gcd_eq_right (dvd_mul_right (q - 1) (q + 1)),
      Nat.mul_div_cancel_left (q + 1) (by omega)]
  let powVal : ℕ × ℕ → F := fun ia ↦ ((g ^ (ia.1 + ia.2 * (q + 1)) : Fˣ) : F)
  have hpowVal_pow : ∀ i a : ℕ, (powVal (i, a)) ^ (q - 1) = (ζ : F) ^ i := fun i a ↦ by
    have hga : (g ^ (a * (q + 1))) ^ (q - 1) = 1 := by
      rw [← pow_mul, show a * (q + 1) * (q - 1) = (q ^ 2 - 1) * a by rw [hfac]; ring,
        pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
    have hu : (g ^ (i + a * (q + 1))) ^ (q - 1) = ζ ^ i := by
      rw [pow_add, mul_pow, hga, mul_one, ← pow_mul, mul_comm i, pow_mul]
    simp only [powVal, ← Units.val_pow_eq_pow_val, hu]
  let S : Finset ℕ → Finset F := fun I ↦
    Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ ∃ i ∈ I, x ^ (q - 1) = (ζ : F) ^ i
  have hS_neg : ∀ I z, z ∈ S I → -z ∈ S I := fun I z hz ↦ by
    obtain ⟨hz0, i, hi, hp⟩ := (Finset.mem_filter.mp hz).2
    have heven : Even (q - 1) := by obtain ⟨t, rfl⟩ := hq_odd; exact ⟨t, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr hz0, i, hi, by
      rw [neg_eq_neg_one_mul, mul_pow, heven.neg_one_pow, one_mul, hp]⟩
  have hS_card : ∀ (I : Finset ℕ), (∀ i ∈ I, i < q + 1) → (S I).card = I.card * (q - 1) := by
    intro I hI
    have heq : S I = (I ×ˢ Finset.range (q - 1)).image powVal := by
      ext z; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨hz0, i, hi, hp⟩
        obtain ⟨n, hn⟩ := hg (Units.mk0 z hz0)
        dsimp only at hn
        have hmod := Int.emod_nonneg n (Nat.cast_pos.mpr (orderOf_pos g)).ne'
        set m := (n % (orderOf g : ℤ)).toNat
        have hm_lt : m < orderOf g := (Int.toNat_lt hmod).mpr
          (Int.emod_lt_of_pos n (Nat.cast_pos.mpr (orderOf_pos g)))
        have hgm : (g ^ m : Fˣ) = Units.mk0 z hz0 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod, zpow_mod_orderOf, hn]
        have hm_split : m = m % (q + 1) + m / (q + 1) * (q + 1) := by
          rw [mul_comm]; exact (Nat.mod_add_div m (q + 1)).symm
        have hζ : ζ ^ (m % (q + 1)) = ζ ^ i := by
          have h1 : (g ^ m) ^ (q - 1) = ζ ^ (m % (q + 1)) := by
            conv_lhs => rw [hm_split]
            have hga : (g ^ ((m / (q + 1)) * (q + 1))) ^ (q - 1) = 1 := by
              rw [← pow_mul, show m / (q + 1) * (q + 1) * (q - 1) = (q ^ 2 - 1) * (m / (q + 1)) by
                rw [hfac]; ring, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
            rw [pow_add, mul_pow, hga, mul_one, ← pow_mul, mul_comm (m % (q + 1)), pow_mul]
          rw [hgm] at h1
          have h2 := congrArg Units.val h1
          rw [Units.val_pow_eq_pow_val, Units.val_mk0, hp, ← Units.val_pow_eq_pow_val] at h2
          exact Units.ext h2.symm
        have hi_eq : m % (q + 1) = i := pow_injOn_Iio_orderOf
          (hord_ζ ▸ Nat.mod_lt m (by omega)) (hord_ζ ▸ hI i hi) hζ
        refine ⟨(i, m / (q + 1)), ⟨hi, by
          rw [hord_g, hfac] at hm_lt
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm_lt)⟩, ?_⟩
        simp only [powVal, show i + m / (q + 1) * (q + 1) = m by
          rw [← hi_eq, mul_comm]; exact Nat.mod_add_div m (q + 1)]
        exact congrArg Units.val hgm
      · rintro ⟨⟨i, a⟩, ⟨hi, _⟩, rfl⟩
        exact ⟨Units.ne_zero _, i, hi, hpowVal_pow i a⟩
    have hinj : Set.InjOn powVal ((I ×ˢ Finset.range (q - 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨i₁, a₁⟩ h₁ ⟨i₂, a₂⟩ h₂ heq'
      have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      have hi₁ := hI i₁ h₁'.1; have ha₁ := Finset.mem_range.mp h₁'.2
      have hi₂ := hI i₂ h₂'.1; have ha₂ := Finset.mem_range.mp h₂'.2
      have hlt₁ : i₁ + a₁ * (q + 1) < orderOf g := by
        rw [hord_g, hfac]
        have hle := Nat.mul_le_mul_right (q + 1) (by omega : a₁ + 1 ≤ q - 1)
        nlinarith only [hi₁, hle]
      have hlt₂ : i₂ + a₂ * (q + 1) < orderOf g := by
        rw [hord_g, hfac]
        have hle := Nat.mul_le_mul_right (q + 1) (by omega : a₂ + 1 ≤ q - 1)
        nlinarith only [hi₂, hle]
      have hexp := pow_injOn_Iio_orderOf hlt₁ hlt₂ (Units.ext heq')
      have hmod := congrArg (· % (q + 1)) hexp
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
      exact Prod.ext hmod (Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1)
        (by linarith only [hexp, hmod]))
    rw [heq, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  let IX : Finset ℕ := Finset.Ico 0 ((q + 1) / 2)
  let IY : Finset ℕ := Finset.Ico 1 ((q + 1) / 2 + 1)
  have hSX_card : (S IX).card = (q ^ 2 - 1) / 2 := by
    rw [hS_card IX (fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega), Nat.card_Ico, Nat.sub_zero]
    obtain ⟨m, rfl⟩ := hq_odd; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 - 1 = 2 * m by omega,
      show ((2 * m + 1) ^ 2 - 1) / 2 = 2 * m * (m + 1) by
        rw [show (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) by
          zify [Nat.one_le_pow 2 (2 * m + 1) (by omega)]; ring,
          Nat.mul_div_right _ (by decide)]]
    ring
  have hSY_card : (S IY).card = (q ^ 2 - 1) / 2 := by
    rw [hS_card IY (fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega), Nat.card_Ico,
      Nat.add_sub_cancel, ← hSX_card, hS_card IX (fun i hi ↦ by
        have := Finset.mem_Ico.mp hi; omega), Nat.card_Ico, Nat.sub_zero]
  let Kfin : Finset F := Finset.univ.filter (· ∈ K)
  have hKfin_card : Kfin.card = q := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hK_card]
  let mkPt : F × F → HomologyPoint F := fun v ↦
    if hv : v ≠ 0 then ⟨⟦⟨v, hv⟩⟧⟩ else ⟨⟦⟨(1, 0), by simp⟩⟧⟩
  have hmkPt_pos : ∀ (v : F × F) (hv : v ≠ 0), mkPt v = ⟨⟦⟨v, hv⟩⟧⟩ := fun v hv ↦ by
    dsimp only [mkPt]; split_ifs; rfl
  let X : Finset (HomologyPoint F) := (Kfin ×ˢ S IX).image mkPt
  let Y : Finset (HomologyBlock F) := ((Kfin ×ˢ S IY).image mkPt).image homologySelfDual
  have hcard_half : ∀ I : Finset ℕ, ((Kfin ×ˢ S I).image mkPt).card =
      q * (S I).card / 2 := fun I ↦ by
    let P₀ := {v : F × F // v ∈ Kfin ×ˢ S I}
    let s₀ : Setoid P₀ :=
      { r := fun u w ↦ w.1 = u.1 ∨ w.1 = -u.1
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := fun {u w} h ↦
              h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, neg_neg]))
            trans := fun {u w z} huw hwz ↦ by
              rcases huw with huw | huw <;> rcases hwz with hwz | hwz
              · exact Or.inl (hwz.trans huw)
              · exact Or.inr (by rw [hwz, huw])
              · exact Or.inr (hwz.trans huw)
              · exact Or.inl (by rw [hwz, huw, neg_neg]) } }
    have hv_ne : ∀ u : P₀, u.1 ≠ 0 := fun u h0 ↦
      (Finset.mem_filter.mp (Finset.mem_product.mp u.2).2).2.1 (by rw [h0]; rfl)
    let neg₀ : P₀ → P₀ := fun u ↦ ⟨-u.1, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        K.neg_mem (Finset.mem_filter.mp (Finset.mem_product.mp u.2).1).2⟩,
      hS_neg I _ (Finset.mem_product.mp u.2).2⟩⟩
    have h2q := natCard_quotient_freeInvolution s₀ neg₀
      (fun u h ↦ homology_neg_ne_self h2F ⟨u.1, hv_ne u⟩ (congrArg Subtype.val h))
      (fun _ _ ↦ ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h)),
        fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h))⟩)
    let eQ : Quotient s₀ ≃ {p : HomologyPoint F // p ∈ (Kfin ×ˢ S I).image mkPt} :=
      { toFun := Quotient.lift (fun u ↦ ⟨⟨⟦⟨u.1, hv_ne u⟩⟧⟩,
          Finset.mem_image.mpr ⟨u.1, u.2, hmkPt_pos u.1 (hv_ne u)⟩⟩)
          (fun _ _ h ↦ Subtype.ext (HomologyPoint.ext (Quotient.sound h)))
        invFun := fun p ↦ ⟦⟨(Finset.mem_image.mp p.2).choose,
          (Finset.mem_image.mp p.2).choose_spec.1⟩⟧
        left_inv := fun q ↦ by
          induction q using Quotient.ind with | _ u =>
          apply Quotient.sound
          have hmem : (⟨⟦⟨u.1, hv_ne u⟩⟧⟩ : HomologyPoint F) ∈ (Kfin ×ˢ S I).image mkPt :=
            Finset.mem_image.mpr ⟨u.1, u.2, hmkPt_pos u.1 (hv_ne u)⟩
          have hspec := (Finset.mem_image.mp hmem).choose_spec
          have hw_ne : (Finset.mem_image.mp hmem).choose ≠ 0 := fun h0 ↦
            (Finset.mem_filter.mp (Finset.mem_product.mp hspec.1).2).2.1 (by rw [h0]; rfl)
          have h2' : (⟦⟨(Finset.mem_image.mp hmem).choose, hw_ne⟩⟧ :
              Quotient (homologyVecSetoid F)) = ⟦⟨u.1, hv_ne u⟩⟧ :=
            HomologyPoint.ext_iff.mp ((hmkPt_pos _ hw_ne).symm.trans hspec.2)
          have hr : (homologyVecSetoid F).r ⟨(Finset.mem_image.mp hmem).choose, hw_ne⟩
              ⟨u.1, hv_ne u⟩ := Quotient.exact h2'
          exact hr.elim Or.inl Or.inr
        right_inv := fun ⟨p, hp⟩ ↦ by
          ext : 1; have hc := (Finset.mem_image.mp hp).choose_spec
          have hne : (Finset.mem_image.mp hp).choose ≠ 0 := fun h0 ↦
            (Finset.mem_filter.mp (Finset.mem_product.mp hc.1).2).2.1 (by rw [h0]; rfl)
          exact (hmkPt_pos _ hne).symm.trans hc.2 }
    rw [Nat.card_congr eQ, Nat.card_eq_fintype_card, Fintype.card_coe,
      Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product, hKfin_card] at h2q
    omega
  have h2dvd_q2 : 2 ∣ q ^ 2 - 1 :=
    (Nat.even_sub (Nat.one_le_pow 2 q (by omega))).mpr (by simp [hq_odd.pow]) |>.two_dvd
  have hX_card : X.card = q * (q ^ 2 - 1) / 4 := by
    rw [hcard_half IX, hSX_card, ← Nat.mul_div_assoc q h2dvd_q2, Nat.div_div_eq_div_mul]
  have hY_card : Y.card = q * (q ^ 2 - 1) / 4 := by
    rw [Finset.card_image_of_injective _ homologySelfDual.injective, hcard_half IY, hSY_card,
      ← Nat.mul_div_assoc q h2dvd_q2, Nat.div_div_eq_div_mul]
  have hXY : IsEquinumerousIncidenceFree X Y := by
    refine ⟨fun p hp l hl hmem ↦ ?_, hX_card.trans hY_card.symm⟩
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
    obtain ⟨⟨x₁, x₂⟩, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨⟨a, b⟩, ha, rfl⟩ := Finset.mem_image.mp hl'
    have hx' := Finset.mem_product.mp hx; have ha' := Finset.mem_product.mp ha
    have hx1K : x₁ ∈ K := (Finset.mem_filter.mp hx'.1).2
    have ha1K : a ∈ K := (Finset.mem_filter.mp ha'.1).2
    obtain ⟨hx2_ne, i, hi, hxi⟩ := (Finset.mem_filter.mp hx'.2).2
    obtain ⟨hb_ne, j, hj, hbj⟩ := (Finset.mem_filter.mp ha'.2).2
    have hx_ne : (x₁, x₂) ≠ 0 := fun h ↦ hx2_ne (congrArg Prod.snd h)
    have ha_ne : (a, b) ≠ 0 := fun h ↦ hb_ne (congrArg Prod.snd h)
    rw [hmkPt_pos (x₁, x₂) hx_ne, hmkPt_pos (a, b) ha_ne] at hmem
    simp only [homologySelfDual, Equiv.coe_fn_mk, mem_homologyBlock_mk_iff] at hmem
    have hsumK : a * x₁ + b * x₂ ∈ K := by
      rcases hmem with h | h <;> rw [h]
      · exact K.one_mem
      · exact K.neg_mem K.one_mem
    have hbxK : b * x₂ ∈ K := by
      simpa using K.sub_mem hsumK (K.mul_mem ha1K hx1K)
    have hbx_ne : b * x₂ ≠ 0 := mul_ne_zero hb_ne hx2_ne
    have hbx_pow1 : (b * x₂) ^ (q - 1) = 1 := mul_right_cancel₀ hbx_ne (by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), (hmem_K _).mp hbxK, one_mul])
    have hζ_pow : ζ ^ (i + j) = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, pow_add, ← hxi, ← hbj, ← mul_pow, mul_comm x₂ b, hbx_pow1,
        Units.val_one])
    have hdvd : q + 1 ∣ i + j := hord_ζ ▸ orderOf_dvd_of_pow_eq_one hζ_pow
    have hij_lt : i + j < q + 1 := by
      have hi' := Finset.mem_Ico.mp hi; have hj' := Finset.mem_Ico.mp hj; omega
    have hij_pos : 0 < i + j := by have := (Finset.mem_Ico.mp hj).1; omega
    exact absurd (Nat.le_of_dvd hij_pos hdvd) (by omega)
  have h4 : 4 ∣ q * (q ^ 2 - 1) := by
    obtain ⟨m, rfl⟩ := hq_odd
    refine ⟨(2 * m + 1) * (m * (m + 1)), ?_⟩
    zify [Nat.one_le_pow 2 (2 * m + 1) (by omega)]; ring
  have hX_real : (X.card : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - 1) / 4 := by
    rw [hX_card]
    have hnat : 4 * (q * (q ^ 2 - 1) / 4) = q * (q ^ 2 - 1) := Nat.mul_div_cancel' h4
    have hr : (4 : ℝ) * ((q * (q ^ 2 - 1) / 4 : ℕ) : ℝ) = ((q * (q ^ 2 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 q (by omega))] at hr; push_cast at hr
    linarith only [hr]
  have hdeg_common : ∀ (I : Finset ℕ), (S I).card = (q ^ 2 - 1) / 2 →
      (∀ z, z ∈ S I → -z ∈ S I) → ∀ x : {v : F × F // v ≠ 0},
      2 * (X.card : ℝ) / ((q ^ 2 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun u : HomologyPoint F ↦
          u ∉ (Kfin ×ˢ S I).image mkPt ∧
            (⟨⟦x⟧⟩ : HomologyPoint F) ∈ homologySelfDual u).card : ℝ) := by
    intro I hSI_card hSI_neg x
    have hbound : 2 * (X.card : ℝ) / ((q ^ 2 : ℕ) : ℝ) ≤ ((q ^ 2 - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      refine le_of_eq ?_
      rw [hX_real, Nat.cast_sub (Nat.one_le_pow 2 q (by omega))]; push_cast
      field_simp [hqpos.ne']; ring
    by_cases hx2 : x.1.2 ≠ 0
    · let f : F → HomologyPoint F := fun a ↦
        if h : (a, (1 - a * x.1.1) / x.1.2) ≠ 0 then ⟨⟦⟨(a, _), h⟩⟧⟩ else ⟨⟦⟨(1, 0), by simp⟩⟧⟩
      have hf_dot : ∀ a : F, a * x.1.1 + ((1 - a * x.1.1) / x.1.2) * x.1.2 = 1 := fun a ↦ by
        rw [div_mul_cancel₀ _ hx2]; ring
      have hf_ne : ∀ a : F, (a, (1 - a * x.1.1) / x.1.2) ≠ 0 := fun a h ↦ by
        have h1 := hf_dot a
        rw [Prod.ext_iff] at h
        dsimp only [Prod.fst_zero, Prod.snd_zero] at h
        rw [h.2, h.1] at h1
        simp only [zero_mul, add_zero, zero_ne_one] at h1
      have hf_eq : ∀ a : F, f a = ⟨⟦⟨(a, (1 - a * x.1.1) / x.1.2), hf_ne a⟩⟧⟩ := fun a ↦ by
        dsimp only [f]; split_ifs with h
        · rfl
        · exact absurd (hf_ne a) h
      have hf_inj : Set.InjOn f ((Finset.univ.filter (· ∉ K) : Finset F) : Set F) := by
        intro a₁ _ a₂ _ heq
        rw [hf_eq a₁, hf_eq a₂] at heq
        rcases Quotient.exact (HomologyPoint.ext_iff.mp heq) with h | h
        · exact (congrArg Prod.fst h).symm
        · have hdot := congrArg (fun v : F × F ↦ v.1 * x.1.1 + v.2 * x.1.2) h
          dsimp at hdot
          have h1 := hf_dot a₂
          have h2' : (-a₁) * x.1.1 + (-((1 - a₁ * x.1.1) / x.1.2)) * x.1.2 =
              -(a₁ * x.1.1 + ((1 - a₁ * x.1.1) / x.1.2) * x.1.2) := by ring
          rw [hdot, h2', hf_dot a₁] at h1; exact absurd (by linear_combination -h1) h2F
      have hf_mem : ∀ a ∈ Finset.univ.filter (· ∉ K),
          f a ∈ Finset.univ.filter fun u : HomologyPoint F ↦
            u ∉ (Kfin ×ˢ S I).image mkPt ∧
              (⟨⟦x⟧⟩ : HomologyPoint F) ∈ homologySelfDual u := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨fun hmem ↦ ha ?_, ?_⟩
        · obtain ⟨⟨a', b'⟩, hab', heq⟩ := Finset.mem_image.mp hmem
          have ha'K : a' ∈ K := (Finset.mem_filter.mp (Finset.mem_product.mp hab').1).2
          have hab'_ne : (a', b') ≠ 0 := fun h0 ↦
            (Finset.mem_filter.mp (Finset.mem_product.mp hab').2).2.1 (by rw [h0]; rfl)
          rw [hmkPt_pos (a', b') hab'_ne, hf_eq a] at heq
          rcases Quotient.exact (HomologyPoint.ext_iff.mp heq) with h | h
          · have ha_eq := congrArg Prod.fst h; dsimp only at ha_eq
            rw [ha_eq]; exact ha'K
          · have ha_eq := congrArg Prod.fst h; dsimp only [Prod.fst_neg] at ha_eq
            rw [ha_eq]; exact K.neg_mem ha'K
        · rw [hf_eq a]; simp only [homologySelfDual, Equiv.coe_fn_mk, mem_homologyBlock_mk_iff]
          exact Or.inl (hf_dot a)
      have hcard_le : (Finset.univ.filter (· ∉ K)).card ≤
          (Finset.univ.filter fun u : HomologyPoint F ↦
            u ∉ (Kfin ×ˢ S I).image mkPt ∧
              (⟨⟦x⟧⟩ : HomologyPoint F) ∈ homologySelfDual u).card := by
        rw [← Finset.card_image_of_injOn hf_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      have hnotK_card : (Finset.univ.filter (· ∉ K)).card = q ^ 2 - q := by
        have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
          (p := (· ∈ K))
        rw [Finset.card_univ, hF, hKfin_card] at hsplit; omega
      have hle_real : ((q ^ 2 - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ ((q ^ 2 - q : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_pow 2 q (by omega)),
          Nat.cast_sub (Nat.le_self_pow two_ne_zero q)]
        push_cast; rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * q))]
        have h11r : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq11
        nlinarith only [h11r, sq_nonneg (q : ℝ)]
      exact hbound.trans (hle_real.trans (Nat.cast_le.mpr (hnotK_card ▸ hcard_le)))
    · have hx2' : x.1.2 = 0 := not_not.mp hx2
      have hx1 : x.1.1 ≠ 0 := fun h ↦ x.2 (Prod.ext h hx2')
      let f : F → HomologyPoint F := fun b ↦
        if h : ((x.1.1)⁻¹, b) ≠ 0 then ⟨⟦⟨((x.1.1)⁻¹, b), h⟩⟧⟩ else ⟨⟦⟨(1, 0), by simp⟩⟧⟩
      have hf_dot : ∀ b : F, (x.1.1)⁻¹ * x.1.1 + b * x.1.2 = 1 := fun b ↦ by
        rw [hx2', mul_zero, add_zero, inv_mul_cancel₀ hx1]
      have hf_ne : ∀ b : F, ((x.1.1)⁻¹, b) ≠ 0 := fun b h ↦
        inv_ne_zero hx1 (congrArg Prod.fst h)
      have hf_eq : ∀ b : F, f b = ⟨⟦⟨((x.1.1)⁻¹, b), hf_ne b⟩⟧⟩ := fun b ↦ by
        dsimp only [f]; split_ifs with h
        · rfl
        · exact absurd (hf_ne b) h
      have hf_inj : Set.InjOn f ((Finset.univ \ S I : Finset F) : Set F) := by
        intro b₁ _ b₂ _ heq
        rw [hf_eq b₁, hf_eq b₂] at heq
        rcases Quotient.exact (HomologyPoint.ext_iff.mp heq) with h | h
        · exact (congrArg Prod.snd h).symm
        · have hdot := congrArg (fun v : F × F ↦ v.1 * x.1.1 + v.2 * x.1.2) h
          dsimp at hdot
          have h1 := hf_dot b₂
          have h2' : (-(x.1.1)⁻¹) * x.1.1 + (-b₁) * x.1.2 =
              -((x.1.1)⁻¹ * x.1.1 + b₁ * x.1.2) := by ring
          rw [hdot, h2', hf_dot b₁] at h1; exact absurd (by linear_combination -h1) h2F
      have hf_mem : ∀ b ∈ Finset.univ \ S I,
          f b ∈ Finset.univ.filter fun u : HomologyPoint F ↦
            u ∉ (Kfin ×ˢ S I).image mkPt ∧
              (⟨⟦x⟧⟩ : HomologyPoint F) ∈ homologySelfDual u := by
        intro b hb
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hb ⊢
        refine ⟨fun hmem ↦ hb ?_, ?_⟩
        · obtain ⟨⟨a', b'⟩, hab', heq⟩ := Finset.mem_image.mp hmem
          have hb'S := (Finset.mem_product.mp hab').2
          have hab'_ne : (a', b') ≠ 0 := fun h0 ↦
            (Finset.mem_filter.mp hb'S).2.1 (by rw [h0]; rfl)
          rw [hmkPt_pos (a', b') hab'_ne, hf_eq b] at heq
          rcases Quotient.exact (HomologyPoint.ext_iff.mp heq) with h | h
          · have hb_eq := congrArg Prod.snd h; dsimp only at hb_eq
            rw [hb_eq]; exact hb'S
          · have hb_eq := congrArg Prod.snd h; dsimp only [Prod.snd_neg] at hb_eq
            rw [hb_eq]; exact hSI_neg b' hb'S
        · rw [hf_eq b]; simp only [homologySelfDual, Equiv.coe_fn_mk, mem_homologyBlock_mk_iff]
          exact Or.inl (hf_dot b)
      have hcard_le : (Finset.univ \ S I).card ≤
          (Finset.univ.filter fun u : HomologyPoint F ↦
            u ∉ (Kfin ×ˢ S I).image mkPt ∧
              (⟨⟦x⟧⟩ : HomologyPoint F) ∈ homologySelfDual u).card := by
        rw [← Finset.card_image_of_injOn hf_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      have hcompl_card : (Finset.univ \ S I).card = (q ^ 2 + 1) / 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hF, hSI_card]
        obtain ⟨m, rfl⟩ := hq_odd
        have h1 : ((2 * m + 1) ^ 2 - 1) / 2 = 2 * m * (m + 1) := by
          rw [show (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) by
            zify [Nat.one_le_pow 2 (2 * m + 1) (by omega)]; ring,
            Nat.mul_div_right _ (by decide)]
        have h2 : ((2 * m + 1) ^ 2 + 1) / 2 = 2 * m * (m + 1) + 1 := by
          rw [show (2 * m + 1) ^ 2 + 1 = 2 * (2 * m * (m + 1) + 1) by ring,
            Nat.mul_div_right _ (by decide)]
        rw [h1, h2]; omega
      have hle_real : ((q ^ 2 - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ (((q ^ 2 + 1) / 2 : ℕ) : ℝ) := by
        have hdvd2 : 2 ∣ q ^ 2 + 1 := by
          obtain ⟨m, rfl⟩ := hq_odd
          exact ⟨2 * m * (m + 1) + 1, by ring⟩
        have h2r : (2 : ℝ) * (((q ^ 2 + 1) / 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 + 1 := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd2)
        rw [Nat.cast_sub (Nat.one_le_pow 2 q (by omega))]; push_cast
        rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * q))]
        rw [show (((q ^ 2 + 1) / 2 : ℕ) : ℝ) * (2 * (q : ℝ)) =
          (2 * (((q ^ 2 + 1) / 2 : ℕ) : ℝ)) * (q : ℝ) by ring, h2r]
        have h11r : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq11
        nlinarith only [h11r, sq_nonneg (q : ℝ)]
      exact hbound.trans (hle_real.trans (Nat.cast_le.mpr (hcompl_card ▸ hcard_le)))
  have hdegP : ∀ p ∉ X, 2 * (X.card : ℝ) / ((q ^ 2 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun l : HomologyBlock F ↦ l ∉ Y ∧ p ∈ l).card : ℝ) := fun ⟨pq⟩ _ ↦ by
    induction pq using Quotient.ind with | _ x =>
    have hc := hdeg_common IY hSY_card (hS_neg IY) x
    have hcard_eq : (Finset.univ.filter fun u : HomologyPoint F ↦
          u ∉ (Kfin ×ˢ S IY).image mkPt ∧
            (⟨⟦x⟧⟩ : HomologyPoint F) ∈ homologySelfDual u).card =
        (Finset.univ.filter fun l : HomologyBlock F ↦
          l ∉ Y ∧ (⟨⟦x⟧⟩ : HomologyPoint F) ∈ l).card := by
      rw [← Finset.card_map homologySelfDual.toEmbedding]
      congr 1; ext l
      obtain ⟨u, rfl⟩ := homologySelfDual.surjective l
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and, homologySelfDual.apply_eq_iff_eq]
      constructor
      · rintro ⟨u', ⟨hu', hmem⟩, rfl⟩
        exact ⟨fun hY ↦ hu' (by
          obtain ⟨u₀, hu₀, heq⟩ := Finset.mem_image.mp hY
          exact homologySelfDual.injective heq ▸ hu₀), hmem⟩
      · rintro ⟨hlY, hmem⟩
        exact ⟨u, ⟨fun hu ↦ hlY (Finset.mem_image.mpr ⟨u, hu, rfl⟩), hmem⟩, rfl⟩
    rwa [← hcard_eq]
  have hdegL : ∀ l ∉ Y, 2 * (X.card : ℝ) / ((q ^ 2 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun p : HomologyPoint F ↦ p ∉ X ∧ p ∈ l).card : ℝ) := fun ⟨lq⟩ _ ↦ by
    induction lq using Quotient.ind with | _ a =>
    have hc := hdeg_common IX hSX_card (hS_neg IX) a
    have hcard_eq : (Finset.univ.filter fun u : HomologyPoint F ↦
          u ∉ (Kfin ×ˢ S IX).image mkPt ∧
            (⟨⟦a⟧⟩ : HomologyPoint F) ∈ homologySelfDual u).card =
        (Finset.univ.filter fun p : HomologyPoint F ↦
          p ∉ X ∧ p ∈ (⟨⟦a⟧⟩ : HomologyBlock F)).card := by
      congr 1; ext ⟨pq⟩; induction pq using Quotient.ind with | _ x =>
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, homologySelfDual, Equiv.coe_fn_mk,
        mem_homologyBlock_mk_iff, X]
      rw [show a.1.1 * x.1.1 + a.1.2 * x.1.2 = x.1.1 * a.1.1 + x.1.2 * a.1.2 by ring]
    rwa [← hcard_eq]
  have hinstH := isDivisibleSemiBiplane_homology F h2F
  let : IsSymmetricIncidenceType (HomologyPoint F) (HomologyBlock F)
      ((Fintype.card F ^ 2 - 1) / 2) (Fintype.card F) 2 := hinstH.toIsSymmetricIncidenceType
  have hv_le : (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℝ) ≤
      9 / 5 * (((q ^ 2 : ℕ) : ℝ) ^ 2 / ((2 : ℕ) : ℝ)) := by
    rw [hv_real]; push_cast; norm_num
    linarith only [show (0 : ℝ) ≤ (q : ℝ) ^ 4 by positivity]
  have hX_le : (X.card : ℝ) ≤ ((q ^ 2 : ℕ) : ℝ) ^ 2 / (10 * ((2 : ℕ) : ℝ)) := by
    have hnat : X.card * 20 ≤ (q ^ 2) ^ 2 := by
      rw [hX_card]
      have hdiv_le : q * (q ^ 2 - 1) / 4 * 20 ≤ 5 * (q * (q ^ 2 - 1)) := by omega
      calc q * (q ^ 2 - 1) / 4 * 20 ≤ 5 * (q * (q ^ 2 - 1)) := hdiv_le
        _ ≤ q * (q * (q ^ 2 - 1)) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ q * (q * q ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le (q ^ 2) 1))
        _ = (q ^ 2) ^ 2 := by ring
    have hr : (X.card : ℝ) * 20 ≤ ((q ^ 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
    push_cast at hr ⊢; norm_num; linarith only [hr]
  have hsis_le := edgeDominationNumber_le_card_sub_of_sis
    (P := HomologyPoint F) (L := HomologyBlock F)
    (v := (Fintype.card F ^ 2 - 1) / 2) (k := Fintype.card F) (lam := 2)
    (by simpa only [hF] using hv_le) (by rw [hF]; nlinarith only [hq11])
    hXY (by simpa only [hF] using hX_le)
    (by simpa only [hF] using hdegP) (by simpa only [hF] using hdegL)
  have hX_le_v : X.card ≤ (Fintype.card F ^ 2 - 1) / 2 := by
    rw [hX_card, hv_eq_q]
    have h1 : 2 * (q * (q ^ 2 - 1)) ≤ 4 * (q ^ 4 - 1) := by
      have hq11z : (11 : ℤ) ≤ q := by exact_mod_cast hq11
      have hq34 : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := pow_le_pow_right₀ (by omega) (by decide)
      zify [Nat.one_le_pow 2 q (by omega), Nat.one_le_pow 4 q (by omega)]
      nlinarith only [hq11z, hq34, show (q : ℤ) ^ 3 = (q : ℤ) * (q : ℤ) ^ 2 by ring]
    omega
  have hle_real : (edgeDominationNumber (HomologyPoint F) (HomologyBlock F) : ℝ) ≤
      ((q : ℝ) ^ 4 - 1) / 2 - (X.card : ℝ) := by
    have hcast : (((Fintype.card F ^ 2 - 1) / 2 - X.card : ℕ) : ℝ) =
        ((q : ℝ) ^ 4 - 1) / 2 - (X.card : ℝ) := by
      rw [Nat.cast_sub hX_le_v, hv_real]
    rw [← hcast]; exact Nat.cast_le.mpr hsis_le
  exact hle_real.trans_eq (by rw [hX_real])

/-- Concrete non-vacuity witness for `edgeDominationNumber_homologyInvolution_bounds` on
`GaloisField 11 2` (`q = 11` odd, `Fintype.card (GaloisField 11 2) = 11 ^ 2`). -/
theorem edgeDominationNumber_homologyInvolution_bounds_galoisField_witness
    (h11 : Fact (Nat.Prime 11) := ⟨by decide⟩) :
    let γ : ℝ := (edgeDominationNumber
      (InvolutionOrbitPoint (homologyInvolution (GaloisField 11 2)))
      (InvolutionOrbitLine (homologyInvolution (GaloisField 11 2))) : ℝ)
    ((11 : ℝ) ^ 4 - 1) / 2 - ((11 : ℝ) ^ 4 - 1) / (2 * 11 + 1) ≤ γ ∧
      γ ≤ ((11 : ℝ) ^ 4 - 1) / 2 - 11 * ((11 : ℝ) ^ 2 - 1) / 4 := by
  let := Fintype.ofFinite (GaloisField 11 2)
  have hF : Fintype.card (GaloisField 11 2) = 11 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 11 2 (by decide)]
  simpa only [Nat.cast_ofNat] using edgeDominationNumber_homologyInvolution_bounds
    (GaloisField 11 2) (by decide : Odd 11) (by decide : 11 ≤ 11) hF

end HomologySemiBiplane

end Papers.arxiv_2211_14339

end
