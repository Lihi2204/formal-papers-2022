module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, "On the Erd\H{o}s-Tuza-Valtr
   Conjecture", arXiv:2206.04260, https://arxiv.org/abs/2206.04260. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Position.Defs
public import PaperLib.Geometry.Convex.Position.ErdosSzekeres
public import PaperLib.Geometry.Convex.Position.Extremal
public import PaperLib.Geometry.Convex.Position.Hull
public import PaperLib.Geometry.Convex.Position.Slopes
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2206_04260.GonsAndConjectures

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Planar Realization Bridge for Combinatorial Configurations

This module establishes in Lean with standard axioms the geometric realization bridge between planar
`x`-distinct general-position point sets in `EuclideanSpace ℝ (Fin 2)` and combinatorial
configurations `Configuration V`:

1. **Planar point sets to configurations**: `planarToLex` embeds `EuclideanSpace ℝ (Fin 2)` into
   `ℝ ×ₗ ℝ`, and `planarConfig P` equips `P` with its induced 3-cap assignment, matching slope
   comparisons on ordered triples.
2. **Cap, cup, and convex polygon correspondences**: `IsPlanarCap` and `IsPlanarCup` match
   `Configuration.IsACap` and `Configuration.IsACup` in `planarConfig P`, weak and strong
   `(a, b)`-gons coincide, and convex `n`-gons match weak and strong `n`-gons.
3. **Isomorphisms, realizability, mirror symmetry, and extremal witnesses**:
   `Configuration.IsIsomorphic` and `Configuration.IsRealizable`, closure under restriction and
   mirror reflection (`planarReflectX`), weak-strong equivalence on realizable configurations, and
   extremal `Fin`-indexed realizable configurations.

## Main declarations

- `planarToLex`, `planarConfig`, `isOrderedCap3_planarConfig_iff`, `isOrderedCup3_planarConfig_iff`.
- `isPlanarCap_iff_isACap`, `isPlanarCup_iff_isACup`, `isWeakABGon_planarConfig_iff_isStrongABGon`.
- `hasWeakNGon_planarConfig_iff`, `hasStrongNGon_planarConfig_iff`.
- `Configuration.IsIsomorphic`, `Configuration.IsRealizable`, `planarReflectX`.
- `exists_realizable_capFree_cupFree`, `exists_realizable_weakNGonFree_capFree_cupFree`,
  `exists_realizable_weakNGonFree`, `etvStatement_of_configuration_bound`.

## Source correspondence

- Section `\label{sec:set}`: `planarConfig`, `Configuration.IsIsomorphic`,
  `Configuration.IsRealizable`, `planarReflectX`, `isIsomorphic_op_planarConfig_planarReflectX`,
  `Configuration.IsRealizable.op`, `Configuration.IsRealizable.isWeakABGon_iff_isStrongABGon`,
  `Configuration.IsRealizable.hasWeakNGon_iff_hasStrongNGon`.
- `\label{conj:es}`, `\label{thm:capcup}`: `exists_realizable_capFree_cupFree`,
  `exists_realizable_weakNGonFree_capFree_cupFree`, `exists_realizable_weakNGonFree`,
  `etvStatement_of_configuration_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_04260

private lemma mem_of_eq {α : Type*} {A B : Finset α} (h : A = B) {x : α} (hx : x ∈ A) : x ∈ B :=
  Eq.mp (congrArg (x ∈ ·) h) hx

private lemma finset_subset_triple {α : Type*} [DecidableEq α] {S : Finset α} {x y z : α}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : ({x, y, z} : Finset α) ⊆ S := by
  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> assumption

/-! ### Planar point sets to combinatorial configurations -/

section PlanarConfig

/-- Coordinate embedding sending `p : EuclideanSpace ℝ (Fin 2)` to `toLex (p 0, p 1)`. -/
def planarToLex : EuclideanSpace ℝ (Fin 2) ↪ ℝ ×ₗ ℝ where
  toFun p := toLex (p 0, p 1)
  inj' p q h := by
    have hpq : (p 0, p 1) = (q 0, q 1) := toLex.injective h
    ext i; fin_cases i; exacts [(Prod.mk.inj hpq).1, (Prod.mk.inj hpq).2]

@[simp, grind =] lemma planarToLex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarToLex p = toLex (p 0, p 1) := by rfl
@[grind =] lemma ofLex_planarToLex (p : EuclideanSpace ℝ (Fin 2)) :
    ofLex (planarToLex p) = (p 0, p 1) := by rfl

private noncomputable def lexToPlanarEmb : (ℝ ×ₗ ℝ) ↪ EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![(ofLex x).1, (ofLex x).2]
  inj' x y h := by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact ofLex.injective (Prod.ext h0 h1)

private lemma planarToLex_lexToPlanarEmb (x : ℝ ×ₗ ℝ) : planarToLex (lexToPlanarEmb x) = x :=
  toLex_ofLex x
private lemma lexToPlanarEmb_planarToLex (p : EuclideanSpace ℝ (Fin 2)) :
    lexToPlanarEmb (planarToLex p) = p := by ext i; fin_cases i <;> rfl
private lemma map_planarToLex_map_lexToPlanarEmb (C : Finset (ℝ ×ₗ ℝ)) :
    (C.map lexToPlanarEmb).map planarToLex = C := by
  ext x; simp only [Finset.mem_map]
  refine ⟨?_, fun hx ↦ ⟨lexToPlanarEmb x, ⟨x, hx, rfl⟩, planarToLex_lexToPlanarEmb x⟩⟩
  rintro ⟨_, ⟨y, hy, hy_eq⟩, hx_eq⟩; rw [← hx_eq, ← hy_eq, planarToLex_lexToPlanarEmb]; exact hy
private lemma map_lexToPlanarEmb_map_planarToLex (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    (A.map planarToLex).map lexToPlanarEmb = A := by
  ext p; simp only [Finset.mem_map]
  refine ⟨?_, fun hp ↦ ⟨planarToLex p, ⟨p, hp, rfl⟩, lexToPlanarEmb_planarToLex p⟩⟩
  rintro ⟨_, ⟨q, hq, hq_eq⟩, hp_eq⟩; rw [← hp_eq, ← hq_eq, lexToPlanarEmb_planarToLex]; exact hq
private lemma map_lexToPlanarEmb_subset_iff {C : Finset (ℝ ×ₗ ℝ)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} : C.map lexToPlanarEmb ⊆ P ↔ C ⊆ P.map planarToLex :=
  ⟨fun h ↦ map_planarToLex_map_lexToPlanarEmb C ▸ Finset.map_subset_map.mpr h,
   fun h ↦ map_lexToPlanarEmb_map_planarToLex P ▸ Finset.map_subset_map.mpr h⟩

private lemma planarToLex_lt_iff_of_injOn {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))))
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) :
    planarToLex p < planarToLex q ↔ p 0 < q 0 := by
  change toLex (p 0, p 1) < toLex (q 0, q 1) ↔ p 0 < q 0; rw [Prod.Lex.toLex_lt_toLex]
  exact ⟨fun h ↦ h.elim id fun ⟨h0, h1⟩ ↦
    absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (hinj hp hq h0)) h1.ne, Or.inl⟩
private lemma planarToLex_le_iff_of_injOn {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))))
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) :
    planarToLex p ≤ planarToLex q ↔ p 0 ≤ q 0 := by
  rw [← not_lt, planarToLex_lt_iff_of_injOn hinj hq hp, not_lt]
private lemma injOn_of_isPlanarGeneralPosition {P A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hAP : A ⊆ P) :
    Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hA := hP.subset hAP; rw [EuclideanSpace.isPlanarGeneralPosition_def] at hA; exact hA.2

/-- On planar `x`-distinct general-position `P`, `planarToLex p < planarToLex q ↔ p 0 < q 0`. -/
theorem planarToLex_lt_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hq : q ∈ P) : planarToLex p < planarToLex q ↔ p 0 < q 0 :=
  planarToLex_lt_iff_of_injOn (injOn_of_isPlanarGeneralPosition hP Finset.Subset.rfl) hp hq
/-- On planar `x`-distinct general-position `P`, `planarToLex p ≤ planarToLex q ↔ p 0 ≤ q 0`. -/
theorem planarToLex_le_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hq : q ∈ P) : planarToLex p ≤ planarToLex q ↔ p 0 ≤ q 0 :=
  planarToLex_le_iff_of_injOn (injOn_of_isPlanarGeneralPosition hP Finset.Subset.rfl) hp hq

/-- Combinatorial configuration induced by a finite planar point set `P`, ordering vertices via
`planarToLex` and taking 3-caps from `EuclideanSpace.IsPlanarCap 3`. -/
noncomputable def planarConfig (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Configuration (ℝ ×ₗ ℝ) where
  verts := P.map planarToLex
  isThreeCap T := ∃ A ⊆ P, A.map planarToLex = T ∧ EuclideanSpace.IsPlanarCap 3 A
  isThreeCap_subset_card := by
    rintro _ ⟨A, hAP, rfl, hcap⟩
    exact ⟨Finset.map_subset_map.mpr hAP,
      by rw [Finset.card_map, (EuclideanSpace.isPlanarCap_iff_planarSlope.mp hcap).1]⟩

@[simp, grind =] lemma planarConfig_verts (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarConfig P).verts = P.map planarToLex := by rfl
@[simp, grind =] lemma planarConfig_card (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarConfig P).card = P.card := by
  rw [Configuration.card_def, planarConfig_verts, Finset.card_map]
@[grind =] lemma planarConfig_isThreeCap_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (ℝ ×ₗ ℝ)} : (planarConfig P).isThreeCap T ↔
      ∃ A ⊆ P, A.map planarToLex = T ∧ EuclideanSpace.IsPlanarCap 3 A := by rfl
@[simp, grind =] lemma planarConfig_isThreeCap_map_iff {P A : Finset (EuclideanSpace ℝ (Fin 2))} :
    (planarConfig P).isThreeCap (A.map planarToLex) ↔ A ⊆ P ∧ EuclideanSpace.IsPlanarCap 3 A :=
  ⟨fun ⟨_, hA'P, hmap, hcap⟩ ↦ Finset.map_inj.mp hmap ▸ ⟨hA'P, hcap⟩,
   fun ⟨hAP, hcap⟩ ↦ ⟨A, hAP, rfl, hcap⟩⟩

/-- Restricting `planarConfig P` to the image of a subset `P' ⊆ P` recovers `planarConfig P'`. -/
lemma planarConfig_restrict_map {P P' : Finset (EuclideanSpace ℝ (Fin 2))} (hsub : P' ⊆ P) :
    (planarConfig P).restrict (P'.map planarToLex) = planarConfig P' := by
  ext T
  · rw [Configuration.restrict_verts, planarConfig_verts, planarConfig_verts,
      Finset.inter_eq_right.mpr (Finset.map_subset_map.mpr hsub)]
  · rw [Configuration.restrict_isThreeCap_iff, planarConfig_isThreeCap_iff,
      planarConfig_isThreeCap_iff]
    exact ⟨fun ⟨hT, A, _, hmap, hcap⟩ ↦ ⟨A, Finset.map_subset_map.mp (hmap ▸ hT), hmap, hcap⟩,
      fun ⟨A, hAP', hmap, hcap⟩ ↦
        ⟨hmap ▸ Finset.map_subset_map.mpr hAP', A, hAP'.trans hsub, hmap, hcap⟩⟩

private lemma map_planarToLex_triple (p q r : EuclideanSpace ℝ (Fin 2)) :
    ({planarToLex p, planarToLex q, planarToLex r} : Finset (ℝ ×ₗ ℝ)) =
      ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))).map planarToLex := by classical ext x; simp
private lemma map_planarToLex_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    ({planarToLex p, planarToLex q} : Finset (ℝ ×ₗ ℝ)) =
      ({p, q} : Finset (EuclideanSpace ℝ (Fin 2))).map planarToLex := by classical ext x; simp
private lemma card_planar_triple_of_lt {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
  classical
  have hpq_ne : p ≠ q := fun h ↦ hpq.ne (congrArg (fun z ↦ z 0) h)
  have hqr_ne : q ≠ r := fun h ↦ hqr.ne (congrArg (fun z ↦ z 0) h)
  have hpr_ne : p ≠ r := fun h ↦ (hpq.trans hqr).ne (congrArg (fun z ↦ z 0) h)
  rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hpr_ne]),
    Finset.card_insert_of_notMem (by simp [hqr_ne]), Finset.card_singleton]
private lemma injOn_planar_triple_of_lt {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    Set.InjOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical intro u hu v hv huv; dsimp only at huv
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | rfl | (exfalso; linarith)
private lemma eq_of_mem_planar_triple_lt {p q r u v w : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0)
    (hu : u ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hv : v ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hw : w ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))))
    (huv : u 0 < v 0) (hvw : v 0 < w 0) : u = p ∧ v = q ∧ w = r := by
  classical simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; linarith)

private lemma planarSlope_ne_of_isPlanarGeneralPosition {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    {p q r : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    EuclideanSpace.planarSlope p q ≠ EuclideanSpace.planarSlope q r := by
  classical rw [EuclideanSpace.isPlanarGeneralPosition_def] at hP
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {p, q, r}
  have hp_s : p ∈ s := Finset.mem_insert_self p _
  have hq_s : q ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hr_s : r ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
  let f : Fin 3 → s := ![⟨p, hp_s⟩, ⟨q, hq_s⟩, ⟨r, hr_s⟩]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval : (f i).1 0 = (f j).1 0 := congrArg (fun x : s ↦ x.1 0) hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hval <;> first | rfl | linarith
  have haf_s := PaperLib.EuclideanSpace.isInGeneralPositionSet_iff.mp hP.1 s
    (finset_subset_triple hp hq hr) Finset.card_le_three
  have hcomp : ((↑) : s → EuclideanSpace ℝ (Fin 2)) ∘ f = ![p, q, r] := by
    ext i k; fin_cases i <;> rfl
  exact (EuclideanSpace.affineIndependent_three_iff_planarSlope_ne hpq hqr).mp
    (hcomp ▸ haf_s.comp_embedding ⟨f, hf_inj⟩)

/-- Three points `p, q, r ∈ P` with `p 0 < q 0 < r 0` form an ordered 3-cap in `planarConfig P` if
and only if `planarSlope q r < planarSlope p q`. -/
theorem isOrderedCap3_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    (planarConfig P).IsOrderedCap3 (planarToLex p) (planarToLex q) (planarToLex r) ↔
      EuclideanSpace.planarSlope q r < EuclideanSpace.planarSlope p q := by
  classical
  rw [Configuration.isOrderedCap3_iff, planarConfig_verts, map_planarToLex_triple,
    planarConfig_isThreeCap_map_iff, EuclideanSpace.isPlanarCap_iff_planarSlope]
  have hp3 : p ∈ ({p, q, r} : Finset _) := Finset.mem_insert_self p _
  have hq3 : q ∈ ({p, q, r} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hr3 : r ∈ ({p, q, r} : Finset _) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
  refine ⟨fun h ↦ h.2.2.2.2.2.2.2.2 hp3 hq3 hr3 hpq hqr, fun hsl ↦
    ⟨Finset.mem_map_of_mem _ hp, Finset.mem_map_of_mem _ hq, Finset.mem_map_of_mem _ hr,
      (planarToLex_lt_iff hP hp hq).mpr hpq, (planarToLex_lt_iff hP hq hr).mpr hqr,
      finset_subset_triple hp hq hr, card_planar_triple_of_lt hpq hqr,
      injOn_planar_triple_of_lt hpq hqr, fun u hu v hv w hw huv hvw ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := eq_of_mem_planar_triple_lt hpq hqr hu hv hw huv hvw
        exact hsl⟩⟩

/-- Three points `p, q, r ∈ P` with `p 0 < q 0 < r 0` in planar `x`-distinct general position form
an ordered 3-cup in `planarConfig P` if and only if `planarSlope p q < planarSlope q r`. -/
theorem isOrderedCup3_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    (planarConfig P).IsOrderedCup3 (planarToLex p) (planarToLex q) (planarToLex r) ↔
      EuclideanSpace.planarSlope p q < EuclideanSpace.planarSlope q r := by
  have hp_mem := mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ hp)
  have hq_mem := mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ hq)
  have hr_mem := mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ hr)
  have hpq_lex : planarToLex p < planarToLex q := (planarToLex_lt_iff hP hp hq).mpr hpq
  have hqr_lex : planarToLex q < planarToLex r := (planarToLex_lt_iff hP hq hr).mpr hqr
  rw [(planarConfig P).isOrderedCup3_iff_not_isOrderedCap3 hp_mem hq_mem hr_mem hpq_lex hqr_lex,
    isOrderedCap3_planarConfig_iff hP hp hq hr hpq hqr, not_lt]
  have hne := planarSlope_ne_of_isPlanarGeneralPosition hP hp hq hr hpq hqr
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩

/-- For `B ⊆ P` in planar `x`-distinct general position, `B.map planarToLex` is a 3-cup of
`planarConfig P` if and only if `B` is a planar 3-cup. -/
lemma isThreeCup_planarConfig_map_iff {P B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hBP : B ⊆ P) :
    (planarConfig P).IsThreeCup (B.map planarToLex) ↔ EuclideanSpace.IsPlanarCup 3 B := by
  classical
  have hinjB := injOn_of_isPlanarGeneralPosition hP hBP
  rw [Configuration.isThreeCup_iff, planarConfig_verts, Finset.map_subset_map, Finset.card_map,
    planarConfig_isThreeCap_map_iff, EuclideanSpace.isPlanarCup_iff_planarSlope,
    EuclideanSpace.isPlanarCap_iff_planarSlope]
  constructor
  · rintro ⟨_, hcard, hnotcap⟩; refine ⟨hcard, hinjB, fun p hp q hq r hr hpq hqr ↦ ?_⟩
    have hB_eq : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) = B :=
      Finset.eq_of_subset_of_card_le (finset_subset_triple hp hq hr)
        (by rw [card_planar_triple_of_lt hpq hqr, hcard])
    by_contra hnot
    have hsl : EuclideanSpace.planarSlope q r < EuclideanSpace.planarSlope p q :=
      lt_of_le_of_ne (not_lt.mp hnot)
        (planarSlope_ne_of_isPlanarGeneralPosition hP (hBP hp) (hBP hq) (hBP hr) hpq hqr).symm
    refine hnotcap ⟨hBP, hcard, hinjB, fun u hu v hv w hw huv hvw ↦ ?_⟩
    rw [← hB_eq] at hu hv hw
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_mem_planar_triple_lt hpq hqr hu hv hw huv hvw; exact hsl
  · rintro ⟨hcard, _, hsl⟩; refine ⟨hBP, hcard, fun ⟨_, _, _, hcap_sl⟩ ↦ ?_⟩
    let e := (B.map planarToLex).orderEmbOfFin (by rw [Finset.card_map, hcard])
    have hmem : ∀ i : Fin 3, ∃ p ∈ B, planarToLex p = e i := fun i ↦
      Finset.mem_map.mp (Finset.orderEmbOfFin_mem _ _ i)
    choose pt hptB hpt_eq using hmem
    have h01 : pt 0 0 < pt 1 0 := (planarToLex_lt_iff hP (hBP (hptB 0)) (hBP (hptB 1))).mp
      (by rw [hpt_eq 0, hpt_eq 1]; exact e.lt_iff_lt.mpr Nat.zero_lt_one)
    have h12 : pt 1 0 < pt 2 0 := (planarToLex_lt_iff hP (hBP (hptB 1)) (hBP (hptB 2))).mp
      (by rw [hpt_eq 1, hpt_eq 2]; exact e.lt_iff_lt.mpr (Nat.lt_succ_self 1))
    exact lt_asymm (hsl (hptB 0) (hptB 1) (hptB 2) h01 h12)
      (hcap_sl (hptB 0) (hptB 1) (hptB 2) h01 h12)

end PlanarConfig

/-! ### Exact cap, cup, and freeness correspondences -/

section CapCupCorrespondence

private lemma isConsecutiveTriple_map_planarToLex_iff {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))))
    {p q r : EuclideanSpace ℝ (Fin 2)} :
    IsConsecutiveTriple (A.map planarToLex) (planarToLex p) (planarToLex q) (planarToLex r) ↔
      p ∈ A ∧ q ∈ A ∧ r ∈ A ∧ p 0 < q 0 ∧ q 0 < r 0 ∧
        (∀ w ∈ A, ¬ (p 0 < w 0 ∧ w 0 < q 0)) ∧ (∀ w ∈ A, ¬ (q 0 < w 0 ∧ w 0 < r 0)) := by
  rw [isConsecutiveTriple_iff]
  simp only [Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ and_congr_right fun hr ↦ ?_
  rw [planarToLex_lt_iff_of_injOn hinj hp hq, planarToLex_lt_iff_of_injOn hinj hq hr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · exact fun w hw ⟨hw1, hw2⟩ ↦ h1 (planarToLex w) ⟨w, hw, rfl⟩
      ⟨(planarToLex_lt_iff_of_injOn hinj hp hw).mpr hw1,
       (planarToLex_lt_iff_of_injOn hinj hw hq).mpr hw2⟩
  · exact fun w hw ⟨hw1, hw2⟩ ↦ h2 (planarToLex w) ⟨w, hw, rfl⟩
      ⟨(planarToLex_lt_iff_of_injOn hinj hq hw).mpr hw1,
       (planarToLex_lt_iff_of_injOn hinj hw hr).mpr hw2⟩
  · rintro _ ⟨w, hw, rfl⟩ ⟨hw1, hw2⟩
    exact h1 w hw ⟨(planarToLex_lt_iff_of_injOn hinj hp hw).mp hw1,
      (planarToLex_lt_iff_of_injOn hinj hw hq).mp hw2⟩
  · rintro _ ⟨w, hw, rfl⟩ ⟨hw1, hw2⟩
    exact h2 w hw ⟨(planarToLex_lt_iff_of_injOn hinj hq hw).mp hw1,
      (planarToLex_lt_iff_of_injOn hinj hw hr).mp hw2⟩

/-- Planar `a`-cap correspondence in `planarConfig P` for nonempty `A ⊆ P`. -/
theorem isPlanarCap_iff_isACap_of_nonempty {P A : Finset (EuclideanSpace ℝ (Fin 2))} {a : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hAP : A ⊆ P) (hne : A.Nonempty) :
    EuclideanSpace.IsPlanarCap a A ↔ (planarConfig P).IsACap a (A.map planarToLex) := by
  classical have hinjA := injOn_of_isPlanarGeneralPosition hP hAP
  rw [EuclideanSpace.isPlanarCap_iff_consecutive_planarSlope, Configuration.isACap_iff,
    Configuration.isCap_iff, planarConfig_verts, Finset.card_map]; constructor
  · rintro ⟨hcard, _, hconsec⟩
    refine ⟨⟨Finset.map_nonempty.mpr hne, Finset.map_subset_map.mpr hAP, fun x y z ht ↦ ?_⟩, hcard⟩
    obtain ⟨hx, hy, hz, _⟩ := isConsecutiveTriple_iff.mp ht
    rcases Finset.mem_map.mp hx with ⟨p, _, hp_eq⟩; rcases Finset.mem_map.mp hy with ⟨q, _, hq_eq⟩
    rcases Finset.mem_map.mp hz with ⟨r, _, hr_eq⟩; rw [← hp_eq, ← hq_eq, ← hr_eq] at ht ⊢
    obtain ⟨hp, hq, hr, hpq, hqr, hadj1, hadj2⟩ :=
      (isConsecutiveTriple_map_planarToLex_iff hinjA).mp ht
    exact ((isOrderedCap3_planarConfig_iff hP (hAP hp) (hAP hq) (hAP hr) hpq hqr).mpr
      (hconsec hp hq hr hpq hqr hadj1 hadj2) |> Configuration.isOrderedCap3_iff.mp).2.2.2.2.2
  · rintro ⟨⟨_, _, h3⟩, hcard⟩
    refine ⟨hcard, hinjA, fun p hp q hq r hr hpq hqr hadj1 hadj2 ↦ ?_⟩
    have ht := (isConsecutiveTriple_map_planarToLex_iff hinjA).mpr
      ⟨hp, hq, hr, hpq, hqr, hadj1, hadj2⟩
    exact (isOrderedCap3_planarConfig_iff hP (hAP hp) (hAP hq) (hAP hr) hpq hqr).mp
      (Configuration.isOrderedCap3_iff.mpr
        ⟨mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ (hAP hp)),
         mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ (hAP hq)),
         mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ (hAP hr)),
         (planarToLex_lt_iff hP (hAP hp) (hAP hq)).mpr hpq,
         (planarToLex_lt_iff hP (hAP hq) (hAP hr)).mpr hqr, h3 ht⟩)
/-- Planar `a`-cap correspondence in `planarConfig P` for `A ⊆ P` and `1 ≤ a`. -/
theorem isPlanarCap_iff_isACap {P A : Finset (EuclideanSpace ℝ (Fin 2))} {a : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hAP : A ⊆ P) (ha : 1 ≤ a) :
    EuclideanSpace.IsPlanarCap a A ↔ (planarConfig P).IsACap a (A.map planarToLex) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h.nonempty (by simp)⟩
    have hcard := (EuclideanSpace.isPlanarCap_iff_planarSlope.mp h).1; simp at hcard; omega
  · exact isPlanarCap_iff_isACap_of_nonempty hP hAP hne
/-- Planar `b`-cup correspondence in `planarConfig P` for nonempty `B ⊆ P`. -/
theorem isPlanarCup_iff_isACup_of_nonempty {P B : Finset (EuclideanSpace ℝ (Fin 2))} {b : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hBP : B ⊆ P) (hne : B.Nonempty) :
    EuclideanSpace.IsPlanarCup b B ↔ (planarConfig P).IsACup b (B.map planarToLex) := by
  classical have hinjB := injOn_of_isPlanarGeneralPosition hP hBP
  rw [EuclideanSpace.isPlanarCup_iff_consecutive_planarSlope, Configuration.isACup_iff,
    Configuration.isCup_iff, planarConfig_verts, Finset.card_map]; constructor
  · rintro ⟨hcard, _, hconsec⟩
    refine ⟨⟨Finset.map_nonempty.mpr hne, Finset.map_subset_map.mpr hBP, fun x y z ht ↦ ?_⟩, hcard⟩
    obtain ⟨hx, hy, hz, _⟩ := isConsecutiveTriple_iff.mp ht
    rcases Finset.mem_map.mp hx with ⟨p, _, hp_eq⟩; rcases Finset.mem_map.mp hy with ⟨q, _, hq_eq⟩
    rcases Finset.mem_map.mp hz with ⟨r, _, hr_eq⟩; rw [← hp_eq, ← hq_eq, ← hr_eq] at ht ⊢
    obtain ⟨hp, hq, hr, hpq, hqr, hadj1, hadj2⟩ :=
      (isConsecutiveTriple_map_planarToLex_iff hinjB).mp ht
    exact ((isOrderedCup3_planarConfig_iff hP (hBP hp) (hBP hq) (hBP hr) hpq hqr).mpr
      (hconsec hp hq hr hpq hqr hadj1 hadj2) |> Configuration.isOrderedCup3_iff.mp).2.2.2.2.2
  · rintro ⟨⟨_, _, h3⟩, hcard⟩
    refine ⟨hcard, hinjB, fun p hp q hq r hr hpq hqr hadj1 hadj2 ↦ ?_⟩
    have ht := (isConsecutiveTriple_map_planarToLex_iff hinjB).mpr
      ⟨hp, hq, hr, hpq, hqr, hadj1, hadj2⟩
    exact (isOrderedCup3_planarConfig_iff hP (hBP hp) (hBP hq) (hBP hr) hpq hqr).mp
      (Configuration.isOrderedCup3_iff.mpr
        ⟨mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ (hBP hp)),
         mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ (hBP hq)),
         mem_of_eq (planarConfig_verts P).symm (Finset.mem_map_of_mem _ (hBP hr)),
         (planarToLex_lt_iff hP (hBP hp) (hBP hq)).mpr hpq,
         (planarToLex_lt_iff hP (hBP hq) (hBP hr)).mpr hqr, h3 ht⟩)
/-- Planar `b`-cup correspondence in `planarConfig P` for `B ⊆ P` and `1 ≤ b`. -/
theorem isPlanarCup_iff_isACup {P B : Finset (EuclideanSpace ℝ (Fin 2))} {b : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hBP : B ⊆ P) (hb : 1 ≤ b) :
    EuclideanSpace.IsPlanarCup b B ↔ (planarConfig P).IsACup b (B.map planarToLex) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h.nonempty (by simp)⟩
    have hcard := (EuclideanSpace.isPlanarCup_iff_planarSlope.mp h).1; simp at hcard; omega
  · exact isPlanarCup_iff_isACup_of_nonempty hP hBP hne

/-- `a`-cap existence correspondence in `planarConfig P` (`1 ≤ a`). -/
theorem exists_isACap_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {a : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (ha : 1 ≤ a) :
    (∃ C, (planarConfig P).IsACap a C) ↔ EuclideanSpace.HasPlanarCap a P := by
  rw [EuclideanSpace.hasPlanarCap_def]
  refine ⟨?_, fun ⟨A, hAP, hA⟩ ↦ ⟨A.map planarToLex, (isPlanarCap_iff_isACap hP hAP ha).mp hA⟩⟩
  rintro ⟨C, hC⟩; let A := C.map lexToPlanarEmb
  have hAP : A ⊆ P := map_lexToPlanarEmb_subset_iff.mpr (planarConfig_verts P ▸ hC.subset)
  exact ⟨A, hAP, (isPlanarCap_iff_isACap hP hAP ha).mpr
    ((map_planarToLex_map_lexToPlanarEmb C).symm ▸ hC)⟩
/-- `b`-cup existence correspondence in `planarConfig P` (`1 ≤ b`). -/
theorem exists_isACup_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {b : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hb : 1 ≤ b) :
    (∃ C, (planarConfig P).IsACup b C) ↔ EuclideanSpace.HasPlanarCup b P := by
  rw [EuclideanSpace.hasPlanarCup_def]
  refine ⟨?_, fun ⟨B, hBP, hB⟩ ↦ ⟨B.map planarToLex, (isPlanarCup_iff_isACup hP hBP hb).mp hB⟩⟩
  rintro ⟨C, hC⟩; let B := C.map lexToPlanarEmb
  have hBP : B ⊆ P := map_lexToPlanarEmb_subset_iff.mpr (planarConfig_verts P ▸ hC.subset)
  exact ⟨B, hBP, (isPlanarCup_iff_isACup hP hBP hb).mpr
    ((map_planarToLex_map_lexToPlanarEmb C).symm ▸ hC)⟩
/-- `planarConfig P` is `a`-cap free (`1 ≤ a`) iff `P` has no planar `a`-cap. -/
theorem isCapFree_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {a : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (ha : 1 ≤ a) :
    (planarConfig P).IsCapFree a ↔ ¬ EuclideanSpace.HasPlanarCap a P := by
  rw [Configuration.isCapFree_iff, exists_isACap_planarConfig_iff hP ha]
/-- `planarConfig P` is `b`-cup free (`1 ≤ b`) iff `P` has no planar `b`-cup. -/
theorem isCupFree_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {b : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hb : 1 ≤ b) :
    (planarConfig P).IsCupFree b ↔ ¬ EuclideanSpace.HasPlanarCup b P := by
  rw [Configuration.isCupFree_iff, exists_isACup_planarConfig_iff hP hb]

private lemma min'_max'_map_planarToLex_iff {P A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hAP : A ⊆ P)
    {p_min p_max : EuclideanSpace ℝ (Fin 2)} :
    (∃ hne : (A.map planarToLex).Nonempty,
        (A.map planarToLex).min' hne = planarToLex p_min ∧
        (A.map planarToLex).max' hne = planarToLex p_max) ↔
      p_min ∈ A ∧ p_max ∈ A ∧ ∀ p ∈ A, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0 := by
  constructor
  · rintro ⟨hne, hmin, hmax⟩
    rcases Finset.mem_map.mp (hmin ▸ Finset.min'_mem _ hne) with ⟨q₁, hq₁, heq₁⟩
    rcases Finset.mem_map.mp (hmax ▸ Finset.max'_mem _ hne) with ⟨q₂, hq₂, heq₂⟩
    have hp_minA : p_min ∈ A := planarToLex.injective heq₁ ▸ hq₁
    have hp_maxA : p_max ∈ A := planarToLex.injective heq₂ ▸ hq₂
    exact ⟨hp_minA, hp_maxA, fun p hp ↦
      ⟨(planarToLex_le_iff hP (hAP hp_minA) (hAP hp)).mp
         (hmin ▸ Finset.min'_le _ _ (Finset.mem_map_of_mem _ hp)),
       (planarToLex_le_iff hP (hAP hp) (hAP hp_maxA)).mp
         (hmax ▸ Finset.le_max' _ _ (Finset.mem_map_of_mem _ hp))⟩⟩
  · rintro ⟨hp_minA, hp_maxA, hbounds⟩
    have hne : (A.map planarToLex).Nonempty := Finset.map_nonempty.mpr ⟨p_min, hp_minA⟩
    refine ⟨hne, (Finset.min'_eq_iff _ hne _).mpr ⟨Finset.mem_map_of_mem _ hp_minA, ?_⟩,
      (Finset.max'_eq_iff _ hne _).mpr ⟨Finset.mem_map_of_mem _ hp_maxA, ?_⟩⟩ <;>
      (intro y hy; rcases Finset.mem_map.mp hy with ⟨p, hp, rfl⟩)
    · exact (planarToLex_le_iff hP (hAP hp_minA) (hAP hp)).mpr (hbounds p hp).1
    · exact (planarToLex_le_iff hP (hAP hp) (hAP hp_maxA)).mpr (hbounds p hp).2

/-- Endpoint characterization of `IsCapFromTo` in `planarConfig P` via extreme `x`-coordinates. -/
lemma isCapFromTo_planarConfig_map_iff {P A : Finset (EuclideanSpace ℝ (Fin 2))} {a : ℕ}
    {p_min p_max : EuclideanSpace ℝ (Fin 2)} (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    (hAP : A ⊆ P) :
    (planarConfig P).IsCapFromTo a (planarToLex p_min) (planarToLex p_max) (A.map planarToLex) ↔
      EuclideanSpace.IsPlanarCap a A ∧ p_min ∈ A ∧ p_max ∈ A ∧
        ∀ p ∈ A, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0 := by
  rw [Configuration.isCapFromTo_iff, min'_max'_map_planarToLex_iff hP hAP]
  exact ⟨fun ⟨hcap, hmin, hmax, hb⟩ ↦
      ⟨(isPlanarCap_iff_isACap_of_nonempty hP hAP ⟨p_min, hmin⟩).mpr hcap, hmin, hmax, hb⟩,
    fun ⟨hcap, hmin, hmax, hb⟩ ↦
      ⟨(isPlanarCap_iff_isACap_of_nonempty hP hAP ⟨p_min, hmin⟩).mp hcap, hmin, hmax, hb⟩⟩
/-- Endpoint characterization of `IsCupFromTo` in `planarConfig P` via extreme `x`-coordinates. -/
lemma isCupFromTo_planarConfig_map_iff {P B : Finset (EuclideanSpace ℝ (Fin 2))} {b : ℕ}
    {p_min p_max : EuclideanSpace ℝ (Fin 2)} (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    (hBP : B ⊆ P) :
    (planarConfig P).IsCupFromTo b (planarToLex p_min) (planarToLex p_max) (B.map planarToLex) ↔
      EuclideanSpace.IsPlanarCup b B ∧ p_min ∈ B ∧ p_max ∈ B ∧
        ∀ p ∈ B, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0 := by
  rw [Configuration.isCupFromTo_iff, min'_max'_map_planarToLex_iff hP hBP]
  exact ⟨fun ⟨hcup, hmin, hmax, hb⟩ ↦
      ⟨(isPlanarCup_iff_isACup_of_nonempty hP hBP ⟨p_min, hmin⟩).mpr hcup, hmin, hmax, hb⟩,
    fun ⟨hcup, hmin, hmax, hb⟩ ↦
      ⟨(isPlanarCup_iff_isACup_of_nonempty hP hBP ⟨p_min, hmin⟩).mp hcup, hmin, hmax, hb⟩⟩

end CapCupCorrespondence

/-! ### Weak vs strong `(a, b)`-gons and convex `n`-gon correspondence -/

section GonCorrespondence

private lemma eq_singleton_of_min'_eq_max' {V : Type*} [LinearOrder V] {C : Finset V} {x : V}
    (hne : C.Nonempty) (hmin : C.min' hne = x) (hmax : C.max' hne = x) : C = {x} := by
  ext z; simp only [Finset.mem_singleton]
  exact ⟨fun hz ↦ le_antisymm (hmax ▸ C.le_max' z hz) (hmin ▸ C.min'_le z hz),
    fun h ↦ h ▸ hmin ▸ C.min'_mem hne⟩

private lemma map_planarToLex_inter (A₁ A₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
    A₁.map planarToLex ∩ A₂.map planarToLex = (A₁ ∩ A₂).map planarToLex := by
  classical ext z; simp only [Finset.mem_inter, Finset.mem_map]
  exact ⟨fun ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ ↦
      ⟨p, ⟨hp, planarToLex.injective (hpz.trans hqz.symm) ▸ hq⟩, hpz⟩,
    fun ⟨p, ⟨hp₁, hp₂⟩, hpz⟩ ↦ ⟨⟨p, hp₁, hpz⟩, ⟨p, hp₂, hpz⟩⟩⟩

private lemma cap_cup_planar_of_fromTo {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) {a b : ℕ} {x y : ℝ ×ₗ ℝ}
    {C₁ C₂ : Finset (ℝ ×ₗ ℝ)} (hxy : x < y)
    (h₁ : (planarConfig P).IsCapFromTo a x y C₁) (h₂ : (planarConfig P).IsCupFromTo b x y C₂) :
    let A₁ := C₁.map lexToPlanarEmb; let A₂ := C₂.map lexToPlanarEmb
    A₁ ⊆ P ∧ A₂ ⊆ P ∧ A₁ ∩ A₂ = {lexToPlanarEmb x, lexToPlanarEmb y} ∧
      (A₁ ∪ A₂).card = a + b - 2 ∧ EuclideanSpace.IsInConvexPositionSet (A₁ ∪ A₂) := by
  classical
  let A₁ := C₁.map lexToPlanarEmb; let A₂ := C₂.map lexToPlanarEmb
  let p_min := lexToPlanarEmb x; let p_max := lexToPlanarEmb y
  have hA₁P : A₁ ⊆ P := map_lexToPlanarEmb_subset_iff.mpr (planarConfig_verts P ▸ h₁.isACap.subset)
  have hA₂P : A₂ ⊆ P := map_lexToPlanarEmb_subset_iff.mpr (planarConfig_verts P ▸ h₂.isACup.subset)
  have h₁_map : (planarConfig P).IsCapFromTo a (planarToLex p_min) (planarToLex p_max)
      (A₁.map planarToLex) := by
    rw [map_planarToLex_map_lexToPlanarEmb, planarToLex_lexToPlanarEmb, planarToLex_lexToPlanarEmb]
    exact h₁
  have h₂_map : (planarConfig P).IsCupFromTo b (planarToLex p_min) (planarToLex p_max)
      (A₂.map planarToLex) := by
    rw [map_planarToLex_map_lexToPlanarEmb, planarToLex_lexToPlanarEmb, planarToLex_lexToPlanarEmb]
    exact h₂
  obtain ⟨hcap₁, hmin₁, hmax₁, hle₁⟩ := (isCapFromTo_planarConfig_map_iff hP hA₁P).mp h₁_map
  obtain ⟨hcup₂, hmin₂, hmax₂, hle₂⟩ := (isCupFromTo_planarConfig_map_iff hP hA₂P).mp h₂_map
  have hlt_lex : planarToLex p_min < planarToLex p_max := by
    rw [planarToLex_lexToPlanarEmb, planarToLex_lexToPlanarEmb]; exact hxy
  have hminmax := (planarToLex_lt_iff hP (hA₁P hmin₁) (hA₁P hmax₁)).mp hlt_lex
  obtain ⟨hinter, hcard, hconv⟩ := EuclideanSpace.isInConvexPositionSet_union_of_cap_cup
    hcap₁ hcup₂ hmin₁ hmax₁ hmin₂ hmax₂ hminmax hle₁ hle₂
  exact ⟨hA₁P, hA₂P, hinter, hcard, hconv⟩

/-- In `planarConfig P` for `P` in planar `x`-distinct general position, weak and strong
`(a, b)`-gons coincide identically for all `a, b` and subsets `C₁, C₂`. -/
theorem isWeakABGon_planarConfig_iff_isStrongABGon {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (a b : ℕ) (C₁ C₂ : Finset (ℝ ×ₗ ℝ)) :
    (planarConfig P).IsWeakABGon a b C₁ C₂ ↔ (planarConfig P).IsStrongABGon a b C₁ C₂ := by
  refine ⟨?_, Configuration.IsStrongABGon.isWeakABGon⟩
  rw [Configuration.isWeakABGon_iff, Configuration.isStrongABGon_iff]
  rintro ⟨x, y, h₁, h₂⟩; refine ⟨x, y, h₁, h₂, ?_⟩
  rcases eq_or_lt_of_le h₁.le with rfl | hxy
  · rcases (Configuration.isCapFromTo_iff.mp h₁).2 with ⟨hne₁, hmin₁, hmax₁⟩
    rcases (Configuration.isCupFromTo_iff.mp h₂).2 with ⟨hne₂, hmin₂, hmax₂⟩
    rw [eq_singleton_of_min'_eq_max' hne₁ hmin₁ hmax₁,
      eq_singleton_of_min'_eq_max' hne₂ hmin₂ hmax₂]
    ext z; simp
  · obtain ⟨_, _, hinter, _, _⟩ := cap_cup_planar_of_fromTo hP hxy h₁ h₂
    rw [← map_planarToLex_map_lexToPlanarEmb C₁, ← map_planarToLex_map_lexToPlanarEmb C₂,
      map_planarToLex_inter, hinter, ← map_planarToLex_pair,
      planarToLex_lexToPlanarEmb, planarToLex_lexToPlanarEmb]

/-- Equivalence of `HasWeakABGon` and `HasStrongABGon` in `planarConfig P`. -/
theorem hasWeakABGon_planarConfig_iff_hasStrongABGon {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (a b : ℕ) :
    (planarConfig P).HasWeakABGon a b ↔ (planarConfig P).HasStrongABGon a b :=
  Configuration.hasWeakABGon_iff.trans ((exists_congr fun C₁ ↦ exists_congr fun C₂ ↦
    isWeakABGon_planarConfig_iff_isStrongABGon hP a b C₁ C₂).trans
      Configuration.hasStrongABGon_iff.symm)
/-- Equivalence of `IsWeakNGon` and `IsStrongNGon` in `planarConfig P`. -/
theorem isWeakNGon_planarConfig_iff_isStrongNGon {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (n : ℕ) (C₁ C₂ : Finset (ℝ ×ₗ ℝ)) :
    (planarConfig P).IsWeakNGon n C₁ C₂ ↔ (planarConfig P).IsStrongNGon n C₁ C₂ :=
  Configuration.isWeakNGon_iff.trans ((exists_congr fun a ↦ exists_congr fun b ↦
    and_congr_right fun _ ↦ isWeakABGon_planarConfig_iff_isStrongABGon hP a b C₁ C₂).trans
      Configuration.isStrongNGon_iff.symm)
/-- Equivalence of `HasWeakNGon` and `HasStrongNGon` in `planarConfig P`. -/
theorem hasWeakNGon_planarConfig_iff_hasStrongNGon {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (n : ℕ) :
    (planarConfig P).HasWeakNGon n ↔ (planarConfig P).HasStrongNGon n :=
  Configuration.hasWeakNGon_iff.trans ((exists_congr fun C₁ ↦ exists_congr fun C₂ ↦
    isWeakNGon_planarConfig_iff_isStrongNGon hP n C₁ C₂).trans
      Configuration.hasStrongNGon_iff.symm)
/-- Equivalence of `IsWeakNGonFree` and `IsStrongNGonFree` in `planarConfig P`. -/
theorem isWeakNGonFree_planarConfig_iff_isStrongNGonFree {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (n : ℕ) :
    (planarConfig P).IsWeakNGonFree n ↔ (planarConfig P).IsStrongNGonFree n :=
  (Configuration.isWeakNGonFree_iff.trans
    (not_congr (hasWeakNGon_planarConfig_iff_hasStrongNGon hP n))).trans
      Configuration.isStrongNGonFree_iff.symm

/-- For `2 ≤ n` and `P` in planar `x`-distinct general position, `planarConfig P` contains a strong
`n`-gon iff `P` contains an `n`-element subset in convex position. -/
theorem hasStrongNGon_planarConfig_iff_of_two_le {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 2 ≤ n) :
    (planarConfig P).HasStrongNGon n ↔ EuclideanSpace.HasPlanarNGon n P := by
  classical rw [EuclideanSpace.hasPlanarNGon_def]; constructor
  · rw [Configuration.hasStrongNGon_iff]; rintro ⟨C₁, C₂, hstrong⟩
    rcases Configuration.isStrongNGon_iff.mp hstrong with ⟨a, b, hab, hg⟩
    rcases Configuration.isStrongABGon_iff.mp hg with ⟨x, y, h₁, h₂, _⟩
    have hxy : x < y := by
      refine lt_of_le_of_ne h₁.le ?_; rintro rfl
      rcases (Configuration.isCapFromTo_iff.mp h₁).2 with ⟨hne₁, hmin₁, hmax₁⟩
      rcases (Configuration.isCupFromTo_iff.mp h₂).2 with ⟨hne₂, hmin₂, hmax₂⟩
      have hc1 : a = 1 := by
        rw [← h₁.card_eq, eq_singleton_of_min'_eq_max' hne₁ hmin₁ hmax₁, Finset.card_singleton]
      have hc2 : b = 1 := by
        rw [← h₂.card_eq, eq_singleton_of_min'_eq_max' hne₂ hmin₂ hmax₂, Finset.card_singleton]
      omega
    obtain ⟨hA₁P, hA₂P, _, hcard_u, hconv_u⟩ := cap_cup_planar_of_fromTo hP hxy h₁ h₂
    exact ⟨_, Finset.union_subset hA₁P hA₂P, by omega, hconv_u⟩
  · rintro ⟨Q, hQP, hQcard, hQconv⟩
    by_cases hn2 : n = 2
    · subst hn2; obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hQcard
      have hp_mem := mem_of_eq (planarConfig_verts P).symm
        (Finset.mem_map_of_mem _ (hQP (Finset.mem_insert_self p _)))
      have hq_mem := mem_of_eq (planarConfig_verts P).symm
        (Finset.mem_map_of_mem _ (hQP (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))))
      rcases lt_or_gt_of_ne (planarToLex.injective.ne hpq) with hlt | hgt
      · exact ((planarConfig P).isACap_two_pair hp_mem hq_mem hlt).hasStrongNGon le_rfl
      · exact ((planarConfig P).isACap_two_pair hq_mem hp_mem hgt).hasStrongNGon le_rfl
    · have hinjQ := injOn_of_isPlanarGeneralPosition hP hQP
      obtain ⟨a, b, A₁, A₂, p_min, p_max, _, _, hsum, hcap₁, hcup₂, hunion, hinter,
        _, _, _, hbounds⟩ :=
        (EuclideanSpace.isInConvexPositionSet_iff_exists_cap_cup hinjQ (by omega)).mp hQconv
      have hA₁Q : A₁ ⊆ Q := hunion ▸ Finset.subset_union_left
      have hA₂Q : A₂ ⊆ Q := hunion ▸ Finset.subset_union_right
      have hmin_inter : p_min ∈ A₁ ∩ A₂ := hinter ▸ Finset.mem_insert_self p_min _
      have hmax_inter : p_max ∈ A₁ ∩ A₂ :=
        hinter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p_max)
      have h₁ := (isCapFromTo_planarConfig_map_iff hP (hA₁Q.trans hQP)).mpr
        ⟨hcap₁, (Finset.mem_inter.mp hmin_inter).1, (Finset.mem_inter.mp hmax_inter).1,
         fun p hp ↦ hbounds p (hA₁Q hp)⟩
      have h₂ := (isCupFromTo_planarConfig_map_iff hP (hA₂Q.trans hQP)).mpr
        ⟨hcup₂, (Finset.mem_inter.mp hmin_inter).2, (Finset.mem_inter.mp hmax_inter).2,
         fun p hp ↦ hbounds p (hA₂Q hp)⟩
      have hinter_map : A₁.map planarToLex ∩ A₂.map planarToLex =
          {planarToLex p_min, planarToLex p_max} := by
        rw [map_planarToLex_inter, hinter, map_planarToLex_pair]
      exact Configuration.hasStrongNGon_iff.mpr ⟨A₁.map planarToLex, A₂.map planarToLex,
        Configuration.isStrongNGon_iff.mpr ⟨a, b, hQcard ▸ hsum,
          Configuration.isStrongABGon_iff.mpr ⟨planarToLex p_min, planarToLex p_max,
            h₁, h₂, hinter_map⟩⟩⟩

/-- Strong `n`-gon correspondence in `planarConfig P` (`3 ≤ n`). -/
theorem hasStrongNGon_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 3 ≤ n) :
    (planarConfig P).HasStrongNGon n ↔ EuclideanSpace.HasPlanarNGon n P :=
  hasStrongNGon_planarConfig_iff_of_two_le hP (by omega)
/-- Weak `n`-gon correspondence in `planarConfig P` (`2 ≤ n`). -/
theorem hasWeakNGon_planarConfig_iff_of_two_le {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 2 ≤ n) :
    (planarConfig P).HasWeakNGon n ↔ EuclideanSpace.HasPlanarNGon n P :=
  (hasWeakNGon_planarConfig_iff_hasStrongNGon hP n).trans
    (hasStrongNGon_planarConfig_iff_of_two_le hP hn)
/-- Weak `n`-gon correspondence in `planarConfig P` (`3 ≤ n`). -/
theorem hasWeakNGon_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 3 ≤ n) :
    (planarConfig P).HasWeakNGon n ↔ EuclideanSpace.HasPlanarNGon n P :=
  hasWeakNGon_planarConfig_iff_of_two_le hP (by omega)
/-- Weak `n`-gon freeness correspondence in `planarConfig P` (`2 ≤ n`). -/
theorem isWeakNGonFree_planarConfig_iff_of_two_le {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 2 ≤ n) :
    (planarConfig P).IsWeakNGonFree n ↔ ¬ EuclideanSpace.HasPlanarNGon n P := by
  rw [Configuration.isWeakNGonFree_iff, hasWeakNGon_planarConfig_iff_of_two_le hP hn]
/-- Weak `n`-gon freeness correspondence in `planarConfig P` (`3 ≤ n`). -/
theorem isWeakNGonFree_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 3 ≤ n) :
    (planarConfig P).IsWeakNGonFree n ↔ ¬ EuclideanSpace.HasPlanarNGon n P :=
  isWeakNGonFree_planarConfig_iff_of_two_le hP (by omega)
/-- Strong `n`-gon freeness correspondence in `planarConfig P` (`3 ≤ n`). -/
theorem isStrongNGonFree_planarConfig_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) (hn : 3 ≤ n) :
    (planarConfig P).IsStrongNGonFree n ↔ ¬ EuclideanSpace.HasPlanarNGon n P := by
  rw [← isWeakNGonFree_planarConfig_iff_isStrongNGonFree hP n,
    isWeakNGonFree_planarConfig_iff hP hn]

end GonCorrespondence

/-! ### Configuration isomorphisms -/

section ConfigurationIsomorphism

variable {V W U : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-- Transport a finite set `C : Finset V` along an order isomorphism
`e : {v // v ∈ A} ≃o {w // w ∈ B}` between vertex subtypes, mapping `{v ∈ A | v ∈ C}` into `B`. -/
def transportFinset {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) (C : Finset V) : Finset W :=
  (A.attach.filter fun v ↦ v.1 ∈ C).map ⟨fun v ↦ (e v).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩

@[simp, grind =] lemma mem_transportFinset_iff {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} {w : W} :
    w ∈ transportFinset e C ↔ ∃ (v : V) (hv : v ∈ A), v ∈ C ∧ (e ⟨v, hv⟩).1 = w := by
  simp only [transportFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨v, hvA, hvC, heq⟩ ↦ ⟨v, hvA, hvC, heq⟩, fun ⟨v, hvA, hvC, heq⟩ ↦ ⟨v, hvA, hvC, heq⟩⟩
lemma apply_mem_transportFinset_iff {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (v : {v // v ∈ A}) :
    (e v).1 ∈ transportFinset e C ↔ v.1 ∈ C := by
  rw [mem_transportFinset_iff]
  exact ⟨fun ⟨_, _, huC, heq⟩ ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)) ▸ huC,
    fun hvC ↦ ⟨v.1, v.2, hvC, rfl⟩⟩
lemma transportFinset_subset {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) (C : Finset V) : transportFinset e C ⊆ B := by
  intro w hw; rcases (mem_transportFinset_iff e).mp hw with ⟨v, hvA, _, rfl⟩; exact (e ⟨v, hvA⟩).2
lemma transportFinset_refl {A C : Finset V} (hC : C ⊆ A) :
    transportFinset (OrderIso.refl {v // v ∈ A}) C = C := by
  ext v; rw [mem_transportFinset_iff]
  exact ⟨fun ⟨_, _, huC, heq⟩ ↦ heq ▸ huC, fun hvC ↦ ⟨v, hC hvC, hvC, rfl⟩⟩
lemma transportFinset_trans {A₁ : Finset V} {A₂ : Finset W} {A₃ : Finset U}
    (e₁ : {v // v ∈ A₁} ≃o {w // w ∈ A₂}) (e₂ : {w // w ∈ A₂} ≃o {u // u ∈ A₃}) (C : Finset V) :
    transportFinset (e₁.trans e₂) C = transportFinset e₂ (transportFinset e₁ C) := by
  ext u; simp only [mem_transportFinset_iff, OrderIso.trans_apply]
  refine ⟨fun ⟨v, hvA, hvC, heq⟩ ↦ ⟨(e₁ ⟨v, hvA⟩).1, (e₁ ⟨v, hvA⟩).2, ⟨v, hvA, hvC, rfl⟩, heq⟩, ?_⟩
  rintro ⟨w, hwA, ⟨v, hvA, hvC, he₁⟩, he₂⟩
  have hw_eq : e₁ ⟨v, hvA⟩ = ⟨w, hwA⟩ := Subtype.ext he₁
  exact ⟨v, hvA, hvC, hw_eq.symm ▸ he₂⟩
lemma transportFinset_symm {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A) :
    transportFinset e.symm (transportFinset e C) = C := by
  rw [← transportFinset_trans, OrderIso.self_trans_symm, transportFinset_refl hC]
lemma card_transportFinset {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A) :
    (transportFinset e C).card = C.card := by
  symm
  refine Finset.card_bij (fun v hv ↦ (e ⟨v, hC hv⟩).1)
    (fun v hv ↦ (apply_mem_transportFinset_iff e ⟨v, hC hv⟩).mpr hv)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h))) fun w hw ↦ ?_
  rcases (mem_transportFinset_iff e).mp hw with ⟨v, _, hvC, rfl⟩; exact ⟨v, hvC, rfl⟩
lemma nonempty_transportFinset_iff {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A) :
    (transportFinset e C).Nonempty ↔ C.Nonempty := by
  rw [← Finset.card_pos, card_transportFinset e hC, Finset.card_pos]
lemma transportFinset_inter {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) (C₁ C₂ : Finset V) :
    transportFinset e (C₁ ∩ C₂) = transportFinset e C₁ ∩ transportFinset e C₂ := by
  ext w; simp only [Finset.mem_inter, mem_transportFinset_iff]
  refine ⟨fun ⟨v, hvA, ⟨hv₁, hv₂⟩, heq⟩ ↦ ⟨⟨v, hvA, hv₁, heq⟩, ⟨v, hvA, hv₂, heq⟩⟩, ?_⟩
  rintro ⟨⟨v₁, hv₁A, hv₁, he₁⟩, ⟨v₂, hv₂A, hv₂, he₂⟩⟩
  have hv_eq : v₁ = v₂ := congrArg Subtype.val (e.injective (Subtype.ext (he₁.trans he₂.symm)))
  subst hv_eq; exact ⟨v₁, hv₁A, ⟨hv₁, hv₂⟩, he₁⟩

private lemma transportFinset_pair {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    transportFinset e {x, y} = {(e ⟨x, hx⟩).1, (e ⟨y, hy⟩).1} := by
  ext w; simp only [mem_transportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl | rfl, rfl⟩; exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl); exacts [⟨x, hx, .inl rfl, rfl⟩, ⟨y, hy, .inr rfl, rfl⟩]
private lemma transportFinset_triple {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    transportFinset e {x, y, z} = {(e ⟨x, hx⟩).1, (e ⟨y, hy⟩).1, (e ⟨z, hz⟩).1} := by
  ext w; simp only [mem_transportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl | rfl | rfl, rfl⟩; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨x, hx, .inl rfl, rfl⟩, ⟨y, hy, .inr (.inl rfl), rfl⟩,
      ⟨z, hz, .inr (.inr rfl), rfl⟩]
private lemma min'_transportFinset {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A) (hne : C.Nonempty) :
    (transportFinset e C).min' ((nonempty_transportFinset_iff e hC).mpr hne) =
      (e ⟨C.min' hne, hC (C.min'_mem hne)⟩).1 := by
  refine (Finset.min'_eq_iff _ _ _).mpr
    ⟨(apply_mem_transportFinset_iff e _).mpr (C.min'_mem hne), fun w hw ↦ ?_⟩
  rcases (mem_transportFinset_iff e).mp hw with ⟨v, _, hvC, rfl⟩
  exact e.le_iff_le.mpr (C.min'_le v hvC)
private lemma max'_transportFinset {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A) (hne : C.Nonempty) :
    (transportFinset e C).max' ((nonempty_transportFinset_iff e hC).mpr hne) =
      (e ⟨C.max' hne, hC (C.max'_mem hne)⟩).1 := by
  refine (Finset.max'_eq_iff _ _ _).mpr
    ⟨(apply_mem_transportFinset_iff e _).mpr (C.max'_mem hne), fun w hw ↦ ?_⟩
  rcases (mem_transportFinset_iff e).mp hw with ⟨v, _, hvC, rfl⟩
  exact e.le_iff_le.mpr (C.le_max' v hvC)
private lemma endpoints_transportFinset_iff {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (∃ hne : C.Nonempty, C.min' hne = x ∧ C.max' hne = y) ↔
      (∃ hne' : (transportFinset e C).Nonempty,
        (transportFinset e C).min' hne' = (e ⟨x, hx⟩).1 ∧
        (transportFinset e C).max' hne' = (e ⟨y, hy⟩).1) := by
  constructor
  · rintro ⟨hne, hmin, hmax⟩
    exact ⟨(nonempty_transportFinset_iff e hC).mpr hne,
      (min'_transportFinset e hC hne).trans
        (congrArg (fun z : {v // v ∈ A} ↦ (e z).1) (Subtype.ext hmin)),
      (max'_transportFinset e hC hne).trans
        (congrArg (fun z : {v // v ∈ A} ↦ (e z).1) (Subtype.ext hmax))⟩
  · rintro ⟨hne', hmin', hmax'⟩
    have hne : C.Nonempty := (nonempty_transportFinset_iff e hC).mp hne'
    rw [min'_transportFinset e hC hne] at hmin'; rw [max'_transportFinset e hC hne] at hmax'
    exact ⟨hne, congrArg Subtype.val (e.injective (Subtype.ext hmin')),
      congrArg Subtype.val (e.injective (Subtype.ext hmax'))⟩
private lemma isConsecutiveTriple_transportFinset_iff {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A)
    {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    IsConsecutiveTriple (transportFinset e C) (e ⟨x, hx⟩).1 (e ⟨y, hy⟩).1 (e ⟨z, hz⟩).1 ↔
      IsConsecutiveTriple C x y z := by
  rw [isConsecutiveTriple_iff, isConsecutiveTriple_iff,
    apply_mem_transportFinset_iff, apply_mem_transportFinset_iff, apply_mem_transportFinset_iff]
  have hlt1 : (e ⟨x, hx⟩).1 < (e ⟨y, hy⟩).1 ↔ x < y := e.lt_iff_lt
  have hlt2 : (e ⟨y, hy⟩).1 < (e ⟨z, hz⟩).1 ↔ y < z := e.lt_iff_lt
  rw [hlt1, hlt2]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · exact fun u hu ⟨hu1, hu2⟩ ↦ h1 (e ⟨u, hC hu⟩).1
      ((apply_mem_transportFinset_iff e ⟨u, hC hu⟩).mpr hu)
      ⟨e.lt_iff_lt.mpr hu1, e.lt_iff_lt.mpr hu2⟩
  · exact fun u hu ⟨hu1, hu2⟩ ↦ h2 (e ⟨u, hC hu⟩).1
      ((apply_mem_transportFinset_iff e ⟨u, hC hu⟩).mpr hu)
      ⟨e.lt_iff_lt.mpr hu1, e.lt_iff_lt.mpr hu2⟩
  · intro w hw ⟨hw1, hw2⟩; rcases (mem_transportFinset_iff e).mp hw with ⟨u, _, huC, rfl⟩
    exact h1 u huC ⟨e.lt_iff_lt.mp hw1, e.lt_iff_lt.mp hw2⟩
  · intro w hw ⟨hw1, hw2⟩; rcases (mem_transportFinset_iff e).mp hw with ⟨u, _, huC, rfl⟩
    exact h2 u huC ⟨e.lt_iff_lt.mp hw1, e.lt_iff_lt.mp hw2⟩
private lemma forall_consecutive_transport_iff {A : Finset V} {B : Finset W}
    (e : {v // v ∈ A} ≃o {w // w ∈ B}) {C : Finset V} (hC : C ⊆ A)
    {P₁ : Finset V → Prop} {P₂ : Finset W → Prop}
    (hP : ∀ ⦃T : Finset V⦄, T ⊆ A → (P₁ T ↔ P₂ (transportFinset e T))) :
    (∀ ⦃x y z : V⦄, IsConsecutiveTriple C x y z → P₁ {x, y, z}) ↔
      (∀ ⦃w₁ w₂ w₃ : W⦄, IsConsecutiveTriple (transportFinset e C) w₁ w₂ w₃ →
        P₂ {w₁, w₂, w₃}) := by
  refine ⟨fun h3 w₁ w₂ w₃ ht ↦ ?_, fun h3 x y z ht ↦ ?_⟩
  · obtain ⟨hw₁, hw₂, hw₃, _⟩ := isConsecutiveTriple_iff.mp ht
    rcases (mem_transportFinset_iff e).mp hw₁ with ⟨x, hx, _, hx_eq⟩
    rcases (mem_transportFinset_iff e).mp hw₂ with ⟨y, hy, _, hy_eq⟩
    rcases (mem_transportFinset_iff e).mp hw₃ with ⟨z, hz, _, hz_eq⟩
    rw [← hx_eq, ← hy_eq, ← hz_eq] at ht ⊢
    rw [← transportFinset_triple e hx hy hz, ← hP (subset_triple hx hy hz)]
    exact h3 ((isConsecutiveTriple_transportFinset_iff e hC hx hy hz).mp ht)
  · obtain ⟨hxC, hyC, hzC, _⟩ := isConsecutiveTriple_iff.mp ht
    have hx := hC hxC; have hy := hC hyC; have hz := hC hzC
    rw [hP (subset_triple hx hy hz), transportFinset_triple e hx hy hz]
    exact h3 ((isConsecutiveTriple_transportFinset_iff e hC hx hy hz).mpr ht)

/-- An order isomorphism `e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}` is a configuration
isomorphism from `S₁` to `S₂` when it sends 3-caps to 3-caps on all subsets of `S₁.verts`. -/
def Configuration.IsConfigIso (S₁ : Configuration V) (S₂ : Configuration W)
    (e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}) : Prop :=
  ∀ ⦃T : Finset V⦄, T ⊆ S₁.verts → (S₁.isThreeCap T ↔ S₂.isThreeCap (transportFinset e T))

@[grind =] lemma Configuration.isConfigIso_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} : S₁.IsConfigIso S₂ e ↔
      ∀ ⦃T : Finset V⦄, T ⊆ S₁.verts → (S₁.isThreeCap T ↔ S₂.isThreeCap (transportFinset e T)) := by
  rfl

/-- Two combinatorial configurations `S₁` and `S₂` are isomorphic if there exists an order
isomorphism `e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}` preserving 3-caps. -/
def Configuration.IsIsomorphic (S₁ : Configuration V) (S₂ : Configuration W) : Prop :=
  ∃ e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}, S₁.IsConfigIso S₂ e

@[grind =] lemma Configuration.isIsomorphic_iff {S₁ : Configuration V} {S₂ : Configuration W} :
    S₁.IsIsomorphic S₂ ↔
      ∃ e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}, S₁.IsConfigIso S₂ e := by rfl

lemma Configuration.IsConfigIso.refl (S : Configuration V) :
    S.IsConfigIso S (OrderIso.refl _) := fun _ hT ↦ by rw [transportFinset_refl hT]
lemma Configuration.IsConfigIso.symm {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e) :
    S₂.IsConfigIso S₁ e.symm := by
  intro T hT; have h1 := he (transportFinset_subset e.symm T)
  have h2 : transportFinset e (transportFinset e.symm T) = T := by
    simpa using transportFinset_symm e.symm hT
  rw [h2] at h1; exact h1.symm
lemma Configuration.IsConfigIso.trans {S₁ : Configuration V} {S₂ : Configuration W}
    {S₃ : Configuration U} {e₁ : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}}
    {e₂ : {w // w ∈ S₂.verts} ≃o {u // u ∈ S₃.verts}}
    (h₁ : S₁.IsConfigIso S₂ e₁) (h₂ : S₂.IsConfigIso S₃ e₂) :
    S₁.IsConfigIso S₃ (e₁.trans e₂) :=
  fun T hT ↦ by rw [transportFinset_trans, h₁ hT, h₂ (transportFinset_subset e₁ T)]

/-- Reflexivity of `Configuration.IsIsomorphic`. -/
theorem Configuration.IsIsomorphic.refl (S : Configuration V) : S.IsIsomorphic S :=
  ⟨OrderIso.refl _, Configuration.IsConfigIso.refl S⟩
/-- Symmetry of `Configuration.IsIsomorphic`. -/
theorem Configuration.IsIsomorphic.symm {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) : S₂.IsIsomorphic S₁ := let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩
/-- Transitivity of `Configuration.IsIsomorphic`. -/
theorem Configuration.IsIsomorphic.trans {S₁ : Configuration V} {S₂ : Configuration W}
    {S₃ : Configuration U} (h₁ : S₁.IsIsomorphic S₂) (h₂ : S₂.IsIsomorphic S₃) :
    S₁.IsIsomorphic S₃ := let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans he₂⟩

/-- Transporting `S` along `e : V ≃o W` yields an isomorphic configuration. -/
theorem Configuration.isIsomorphic_mapOrderIso (e : V ≃o W) (S : Configuration V) :
    S.IsIsomorphic (S.mapOrderIso e) := by
  let eSub : {v // v ∈ S.verts} ≃o {w // w ∈ (S.mapOrderIso e).verts} :=
    { toFun := fun v ↦ ⟨e v.1, mem_of_eq (S.mapOrderIso_verts e).symm (Finset.mem_map_of_mem _ v.2)⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        rcases Finset.mem_map.mp (mem_of_eq (S.mapOrderIso_verts e) w.2) with ⟨u, hu, hu_eq⟩
        rw [← hu_eq]; simpa using hu⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_rel_iff' := fun {a b} ↦ e.le_iff_le }
  refine ⟨eSub, fun T hT ↦ ?_⟩
  have hmap : transportFinset eSub T = T.map e.toEquiv.toEmbedding := by
    ext w; rw [mem_transportFinset_iff, Finset.mem_map]
    exact ⟨fun ⟨v, _, hvT, heq⟩ ↦ ⟨v, hvT, heq⟩, fun ⟨v, hvT, heq⟩ ↦ ⟨v, hT hvT, hvT, heq⟩⟩
  rw [hmap, S.mapOrderIso_isThreeCap_map e T]

/-- Canonical normalization of `S` (`S.card = m`) onto `Fin m`. -/
noncomputable def Configuration.toFinCard (S : Configuration V) {m : ℕ} (hm : S.card = m) :
    Configuration (Fin m) where
  verts := Finset.univ
  isThreeCap T := S.isThreeCap (T.map (S.verts.orderEmbOfFin (S.card_verts.trans hm)).toEmbedding)
  isThreeCap_subset_card := fun T hcap ↦ by
    have hcard := S.isThreeCap_card hcap; rw [Finset.card_map] at hcard
    exact ⟨Finset.subset_univ T, hcard⟩

@[simp, grind =] lemma Configuration.toFinCard_verts (S : Configuration V) {m : ℕ}
    (hm : S.card = m) : (S.toFinCard hm).verts = Finset.univ := by rfl
@[simp, grind =] lemma Configuration.toFinCard_card (S : Configuration V) {m : ℕ}
    (hm : S.card = m) : (S.toFinCard hm).card = m := by
  rw [Configuration.card_def, toFinCard_verts, Finset.card_univ, Fintype.card_fin]
@[simp, grind =] lemma Configuration.toFinCard_isThreeCap_iff (S : Configuration V) {m : ℕ}
    (hm : S.card = m) (T : Finset (Fin m)) : (S.toFinCard hm).isThreeCap T ↔
      S.isThreeCap (T.map (S.verts.orderEmbOfFin (S.card_verts.trans hm)).toEmbedding) := by rfl

/-- Every configuration `S` with `S.card = m` is isomorphic to `S.toFinCard hm`. -/
theorem Configuration.isIsomorphic_toFinCard (S : Configuration V) {m : ℕ} (hm : S.card = m) :
    S.IsIsomorphic (S.toFinCard hm) := by
  let isoFin : Fin m ≃o {v // v ∈ S.verts} := S.verts.orderIsoOfFin (S.card_verts.trans hm)
  let eSub : {v // v ∈ S.verts} ≃o {i : Fin m // i ∈ (S.toFinCard hm).verts} :=
    { toFun := fun v ↦ ⟨isoFin.symm v, mem_of_eq (S.toFinCard_verts hm).symm (Finset.mem_univ _)⟩
      invFun := fun i ↦ isoFin i.1
      left_inv := fun v ↦ isoFin.apply_symm_apply v
      right_inv := fun i ↦ Subtype.ext (isoFin.symm_apply_apply i.1)
      map_rel_iff' := fun {a b} ↦ isoFin.symm.le_iff_le }
  refine ⟨eSub, fun T hT ↦ ?_⟩; rw [S.toFinCard_isThreeCap_iff hm]
  have hmap : (transportFinset eSub T).map
      (S.verts.orderEmbOfFin (S.card_verts.trans hm)).toEmbedding = T := by
    ext v; simp only [Finset.mem_map, mem_transportFinset_iff]; constructor
    · rintro ⟨i, ⟨u, huS, huT, hi_eq⟩, hv_eq⟩
      change isoFin.symm ⟨u, huS⟩ = i at hi_eq
      change S.verts.orderEmbOfFin (S.card_verts.trans hm) i = v at hv_eq
      have hu_eq : S.verts.orderEmbOfFin (S.card_verts.trans hm) (isoFin.symm ⟨u, huS⟩) = u :=
        congrArg Subtype.val (isoFin.apply_symm_apply ⟨u, huS⟩)
      rw [← hv_eq, ← hi_eq, hu_eq]; exact huT
    · exact fun hvT ↦ ⟨isoFin.symm ⟨v, hT hvT⟩, ⟨v, hT hvT, hvT, rfl⟩,
        congrArg Subtype.val (isoFin.apply_symm_apply ⟨v, hT hvT⟩)⟩
  rw [hmap]

/-- Isomorphic configurations have the same cardinality. -/
theorem Configuration.IsIsomorphic.card_eq {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) : S₁.card = S₂.card := by
  rcases h with ⟨e, _⟩; rw [Configuration.card_def, Configuration.card_def]
  have hcard := Fintype.card_congr e.toEquiv; rwa [Fintype.card_coe, Fintype.card_coe] at hcard

lemma Configuration.IsConfigIso.isThreeCup_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {T : Finset V} (hT : T ⊆ S₁.verts) : S₁.IsThreeCup T ↔ S₂.IsThreeCup (transportFinset e T) := by
  rw [Configuration.isThreeCup_iff, Configuration.isThreeCup_iff, card_transportFinset e hT,
    ← he hT]
  exact ⟨fun ⟨_, hc, hn⟩ ↦ ⟨transportFinset_subset e T, hc, hn⟩, fun ⟨_, hc, hn⟩ ↦ ⟨hT, hc, hn⟩⟩
lemma Configuration.IsConfigIso.isCap_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {C : Finset V} (hC : C ⊆ S₁.verts) : S₁.IsCap C ↔ S₂.IsCap (transportFinset e C) := by
  rw [Configuration.isCap_iff, Configuration.isCap_iff, nonempty_transportFinset_iff e hC,
    forall_consecutive_transport_iff e hC he]
  exact ⟨fun ⟨hne, _, h3⟩ ↦ ⟨hne, transportFinset_subset e C, h3⟩, fun ⟨hne, _, h3⟩ ↦ ⟨hne, hC, h3⟩⟩
lemma Configuration.IsConfigIso.isCup_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {C : Finset V} (hC : C ⊆ S₁.verts) : S₁.IsCup C ↔ S₂.IsCup (transportFinset e C) := by
  rw [Configuration.isCup_iff, Configuration.isCup_iff, nonempty_transportFinset_iff e hC,
    forall_consecutive_transport_iff e hC fun _ hT ↦ he.isThreeCup_iff hT]
  exact ⟨fun ⟨hne, _, h3⟩ ↦ ⟨hne, transportFinset_subset e C, h3⟩, fun ⟨hne, _, h3⟩ ↦ ⟨hne, hC, h3⟩⟩
/-- Preservation of `IsACap` under a configuration isomorphism `e`. -/
theorem Configuration.IsConfigIso.isACap_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {a : ℕ} {C : Finset V} (hC : C ⊆ S₁.verts) :
    S₁.IsACap a C ↔ S₂.IsACap a (transportFinset e C) := by
  rw [Configuration.isACap_iff, Configuration.isACap_iff, he.isCap_iff hC,
    card_transportFinset e hC]
/-- Preservation of `IsACup` under a configuration isomorphism `e`. -/
theorem Configuration.IsConfigIso.isACup_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {b : ℕ} {C : Finset V} (hC : C ⊆ S₁.verts) :
    S₁.IsACup b C ↔ S₂.IsACup b (transportFinset e C) := by
  rw [Configuration.isACup_iff, Configuration.isACup_iff, he.isCup_iff hC,
    card_transportFinset e hC]
lemma Configuration.IsConfigIso.isCapFromTo_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {a : ℕ} {x y : V} (hx : x ∈ S₁.verts) (hy : y ∈ S₁.verts) {C : Finset V} (hC : C ⊆ S₁.verts) :
    S₁.IsCapFromTo a x y C ↔
      S₂.IsCapFromTo a (e ⟨x, hx⟩).1 (e ⟨y, hy⟩).1 (transportFinset e C) := by
  rw [Configuration.isCapFromTo_iff, Configuration.isCapFromTo_iff, he.isACap_iff hC,
    endpoints_transportFinset_iff e hC hx hy]
lemma Configuration.IsConfigIso.isCupFromTo_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {b : ℕ} {x y : V} (hx : x ∈ S₁.verts) (hy : y ∈ S₁.verts) {C : Finset V} (hC : C ⊆ S₁.verts) :
    S₁.IsCupFromTo b x y C ↔
      S₂.IsCupFromTo b (e ⟨x, hx⟩).1 (e ⟨y, hy⟩).1 (transportFinset e C) := by
  rw [Configuration.isCupFromTo_iff, Configuration.isCupFromTo_iff, he.isACup_iff hC,
    endpoints_transportFinset_iff e hC hx hy]

private lemma Configuration.IsConfigIso.isWeakABGon {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {a b : ℕ} {C₁ C₂ : Finset V} (hC₁ : C₁ ⊆ S₁.verts) (hC₂ : C₂ ⊆ S₁.verts)
    (hg : S₁.IsWeakABGon a b C₁ C₂) :
    S₂.IsWeakABGon a b (transportFinset e C₁) (transportFinset e C₂) := by
  rcases Configuration.isWeakABGon_iff.mp hg with ⟨x, y, h₁, h₂⟩
  have hx := hC₁ h₁.left_mem; have hy := hC₁ h₁.right_mem
  exact Configuration.isWeakABGon_iff.mpr ⟨(e ⟨x, hx⟩).1, (e ⟨y, hy⟩).1,
    (he.isCapFromTo_iff hx hy hC₁).mp h₁, (he.isCupFromTo_iff hx hy hC₂).mp h₂⟩
private lemma Configuration.IsConfigIso.isStrongABGon {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {a b : ℕ} {C₁ C₂ : Finset V} (hC₁ : C₁ ⊆ S₁.verts) (hC₂ : C₂ ⊆ S₁.verts)
    (hg : S₁.IsStrongABGon a b C₁ C₂) :
    S₂.IsStrongABGon a b (transportFinset e C₁) (transportFinset e C₂) := by
  rcases Configuration.isStrongABGon_iff.mp hg with ⟨x, y, h₁, h₂, hinter⟩
  have hx := hC₁ h₁.left_mem; have hy := hC₁ h₁.right_mem
  refine Configuration.isStrongABGon_iff.mpr ⟨(e ⟨x, hx⟩).1, (e ⟨y, hy⟩).1,
    (he.isCapFromTo_iff hx hy hC₁).mp h₁, (he.isCupFromTo_iff hx hy hC₂).mp h₂, ?_⟩
  rw [← transportFinset_inter, hinter, transportFinset_pair e hx hy]
/-- Preservation of `IsWeakABGon` under a configuration isomorphism `e`. -/
theorem Configuration.IsConfigIso.isWeakABGon_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {a b : ℕ} {C₁ C₂ : Finset V} (hC₁ : C₁ ⊆ S₁.verts) (hC₂ : C₂ ⊆ S₁.verts) :
    S₁.IsWeakABGon a b C₁ C₂ ↔
      S₂.IsWeakABGon a b (transportFinset e C₁) (transportFinset e C₂) :=
  ⟨he.isWeakABGon hC₁ hC₂, fun hg ↦ transportFinset_symm e hC₁ ▸ transportFinset_symm e hC₂ ▸
    he.symm.isWeakABGon (transportFinset_subset e C₁) (transportFinset_subset e C₂) hg⟩
/-- Preservation of `IsStrongABGon` under a configuration isomorphism `e`. -/
theorem Configuration.IsConfigIso.isStrongABGon_iff {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e)
    {a b : ℕ} {C₁ C₂ : Finset V} (hC₁ : C₁ ⊆ S₁.verts) (hC₂ : C₂ ⊆ S₁.verts) :
    S₁.IsStrongABGon a b C₁ C₂ ↔
      S₂.IsStrongABGon a b (transportFinset e C₁) (transportFinset e C₂) :=
  ⟨he.isStrongABGon hC₁ hC₂, fun hg ↦ transportFinset_symm e hC₁ ▸ transportFinset_symm e hC₂ ▸
    he.symm.isStrongABGon (transportFinset_subset e C₁) (transportFinset_subset e C₂) hg⟩
/-- Isomorphic configurations have the same `a`-cap existence. -/
theorem Configuration.IsIsomorphic.exists_isACap_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (a : ℕ) : (∃ C, S₁.IsACap a C) ↔ (∃ C, S₂.IsACap a C) :=
  let ⟨e, he⟩ := h
  ⟨fun ⟨C, hC⟩ ↦ ⟨transportFinset e C, (he.isACap_iff hC.subset).mp hC⟩,
   fun ⟨C, hC⟩ ↦ ⟨transportFinset e.symm C, (he.symm.isACap_iff hC.subset).mp hC⟩⟩
/-- Isomorphic configurations have the same `b`-cup existence. -/
theorem Configuration.IsIsomorphic.exists_isACup_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (b : ℕ) : (∃ C, S₁.IsACup b C) ↔ (∃ C, S₂.IsACup b C) :=
  let ⟨e, he⟩ := h
  ⟨fun ⟨C, hC⟩ ↦ ⟨transportFinset e C, (he.isACup_iff hC.subset).mp hC⟩,
   fun ⟨C, hC⟩ ↦ ⟨transportFinset e.symm C, (he.symm.isACup_iff hC.subset).mp hC⟩⟩
/-- Isomorphic configurations have the same weak `(a, b)`-gon existence. -/
theorem Configuration.IsIsomorphic.hasWeakABGon_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (a b : ℕ) : S₁.HasWeakABGon a b ↔ S₂.HasWeakABGon a b := by
  rcases h with ⟨e, he⟩
  rw [Configuration.hasWeakABGon_iff (S := S₁), Configuration.hasWeakABGon_iff (S := S₂)]
  exact ⟨fun ⟨C₁, C₂, hg⟩ ↦ let ⟨_, _, h₁, h₂⟩ := Configuration.isWeakABGon_iff.mp hg;
      ⟨_, _, he.isWeakABGon h₁.isACap.subset h₂.isACup.subset hg⟩,
    fun ⟨C₁, C₂, hg⟩ ↦ let ⟨_, _, h₁, h₂⟩ := Configuration.isWeakABGon_iff.mp hg;
      ⟨_, _, he.symm.isWeakABGon h₁.isACap.subset h₂.isACup.subset hg⟩⟩
/-- Isomorphic configurations have the same strong `(a, b)`-gon existence. -/
theorem Configuration.IsIsomorphic.hasStrongABGon_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (a b : ℕ) : S₁.HasStrongABGon a b ↔ S₂.HasStrongABGon a b := by
  rcases h with ⟨e, he⟩
  rw [Configuration.hasStrongABGon_iff (S := S₁), Configuration.hasStrongABGon_iff (S := S₂)]
  exact ⟨fun ⟨C₁, C₂, hg⟩ ↦ let ⟨_, _, h₁, h₂, _⟩ := Configuration.isStrongABGon_iff.mp hg;
      ⟨_, _, he.isStrongABGon h₁.isACap.subset h₂.isACup.subset hg⟩,
    fun ⟨C₁, C₂, hg⟩ ↦ let ⟨_, _, h₁, h₂, _⟩ := Configuration.isStrongABGon_iff.mp hg;
      ⟨_, _, he.symm.isStrongABGon h₁.isACap.subset h₂.isACup.subset hg⟩⟩
/-- Isomorphic configurations have the same weak `n`-gon existence. -/
theorem Configuration.IsIsomorphic.hasWeakNGon_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (n : ℕ) : S₁.HasWeakNGon n ↔ S₂.HasWeakNGon n := by
  have hw1 := fun a b ↦ h.hasWeakABGon_iff a b
  simp only [Configuration.hasWeakNGon_iff, Configuration.isWeakNGon_iff,
    Configuration.hasWeakABGon_iff] at hw1 ⊢
  exact ⟨fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
      let ⟨D₁, D₂, hg'⟩ := (hw1 a b).mp ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩,
    fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
      let ⟨D₁, D₂, hg'⟩ := (hw1 a b).mpr ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩⟩
/-- Isomorphic configurations have the same strong `n`-gon existence. -/
theorem Configuration.IsIsomorphic.hasStrongNGon_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (n : ℕ) : S₁.HasStrongNGon n ↔ S₂.HasStrongNGon n := by
  have hs1 := fun a b ↦ h.hasStrongABGon_iff a b
  simp only [Configuration.hasStrongNGon_iff, Configuration.isStrongNGon_iff,
    Configuration.hasStrongABGon_iff] at hs1 ⊢
  exact ⟨fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
      let ⟨D₁, D₂, hg'⟩ := (hs1 a b).mp ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩,
    fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
      let ⟨D₁, D₂, hg'⟩ := (hs1 a b).mpr ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩⟩

/-- Isomorphic configurations preserve `IsCapFree`. -/
theorem Configuration.IsIsomorphic.isCapFree_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (a : ℕ) : S₁.IsCapFree a ↔ S₂.IsCapFree a := by
  rw [Configuration.isCapFree_iff, Configuration.isCapFree_iff, h.exists_isACap_iff a]
/-- Isomorphic configurations preserve `IsCupFree`. -/
theorem Configuration.IsIsomorphic.isCupFree_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (b : ℕ) : S₁.IsCupFree b ↔ S₂.IsCupFree b := by
  rw [Configuration.isCupFree_iff, Configuration.isCupFree_iff, h.exists_isACup_iff b]
/-- Isomorphic configurations preserve `IsWeakNGonFree`. -/
theorem Configuration.IsIsomorphic.isWeakNGonFree_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) (n : ℕ) : S₁.IsWeakNGonFree n ↔ S₂.IsWeakNGonFree n :=
  (Configuration.isWeakNGonFree_iff.trans (not_congr (h.hasWeakNGon_iff n))).trans
    Configuration.isWeakNGonFree_iff.symm
/-- Isomorphic configurations preserve `IsStrongNGonFree`. -/
theorem Configuration.IsIsomorphic.isStrongNGonFree_iff {S₁ : Configuration V}
    {S₂ : Configuration W} (h : S₁.IsIsomorphic S₂) (n : ℕ) :
    S₁.IsStrongNGonFree n ↔ S₂.IsStrongNGonFree n :=
  (Configuration.isStrongNGonFree_iff.trans (not_congr (h.hasStrongNGon_iff n))).trans
    Configuration.isStrongNGonFree_iff.symm

/-- Mirror reflection `Configuration.op` preserves `Configuration.IsIsomorphic`. -/
theorem Configuration.IsIsomorphic.op {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) : S₁.op.IsIsomorphic S₂.op := by
  rcases h with ⟨e, he⟩
  have hv1 : ∀ v : {v : Vᵒᵈ // v ∈ S₁.op.verts}, OrderDual.ofDual v.1 ∈ S₁.verts := fun v ↦
    mem_finsetOp_iff.mp (mem_of_eq S₁.op_verts v.2)
  have hw2 : ∀ w : {w : Wᵒᵈ // w ∈ S₂.op.verts}, OrderDual.ofDual w.1 ∈ S₂.verts := fun w ↦
    mem_finsetOp_iff.mp (mem_of_eq S₂.op_verts w.2)
  let eOp : {v : Vᵒᵈ // v ∈ S₁.op.verts} ≃o {w : Wᵒᵈ // w ∈ S₂.op.verts} :=
    { toFun := fun v ↦ ⟨OrderDual.toDual (e ⟨OrderDual.ofDual v.1, hv1 v⟩).1,
        mem_of_eq S₂.op_verts.symm (mem_finsetOp_toDual.mpr (e _).2)⟩
      invFun := fun w ↦ ⟨OrderDual.toDual (e.symm ⟨OrderDual.ofDual w.1, hw2 w⟩).1,
        mem_of_eq S₁.op_verts.symm (mem_finsetOp_toDual.mpr (e.symm _).2)⟩
      left_inv := fun v ↦ Subtype.ext (by
        change OrderDual.toDual (e.symm (e ⟨OrderDual.ofDual v.1, _⟩)).1 = v.1
        rw [e.symm_apply_apply]; exact OrderDual.toDual_ofDual v.1)
      right_inv := fun w ↦ Subtype.ext (by
        change OrderDual.toDual (e (e.symm ⟨OrderDual.ofDual w.1, _⟩)).1 = w.1
        rw [e.apply_symm_apply]; exact OrderDual.toDual_ofDual w.1)
      map_rel_iff' := fun {a b} ↦ OrderDual.toDual_le_toDual.trans e.le_iff_le }
  refine ⟨eOp, fun T' hT' ↦ ?_⟩
  let T : Finset V := T'.map OrderDual.ofDual.toEmbedding
  have hTT' : finsetOp T = T' := finsetOp_map_ofDual T'
  have hTS₁ : T ⊆ S₁.verts := finsetOp_subset_finsetOp.mp (hTT'.symm ▸ S₁.op_verts ▸ hT')
  have htr : transportFinset eOp T' = finsetOp (transportFinset e T) := by
    ext w; rw [mem_transportFinset_iff, mem_finsetOp_iff, mem_transportFinset_iff]; constructor
    · rintro ⟨v, hv, hvT', rfl⟩; refine ⟨OrderDual.ofDual v, hv1 ⟨v, hv⟩, ?_, rfl⟩
      rw [← hTT', mem_finsetOp_iff] at hvT'; exact hvT'
    · rintro ⟨u, huS, huT, heq⟩
      refine ⟨OrderDual.toDual u, mem_of_eq S₁.op_verts.symm (mem_finsetOp_toDual.mpr huS), ?_, ?_⟩
      · rw [← hTT']; exact mem_finsetOp_toDual.mpr huT
      · change OrderDual.toDual (e ⟨u, huS⟩).1 = w; rw [heq, OrderDual.toDual_ofDual]
  rw [← hTT', S₁.op_isThreeCap_finsetOp, he hTS₁, hTT', htr, S₂.op_isThreeCap_finsetOp]

/-- Induced subconfiguration restriction preserves configuration isomorphism. -/
lemma Configuration.IsConfigIso.restrict {S₁ : Configuration V} {S₂ : Configuration W}
    {e : {v // v ∈ S₁.verts} ≃o {w // w ∈ S₂.verts}} (he : S₁.IsConfigIso S₂ e) (S' : Finset V) :
    (S₁.restrict S').IsIsomorphic (S₂.restrict (transportFinset e S')) := by
  let W' := transportFinset e S'
  have hv_mem : ∀ v : {v // v ∈ (S₁.restrict S').verts}, v.1 ∈ S₁.verts ∧ v.1 ∈ S' :=
    fun v ↦ Finset.mem_inter.mp (mem_of_eq (S₁.restrict_verts S') v.2)
  have hw_mem : ∀ w : {w // w ∈ (S₂.restrict W').verts}, w.1 ∈ S₂.verts ∧ w.1 ∈ W' :=
    fun w ↦ Finset.mem_inter.mp (mem_of_eq (S₂.restrict_verts W') w.2)
  have hw_pre : ∀ w : {w // w ∈ (S₂.restrict W').verts},
      (e.symm ⟨w.1, (hw_mem w).1⟩).1 ∈ (S₁.restrict S').verts := fun w ↦ by
    refine mem_of_eq (S₁.restrict_verts S').symm (Finset.mem_inter.mpr ⟨(e.symm _).2, ?_⟩)
    have heq : (e (e.symm ⟨w.1, (hw_mem w).1⟩)).1 = w.1 :=
      congrArg Subtype.val (e.apply_symm_apply _)
    exact (apply_mem_transportFinset_iff e _).mp (heq.symm ▸ (hw_mem w).2)
  let eRes : {v // v ∈ (S₁.restrict S').verts} ≃o {w // w ∈ (S₂.restrict W').verts} :=
    { toFun := fun v ↦ ⟨(e ⟨v.1, (hv_mem v).1⟩).1, mem_of_eq (S₂.restrict_verts W').symm
        (Finset.mem_inter.mpr ⟨(e _).2, (apply_mem_transportFinset_iff e _).mpr (hv_mem v).2⟩)⟩
      invFun := fun w ↦ ⟨(e.symm ⟨w.1, (hw_mem w).1⟩).1, hw_pre w⟩
      left_inv := fun v ↦ Subtype.ext (by
        change (e.symm (e ⟨v.1, (hv_mem v).1⟩)).1 = v.1; rw [e.symm_apply_apply])
      right_inv := fun w ↦ Subtype.ext (by
        change (e (e.symm ⟨w.1, (hw_mem w).1⟩)).1 = w.1; rw [e.apply_symm_apply])
      map_rel_iff' := fun {a b} ↦ e.le_iff_le }
  refine ⟨eRes, fun T hT ↦ ?_⟩
  have hT_inter : T ⊆ S₁.verts ∩ S' := S₁.restrict_verts S' ▸ hT
  have hTS₁ : T ⊆ S₁.verts := hT_inter.trans Finset.inter_subset_left
  have hTS' : T ⊆ S' := hT_inter.trans Finset.inter_subset_right
  have htr_eq : transportFinset eRes T = transportFinset e T := by
    ext w; rw [mem_transportFinset_iff, mem_transportFinset_iff]
    exact ⟨fun ⟨v, hv, hvT, heq⟩ ↦ ⟨v, (hv_mem ⟨v, hv⟩).1, hvT, heq⟩,
      fun ⟨v, hvS₁, hvT, heq⟩ ↦ ⟨v, mem_of_eq (S₁.restrict_verts S').symm
        (Finset.mem_inter.mpr ⟨hvS₁, hTS' hvT⟩), hvT, heq⟩⟩
  have htrW' : transportFinset e T ⊆ W' := fun w hw ↦ by
    rcases (mem_transportFinset_iff e).mp hw with ⟨v, hvS₁, hvT, rfl⟩
    exact (apply_mem_transportFinset_iff e ⟨v, hvS₁⟩).mpr (hTS' hvT)
  rw [Configuration.restrict_isThreeCap_iff, Configuration.restrict_isThreeCap_iff, htr_eq,
    and_iff_right hTS', and_iff_right htrW']
  exact he hTS₁

end ConfigurationIsomorphism

/-! ### Realizable configurations, $y$-axis reflection, and extremal lower bounds -/

section RealizableAndExtremal

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- A configuration `S` is realizable if it is isomorphic to `planarConfig P` for some planar
`x`-distinct general-position finite point set `P`. -/
def Configuration.IsRealizable (S : Configuration V) : Prop :=
  ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    EuclideanSpace.IsPlanarGeneralPosition P ∧ S.IsIsomorphic (planarConfig P)
@[grind =] lemma Configuration.isRealizable_iff {S : Configuration V} :
    S.IsRealizable ↔ ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.IsPlanarGeneralPosition P ∧ S.IsIsomorphic (planarConfig P) := by rfl
/-- Every planar `x`-distinct general-position set `P` induces a realizable `planarConfig P`. -/
theorem isRealizable_planarConfig {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) : (planarConfig P).IsRealizable :=
  ⟨P, hP, Configuration.IsIsomorphic.refl _⟩
/-- Realizability is invariant under `Configuration.IsIsomorphic`. -/
theorem Configuration.IsIsomorphic.isRealizable_iff {S₁ : Configuration V} {S₂ : Configuration W}
    (h : S₁.IsIsomorphic S₂) : S₁.IsRealizable ↔ S₂.IsRealizable :=
  ⟨fun ⟨P, hP, hi⟩ ↦ ⟨P, hP, h.symm.trans hi⟩, fun ⟨P, hP, hi⟩ ↦ ⟨P, hP, h.trans hi⟩⟩
/-- Realizability is invariant under `Configuration.mapOrderIso`. -/
theorem Configuration.mapOrderIso_isRealizable_iff (e : V ≃o W) (S : Configuration V) :
    (S.mapOrderIso e).IsRealizable ↔ S.IsRealizable :=
  (S.isIsomorphic_mapOrderIso e).symm.isRealizable_iff
/-- Realizability is invariant under `Configuration.toFinCard`. -/
theorem Configuration.toFinCard_isRealizable_iff (S : Configuration V) {m : ℕ} (hm : S.card = m) :
    (S.toFinCard hm).IsRealizable ↔ S.IsRealizable :=
  (S.isIsomorphic_toFinCard hm).symm.isRealizable_iff
/-- Every induced subconfiguration of a realizable configuration is realizable. -/
theorem Configuration.IsRealizable.restrict {S : Configuration V} (hS : S.IsRealizable)
    (S' : Finset V) : (S.restrict S').IsRealizable := by
  rcases hS with ⟨P, hP, e, he⟩
  have hP'P : (transportFinset e S').map lexToPlanarEmb ⊆ P :=
    map_lexToPlanarEmb_subset_iff.mpr (planarConfig_verts P ▸ transportFinset_subset e S')
  have hiso := he.restrict S'
  rw [← map_planarToLex_map_lexToPlanarEmb (transportFinset e S'),
    planarConfig_restrict_map hP'P] at hiso
  exact ⟨_, hP.subset hP'P, hiso⟩

/-- Horizontal reflection `(p 0, p 1) ↦ (-p 0, p 1)` across the $y$-axis on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarReflectX : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![-p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun p := WithLp.toLp 2 ![-p 0, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
@[simp, grind =] lemma planarReflectX_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX p 0 = -p 0 := by rfl
@[simp, grind =] lemma planarReflectX_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX p 1 = p 1 := by rfl
@[simp, grind =] lemma planarReflectX_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX (planarReflectX p) = p := by ext i; fin_cases i <;> simp
@[simp, grind =] lemma map_planarReflectX_map_planarReflectX
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P.map planarReflectX.toEquiv.toEmbedding).map planarReflectX.toEquiv.toEmbedding = P := by
  ext p; simp only [Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
  refine ⟨?_, fun hp ↦ ⟨planarReflectX p, ⟨p, hp, rfl⟩, planarReflectX_involutive p⟩⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, hp_eq⟩; rw [← hp_eq, planarReflectX_involutive]; exact hq

/-- Horizontal reflection across the $y$-axis preserves `IsPlanarGeneralPosition`. -/
@[grind =] theorem isPlanarGeneralPosition_map_planarReflectX_iff
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.IsPlanarGeneralPosition (P.map planarReflectX.toEquiv.toEmbedding) ↔
      EuclideanSpace.IsPlanarGeneralPosition P := by
  have hgp :
      PaperLib.EuclideanSpace.IsInGeneralPositionSet (P.map planarReflectX.toEquiv.toEmbedding) ↔
        PaperLib.EuclideanSpace.IsInGeneralPositionSet P :=
    PaperLib.EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff
      planarReflectX.toAffineEquiv P
  rw [EuclideanSpace.isPlanarGeneralPosition_def, EuclideanSpace.isPlanarGeneralPosition_def]
  refine and_congr hgp ⟨fun hinj p hp q hq hpq0 ↦ planarReflectX.injective (hinj
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩)) (by simp [hpq0])), fun hinj ↦ ?_⟩
  rintro _ hp _ hq hpq0
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpP, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqP, rfl⟩
  congr 1; exact hinj hpP hqP (neg_inj.mp hpq0)
private lemma strictConcaveOn_comp_neg {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f) :
    StrictConcaveOn ℝ Set.univ (fun t ↦ f (-t)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h := hf.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (fun h ↦ hxy (neg_inj.mp h)) ha hb hab
  have hlin : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_eq_mul]; ring
  dsimp only; rwa [hlin]
/-- Horizontal reflection across the $y$-axis preserves planar `a`-caps. -/
@[simp, grind =] theorem isPlanarCap_map_planarReflectX_iff {a : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.IsPlanarCap a (A.map planarReflectX.toEquiv.toEmbedding) ↔
      EuclideanSpace.IsPlanarCap a A := by
  have hfwd : ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), EuclideanSpace.IsPlanarCap a B →
      EuclideanSpace.IsPlanarCap a (B.map planarReflectX.toEquiv.toEmbedding) := by
    intro B hB; rw [EuclideanSpace.isPlanarCap_def] at hB ⊢
    rcases hB with ⟨hcard, f, hf, hgraph⟩
    refine ⟨by simp [hcard], fun t ↦ f (-t), strictConcaveOn_comp_neg hf, fun q hq ↦ ?_⟩
    rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩; simp [hgraph p hp]
  exact ⟨fun h ↦ map_planarReflectX_map_planarReflectX A ▸ hfwd _ h, hfwd A⟩
/-- Horizontal reflection across the $y$-axis preserves planar `b`-cups. -/
@[simp, grind =] theorem isPlanarCup_map_planarReflectX_iff {b : ℕ}
    (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.IsPlanarCup b (B.map planarReflectX.toEquiv.toEmbedding) ↔
      EuclideanSpace.IsPlanarCup b B := by
  have hcomm : (B.map planarReflectX.toEquiv.toEmbedding).map
      EuclideanSpace.planarReflectY.toEquiv.toEmbedding =
      (B.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding).map
        planarReflectX.toEquiv.toEmbedding := by
    ext q; simp only [Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩; ext i; fin_cases i <;> simp
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩; ext i; fin_cases i <;> simp
  rw [EuclideanSpace.isPlanarCup_iff_isPlanarCap_planarReflectY,
    EuclideanSpace.isPlanarCup_iff_isPlanarCap_planarReflectY, hcomm,
    isPlanarCap_map_planarReflectX_iff]

/-- For `P` in planar `x`-distinct general position, `(planarConfig P).op` is isomorphic to
`planarConfig (P.map planarReflectX.toEquiv.toEmbedding)`. -/
theorem isIsomorphic_op_planarConfig_planarReflectX {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.IsPlanarGeneralPosition P) :
    (planarConfig P).op.IsIsomorphic
      (planarConfig (P.map planarReflectX.toEquiv.toEmbedding)) := by
  let P' := P.map planarReflectX.toEquiv.toEmbedding
  have hP' : EuclideanSpace.IsPlanarGeneralPosition P' :=
    (isPlanarGeneralPosition_map_planarReflectX_iff P).mpr hP
  let fwd : ℝ ×ₗ ℝ → ℝ ×ₗ ℝ := fun x ↦ planarToLex (planarReflectX (lexToPlanarEmb x))
  have hfwd_inv : ∀ x : ℝ ×ₗ ℝ, fwd (fwd x) = x := fun x ↦ by
    dsimp [fwd]; rw [lexToPlanarEmb_planarToLex, planarReflectX_involutive,
      planarToLex_lexToPlanarEmb]
  have hfwd_apply : ∀ p : EuclideanSpace ℝ (Fin 2),
      fwd (planarToLex p) = planarToLex (planarReflectX p) := fun p ↦ by
    dsimp [fwd]; rw [lexToPlanarEmb_planarToLex]
  have hv_mem_map : ∀ v : {v : (ℝ ×ₗ ℝ)ᵒᵈ // v ∈ (planarConfig P).op.verts},
      OrderDual.ofDual v.1 ∈ P.map planarToLex := fun v ↦
    mem_of_eq (planarConfig_verts P) (mem_finsetOp_iff.mp (mem_of_eq (planarConfig P).op_verts v.2))
  let e : {v : (ℝ ×ₗ ℝ)ᵒᵈ // v ∈ (planarConfig P).op.verts} ≃o
      {w : ℝ ×ₗ ℝ // w ∈ (planarConfig P').verts} :=
    { toFun := fun v ↦ ⟨fwd (OrderDual.ofDual v.1), mem_of_eq (planarConfig_verts P').symm (by
          rcases Finset.mem_map.mp (hv_mem_map v) with ⟨p, hp, heq⟩; rw [← heq, hfwd_apply]
          exact Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hp))⟩
      invFun := fun w ↦
        ⟨OrderDual.toDual (fwd w.1), mem_of_eq (planarConfig P).op_verts.symm (by
          rw [mem_finsetOp_toDual, planarConfig_verts]
          rcases Finset.mem_map.mp (mem_of_eq (planarConfig_verts P') w.2) with ⟨q, hq', hq_eq⟩
          rcases Finset.mem_map.mp hq' with ⟨p, hp, rfl⟩
          simp only [Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv] at hq_eq
          rw [← hq_eq, hfwd_apply, planarReflectX_involutive]; exact Finset.mem_map_of_mem _ hp)⟩
      left_inv := fun v ↦ Subtype.ext (by
        change OrderDual.toDual (fwd (fwd (OrderDual.ofDual v.1))) = v.1
        rw [hfwd_inv, OrderDual.toDual_ofDual])
      right_inv := fun w ↦ Subtype.ext (hfwd_inv w.1)
      map_rel_iff' := fun {a b} ↦ by
        rcases Finset.mem_map.mp (hv_mem_map a) with ⟨p, hp, ha_eq⟩
        rcases Finset.mem_map.mp (hv_mem_map b) with ⟨q, hq, hb_eq⟩
        have hpP' : planarReflectX p ∈ P' := Finset.mem_map.mpr ⟨p, hp, rfl⟩
        have hqP' : planarReflectX q ∈ P' := Finset.mem_map.mpr ⟨q, hq, rfl⟩
        change fwd (OrderDual.ofDual a.1) ≤ fwd (OrderDual.ofDual b.1) ↔
          OrderDual.ofDual b.1 ≤ OrderDual.ofDual a.1
        rw [← ha_eq, ← hb_eq, hfwd_apply, hfwd_apply, planarToLex_le_iff hP' hpP' hqP',
          planarToLex_le_iff hP hq hp, planarReflectX_apply_zero, planarReflectX_apply_zero,
          neg_le_neg_iff] }
  refine ⟨e, fun T' hT' ↦ ?_⟩
  let T : Finset (ℝ ×ₗ ℝ) := T'.map OrderDual.ofDual.toEmbedding
  have hTT' : finsetOp T = T' := finsetOp_map_ofDual T'
  have hT'_op : T' ⊆ finsetOp (P.map planarToLex) := by
    rwa [Configuration.op_verts, planarConfig_verts] at hT'
  have hTP : T ⊆ P.map planarToLex := finsetOp_subset_finsetOp.mp (hTT'.symm ▸ hT'_op)
  let A := T.map lexToPlanarEmb
  have hAT : A.map planarToLex = T := map_planarToLex_map_lexToPlanarEmb T
  have htr : transportFinset e T' =
      (A.map planarReflectX.toEquiv.toEmbedding).map planarToLex := by
    ext w; rw [mem_transportFinset_iff, Finset.mem_map]; constructor
    · rintro ⟨v, _, hvT', rfl⟩
      refine ⟨planarReflectX (lexToPlanarEmb (OrderDual.ofDual v)), Finset.mem_map.mpr
        ⟨lexToPlanarEmb (OrderDual.ofDual v), Finset.mem_map_of_mem _ ?_, rfl⟩, rfl⟩
      rw [← hTT', mem_finsetOp_iff] at hvT'; exact hvT'
    · rintro ⟨_, hmem, rfl⟩; rcases Finset.mem_map.mp hmem with ⟨p, hpA, rfl⟩
      have hpT : planarToLex p ∈ T := hAT ▸ Finset.mem_map_of_mem _ hpA
      have hp_op : OrderDual.toDual (planarToLex p) ∈ (planarConfig P).op.verts := by
        rw [Configuration.op_verts, planarConfig_verts]; exact mem_finsetOp_toDual.mpr (hTP hpT)
      refine ⟨OrderDual.toDual (planarToLex p), hp_op, ?_, hfwd_apply p⟩
      rw [← hTT']; exact mem_finsetOp_toDual.mpr hpT
  rw [← hTT', (planarConfig P).op_isThreeCap_finsetOp, ← hAT, planarConfig_isThreeCap_map_iff,
    hAT, hTT', htr, planarConfig_isThreeCap_map_iff, Finset.map_subset_map,
    isPlanarCap_map_planarReflectX_iff]

/-- Mirror reflection `S.op` of a realizable configuration `S` is realizable. -/
theorem Configuration.IsRealizable.op {S : Configuration V} (hS : S.IsRealizable) :
    S.op.IsRealizable := by
  rcases hS with ⟨P, hP, hiso⟩
  exact ⟨P.map planarReflectX.toEquiv.toEmbedding,
    (isPlanarGeneralPosition_map_planarReflectX_iff P).mpr hP,
    hiso.op.trans (isIsomorphic_op_planarConfig_planarReflectX hP)⟩
/-- `S.op` is realizable if and only if `S` is realizable. -/
@[simp, grind =] theorem Configuration.op_isRealizable_iff {S : Configuration V} :
    S.op.IsRealizable ↔ S.IsRealizable := ⟨fun h ↦ S.op_op ▸ h.op, Configuration.IsRealizable.op⟩

/-- In any realizable configuration `S`, weak and strong `(a, b)`-gons coincide identically. -/
theorem Configuration.IsRealizable.isWeakABGon_iff_isStrongABGon {S : Configuration V}
    (hS : S.IsRealizable) (a b : ℕ) (C₁ C₂ : Finset V) :
    S.IsWeakABGon a b C₁ C₂ ↔ S.IsStrongABGon a b C₁ C₂ := by
  refine ⟨fun hw ↦ ?_, Configuration.IsStrongABGon.isWeakABGon⟩
  rcases hS with ⟨P, hP, e, he⟩; rcases Configuration.isWeakABGon_iff.mp hw with ⟨_, _, h₁, h₂⟩
  exact (he.isStrongABGon_iff h₁.isACap.subset h₂.isACup.subset).mpr
    ((isWeakABGon_planarConfig_iff_isStrongABGon hP a b _ _).mp
      ((he.isWeakABGon_iff h₁.isACap.subset h₂.isACup.subset).mp hw))
/-- In any realizable configuration `S`, `HasWeakABGon` and `HasStrongABGon` coincide. -/
theorem Configuration.IsRealizable.hasWeakABGon_iff_hasStrongABGon {S : Configuration V}
    (hS : S.IsRealizable) (a b : ℕ) : S.HasWeakABGon a b ↔ S.HasStrongABGon a b := by
  rcases hS with ⟨P, hP, hiso⟩; rw [hiso.hasWeakABGon_iff, hiso.hasStrongABGon_iff]
  exact hasWeakABGon_planarConfig_iff_hasStrongABGon hP a b
/-- In any realizable configuration `S`, `IsWeakNGon` and `IsStrongNGon` coincide. -/
theorem Configuration.IsRealizable.isWeakNGon_iff_isStrongNGon {S : Configuration V}
    (hS : S.IsRealizable) (n : ℕ) (C₁ C₂ : Finset V) :
    S.IsWeakNGon n C₁ C₂ ↔ S.IsStrongNGon n C₁ C₂ :=
  Configuration.isWeakNGon_iff.trans ((exists_congr fun a ↦ exists_congr fun b ↦
    and_congr_right fun _ ↦ hS.isWeakABGon_iff_isStrongABGon a b C₁ C₂).trans
      Configuration.isStrongNGon_iff.symm)
/-- In any realizable configuration `S`, `S.HasWeakNGon n ↔ S.HasStrongNGon n`. -/
theorem Configuration.IsRealizable.hasWeakNGon_iff_hasStrongNGon {S : Configuration V}
    (hS : S.IsRealizable) (n : ℕ) : S.HasWeakNGon n ↔ S.HasStrongNGon n := by
  rcases hS with ⟨P, hP, hiso⟩; rw [hiso.hasWeakNGon_iff, hiso.hasStrongNGon_iff]
  exact hasWeakNGon_planarConfig_iff_hasStrongNGon hP n
/-- In any realizable configuration `S`, `IsWeakNGonFree` and `IsStrongNGonFree` coincide. -/
theorem Configuration.IsRealizable.isWeakNGonFree_iff_isStrongNGonFree {S : Configuration V}
    (hS : S.IsRealizable) (n : ℕ) : S.IsWeakNGonFree n ↔ S.IsStrongNGonFree n :=
  (Configuration.isWeakNGonFree_iff.trans
    (not_congr (hS.hasWeakNGon_iff_hasStrongNGon n))).trans
      Configuration.isStrongNGonFree_iff.symm

/-- Equivalence between `IsTriplet` and `EuclideanSpace.IsETVTriplet`. -/
@[simp, grind =] theorem isTriplet_iff_isETVTriplet {n a b : ℕ} :
    IsTriplet n a b ↔ EuclideanSpace.IsETVTriplet n a b := by
  rw [isTriplet_iff, EuclideanSpace.isETVTriplet_def]; tauto

/-- For all `2 ≤ a` and `2 ≤ b`, there exists a realizable configuration on
`Fin ((a + b - 4).choose (a - 2))` with vertex set `Finset.univ` that is `a`-cap and `b`-cup free.
-/
theorem exists_realizable_capFree_cupFree {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ S : Configuration (Fin ((a + b - 4).choose (a - 2))),
      S.IsRealizable ∧ S.verts = Finset.univ ∧ S.IsCapFree a ∧ S.IsCupFree b := by
  obtain ⟨P, hP, hcard, hcap, hcup⟩ := EuclideanSpace.exists_planar_no_cap_no_cup ha hb
  have hm : (planarConfig P).card = (a + b - 4).choose (a - 2) := (planarConfig_card P).trans hcard
  have hiso := (planarConfig P).isIsomorphic_toFinCard hm
  exact ⟨(planarConfig P).toFinCard hm,
    (Configuration.toFinCard_isRealizable_iff _ hm).mpr (isRealizable_planarConfig hP),
    Configuration.toFinCard_verts _ hm,
    (hiso.isCapFree_iff a).mp ((isCapFree_planarConfig_iff hP (by omega)).mpr hcap),
    (hiso.isCupFree_iff b).mp ((isCupFree_planarConfig_iff hP (by omega)).mpr hcup)⟩

/-- For every admissible triplet `(n, a, b)`, there exists a realizable configuration on `Fin m`
(`m = ∑ i ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose i`) with vertex set `Finset.univ` that is
weak `n`-gon free, `a`-cap free, and `b`-cup free. -/
theorem exists_realizable_weakNGonFree_capFree_cupFree {n a b : ℕ} (ht : IsTriplet n a b) :
    ∃ S : Configuration (Fin (∑ i ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose i)),
      S.IsRealizable ∧ S.verts = Finset.univ ∧
        S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b := by
  obtain ⟨ha2, hb2, han, hbn, hsum⟩ := isTriplet_iff.mp ht
  obtain ⟨P, hP, hcard, hngon, hcap, hcup⟩ :=
    EuclideanSpace.exists_planar_no_nGon_cap_cup ha2 han hb2 hbn hsum
  have hm : (planarConfig P).card = ∑ i ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose i :=
    (planarConfig_card P).trans hcard
  have hiso := (planarConfig P).isIsomorphic_toFinCard hm
  exact ⟨(planarConfig P).toFinCard hm,
    (Configuration.toFinCard_isRealizable_iff _ hm).mpr (isRealizable_planarConfig hP),
    Configuration.toFinCard_verts _ hm,
    (hiso.isWeakNGonFree_iff n).mp
      ((isWeakNGonFree_planarConfig_iff_of_two_le hP (ha2.trans han)).mpr hngon),
    (hiso.isCapFree_iff a).mp ((isCapFree_planarConfig_iff hP (by omega)).mpr hcap),
    (hiso.isCupFree_iff b).mp ((isCupFree_planarConfig_iff hP (by omega)).mpr hcup)⟩

/-- For all `2 ≤ n`, there exists a realizable configuration on `Fin (2 ^ (n - 2))` with vertex set
`Finset.univ` that is weak `n`-gon free. -/
theorem exists_realizable_weakNGonFree {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Configuration (Fin (2 ^ (n - 2))),
      S.IsRealizable ∧ S.verts = Finset.univ ∧ S.IsWeakNGonFree n := by
  have ht : IsTriplet n n n := isTriplet_iff.mpr ⟨hn, hn, le_rfl, le_rfl, by omega⟩
  obtain ⟨S, hreal, hverts, hngon, _, _⟩ := exists_realizable_weakNGonFree_capFree_cupFree ht
  have hsum : (∑ i ∈ Finset.Icc (n - n) (n - 2), (n - 2).choose i) = 2 ^ (n - 2) := by
    rw [Nat.sub_self]
    have hIcc : Finset.Icc 0 (n - 2) = Finset.range ((n - 2) + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Nat.sum_range_choose]
  have hm : S.card = 2 ^ (n - 2) := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin, hsum]
  have hiso := S.isIsomorphic_toFinCard hm
  exact ⟨S.toFinCard hm, (Configuration.toFinCard_isRealizable_iff _ hm).mpr hreal,
    Configuration.toFinCard_verts _ hm, (hiso.isWeakNGonFree_iff n).mp hngon⟩

/-- Combinatorial-to-planar reduction for the Erdős–Tuza–Valtr conjecture: if every weak `n`-gon
free, `a`-cap free, `b`-cup free configuration on `Fin k` (`verts = Finset.univ`) has cardinality
at most `∑ i ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose i`, then
`EuclideanSpace.etvStatement n a b` holds. -/
theorem etvStatement_of_configuration_bound {n a b : ℕ} (ht : IsTriplet n a b)
    (hbound : ∀ (k : ℕ) (S : Configuration (Fin k)),
      S.verts = Finset.univ → S.IsWeakNGonFree n → S.IsCapFree a → S.IsCupFree b →
        k ≤ ∑ i ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose i) :
    EuclideanSpace.etvStatement n a b := by
  have hetv : EuclideanSpace.IsETVTriplet n a b := isTriplet_iff_isETVTriplet.mp ht
  obtain ⟨ha2, _, han, _, _⟩ := isTriplet_iff.mp ht
  obtain ⟨_, _, ⟨P, hP, hngon, hcap, hcup, hcard⟩, hlb, _⟩ := EuclideanSpace.etvNumber_bounds hetv
  rw [EuclideanSpace.etvStatement_def]; refine le_antisymm ?_ hlb; rw [← hcard]
  have hm : (planarConfig P).card = P.card := planarConfig_card P
  have hiso := (planarConfig P).isIsomorphic_toFinCard hm
  exact hbound P.card ((planarConfig P).toFinCard hm) (Configuration.toFinCard_verts _ hm)
    ((hiso.isWeakNGonFree_iff n).mp
      ((isWeakNGonFree_planarConfig_iff_of_two_le hP (ha2.trans han)).mpr hngon))
    ((hiso.isCapFree_iff a).mp ((isCapFree_planarConfig_iff hP (by omega)).mpr hcap))
    ((hiso.isCupFree_iff b).mp ((isCupFree_planarConfig_iff hP (by omega)).mpr hcup))

end RealizableAndExtremal

end Papers.arxiv_2206_04260
