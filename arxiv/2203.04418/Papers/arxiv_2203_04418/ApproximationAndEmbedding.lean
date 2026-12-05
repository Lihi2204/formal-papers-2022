module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Papers.arxiv_2203_04418.Characterization
public import Papers.arxiv_2203_04418.Defs
public import Papers.arxiv_2203_04418.Perturbations

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Best Transitive Approximations and Non-Embeddability

Formalization of Sections 5 and 6 of Nishimura and Ok (`arXiv:2203.04418`), under standard Lean
axioms: transitive extensions `Ext`, best transitive extensions `IsBestTransitiveExt`, transitive
closure `tranAcyclic` of an antisymmetric acyclic order, Example 5.1, Footnote 13, both lemmas
labeled `Lemma 5.2`, Theorem 5.1 (optimality, uniqueness counterexamples, and full-support
repairs), and Proposition 6.1 (non-embeddability of `(ℙ*(X), D^μ)` in strictly convex normed
spaces and Euclidean spaces).

## Main declarations

- `Ext`, `IsBestTransitiveExt`, `tranAcyclic`
- `first_lemma_5_2`, `ex51R`, `ex51T`, `fn13CyclicRel`, `fn13NonAntisymm`
- `second_lemma_5_2_counterexample`, `second_lemma_5_2_of_not_isPreorder`,
  `second_lemma_5_2_repair`, `second_lemma_5_2_repair_eq`
- `theorem_5_1_optimality`, `theorem_5_1_uniqueness_counterexample_counting`,
  `theorem_5_1_uniqueness_counterexample_partialOrder`,
  `theorem_5_1_unique_asym_of_fullSupport`, `theorem_5_1_unique_partialOrder_of_fullSupport`
- `topDiffSemimetric_diag_singletonAdd`, `proposition_6_1`, `proposition_6_1_isometry`,
  `proposition_6_1_of_ne_zero`, `proposition_6_1_euclidean`,
  `proposition_6_1_euclidean_of_ne_zero`, `proposition_6_1_preordersSet`,
  `proposition_6_1_acyclicOrder`

## Source correspondence

- Section 5 (`main.tex:2292-2306`): `Ext`, `IsBestTransitiveExt`
- Theorem 5.1 (`main.tex:2309-2315`): `theorem_5_1_optimality` and full-support uniqueness repairs
- Example 5.1 (`main.tex:2326-2339`): `ex51R`, `ex51T`, `ex51T_not_mem_Ext`,
  `ex51_topDiffDist_ex51T`, `ex51_topDiffDist_tranAcyclic`, `ex51_topDiffDist_lt`
- Footnote 13 (`main.tex:2353-2359`): `fn13CyclicRel`, `fn13CyclicRel_properties`,
  `fn13NonAntisymm`, `fn13NonAntisymm_properties`
- First Lemma 5.2 (`\ref{tra}`, `main.tex:2363-2401`): `first_lemma_5_2`
- Second Lemma 5.2 (`main.tex:2403-2449`): `second_lemma_5_2_of_not_isPreorder`,
  `second_lemma_5_2_repair`
- Section 6, Proposition 6.1 (`main.tex:2480-2525`): `topDiffSemimetric_diag_singletonAdd`,
  `proposition_6_1`, `proposition_6_1_of_ne_zero`, `proposition_6_1_euclidean`

## Formalization Notes

- **Theorem 5.1 (`main.tex:2309-2315`)**: Literal uniqueness of `tran(R)` in `Ext(R)` fails even
  for counting measure `D` (since `totalIndiffOrder X ∈ Ext (diagOrder X)` achieves distance `0`
  while differing from `diagOrder X` for `|X| ≥ 2`), and fails even among partial orders when
  `μ` lacks full support (e.g., `μ = dirac 0` on `Fin 2`). Optimality holds for every finite
  measure `μ`; under full support (`0 < μ({x})` for all `x`), `tran(R)` is unique up to
  asymmetric part in `Ext(R)` and strictly unique in `Ext(R) ∩ ℙ*(X)`.
- **Second Lemma 5.2 (`main.tex:2403-2406`, duplicate label in source)**: The claim that `tran(R)`
  is in-between `R` and `T ∈ Ext(R)` fails when `R` is already a preorder (e.g.,
  `R = diagOrder X`), because `InBetween` requires at least one step and every step changes the
  asymmetric part. The sharp repair holds whenever `¬ R.IsPreorder` (equivalently
  `R.IsPreorder ∨ InBetween ...`).
- **Proposition 6.1 proof (`main.tex:2515`)**: Minor typographical slip printing
  `2 ^ (|X| - 1) * μ({b})` instead of `2 ^ (|X| - 2) * μ({b})` for `D^μ(Δ_X, ≿₀)`. For general
  finite `μ` (which in the paper's convention includes the zero measure), non-embeddability holds
  for injective distance-preserving maps; when `μ ≠ 0`, even non-injective distance-preserving
  maps fail to exist.
-/

namespace Papers.arxiv_2203_04418

open MeasureTheory

public section

/-! ### Transitive Extensions and Transitive Closure -/

/-- The set `Ext(R)` of all transitive extensions (preorders extending `R^>`) of `R`. -/
def Ext {X : Type*} (R : AcyclicOrder X) : Set (AcyclicOrder X) :=
  {T | T.IsPreorder ∧ ∀ x y, R.asym x y → T.asym x y}

@[simp]
theorem mem_Ext_iff {X : Type*} {R T : AcyclicOrder X} :
    T ∈ Ext R ↔ T.IsPreorder ∧ ∀ x y, R.asym x y → T.asym x y := by
  rfl

/-- `T` is a best transitive extension of `R` relative to `D^μ` if `T ∈ Ext(R)` minimizes
`D^μ(R, ·)` over `Ext(R)`. -/
def IsBestTransitiveExt {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) (R T : AcyclicOrder X) : Prop :=
  T ∈ Ext R ∧ ∀ U ∈ Ext R, topDiffSemimetric μ R T ≤ topDiffSemimetric μ R U

theorem isBestTransitiveExt_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) (R T : AcyclicOrder X) :
    IsBestTransitiveExt μ R T ↔
      T ∈ Ext R ∧ ∀ U ∈ Ext R, topDiffSemimetric μ R T ≤ topDiffSemimetric μ R U := by
  rfl

private theorem transGen_rel_eq_or_transGen_asym {X : Type*} {R : AcyclicOrder X}
    (hanti : R.IsAntisymm) {x y : X} (h : Relation.TransGen R.rel x y) :
    x = y ∨ Relation.TransGen R.asym x y := by
  induction h with
  | @single c hxc =>
      by_cases heq : x = c
      · exact Or.inl heq
      · exact Or.inr (Relation.TransGen.single
          ((AcyclicOrder.asym_eq_of_antisymm_iff hanti).mpr ⟨hxc, heq⟩))
  | @tail b c _ hbc ih =>
      rcases ih with rfl | hab
      · by_cases heq : x = c
        · exact Or.inl heq
        · exact Or.inr (Relation.TransGen.single
            ((AcyclicOrder.asym_eq_of_antisymm_iff hanti).mpr ⟨hbc, heq⟩))
      · by_cases heq : b = c
        · exact Or.inr (heq ▸ hab)
        · exact Or.inr (Relation.TransGen.tail hab
            ((AcyclicOrder.asym_eq_of_antisymm_iff hanti).mpr ⟨hbc, heq⟩))

/-- The transitive closure `tran(R)` as an `AcyclicOrder` for an antisymmetric `R`. -/
def tranAcyclic {X : Type*} (R : AcyclicOrder X) (_hanti : R.IsAntisymm) : AcyclicOrder X where
  rel := tranClosure R.rel
  refl := tranClosure_refl_of_refl R.refl
  acyclic := isAcyclic_of_trans (tranClosure_trans R.rel)

theorem tranAcyclic_rel_iff {X : Type*} {R : AcyclicOrder X} {hanti : R.IsAntisymm}
    {x y : X} : (tranAcyclic R hanti).rel x y ↔ tranClosure R.rel x y := by
  rfl

/-- The transitive closure `tran(R)` of an antisymmetric acyclic order is a partial order. -/
theorem tranAcyclic_isPartialOrder {X : Type*} {R : AcyclicOrder X} (hanti : R.IsAntisymm) :
    (tranAcyclic R hanti).IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def,
    isAntisymmRel_def]
  refine ⟨tranClosure_trans R.rel, fun x y hxy hyx => ?_⟩
  rw [tranAcyclic_rel_iff, tranClosure_iff] at hxy hyx
  by_contra hne
  rcases transGen_rel_eq_or_transGen_asym hanti hxy with rfl | h1
  · exact hne rfl
  · rcases transGen_rel_eq_or_transGen_asym hanti hyx with heq | h2
    · exact hne heq.symm
    · have hacyc := isAcyclic_def.mp R.acyclic x
      rw [← AcyclicOrder.asym_eq_asymPart] at hacyc
      exact hacyc (Relation.TransGen.trans h1 h2)

theorem tranAcyclic_asym_iff_transGen_asym {X : Type*} {R : AcyclicOrder X}
    {hanti : R.IsAntisymm} {x y : X} :
    (tranAcyclic R hanti).asym x y ↔ Relation.TransGen R.asym x y := by
  have hantiT := (AcyclicOrder.isPartialOrder_def.mp (tranAcyclic_isPartialOrder hanti)).2
  constructor
  · intro h
    have hne : x ≠ y := (tranAcyclic R hanti).asym_ne h
    have hrel : Relation.TransGen R.rel x y := by
      simpa only [tranClosure_iff, tranAcyclic_rel_iff] using (AcyclicOrder.asym_iff.mp h).1
    rcases transGen_rel_eq_or_transGen_asym hanti hrel with rfl | hasym
    · exact False.elim (hne rfl)
    · exact hasym
  · intro h
    have hrel : (tranAcyclic R hanti).rel x y := by
      rw [tranAcyclic_rel_iff, tranClosure_iff]
      exact Relation.TransGen.mono (fun _ _ huv => (AcyclicOrder.asym_iff.mp huv).1) _ _ h
    refine (AcyclicOrder.asym_eq_of_antisymm_iff hantiT).mpr ⟨hrel, ?_⟩
    rintro rfl
    have hacyc := isAcyclic_def.mp R.acyclic x
    rw [← AcyclicOrder.asym_eq_asymPart] at hacyc
    exact hacyc h

theorem tranAcyclic_asym_iff {X : Type*} {R : AcyclicOrder X} {hanti : R.IsAntisymm}
    {x y : X} : (tranAcyclic R hanti).asym x y ↔ tranClosure R.rel x y ∧ x ≠ y := by
  have hantiT := (AcyclicOrder.isPartialOrder_def.mp (tranAcyclic_isPartialOrder hanti)).2
  rw [AcyclicOrder.asym_eq_of_antisymm_iff hantiT, tranAcyclic_rel_iff]

theorem tranAcyclic_eq_self_of_isPreorder {X : Type*} {R : AcyclicOrder X}
    (hanti : R.IsAntisymm) (hpre : R.IsPreorder) : tranAcyclic R hanti = R := by
  ext x y
  rw [tranAcyclic_rel_iff]
  refine ⟨fun h => tranClosure_minimal (fun _ _ huv => huv)
      (AcyclicOrder.isPreorder_def.mp hpre) h, fun h => ?_⟩
  rw [tranClosure_iff]; exact Relation.TransGen.single h

/-- For any antisymmetric acyclic order `R`, `tran(R)` is a partial order extending `R`, and
for every `T ∈ Ext(R)`, `R^> ⊆ tran(R)^> ⊆ T^>`. -/
theorem first_lemma_5_2 {X : Type*} {R : AcyclicOrder X} (hanti : R.IsAntisymm) :
    (tranAcyclic R hanti).IsPartialOrder ∧ tranAcyclic R hanti ∈ Ext R ∧
      ∀ T ∈ Ext R, ∀ x y : X,
        (R.asym x y → (tranAcyclic R hanti).asym x y) ∧
          ((tranAcyclic R hanti).asym x y → T.asym x y) := by
  have hpo := tranAcyclic_isPartialOrder hanti
  have hpre := (AcyclicOrder.isPartialOrder_def.mp hpo).1
  have hsub : ∀ x y : X, R.asym x y → (tranAcyclic R hanti).asym x y := fun x y h =>
    tranAcyclic_asym_iff_transGen_asym.mpr (Relation.TransGen.single h)
  refine ⟨hpo, mem_Ext_iff.mpr ⟨hpre, hsub⟩, fun T hT x y => ⟨hsub x y, fun h => ?_⟩⟩
  rw [tranAcyclic_asym_iff_transGen_asym, ← tranClosure_iff] at h
  have hT_qt : IsTransRel T.asym := by
    rw [AcyclicOrder.asym_eq_asymPart]
    exact isQuasitransitive_def.mp (isQuasitransitive_of_trans
      (AcyclicOrder.isPreorder_def.mp (mem_Ext_iff.mp hT).1))
  exact tranClosure_minimal (mem_Ext_iff.mp hT).2 hT_qt h

/-! ### Example 5.1 and Footnote 13 -/

private abbrev ex51RRel (x y : Fin 4) : Prop :=
  x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)

private abbrev ex51TRel (x y : Fin 4) : Prop :=
  x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)

private def ex51RBool (x y : Fin 4) : Bool := decide (ex51RRel x y)
private def ex51TBool (x y : Fin 4) : Bool := decide (ex51TRel x y)
private def ex51LinBool (x y : Fin 4) : Bool := decide (x ≤ y)

private theorem ex51RRel_acyclic : IsAcyclic ex51RRel := by
  apply isAcyclic_of_subrel_asym (R₂ := fun x y : Fin 4 => x ≤ y)
  · intro x y h; rw [asymPart_iff] at h ⊢
    exact (by decide : ∀ u v : Fin 4,
      (ex51RRel u v ∧ ¬ ex51RRel v u) → (u ≤ v ∧ ¬ v ≤ u)) x y h
  · exact isAcyclic_of_trans (isTransRel_def.mpr fun _ _ _ => le_trans)

private theorem ex51TRel_trans : IsTransRel ex51TRel :=
  isTransRel_def.mpr fun x y z =>
    (by decide : ∀ u v w : Fin 4, ex51TRel u v → ex51TRel v w → ex51TRel u w) x y z

/-- The 4-element antisymmetric acyclic order `0 ≻ 1 ≻ 2 ≻ 3`. -/
def ex51R : AcyclicOrder (Fin 4) where
  rel := ex51RRel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := ex51RRel_acyclic

/-- The 4-element partial order with strict comparisons `0 ≻ 1` and `2 ≻ 3`. -/
def ex51T : AcyclicOrder (Fin 4) where
  rel := ex51TRel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans ex51TRel_trans

@[simp]
theorem ex51R_rel {x y : Fin 4} :
    ex51R.rel x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := by rfl

@[simp]
theorem ex51T_rel {x y : Fin 4} :
    ex51T.rel x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) := by rfl

/-- `ex51R` is antisymmetric on `Fin 4`. -/
theorem ex51R_isAntisymm : ex51R.IsAntisymm := by
  rw [AcyclicOrder.isAntisymm_def, isAntisymmRel_def]; simp only [ex51R_rel]; decide

/-- `ex51T` is a partial order on `Fin 4`. -/
theorem ex51T_isPartialOrder : ex51T.IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def]
  exact ⟨ex51TRel_trans, isAntisymmRel_def.mpr (by simp only [ex51T_rel]; decide)⟩

/-- `ex51T` is not a transitive extension of `ex51R`. -/
theorem ex51T_not_mem_Ext : ex51T ∉ Ext ex51R := by
  intro h
  have h12R : ex51R.asym 1 2 := by rw [AcyclicOrder.asym_iff, ex51R_rel, ex51R_rel]; decide
  have h12T := (mem_Ext_iff.mp h).2 1 2 h12R
  rw [AcyclicOrder.asym_iff, ex51T_rel, ex51T_rel] at h12T
  exact (by decide : ¬ (ex51TRel 1 2 ∧ ¬ ex51TRel 2 1)) h12T

private theorem ex51_tranAcyclic_rel {x y : Fin 4} :
    (tranAcyclic ex51R ex51R_isAntisymm).rel x y ↔ x ≤ y := by
  rw [tranAcyclic_rel_iff]
  constructor
  · refine tranClosure_minimal (fun u v huv => ?_)
      (isTransRel_def.mpr fun (a b c : Fin 4) (h1 : a ≤ b) (h2 : b ≤ c) => le_trans h1 h2)
    rw [ex51R_rel] at huv
    exact (by decide : ∀ a b : Fin 4, ex51RRel a b → a ≤ b) u v huv
  · rw [tranClosure_iff]
    have h01 : ex51R.rel 0 1 := ex51R_rel.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h12 : ex51R.rel 1 2 := ex51R_rel.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h23 : ex51R.rel 2 3 := ex51R_rel.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    intro hxy
    fin_cases x <;> fin_cases y <;> try contradiction
    all_goals first
      | exact Relation.TransGen.single (ex51R_rel.mpr (Or.inl rfl))
      | exact Relation.TransGen.single h01
      | exact Relation.TransGen.single h12
      | exact Relation.TransGen.single h23
      | exact Relation.TransGen.tail (Relation.TransGen.single h01) h12
      | exact Relation.TransGen.tail (Relation.TransGen.single h12) h23
      | exact Relation.TransGen.tail
          (Relation.TransGen.tail (Relation.TransGen.single h01) h12) h23

private def decMaximals4 (r : Fin 4 → Fin 4 → Bool) (S : Finset (Fin 4)) : Finset (Fin 4) :=
  S.filter fun x => ∀ y ∈ S, !(r y x && !r x y)

private theorem maximalsFinset_eq_decMaximals4 {R : AcyclicOrder (Fin 4)}
    (r : Fin 4 → Fin 4 → Bool) (hr : ∀ x y, R.rel x y ↔ r x y = true) (S : Finset (Fin 4)) :
    maximalsFinset S R.rel = decMaximals4 r S := by
  ext x
  simp only [mem_maximalsFinset, asymPart_iff, hr, decMaximals4, Finset.mem_filter]
  refine and_congr_right fun _ => forall₂_congr fun y _ => ?_
  cases r y x <;> cases r x y <;> decide

private theorem ex51R_bool_iff (x y : Fin 4) : ex51R.rel x y ↔ ex51RBool x y = true := by
  rw [ex51R_rel, ex51RBool, decide_eq_true_eq]

private theorem ex51T_bool_iff (x y : Fin 4) : ex51T.rel x y ↔ ex51TBool x y = true := by
  rw [ex51T_rel, ex51TBool, decide_eq_true_eq]

private theorem ex51Lin_bool_iff (x y : Fin 4) :
    (tranAcyclic ex51R ex51R_isAntisymm).rel x y ↔ ex51LinBool x y = true := by
  rw [ex51_tranAcyclic_rel, ex51LinBool, decide_eq_true_eq]

/-- Top-difference distance `D(ex51R, ex51T) = 4`. -/
theorem ex51_topDiffDist_ex51T : topDiffDist ex51R ex51T = 4 := by
  rw [topDiffDist_eq_sum_card]
  have hsum :
      (∑ S : Finset (Fin 4),
          (symmDiff (maximalsFinset S ex51R.rel) (maximalsFinset S ex51T.rel)).card) =
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          (symmDiff (decMaximals4 ex51RBool S) (decMaximals4 ex51TBool S)).card := by
    rw [Finset.powerset_univ]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [maximalsFinset_eq_decMaximals4 ex51RBool ex51R_bool_iff,
      maximalsFinset_eq_decMaximals4 ex51TBool ex51T_bool_iff]
  have hval :
      (∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          (symmDiff (decMaximals4 ex51RBool S) (decMaximals4 ex51TBool S)).card) = 4 := by
    decide
  rw [← Nat.cast_sum, hsum, hval]; norm_num

/-- Top-difference distance `D(ex51R, tran(ex51R)) = 5`. -/
theorem ex51_topDiffDist_tranAcyclic :
    topDiffDist ex51R (tranAcyclic ex51R ex51R_isAntisymm) = 5 := by
  rw [topDiffDist_eq_sum_card]
  have hsum :
      (∑ S : Finset (Fin 4),
          (symmDiff (maximalsFinset S ex51R.rel)
            (maximalsFinset S (tranAcyclic ex51R ex51R_isAntisymm).rel)).card) =
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          (symmDiff (decMaximals4 ex51RBool S) (decMaximals4 ex51LinBool S)).card := by
    rw [Finset.powerset_univ]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [maximalsFinset_eq_decMaximals4 ex51RBool ex51R_bool_iff,
      maximalsFinset_eq_decMaximals4 ex51LinBool ex51Lin_bool_iff]
  have hval :
      (∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          (symmDiff (decMaximals4 ex51RBool S) (decMaximals4 ex51LinBool S)).card) = 5 := by
    decide
  rw [← Nat.cast_sum, hsum, hval]; norm_num

/-- `ex51T` is strictly closer to `ex51R` than `tran(ex51R)` under `D`. -/
theorem ex51_topDiffDist_lt :
    topDiffDist ex51R ex51T < topDiffDist ex51R (tranAcyclic ex51R ex51R_isAntisymm) := by
  rw [ex51_topDiffDist_ex51T, ex51_topDiffDist_tranAcyclic]; norm_num

/-- Reflexive, antisymmetric, cyclic 3-element relation `Δ_X ⊔ {(0,1), (1,2), (2,0)}`. -/
def fn13CyclicRel (x y : Fin 3) : Prop :=
  x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

@[simp]
theorem fn13CyclicRel_iff {x y : Fin 3} :
    fn13CyclicRel x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by rfl

/-- A 3-element reflexive antisymmetric relation with a 3-cycle has `tranClosure` equal to
`X × X` and fails to preserve strict comparisons. -/
theorem fn13CyclicRel_properties :
    IsReflRel fn13CyclicRel ∧ IsAntisymmRel fn13CyclicRel ∧ ¬ IsAcyclic fn13CyclicRel ∧
      tranClosure fn13CyclicRel = (totalIndiffOrder (Fin 3)).rel ∧
      ¬ (∀ x y, asymPart fn13CyclicRel x y →
        asymPart (tranClosure fn13CyclicRel) x y) := by
  have hrefl : IsReflRel fn13CyclicRel := isReflRel_def.mpr fun _ => Or.inl rfl
  have hanti : IsAntisymmRel fn13CyclicRel := isAntisymmRel_def.mpr (by
    simp only [fn13CyclicRel_iff]; decide)
  have h01 : asymPart fn13CyclicRel 0 1 := by
    rw [asymPart_iff]; simp only [fn13CyclicRel_iff]; decide
  have h12 : asymPart fn13CyclicRel 1 2 := by
    rw [asymPart_iff]; simp only [fn13CyclicRel_iff]; decide
  have h20 : asymPart fn13CyclicRel 2 0 := by
    rw [asymPart_iff]; simp only [fn13CyclicRel_iff]; decide
  have hcyc : ¬ IsAcyclic fn13CyclicRel := fun h =>
    isAcyclic_def.mp h 0
      (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single h01) h12) h20)
  have htran : tranClosure fn13CyclicRel = (totalIndiffOrder (Fin 3)).rel := by
    funext x y
    refine propext ⟨fun _ => totalIndiffOrder_rel, fun _ => ?_⟩
    rw [tranClosure_iff]
    have hstep : ∀ u : Fin 3, fn13CyclicRel u (u + 1) := fun u => by
      simp only [fn13CyclicRel_iff]; revert u; decide
    rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 1 + 1) x y with
      rfl | rfl | rfl
    · exact Relation.TransGen.single (Or.inl rfl)
    · exact Relation.TransGen.single (hstep x)
    · exact Relation.TransGen.tail (Relation.TransGen.single (hstep x)) (hstep (x + 1))
  refine ⟨hrefl, hanti, hcyc, htran, fun h => ?_⟩
  have h01' := h 0 1 h01
  rw [htran, asymPart_iff] at h01'
  exact h01'.2 totalIndiffOrder_rel

/-- Non-antisymmetric acyclic 3-element order `(X × X) \ {(2, 1)}`. -/
def fn13NonAntisymm : AcyclicOrder (Fin 3) where
  rel x y := ¬ (x = 2 ∧ y = 1)
  refl := isReflRel_def.mpr fun _ ⟨h1, h2⟩ => absurd (h1.symm.trans h2) (by decide)
  acyclic := by
    have htr : IsAcyclic (fun x y : Fin 3 => (x = 1 ∧ y = 2) ∨ x = y) := by
      apply isAcyclic_of_trans
      rw [isTransRel_def]
      intro x y z hxy hyz
      rcases hxy with ⟨rfl, rfl⟩ | rfl
      · rcases hyz with ⟨h21, _⟩ | rfl
        · exact absurd h21 (by decide)
        · exact Or.inl ⟨rfl, rfl⟩
      · exact hyz
    apply isAcyclic_of_subrel_asym _ htr
    intro x y hxy
    rw [asymPart_iff] at hxy ⊢
    have heq : x = 1 ∧ y = 2 := by tauto
    refine ⟨Or.inl heq, ?_⟩
    rintro (⟨h1, _⟩ | h12)
    · exact absurd (heq.2.symm.trans h1) (by decide)
    · exact absurd (heq.1.symm.trans (h12.symm.trans heq.2)) (by decide)

/-- A 3-element non-antisymmetric acyclic order whose transitive closure is `X × X`, while
`totalIndiffOrder (Fin 3)` does not belong to `Ext fn13NonAntisymm`. -/
theorem fn13NonAntisymm_properties :
    ¬ fn13NonAntisymm.IsAntisymm ∧
      tranClosure fn13NonAntisymm.rel = (totalIndiffOrder (Fin 3)).rel ∧
      totalIndiffOrder (Fin 3) ∉ Ext fn13NonAntisymm := by
  have hnotAnti : ¬ fn13NonAntisymm.IsAntisymm := fun h => by
    have h01 : fn13NonAntisymm.rel 0 1 := by simp [fn13NonAntisymm]
    have h10 : fn13NonAntisymm.rel 1 0 := by simp [fn13NonAntisymm]
    exact absurd (isAntisymmRel_def.mp (AcyclicOrder.isAntisymm_def.mp h) 0 1 h01 h10) (by decide)
  have htran : tranClosure fn13NonAntisymm.rel = (totalIndiffOrder (Fin 3)).rel := by
    funext x y
    refine propext ⟨fun _ => totalIndiffOrder_rel, fun _ => ?_⟩
    rw [tranClosure_iff]
    by_cases h : x = 2 ∧ y = 1
    · rcases h with ⟨rfl, rfl⟩
      exact Relation.TransGen.tail
        (Relation.TransGen.single (by simp [fn13NonAntisymm] : fn13NonAntisymm.rel 2 0))
        (by simp [fn13NonAntisymm] : fn13NonAntisymm.rel 0 1)
    · exact Relation.TransGen.single h
  refine ⟨hnotAnti, htran, fun hExt => ?_⟩
  have h12 : fn13NonAntisymm.asym 1 2 := by
    rw [AcyclicOrder.asym_iff]; simp [fn13NonAntisymm]
  exact totalIndiffOrder_asym ((mem_Ext_iff.mp hExt).2 1 2 h12)

/-! ### Second Lemma 5.2 (Counterexample and Repair) -/

/-- When `R` is already transitive, `tran(R) = R` need not lie strictly in-between `R` and
`T ∈ Ext(R)`: `diagOrder X` is antisymmetric and in `Ext(diagOrder X)`, yet
`¬ InBetween (diagOrder X) (tran(diagOrder X)) (diagOrder X)`. -/
theorem second_lemma_5_2_counterexample (X : Type*) :
    (diagOrder X).IsAntisymm ∧ diagOrder X ∈ Ext (diagOrder X) ∧
      ¬ InBetween (diagOrder X)
        (tranAcyclic (diagOrder X)
          (AcyclicOrder.isPartialOrder_def.mp (diagOrder_isPartialOrder X)).2)
        (diagOrder X) := by
  have hpo := AcyclicOrder.isPartialOrder_def.mp (diagOrder_isPartialOrder X)
  have hself : tranAcyclic (diagOrder X) hpo.2 = diagOrder X :=
    tranAcyclic_eq_self_of_isPreorder hpo.2 hpo.1
  refine ⟨hpo.2, mem_Ext_iff.mpr ⟨hpo.1, fun _ _ h => h⟩, ?_⟩
  rw [hself]
  exact not_inBetween_self (diagOrder X) (diagOrder X)

private noncomputable def missingTranFinset {X : Type*} [Fintype X]
    (R : AcyclicOrder X) : Finset (X × X) :=
  @Finset.filter (X × X) (fun p => tranClosure R.rel p.1 p.2 ∧ ¬ R.rel p.1 p.2)
    (Classical.decPred _) Finset.univ

@[simp]
private theorem mem_missingTranFinset {X : Type*} [Fintype X] {R : AcyclicOrder X}
    {p : X × X} :
    p ∈ missingTranFinset R ↔ tranClosure R.rel p.1 p.2 ∧ ¬ R.rel p.1 p.2 := by
  classical
  simp [missingTranFinset]

private theorem missingTranFinset_nonempty_of_not_isPreorder {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hnt : ¬ R.IsPreorder) : (missingTranFinset R).Nonempty := by
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnone
  apply hnt
  rw [AcyclicOrder.isPreorder_def, isTransRel_def]
  intro x y z hxy hyz
  by_contra hnot
  have htran : tranClosure R.rel x z :=
    tranClosure_iff.mpr (Relation.TransGen.tail (Relation.TransGen.single hxy) hyz)
  exact hnone (x, z) (mem_missingTranFinset.mpr ⟨htran, hnot⟩)

private theorem second_lemma_5_2_aux {X : Type*} [Fintype X] :
    ∀ n : ℕ, ∀ R T : AcyclicOrder X, (missingTranFinset R).card = n →
      ∀ (hanti : R.IsAntisymm), ¬ R.IsPreorder → T ∈ Ext R →
        InBetween R (tranAcyclic R hanti) T := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro R T hn hanti hnt hT
      obtain ⟨⟨a, b⟩, hab_mem⟩ := missingTranFinset_nonempty_of_not_isPreorder hnt
      rcases mem_missingTranFinset.mp hab_mem with ⟨htran_ab, hnot_ab⟩
      have hab : a ≠ b := fun heq => hnot_ab (heq ▸ isReflRel_def.mp R.refl a)
      have hpoT := AcyclicOrder.isPartialOrder_def.mp (tranAcyclic_isPartialOrder hanti)
      have hnot_ba : ¬ R.rel b a := by
        intro hba
        exact hab (isAntisymmRel_def.mp (AcyclicOrder.isAntisymm_def.mp hpoT.2) a b
          ((tranAcyclic_rel_iff).mpr htran_ab)
          ((tranAcyclic_rel_iff).mpr (rel_subset_tranClosure hba)))
      have hrel : Incomp R.rel a b := incomp_iff.mpr ⟨hnot_ab, hnot_ba⟩
      have hinc : Incomp R.asym a b := incomp_iff.mpr
        ⟨fun h => hnot_ab (AcyclicOrder.asym_iff.mp h).1,
         fun h => hnot_ba (AcyclicOrder.asym_iff.mp h).1⟩
      have hinc' : Incomp (asymPart R.rel) a b := by
        rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc
      have hT_ab : T.asym a b :=
        ((first_lemma_5_2 hanti).2.2 T hT a b).2 (tranAcyclic_asym_iff.mpr ⟨htran_ab, hab⟩)
      have hsub_raw : ∀ x y, rawSingleAdd R.rel a b x y → (tranAcyclic R hanti).rel x y := by
        intro x y hxy
        rw [rawSingleAdd_iff] at hxy
        simp only [hinc', hrel, true_and, not_true_eq_false, false_and, or_false] at hxy
        rcases hxy with hRxy | ⟨rfl, rfl⟩
        · exact (tranAcyclic_rel_iff).mpr (rel_subset_tranClosure hRxy)
        · exact (tranAcyclic_rel_iff).mpr htran_ab
      have hacyc : IsAcyclic (rawSingleAdd R.rel a b) := by
        apply isAcyclic_of_subrel_asym _ (tranAcyclic R hanti).acyclic
        intro x y hxy
        rw [asymPart_iff] at hxy ⊢
        have hne_xy : x ≠ y := fun heq =>
          hxy.2 (heq ▸ isReflRel_def.mp (rawSingleAdd_refl R.refl hab hinc') y)
        exact ⟨hsub_raw x y hxy.1, fun hyx => hne_xy (isAntisymmRel_def.mp
          (AcyclicOrder.isAntisymm_def.mp hpoT.2) x y (hsub_raw x y hxy.1) hyx)⟩
      let R₀ := singleAdd R a b hab hinc hacyc
      have hstep : OneStepPerturb R R₀ T := OneStepPerturb.add a b hab hinc hT_ab hacyc rfl
      have hR₀_sub : ∀ x y, R₀.rel x y → (tranAcyclic R hanti).rel x y := by
        intro x y hxy
        rw [singleAdd_rel_of_incomp hab hinc hacyc hrel] at hxy
        rcases hxy with hRxy | ⟨rfl, rfl⟩
        · exact (tranAcyclic_rel_iff).mpr (rel_subset_tranClosure hRxy)
        · exact (tranAcyclic_rel_iff).mpr htran_ab
      have hanti₀ : R₀.IsAntisymm := by
        rw [AcyclicOrder.isAntisymm_def, isAntisymmRel_def]
        intro x y hxy hyx
        exact isAntisymmRel_def.mp (AcyclicOrder.isAntisymm_def.mp hpoT.2) x y
          (hR₀_sub x y hxy) (hR₀_sub y x hyx)
      have htran₀_eq : tranAcyclic R₀ hanti₀ = tranAcyclic R hanti := by
        ext x y
        rw [tranAcyclic_rel_iff, tranAcyclic_rel_iff]
        constructor
        · exact tranClosure_minimal hR₀_sub (AcyclicOrder.isPreorder_def.mp hpoT.1)
        · rw [tranClosure_iff, tranClosure_iff]
          exact Relation.TransGen.mono (fun u v huv =>
            (singleAdd_rel_of_incomp hab hinc hacyc hrel).mpr (Or.inl huv)) _ _
      by_cases hpre₀ : R₀.IsPreorder
      · have hR₀_eq : R₀ = tranAcyclic R hanti := by
          rw [← htran₀_eq, tranAcyclic_eq_self_of_isPreorder hanti₀ hpre₀]
        rw [← hR₀_eq]; exact inBetween_of_oneStepPerturb hstep
      · have hT₀ : T ∈ Ext R₀ := by
          refine mem_Ext_iff.mpr ⟨(mem_Ext_iff.mp hT).1, fun x y hxy => ?_⟩
          rw [singleAdd_asym_iff hab hinc hacyc] at hxy
          rcases hxy with hRxy | ⟨rfl, rfl⟩
          · exact (mem_Ext_iff.mp hT).2 x y hRxy
          · exact hT_ab
        have hlt : (missingTranFinset R₀).card < n := by
          rw [← hn]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => ?_, fun heq => ?_⟩
          · rw [mem_missingTranFinset] at hp ⊢
            have htp : tranClosure R.rel p.1 p.2 := by
              change (tranAcyclic R hanti).rel p.1 p.2
              rw [← htran₀_eq]; exact hp.1
            exact ⟨htp, fun hRp => hp.2 ((singleAdd_rel_of_incomp hab hinc hacyc hrel).mpr
              (Or.inl hRp))⟩
          · have hmem₀ : (a, b) ∈ missingTranFinset R₀ := by
              rw [heq, mem_missingTranFinset]; exact ⟨htran_ab, hnot_ab⟩
            rw [mem_missingTranFinset] at hmem₀
            exact hmem₀.2 ((singleAdd_rel_of_incomp hab hinc hacyc hrel).mpr (Or.inr ⟨rfl, rfl⟩))
        have htail : InBetween R₀ (tranAcyclic R₀ hanti₀) T :=
          ih (missingTranFinset R₀).card hlt R₀ T rfl hanti₀ hpre₀ hT₀
        rw [htran₀_eq, inBetween_iff] at htail
        exact inBetween_iff.mpr (Relation.TransGen.head hstep htail)

/-- When a finite antisymmetric acyclic order `R` is not a preorder and `T ∈ Ext(R)`,
`tran(R)` lies strictly in-between `R` and `T`. -/
theorem second_lemma_5_2_of_not_isPreorder {X : Type*} [Finite X] {R T : AcyclicOrder X}
    (hanti : R.IsAntisymm) (hnt : ¬ R.IsPreorder) (hT : T ∈ Ext R) :
    InBetween R (tranAcyclic R hanti) T := by
  let _ : Fintype X := Fintype.ofFinite X
  exact second_lemma_5_2_aux (missingTranFinset R).card R T rfl hanti hnt hT

/-- For any antisymmetric acyclic order `R` on a finite set and `T ∈ Ext(R)`, either `R` is
already a preorder or `tran(R)` lies strictly in-between `R` and `T`. -/
theorem second_lemma_5_2_repair {X : Type*} [Finite X] {R T : AcyclicOrder X}
    (hanti : R.IsAntisymm) (hT : T ∈ Ext R) :
    R.IsPreorder ∨ InBetween R (tranAcyclic R hanti) T := by
  by_cases hpre : R.IsPreorder
  · exact Or.inl hpre
  · exact Or.inr (second_lemma_5_2_of_not_isPreorder hanti hpre hT)

/-- Either `tran(R) = R` or `tran(R)` lies strictly in-between `R` and `T ∈ Ext(R)`. -/
theorem second_lemma_5_2_repair_eq {X : Type*} [Finite X] {R T : AcyclicOrder X}
    (hanti : R.IsAntisymm) (hT : T ∈ Ext R) :
    tranAcyclic R hanti = R ∨ InBetween R (tranAcyclic R hanti) T := by
  rcases second_lemma_5_2_repair hanti hT with hpre | hbtw
  · exact Or.inl (tranAcyclic_eq_self_of_isPreorder hanti hpre)
  · exact Or.inr hbtw

/-! ### Optimality and Uniqueness of Best Transitive Extensions -/

/-- For every finite measure `μ` and every antisymmetric acyclic order `R`, `tran(R)` is a best
transitive extension of `R` relative to `D^μ`. -/
theorem theorem_5_1_optimality {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {R : AcyclicOrder X} (hanti : R.IsAntisymm) :
    IsBestTransitiveExt μ R (tranAcyclic R hanti) := by
  refine (isBestTransitiveExt_def μ R _).mpr ⟨(first_lemma_5_2 hanti).2.1, fun U hU => ?_⟩
  by_cases hpre : R.IsPreorder
  · rw [tranAcyclic_eq_self_of_isPreorder hanti hpre, (topDiffSemimetric_isSemimetric μ).self]
    exact (topDiffSemimetric_isSemimetric μ).nonneg R U
  · have hbtw := second_lemma_5_2_of_not_isPreorder hanti hpre hU
    have hadd := axiom1_iff.mp (topDiffSemimetric_axiom1 μ) R (tranAcyclic R hanti) U hbtw
    have hnonneg := (topDiffSemimetric_isSemimetric μ).nonneg (tranAcyclic R hanti) U
    linarith

/-- Even under counting measure `D`, uniqueness in `Ext(R)` fails for `|X| ≥ 2`:
`totalIndiffOrder X` belongs to `Ext(Δ_X)` and is a best transitive extension of `Δ_X`, yet
differs from `tran(Δ_X) = Δ_X`. -/
theorem theorem_5_1_uniqueness_counterexample_counting {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (hcard : 2 ≤ Fintype.card X) :
    totalIndiffOrder X ∈ Ext (diagOrder X) ∧
      IsBestTransitiveExt (Measure.count : Measure X) (diagOrder X) (totalIndiffOrder X) ∧
      totalIndiffOrder X ≠
        tranAcyclic (diagOrder X)
          (AcyclicOrder.isPartialOrder_def.mp (diagOrder_isPartialOrder X)).2 := by
  have hpoΔ := AcyclicOrder.isPartialOrder_def.mp (diagOrder_isPartialOrder X)
  have hExt : totalIndiffOrder X ∈ Ext (diagOrder X) :=
    mem_Ext_iff.mpr ⟨(AcyclicOrder.isTotalPreorder_def.mp (totalIndiffOrder_isTotalPreorder X)).1,
      fun _ _ h => False.elim (diagOrder_asym h)⟩
  have hzero :
      topDiffSemimetric (Measure.count : Measure X) (diagOrder X) (totalIndiffOrder X) = 0 :=
    topDiffSemimetric_diag_totalIndiff Measure.count
  have hbest :
      IsBestTransitiveExt (Measure.count : Measure X) (diagOrder X) (totalIndiffOrder X) := by
    refine (isBestTransitiveExt_def Measure.count (diagOrder X) _).mpr ⟨hExt, fun U _ => ?_⟩
    rw [hzero, topDiffSemimetric_def]
    exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hne : totalIndiffOrder X ≠ tranAcyclic (diagOrder X) hpoΔ.2 := by
    intro heq
    rw [tranAcyclic_eq_self_of_isPreorder hpoΔ.2 hpoΔ.1] at heq
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hrel : (totalIndiffOrder X).rel x y := totalIndiffOrder_rel
    rw [heq, diagOrder_rel] at hrel
    exact hxy hrel
  exact ⟨hExt, hbest, hne⟩

/-- Uniqueness even within `ℙ*(X)` fails when `μ` lacks full support: on `Fin 2` with
`μ = dirac 0`, the partial order `0 ≻ 1` differs from `Δ_X = tran(Δ_X)` yet is a best
transitive extension of `Δ_X`. -/
theorem theorem_5_1_uniqueness_counterexample_partialOrder :
    ∃ T : AcyclicOrder (Fin 2),
      T ∈ Ext (diagOrder (Fin 2)) ∩ partialOrdersSet (Fin 2) ∧
        T ≠ diagOrder (Fin 2) ∧
        T ≠ tranAcyclic (diagOrder (Fin 2))
          (AcyclicOrder.isPartialOrder_def.mp (diagOrder_isPartialOrder (Fin 2))).2 ∧
        IsBestTransitiveExt (Measure.dirac (0 : Fin 2)) (diagOrder (Fin 2)) T := by
  let T : AcyclicOrder (Fin 2) :=
    { rel := fun x y => x ≤ y
      refl := isReflRel_def.mpr fun _ => le_rfl
      acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun _ _ _ => le_trans) }
  have hpo : T.IsPartialOrder := by
    rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def]
    exact ⟨isTransRel_def.mpr fun _ _ _ => le_trans,
      isAntisymmRel_def.mpr fun _ _ h1 h2 => le_antisymm h1 h2⟩
  have hpoΔ := AcyclicOrder.isPartialOrder_def.mp (diagOrder_isPartialOrder (Fin 2))
  have hExt : T ∈ Ext (diagOrder (Fin 2)) :=
    mem_Ext_iff.mpr ⟨(AcyclicOrder.isPartialOrder_def.mp hpo).1,
      fun _ _ h => False.elim (diagOrder_asym h)⟩
  have hne : T ≠ diagOrder (Fin 2) := by
    intro heq
    have h01 : T.rel 0 1 := by decide
    rw [heq, diagOrder_rel] at h01
    exact absurd h01 (by decide)
  have hne_tran : T ≠ tranAcyclic (diagOrder (Fin 2)) hpoΔ.2 := by
    rwa [tranAcyclic_eq_self_of_isPreorder hpoΔ.2 hpoΔ.1]
  have hzero : topDiffSemimetric (Measure.dirac (0 : Fin 2)) (diagOrder (Fin 2)) T = 0 := by
    rw [topDiffSemimetric_def]
    apply Finset.sum_eq_zero
    intro S _
    have h0not : (0 : Fin 2) ∉
        symmDiff (maximalsFinset S (diagOrder (Fin 2)).rel) (maximalsFinset S T.rel) := by
      rw [Finset.mem_symmDiff]
      have h0eq : (0 : Fin 2) ∈ maximalsFinset S (diagOrder (Fin 2)).rel ↔
          (0 : Fin 2) ∈ maximalsFinset S T.rel := by
        simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart]
        refine ⟨fun ⟨h0S, _⟩ => ⟨h0S, fun y _ hy0 => ?_⟩, fun ⟨h0S, _⟩ => ⟨h0S, fun _ _ h =>
          diagOrder_asym h⟩⟩
        rw [AcyclicOrder.asym_iff] at hy0
        have hyz : y = 0 := le_antisymm hy0.1 (Fin.zero_le y)
        exact hy0.2 (hyz ▸ le_rfl)
      tauto
    have h0not_coe : (0 : Fin 2) ∉
        ((symmDiff (maximalsFinset S (diagOrder (Fin 2)).rel) (maximalsFinset S T.rel) :
          Finset (Fin 2)) : Set (Fin 2)) :=
      Finset.mem_coe.not.mpr h0not
    rw [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem h0not_coe, ENNReal.toReal_zero]
  have hbest : IsBestTransitiveExt (Measure.dirac (0 : Fin 2)) (diagOrder (Fin 2)) T := by
    refine (isBestTransitiveExt_def _ _ _).mpr ⟨hExt, fun U _ => ?_⟩
    rw [hzero]
    exact (topDiffSemimetric_isSemimetric (Measure.dirac (0 : Fin 2))).nonneg _ U
  exact ⟨T, ⟨hExt, mem_partialOrdersSet.mpr hpo⟩, hne, hne_tran, hbest⟩

/-- When `μ` has full support, every best transitive extension of an antisymmetric acyclic
order `R` has the same asymmetric part as `tran(R)`. -/
theorem theorem_5_1_unique_asym_of_fullSupport {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : ∀ x : X, 0 < μ.real {x}) {R T : AcyclicOrder X} (hanti : R.IsAntisymm)
    (hbest : IsBestTransitiveExt μ R T) :
    T.asym = (tranAcyclic R hanti).asym := by
  let tranR := tranAcyclic R hanti
  have hanti_tran := (AcyclicOrder.isPartialOrder_def.mp (tranAcyclic_isPartialOrder hanti)).2
  have hopt := theorem_5_1_optimality μ hanti
  have hle1 : topDiffSemimetric μ R tranR ≤ topDiffSemimetric μ R T :=
    ((isBestTransitiveExt_def μ R tranR).mp hopt).2 T
      ((isBestTransitiveExt_def μ R T).mp hbest).1
  have hle2 : topDiffSemimetric μ R T ≤ topDiffSemimetric μ R tranR :=
    ((isBestTransitiveExt_def μ R T).mp hbest).2 tranR
      ((isBestTransitiveExt_def μ R tranR).mp hopt).1
  have heq : topDiffSemimetric μ R T = topDiffSemimetric μ R tranR := le_antisymm hle2 hle1
  have hzero_T : topDiffSemimetric μ tranR T = 0 := by
    by_cases hpre : R.IsPreorder
    · have hEq : tranR = R := tranAcyclic_eq_self_of_isPreorder hanti hpre
      rw [hEq, heq, ← hEq, (topDiffSemimetric_isSemimetric μ).self]
    · have hbtw := second_lemma_5_2_of_not_isPreorder hanti hpre
        ((isBestTransitiveExt_def μ R T).mp hbest).1
      have hadd := axiom1_iff.mp (topDiffSemimetric_axiom1 μ) R tranR T hbtw
      linarith
  let TStar := asymStrip T
  have hasym_TStar : T.asym = TStar.asym := by
    funext x y; exact propext asymStrip_asym.symm
  have hD_TStar : topDiffSemimetric μ T TStar = 0 :=
    axiom4_iff.mp (topDiffSemimetric_axiom4 μ) T TStar hasym_TStar
  have htri := (topDiffSemimetric_isSemimetric μ).triangle tranR T TStar
  have hnonneg := (topDiffSemimetric_isSemimetric μ).nonneg tranR TStar
  have hzero_TStar : topDiffSemimetric μ tranR TStar = 0 := by linarith
  by_contra hne_asym
  have hne : tranR ≠ TStar :=
    fun h => hne_asym (hasym_TStar.trans (congrArg AcyclicOrder.asym h.symm))
  have hsym_tranR : tranR.sym = (diagOrder X).sym := by
    funext x y
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := (AcyclicOrder.sym_iff.mp h).1
      have h2 := (AcyclicOrder.sym_iff.mp h).2
      rw [isAntisymmRel_def.mp (AcyclicOrder.isAntisymm_def.mp hanti_tran) x y h1 h2]
      exact (diagOrder X).sym_refl y
    · have heq_xy : x = y := by rw [AcyclicOrder.sym_iff, diagOrder_rel] at h; exact h.1
      rw [heq_xy]; exact tranR.sym_refl y
  have hsym_TStar : TStar.sym = (diagOrder X).sym := by
    funext x y
    change (asymStrip T).sym x y = (diagOrder X).sym x y
    rw [asymStrip_sym, AcyclicOrder.sym_iff]
    simp only [diagOrder_rel]
    exact propext ⟨fun h => ⟨h, h.symm⟩, fun h => h.1⟩
  obtain ⟨R₀, hstep⟩ := exists_oneStepPerturb_of_sym_eq hne (hsym_tranR.trans hsym_TStar.symm)
  have hadd' := axiom1'_iff.mp (topDiffSemimetric_axiom1' μ) tranR R₀ TStar hstep
  have hnonneg₀ := (topDiffSemimetric_isSemimetric μ).nonneg R₀ TStar
  have hpos : 0 < topDiffSemimetric μ tranR R₀ := by
    cases hstep with
    | add a b hab hinc _ hacyc hR₀ =>
        subst hR₀
        rw [(axiom3_iff.mp (topDiffSemimetric_axiom3 μ)).1 tranR a b hab hinc hacyc,
          topDiffSemimetric_elemTestOrder μ hab]
        exact mul_pos (by positivity) (hsupp b)
    | del a b hab _ _ hR₀ =>
        subst hR₀
        rw [(axiom3_iff.mp (topDiffSemimetric_axiom3 μ)).2 tranR a b hab,
          topDiffSemimetric_elemTestOrder μ (tranR.asym_ne hab)]
        exact mul_pos (by positivity) (hsupp b)
  linarith

/-- When `μ` has full support, `tran(R)` is the unique best transitive extension of an
antisymmetric acyclic order `R` among partial orders. -/
theorem theorem_5_1_unique_partialOrder_of_fullSupport {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : ∀ x : X, 0 < μ.real {x}) {R T : AcyclicOrder X} (hanti : R.IsAntisymm)
    (hpart : T ∈ partialOrdersSet X) (hbest : IsBestTransitiveExt μ R T) :
    T = tranAcyclic R hanti :=
  AcyclicOrder.eq_of_antisymm_of_asym_eq
    (AcyclicOrder.isPartialOrder_def.mp (mem_partialOrdersSet.mp hpart)).2
    (AcyclicOrder.isPartialOrder_def.mp (tranAcyclic_isPartialOrder hanti)).2
    (theorem_5_1_unique_asym_of_fullSupport hsupp hanti hbest)

/-! ### Section 6: Non-Embeddability in Strictly Convex and Euclidean Spaces -/

/-- Exact formula `D^μ(Δ_X, Δ_X ⊕ (a, b)) = 2 ^ (|X| - 2) * μ({b})` for distinct `a, b : X`. -/
theorem topDiffSemimetric_diag_singletonAdd {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) {a b : X} (hab : a ≠ b)
    (hinc : Incomp (diagOrder X).asym a b)
    (hacyc : IsAcyclic (rawSingleAdd (diagOrder X).rel a b)) :
    topDiffSemimetric μ (diagOrder X) (singleAdd (diagOrder X) a b hab hinc hacyc) =
      (2 : ℝ) ^ (Fintype.card X - 2) * μ.real {b} := by
  have hN : notStrictlyAboveFinset b (diagOrder X) = Finset.univ.erase b := by
    ext x
    simp only [mem_notStrictlyAboveFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, diagOrder_asym⟩⟩
  have hcount : notStrictlyAboveCount b (diagOrder X) = Fintype.card X - 1 := by
    rw [notStrictlyAboveCount_def, hN, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ]
  rw [(axiom3_iff.mp (topDiffSemimetric_axiom3 μ)).1 (diagOrder X) a b hab hinc hacyc,
    topDiffSemimetric_elemTestOrder μ hab, hcount,
    show Fintype.card X - 1 - 1 = Fintype.card X - 2 by omega]

private theorem doubleTopOrder_trans {X : Type*} {a a' b : X} (hab : a ≠ b) (ha'b : a' ≠ b) :
    IsTransRel (fun x y : X => x = y ∨ ((x = a ∨ x = a') ∧ y = b)) := by
  rw [isTransRel_def]
  intro x y z hxy hyz
  rcases hxy with rfl | ⟨hx, rfl⟩
  · exact hyz
  · rcases hyz with rfl | ⟨hba | hba', _⟩
    · exact Or.inr ⟨hx, rfl⟩
    · exact False.elim (hab hba.symm)
    · exact False.elim (ha'b hba'.symm)

private def doubleTopOrder {X : Type*} (a a' b : X) (hab : a ≠ b) (ha'b : a' ≠ b) :
    AcyclicOrder X where
  rel x y := x = y ∨ ((x = a ∨ x = a') ∧ y = b)
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans (doubleTopOrder_trans hab ha'b)

@[simp]
private theorem doubleTopOrder_rel {X : Type*} {a a' b x y : X} {hab : a ≠ b} {ha'b : a' ≠ b} :
    (doubleTopOrder a a' b hab ha'b).rel x y ↔ x = y ∨ ((x = a ∨ x = a') ∧ y = b) := by rfl

private theorem doubleTopOrder_asym {X : Type*} {a a' b x y : X} {hab : a ≠ b} {ha'b : a' ≠ b} :
    (doubleTopOrder a a' b hab ha'b).asym x y ↔ (x = a ∨ x = a') ∧ y = b := by
  rw [AcyclicOrder.asym_iff, doubleTopOrder_rel, doubleTopOrder_rel]
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact h
  · rintro ⟨hxa | hxa', rfl⟩
    · refine ⟨Or.inr ⟨Or.inl hxa, rfl⟩, ?_⟩
      rintro (hbx | ⟨h1 | h2, _⟩)
      · exact hab (hxa.symm.trans hbx.symm)
      · exact hab h1.symm
      · exact ha'b h2.symm
    · refine ⟨Or.inr ⟨Or.inr hxa', rfl⟩, ?_⟩
      rintro (hbx | ⟨h1 | h2, _⟩)
      · exact ha'b (hxa'.symm.trans hbx.symm)
      · exact hab h1.symm
      · exact ha'b h2.symm

private theorem doubleTopOrder_isPartialOrder {X : Type*} {a a' b : X}
    (hab : a ≠ b) (ha'b : a' ≠ b) : (doubleTopOrder a a' b hab ha'b).IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def,
    isAntisymmRel_def]
  refine ⟨doubleTopOrder_trans hab ha'b, fun x y hxy hyx => ?_⟩
  rcases hxy with rfl | ⟨hxa | hxa', rfl⟩
  · rfl
  · rcases hyx with hbx | ⟨hba | hba', _⟩
    · exact hbx.symm
    · exact False.elim (hab hba.symm)
    · exact False.elim (ha'b hba'.symm)
  · rcases hyx with hbx | ⟨hba | hba', _⟩
    · exact hbx.symm
    · exact False.elim (hab hba.symm)
    · exact False.elim (ha'b hba'.symm)

private abbrev singlePairOrder {X : Type*} (a b : X) (hab : a ≠ b) : AcyclicOrder X :=
  doubleTopOrder a a b hab hab

private theorem singlePairOrder_rel {X : Type*} {a b x y : X} {hab : a ≠ b} :
    (singlePairOrder a b hab).rel x y ↔ x = y ∨ (x = a ∧ y = b) := by
  simp only [singlePairOrder, doubleTopOrder_rel, or_self]

private theorem singlePairOrder_asym {X : Type*} {a b x y : X} {hab : a ≠ b} :
    (singlePairOrder a b hab).asym x y ↔ x = a ∧ y = b := by
  simp only [singlePairOrder, doubleTopOrder_asym, or_self]

private theorem singleAdd_of_rel_eq {X : Type*} {R T : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hrel : Incomp R.rel a b)
    (hiff : ∀ x y, R.rel x y ∨ (x = a ∧ y = b) ↔ T.rel x y) :
    ∃ hacyc : IsAcyclic (rawSingleAdd R.rel a b), T = singleAdd R a b hab hinc hacyc := by
  have hinc' : Incomp (asymPart R.rel) a b := by
    rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc
  have hraw : ∀ x y, rawSingleAdd R.rel a b x y ↔ T.rel x y := fun x y => by
    rw [rawSingleAdd_iff]
    simp only [hinc', hrel, true_and, not_true_eq_false, false_and, or_false]
    exact hiff x y
  have hacyc : IsAcyclic (rawSingleAdd R.rel a b) := by
    apply isAcyclic_of_subrel_asym _ T.acyclic
    intro x y hxy; rw [asymPart_iff, hraw, hraw] at hxy; exact asymPart_iff.mpr hxy
  exact ⟨hacyc, by
    ext x y; rw [singleAdd_rel_of_incomp hab hinc hacyc hrel]; exact (hiff x y).symm⟩

private theorem prop_6_1_collinear {X E : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (hcard : 3 ≤ Fintype.card X) {a a' b : X} (hab : a ≠ b) (ha'b : a' ≠ b) (haa' : a ≠ a')
    (φ : partialOrdersSet X → E)
    (hdist : ∀ R₁ R₂ : partialOrdersSet X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁.1 R₂.1) :
    φ ⟨singlePairOrder a b hab,
        mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hab hab)⟩ =
      φ ⟨singlePairOrder a' b ha'b,
        mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder ha'b ha'b)⟩ := by
  have singlePair_ratios :
      ∀ {u v : X} (hub : u ≠ b) (hvb : v ≠ b) (huv : u ≠ v),
        φ ⟨singlePairOrder u b hub,
            mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hub hub)⟩ =
          AffineMap.lineMap
            (φ ⟨diagOrder X, mem_partialOrdersSet.mpr (diagOrder_isPartialOrder X)⟩)
            (φ ⟨doubleTopOrder u v b hub hvb,
              mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hub hvb)⟩)
            (2 / 3 : ℝ) := by
    intro u v hub hvb huv
    let Δ := diagOrder X
    let R₀ := singlePairOrder u b hub
    let T := doubleTopOrder u v b hub hvb
    have hincΔ : Incomp Δ.asym u b := incomp_iff.mpr ⟨diagOrder_asym, diagOrder_asym⟩
    have hrelΔ : Incomp Δ.rel u b := by
      simp only [incomp_iff, Δ, diagOrder_rel]; exact ⟨hub, hub.symm⟩
    obtain ⟨hacycΔ, hR₀_eq⟩ := singleAdd_of_rel_eq (R := Δ) (T := R₀) hub hincΔ hrelΔ
      fun x y => by simp only [Δ, diagOrder_rel, R₀, singlePairOrder_rel]
    have hDΔR₀ : topDiffSemimetric μ Δ R₀ = (2 : ℝ) ^ (Fintype.card X - 2) * μ.real {b} := by
      rw [hR₀_eq, topDiffSemimetric_diag_singletonAdd μ hub hincΔ hacycΔ]
    have hstep₁ : OneStepPerturb Δ R₀ T :=
      OneStepPerturb.add u b hub hincΔ
        (doubleTopOrder_asym.mpr ⟨Or.inl rfl, rfl⟩) hacycΔ hR₀_eq
    have hinc₀ : Incomp R₀.asym v b := by
      rw [incomp_iff]; simp only [R₀, singlePairOrder_asym]
      exact ⟨fun h => huv h.1.symm, fun h => hvb h.2⟩
    have hrel₀ : Incomp R₀.rel v b := by
      rw [incomp_iff]; simp only [R₀, singlePairOrder_rel]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨h1, _⟩)
        · exact hvb h
        · exact huv h1.symm
      · rintro (h | ⟨_, h2⟩)
        · exact hvb h.symm
        · exact hvb h2
    obtain ⟨hacyc₀, hT_eq⟩ := singleAdd_of_rel_eq (R := R₀) (T := T) hvb hinc₀ hrel₀
      fun x y => by simp only [R₀, singlePairOrder_rel, T, doubleTopOrder_rel]; tauto
    have hN₀ : notStrictlyAboveFinset b R₀ = (Finset.univ.erase b).erase u := by
      ext x
      simp only [mem_notStrictlyAboveFinset, Finset.mem_erase, Finset.mem_univ, and_true,
        R₀, singlePairOrder_asym]
      exact ⟨fun ⟨hxb, hnot⟩ => ⟨hnot, hxb⟩, fun ⟨hxu, hxb⟩ => ⟨hxb, hxu⟩⟩
    have hcount₀ : notStrictlyAboveCount b R₀ = Fintype.card X - 2 := by
      rw [notStrictlyAboveCount_def, hN₀,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hub, Finset.mem_univ u⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
      omega
    have hDR₀T : topDiffSemimetric μ R₀ T = (2 : ℝ) ^ (Fintype.card X - 3) * μ.real {b} := by
      rw [hT_eq, (axiom3_iff.mp (topDiffSemimetric_axiom3 μ)).1 R₀ v b hvb hinc₀ hacyc₀,
        topDiffSemimetric_elemTestOrder μ hvb, hcount₀,
        show Fintype.card X - 2 - 1 = Fintype.card X - 3 by omega]
    have hpow : (2 : ℝ) ^ (Fintype.card X - 2) = 2 * (2 : ℝ) ^ (Fintype.card X - 3) := by
      rw [show Fintype.card X - 2 = (Fintype.card X - 3) + 1 by omega, pow_succ']
    have hrel_d : topDiffSemimetric μ Δ R₀ = 2 * topDiffSemimetric μ R₀ T := by
      rw [hDΔR₀, hDR₀T, hpow, mul_assoc]
    have hadd : topDiffSemimetric μ Δ T =
        topDiffSemimetric μ Δ R₀ + topDiffSemimetric μ R₀ T :=
      axiom1'_iff.mp (topDiffSemimetric_axiom1' μ) Δ R₀ T hstep₁
    let pΔ : partialOrdersSet X := ⟨Δ, mem_partialOrdersSet.mpr (diagOrder_isPartialOrder X)⟩
    let p₀ : partialOrdersSet X :=
      ⟨R₀, mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hub hub)⟩
    let pT : partialOrdersSet X :=
      ⟨T, mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hub hvb)⟩
    have hxy : dist (φ pΔ) (φ p₀) = (2 / 3 : ℝ) * dist (φ pΔ) (φ pT) := by
      rw [hdist pΔ p₀, hdist pΔ pT]; change topDiffSemimetric μ Δ R₀ = _; linarith
    have hyz : dist (φ p₀) (φ pT) = (1 - 2 / 3 : ℝ) * dist (φ pΔ) (φ pT) := by
      rw [hdist p₀ pT, hdist pΔ pT]; change topDiffSemimetric μ R₀ T = _; linarith
    exact eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (E := E) hxy hyz
  have h1 := singlePair_ratios hab ha'b haa'
  have h2 := singlePair_ratios ha'b hab haa'.symm
  have hswap :
      (⟨doubleTopOrder a a' b hab ha'b,
          mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hab ha'b)⟩ :
          partialOrdersSet X) =
        ⟨doubleTopOrder a' a b ha'b hab,
          mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder ha'b hab)⟩ :=
    Subtype.ext (by ext x y; simp only [doubleTopOrder_rel]; tauto)
  rw [hswap] at h1
  exact h1.trans h2.symm

/-- For `|X| ≥ 3` and any finite measure `μ`, `(ℙ*(X), D^μ)` admits no injective
distance-preserving map into any strictly convex real normed linear space. -/
theorem proposition_6_1 {X E : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : partialOrdersSet X → E, Function.Injective φ ∧
      ∀ R₁ R₂ : partialOrdersSet X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁.1 R₂.1 := by
  rintro ⟨φ, hinj, hdist⟩
  let e := (Fintype.equivFin X).symm
  let a := e ⟨0, by omega⟩
  let a' := e ⟨1, by omega⟩
  let b := e ⟨2, by omega⟩
  have hab : a ≠ b := fun h => by have h' := e.injective h; simp [Fin.ext_iff] at h'
  have ha'b : a' ≠ b := fun h => by have h' := e.injective h; simp [Fin.ext_iff] at h'
  have haa' : a ≠ a' := fun h => by have h' := e.injective h; simp [Fin.ext_iff] at h'
  have heq := hinj (prop_6_1_collinear μ hcard hab ha'b haa' φ hdist)
  have hrel : (singlePairOrder a b hab).rel a b := singlePairOrder_rel.mpr (Or.inr ⟨rfl, rfl⟩)
  rw [congrArg (fun R : partialOrdersSet X => R.1.rel a b) heq, singlePairOrder_rel] at hrel
  rcases hrel with h | ⟨h1, _⟩
  · exact hab h
  · exact haa' h1

/-- `Isometry` form of non-embeddability of `(ℙ*(X), D^μ)` under `topDiffPseudoMetricSpace μ`. -/
theorem proposition_6_1_isometry {X E : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : partialOrdersSet X → E, Function.Injective φ ∧
      @Isometry (partialOrdersSet X) E
        (@Subtype.pseudoMetricSpace (AcyclicOrder X) (topDiffPseudoMetricSpace μ)
          (· ∈ partialOrdersSet X)).toPseudoEMetricSpace _ φ := by
  rintro ⟨φ, hinj, hiso⟩
  apply proposition_6_1 μ (E := E) hcard
  refine ⟨φ, hinj, fun R₁ R₂ => ?_⟩
  let _ : PseudoMetricSpace (AcyclicOrder X) := topDiffPseudoMetricSpace μ
  exact (hiso.dist_eq R₁ R₂).trans (topDiffPseudoMetricSpace_dist μ R₁.1 R₂.1)

/-- When `∃ b, 0 < μ({b})`, even a non-injective distance-preserving map from `(ℙ*(X), D^μ)` into
a strictly convex space cannot exist. -/
theorem proposition_6_1_of_ne_zero {X E : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : ∃ b : X, 0 < μ.real {b})
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : partialOrdersSet X → E,
      ∀ R₁ R₂ : partialOrdersSet X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁.1 R₂.1 := by
  rintro ⟨φ, hdist⟩
  rcases hμ with ⟨b, hb⟩
  have hcard_erase : 1 < (Finset.univ.erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
  obtain ⟨a, ha_mem, a', ha'_mem, haa'⟩ := Finset.one_lt_card.mp hcard_erase
  have hab : a ≠ b := (Finset.mem_erase.mp ha_mem).1
  have ha'b : a' ≠ b := (Finset.mem_erase.mp ha'_mem).1
  have hcol := prop_6_1_collinear μ hcard hab ha'b haa' φ hdist
  let p0 : partialOrdersSet X :=
    ⟨singlePairOrder a b hab, mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder hab hab)⟩
  let p1 : partialOrdersSet X :=
    ⟨singlePairOrder a' b ha'b,
      mem_partialOrdersSet.mpr (doubleTopOrder_isPartialOrder ha'b ha'b)⟩
  have hzero : topDiffSemimetric μ p0.1 p1.1 = 0 := by rw [← hdist p0 p1, hcol, dist_self]
  have hM0 : maximalsFinset ({a, b} : Finset X) p0.1.rel = {a} := by
    ext x
    simp only [mem_maximalsFinset, Finset.mem_insert, Finset.mem_singleton,
      ← AcyclicOrder.asym_eq_asymPart, p0, singlePairOrder_asym]
    constructor
    · rintro ⟨rfl | rfl, hmax⟩
      · rfl
      · exact False.elim (hmax a (Or.inl rfl) ⟨rfl, rfl⟩)
    · rintro rfl
      exact ⟨Or.inl rfl, fun y _ h => hab h.2⟩
  have hM1 : maximalsFinset ({a, b} : Finset X) p1.1.rel = {a, b} := by
    ext x
    simp only [mem_maximalsFinset, Finset.mem_insert, Finset.mem_singleton,
      ← AcyclicOrder.asym_eq_asymPart, p1, singlePairOrder_asym]
    refine ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, ?_⟩⟩
    rintro y (hya | hyb) h
    · exact haa' (hya.symm.trans h.1)
    · exact ha'b (hyb.symm.trans h.1).symm
  have hsd :
      symmDiff (maximalsFinset ({a, b} : Finset X) p0.1.rel)
        (maximalsFinset ({a, b} : Finset X) p1.1.rel) = {b} := by
    rw [hM0, hM1]; ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨rfl, hnot⟩ | ⟨rfl | rfl, hnot⟩)
      · exact False.elim (hnot (Or.inl rfl))
      · exact False.elim (hnot rfl)
      · rfl
    · rintro rfl; exact Or.inr ⟨Or.inr rfl, hab.symm⟩
  have hle : μ.real {b} ≤ topDiffSemimetric μ p0.1 p1.1 := by
    rw [topDiffSemimetric_def]
    calc
      μ.real {b}
          = μ.real ((symmDiff (maximalsFinset ({a, b} : Finset X) p0.1.rel)
              (maximalsFinset ({a, b} : Finset X) p1.1.rel) : Finset X) : Set X) := by
            rw [hsd, Finset.coe_singleton]
      _ ≤ ∑ S : Finset X,
            μ.real ((symmDiff (maximalsFinset S p0.1.rel)
              (maximalsFinset S p1.1.rel) : Finset X) : Set X) :=
            Finset.single_le_sum
              (f := fun S : Finset X => μ.real ((symmDiff (maximalsFinset S p0.1.rel)
                (maximalsFinset S p1.1.rel) : Finset X) : Set X))
              (fun _ _ => measureReal_nonneg) (Finset.mem_univ {a, b})
  linarith

/-- `(ℙ*(X), D^μ)` admits no injective distance-preserving map into `EuclideanSpace ℝ (Fin d)`
when `|X| ≥ 3`. -/
theorem proposition_6_1_euclidean {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (d : ℕ)
    (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : partialOrdersSet X → EuclideanSpace ℝ (Fin d), Function.Injective φ ∧
      ∀ R₁ R₂ : partialOrdersSet X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁.1 R₂.1 :=
  proposition_6_1 μ hcard

/-- When `∃ b, 0 < μ({b})`, `(ℙ*(X), D^μ)` admits no distance-preserving map into
`EuclideanSpace ℝ (Fin d)` when `|X| ≥ 3`. -/
theorem proposition_6_1_euclidean_of_ne_zero {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : ∃ b : X, 0 < μ.real {b}) (d : ℕ) (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : partialOrdersSet X → EuclideanSpace ℝ (Fin d),
      ∀ R₁ R₂ : partialOrdersSet X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁.1 R₂.1 :=
  proposition_6_1_of_ne_zero hμ hcard

/-- Corollary for `ℙ(X)`: `(ℙ(X), D^μ)` admits no injective distance-preserving map into a
strictly convex normed space when `|X| ≥ 3`. -/
theorem proposition_6_1_preordersSet {X E : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : preordersSet X → E, Function.Injective φ ∧
      ∀ R₁ R₂ : preordersSet X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁.1 R₂.1 := by
  rintro ⟨φ, hinj, hdist⟩
  refine proposition_6_1 μ (E := E) hcard
    ⟨fun R => φ ⟨R.1, partialOrdersSet_subset_preordersSet X R.2⟩,
      fun R₁ R₂ h => Subtype.ext (congrArg (fun x : preordersSet X => x.1) (hinj h)),
      fun R₁ R₂ => hdist ⟨R₁.1, partialOrdersSet_subset_preordersSet X R₁.2⟩
        ⟨R₂.1, partialOrdersSet_subset_preordersSet X R₂.2⟩⟩

/-- Corollary for `𝔸(X)`: `(𝔸(X), D^μ)` admits no injective distance-preserving map into a
strictly convex normed space when `|X| ≥ 3`. -/
theorem proposition_6_1_acyclicOrder {X E : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (hcard : 3 ≤ Fintype.card X) :
    ¬ ∃ φ : AcyclicOrder X → E, Function.Injective φ ∧
      ∀ R₁ R₂ : AcyclicOrder X, dist (φ R₁) (φ R₂) = topDiffSemimetric μ R₁ R₂ := by
  rintro ⟨φ, hinj, hdist⟩
  exact proposition_6_1 μ (E := E) hcard
    ⟨fun R => φ R.1, fun _ _ h => Subtype.ext (hinj h), fun R₁ R₂ => hdist R₁.1 R₂.1⟩

end

end Papers.arxiv_2203_04418
