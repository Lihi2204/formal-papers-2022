module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.BasicFamilies
public import Papers.arxiv_2201_03098.Trichromatic
public import Papers.arxiv_2201_03098.TrichromaticStrong
public import Papers.arxiv_2201_03098.Dichromatic
public import Papers.arxiv_2201_03098.Walecki
public import Papers.arxiv_2201_03098.LinearSpaceGeometry
public import Papers.arxiv_2201_03098.LyndonAlgebra

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Boundary and Statement-Discrepancy Counterexamples (`arxiv-2201.03098`)

Companion module to `Papers.arxiv_2201_03098.Errata` formalizing genuine-carrier
counterexamples under standard Lean axioms for Sections 5–8 and the Summary Table of
`arXiv:2201.03098`:

1. **Theorem `thm:trichromatic` (`n = 1`)**: `counterexample_trichromatic_one` (`K_2`) and
   `trichromatic_one_classification` / `not_exists_qualColoring_trichromatic_one_on_one`.
2. **Lemma `lem:quasigrps` (`n = 1`)**: `finOneQuasigroup` on `Fin 1` satisfies
   `IsCommIdempQuasigroup` and `SatisfiesThreeCycle`, yet `quasigroupColoring₁` fails
   surjectivity, `IsFeebleRep`, and `IsQualRep`, while `quasigroupColoring₂` succeeds
   (`counterexample_lem_quasigrps_one`).
3. **Section 7 Ramsey algebras (`n = 0`, `K_0` vs `K_1`)**: `counterexample_ramsey_zero_empty_graph`
   refutes representability of `ChromaticAlg (Fin 0) {2, 3}` on `K_{2 * 0} = K_0` (`Fin 0`), while
   `Unit` (`K_1`) gives a strong and qualitative representation.
4. **Theorem `thm:drop` (`n = 3, k = 1`)**: `(PuncturedZMod3Point, PuncturedZMod3Line,
   puncturedZMod3Parallel)` satisfies linear-space parallelism axioms yet fails `(LS4)`
   (`counterexample_drop_three_one`).
5. **Corollary `cor:notstrLyndon` & `{1, 2}` Summary Row**: `counterexample_lyndon_three`,
   `counterexample_lyndon_one`, and finite strong representations on `Fin 3` (`n = 1`) and
   `ZMod 13` (`paley13Coloring`, `n = 2`).
6. **Section 8 `L_∞` presentation (`main.tex` L1399, L1425–1431)**:
   `not_linearSpace_adjoined_nearPencil3` and `not_linearSpace_adjoined_dropped_f4`.
7. **Summary Table Rows `{1, 3}`, `{2}`, `{1}`, `∅` (`main.tex` L1718–1720, L1736, L1741,
   L1746)**: `counterexample_summary_lyndon_strong` (`n = 1, 3, 0` vs projective plane of order
   `n - 1`), `counterexample_summary_dichromatic_small` (`n = 0, 1, 2` strong & qualitative reps
   for `{2}`), and `counterexample_summary_zero_colors` (`n = 0` strong & qualitative reps for `{1}`
   and `∅`).
-/

namespace Papers.arxiv_2201_03098

public section

open scoped RelationAlgebra SetRel

/-! ### 1. Theorem `thm:trichromatic` (`n = 1`) and Lemma `lem:quasigrps` (`n = 1`) -/

section TrichromaticAndQuasigroupCounterexamples

/-- At `n = 1`, `ChromaticAlg (Fin 1) {3}` is both strongly and qualitatively representable
(on `K_2`), refuting the paper's `3 ≤ n ∧ Odd n` and `n = 3` conditions. -/
theorem counterexample_trichromatic_one :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {3}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 1) {3}) ∧
      ¬ (3 ≤ 1 ∧ Odd 1) ∧ (1 : ℕ) ≠ 3 :=
  ⟨isStronglyRepresentable_trichromatic_one, isQualitativelyRepresentable_trichromatic_one,
    by omega, by decide⟩

/-- Trivial commutative idempotent quasigroup of order `1` on `Fin 1`. -/
def finOneQuasigroup : LatinSquare (Fin 1) where
  toFun _ _ := 0
  row_bijective _ := ⟨fun a b _ ↦ Subsingleton.elim a b, fun a ↦ ⟨0, Subsingleton.elim 0 a⟩⟩
  col_bijective _ := ⟨fun a b _ ↦ Subsingleton.elim a b, fun a ↦ ⟨0, Subsingleton.elim 0 a⟩⟩

lemma isCommIdempQuasigroup_finOneQuasigroup :
    IsCommIdempQuasigroup finOneQuasigroup :=
  (isCommIdempQuasigroup_iff finOneQuasigroup).mpr
    ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

lemma satisfiesThreeCycle_finOneQuasigroup :
    SatisfiesThreeCycle finOneQuasigroup := by
  rw [satisfiesThreeCycle_iff]
  intro x y _ hxy
  exact absurd (Subsingleton.elim x y) hxy

/-- Counterexample to Lemma `lem:quasigrps` (`main.tex` L443–451) at `n = 1`: `finOneQuasigroup`
is a commutative idempotent quasigroup satisfying `SatisfiesThreeCycle`, yet `quasigroupColoring₁`
on `K_1` (`Fin 1`) is neither surjective nor a feeble/qualitative representation, whereas
`quasigroupColoring₂` on `K_2` (`Option (Fin 1)`) is a qualitative representation. -/
theorem counterexample_lem_quasigrps_one :
    IsCommIdempQuasigroup finOneQuasigroup ∧
      SatisfiesThreeCycle finOneQuasigroup ∧
      ¬ IsSurjectiveColoring
        (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) ∧
      ¬ IsFeebleColoring ({3} : Set ℕ)
        (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) ∧
      ¬ IsQualColoring ({3} : Set ℕ)
        (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) ∧
      ¬ RelationAlgebra.IsFeebleRep
        (coloringRep (S := {3})
          (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _))) ∧
      ¬ RelationAlgebra.IsQualRep
        (coloringRep (S := {3})
          (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _))) ∧
      IsQualColoring ({3} : Set ℕ)
        (quasigroupColoring₂ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) ∧
      RelationAlgebra.IsQualRep
        (coloringRep (S := {3})
          (quasigroupColoring₂ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _))) := by
  have hQ : IsCommIdempQuasigroup finOneQuasigroup := isCommIdempQuasigroup_finOneQuasigroup
  have hns : ¬ IsSurjectiveColoring
      (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) := by
    intro hs
    obtain ⟨x, y, hxy, _⟩ := ((isSurjectiveColoring_iff _).mp hs).2 0
    exact hxy (Subsingleton.elim x y)
  have hnf : ¬ IsFeebleColoring ({3} : Set ℕ)
      (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) :=
    fun hf ↦ hns ((isFeebleColoring_iff _).mp hf).1
  have hnq : ¬ IsQualColoring ({3} : Set ℕ)
      (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) :=
    fun hq ↦ hns ((isQualColoring_iff _).mp hq).1
  have hnf_rep : ¬ RelationAlgebra.IsFeebleRep
      (coloringRep (S := {3})
        (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _))) :=
    fun hr ↦ hnf ((coloringRep_isFeebleRep_iff _).mp hr)
  have hnq_rep : ¬ RelationAlgebra.IsQualRep
      (coloringRep (S := {3})
        (quasigroupColoring₁ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _))) :=
    fun hr ↦ hnf_rep hr.isFeebleRep
  have hf2 : IsFeebleColoring ({3} : Set ℕ)
      (quasigroupColoring₂ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) :=
    isFeebleColoring_quasigroupColoring₂ hQ
  have hq2 : IsQualColoring ({3} : Set ℕ)
      (quasigroupColoring₂ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)) := by
    rw [isQualColoring_iff]
    refine ⟨((isFeebleColoring_iff _).mp hf2).1, fun a b d ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
    · rw [Set.mem_singleton_iff,
        (ncard_triple_eq_one a b d).mpr ⟨Subsingleton.elim a b, Subsingleton.elim b d⟩] at hmem
      omega
    · rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
      exact ((isFeebleColoring_iff _).mp hf2).2 x y z hxz hzy hxy
  exact ⟨hQ, satisfiesThreeCycle_finOneQuasigroup, hns, hnf, hnq, hnf_rep, hnq_rep, hq2,
    (coloringRep_isQualRep_iff _).mpr hq2⟩

/-- At `n = 1`, no qualitative `{3}`-coloring exists on `K_1` (`Fin 1`). -/
theorem not_exists_qualColoring_trichromatic_one_on_one :
    ¬ ∃ c : SimpleGraph.TopEdgeLabeling (Fin 1) (Fin 1), IsQualColoring ({3} : Set ℕ) c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, y, hxy, _⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).2 0
  exact hxy (Subsingleton.elim x y)

/-- Structural `thm:trichromatic` Part 2 at `n = 1`: every qualitative representation of
`ChromaticAlg (Fin 1) {3}` has `|V| = 2` (`V ≃ Option (Fin 1)`) and arises exclusively from
`quasigroupColoring₂` on `finOneQuasigroup` (never `quasigroupColoring₁` on `K_1`). -/
theorem trichromatic_one_classification {V : Type*}
    {c : SimpleGraph.TopEdgeLabeling V (Fin 1)} (hc : IsQualColoring ({3} : Set ℕ) c) :
    IsEmpty (V ≃ Fin 1) ∧
      ∃ e : V ≃ Option (Fin 1),
        ∀ (x y : V) (hxy : x ≠ y),
          c.get x y hxy =
            (quasigroupColoring₂ finOneQuasigroup (fun _ _ ↦ Subsingleton.elim _ _)).get
              (e x) (e y) (e.injective.ne hxy) := by
  have hno : IsEmpty (V ≃ Fin 1) := ⟨fun e ↦ by
    obtain ⟨x, y, hxy, _⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).2 0
    exact hxy (e.injective (Subsingleton.elim (e x) (e y)))⟩
  obtain ⟨_, _, ⟨e, _⟩ | ⟨e, _, heAgree⟩⟩ := isQualColoring_trichromatic_classification hc
  · exact False.elim (hno.false e)
  · exact ⟨hno, e, fun x y hxy ↦ (heAgree x y hxy).trans (Subsingleton.elim _ _)⟩

end TrichromaticAndQuasigroupCounterexamples

/-! ### 2. Section 7 Ramsey algebras at `n = 0` (`K_0` vs `K_1`) -/

section RamseyZeroCounterexample

/-- Section 7 (`main.tex` L1360–1363) asserts that `E_{n+1}^{\{2,3\}}` is qualitatively
representable on `K_{2n}` for every natural number `n`, which fails at `n = 0`: `Fin (2 * 0)`
(`K_0`) cannot carry any herd embedding, feeble/qualitative representation, or surjective edge
coloring, while `Unit` (`K_1`) realizes a strong and qualitative representation. -/
theorem counterexample_ramsey_zero_empty_graph :
    (¬ ∃ φ : ChromaticAlg (Fin 0) {2, 3} → SetRel (Fin (2 * 0)) (Fin (2 * 0)),
        RelationAlgebra.IsHerdMap φ) ∧
      (¬ ∃ φ : ChromaticAlg (Fin 0) {2, 3} → SetRel (Fin (2 * 0)) (Fin (2 * 0)),
        RelationAlgebra.IsFeebleRep φ) ∧
      (¬ ∃ φ : ChromaticAlg (Fin 0) {2, 3} → SetRel (Fin (2 * 0)) (Fin (2 * 0)),
        RelationAlgebra.IsQualRep φ) ∧
      (¬ ∃ c : SimpleGraph.TopEdgeLabeling (Fin (2 * 0)) (Fin 0),
        IsQualColoring ({2, 3} : Set ℕ) c) ∧
      RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 0) {2, 3}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 0) {2, 3}) := by
  have hno_herd :
      ¬ ∃ φ : ChromaticAlg (Fin 0) {2, 3} → SetRel (Fin (2 * 0)) (Fin (2 * 0)),
        RelationAlgebra.IsHerdMap φ := by
    rintro ⟨φ, hφ⟩
    have htop_bot : (⊤ : ChromaticAlg (Fin 0) {2, 3}) = ⊥ := by
      apply hφ.injective
      rw [hφ.map_top, hφ.map_bot]
      ext ⟨x, _⟩
      exact absurd x.isLt (by omega)
    have hid_top : ChromaticAtom.id ∈ (⊤ : ChromaticAlg (Fin 0) {2, 3}) :=
      RelationAlgebra.ComplexAlgebra.mem_top.mpr trivial
    rw [htop_bot] at hid_top
    exact RelationAlgebra.ComplexAlgebra.mem_bot.mp hid_top
  refine ⟨hno_herd, ?_, ?_, ?_, isStronglyRepresentable_zero {2, 3},
    isQualitativelyRepresentable_ramsey 0⟩
  · rintro ⟨φ, hf⟩; exact hno_herd ⟨φ, hf.isHerdMap⟩
  · rintro ⟨φ, hq⟩; exact hno_herd ⟨φ, hq.isHerdMap⟩
  · rintro ⟨c, hc⟩
    obtain ⟨v⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).1
    exact absurd v.isLt (by omega)

/-- Standalone form of the Section 7 `n = 0` boundary obstruction: no map
`ChromaticAlg (Fin 0) {2, 3} → SetRel (Fin (2 * 0)) (Fin (2 * 0))` is a qualitative
representation. -/
theorem not_isQualRep_ramsey_fin_zero :
    ¬ ∃ φ : ChromaticAlg (Fin 0) {2, 3} → SetRel (Fin (2 * 0)) (Fin (2 * 0)),
      RelationAlgebra.IsQualRep φ :=
  counterexample_ramsey_zero_empty_graph.2.2.1

end RamseyZeroCounterexample

/-! ### 3. Counterexample to Theorem `thm:drop` at `n = 3, k = 1` -/

section DropThreeOneCounterexample

/-- Point carrier `(ZMod 3 × ZMod 3) \ {(0, 0)}` obtained by deleting `1` point from the affine
plane of order `3`. -/
abbrev PuncturedZMod3Point : Type :=
  {p : ZMod 3 × ZMod 3 // p ≠ (0, 0)}

/-- Line carrier for the punctured affine plane on `PuncturedZMod3Point`, wrapping
`Configuration.AffinePlaneLine (ZMod 3)`. -/
@[ext]
structure PuncturedZMod3Line : Type where
  /-- Underlying affine line in `ZMod 3 × ZMod 3`. -/
  val : Configuration.AffinePlaneLine (ZMod 3)

/-- Point-line incidence on `(PuncturedZMod3Point, PuncturedZMod3Line)`. -/
instance instMembershipPuncturedZMod3 :
    Membership PuncturedZMod3Point PuncturedZMod3Line :=
  ⟨fun l p ↦ p.1 ∈ l.val⟩

/-- Incidence in `PuncturedZMod3Point` reduces to incidence of the underlying coordinate
point. -/
@[simp] lemma mem_puncturedZMod3_iff {p : PuncturedZMod3Point} {l : PuncturedZMod3Line} :
    p ∈ l ↔ p.1 ∈ l.val :=
  Iff.rfl

/-- Punctured parallelism of Theorem `thm:drop` for `D = {(0, 0)}`: lines through `(0, 0)` form
a new parallel class, while lines avoiding `(0, 0)` retain their ambient affine parallelism. -/
def puncturedZMod3Parallel (l₁ l₂ : PuncturedZMod3Line) : Prop :=
  (((0 : ZMod 3), (0 : ZMod 3)) ∈ l₁.val ∧ ((0 : ZMod 3), (0 : ZMod 3)) ∈ l₂.val) ∨
    (((0 : ZMod 3), (0 : ZMod 3)) ∉ l₁.val ∧ ((0 : ZMod 3), (0 : ZMod 3)) ∉ l₂.val ∧
      Configuration.Parallel (ZMod 3 × ZMod 3) l₁.val l₂.val)

/-- Characterization of `puncturedZMod3Parallel`. -/
lemma puncturedZMod3Parallel_iff {l₁ l₂ : PuncturedZMod3Line} :
    puncturedZMod3Parallel l₁ l₂ ↔
      (((0 : ZMod 3), (0 : ZMod 3)) ∈ l₁.val ∧ ((0 : ZMod 3), (0 : ZMod 3)) ∈ l₂.val) ∨
        (((0 : ZMod 3), (0 : ZMod 3)) ∉ l₁.val ∧ ((0 : ZMod 3), (0 : ZMod 3)) ∉ l₂.val ∧
          Configuration.Parallel (ZMod 3 × ZMod 3) l₁.val l₂.val) := by
  unfold puncturedZMod3Parallel; rfl

/-- Deleting one point from `(ZMod 3 × ZMod 3, AffinePlaneLine (ZMod 3))` yields a linear space. -/
theorem linearSpace_puncturedZMod3 :
    LinearSpace PuncturedZMod3Point PuncturedZMod3Line where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ :=
    (Configuration.PartialLinear.eq_or_eq (P := ZMod 3 × ZMod 3) h₁₁ h₂₁ h₁₂ h₂₂).imp
      Subtype.ext PuncturedZMod3Line.ext
  exists_line_mem {p₁ p₂} hne := by
    obtain ⟨l, hl⟩ := LinearSpace.exists_line_mem
      (G := ZMod 3 × ZMod 3) (L := Configuration.AffinePlaneLine (ZMod 3))
      (Subtype.coe_ne_coe.mpr hne)
    exact ⟨⟨l⟩, hl⟩
  exists_two_points_mem l := by
    classical
    have hfin : Finite {p : ZMod 3 × ZMod 3 // p ∈ l.val} := inferInstance
    cases nonempty_fintype {p : ZMod 3 × ZMod 3 // p ∈ l.val}
    have hord : Configuration.AffinePlane.order (ZMod 3 × ZMod 3)
        (Configuration.AffinePlaneLine (ZMod 3)) = 3 :=
      (Configuration.affineOrder_coord_eq_card (ZMod 3)).trans (Nat.card_zmod 3)
    have hpc : ENat.card {p : ZMod 3 × ZMod 3 // p ∈ l.val} = 3 := by
      have h1 := Configuration.AffinePlane.pointCount_eq (P := ZMod 3 × ZMod 3) l.val
      rw [Configuration.pointCount, hord, Nat.card_eq_fintype_card] at h1
      rw [ENat.card_eq_coe_fintype_card, h1]; rfl
    obtain ⟨p₁⟩ := (ENat.one_le_card_iff_nonempty _).mp (by rw [hpc]; decide)
    obtain ⟨p₂, hp₂₁, -⟩ := ENat.exists_ne_ne_of_three_le (by rw [hpc]) p₁ p₁
    obtain ⟨p₃, hp₃₁, hp₃₂⟩ := ENat.exists_ne_ne_of_three_le (by rw [hpc]) p₁ p₂
    by_cases h1 : p₁.1 = (0, 0)
    · refine ⟨⟨p₂.1, fun h ↦ hp₂₁ (Subtype.ext (h.trans h1.symm))⟩,
        ⟨p₃.1, fun h ↦ hp₃₁ (Subtype.ext (h.trans h1.symm))⟩,
        fun h ↦ hp₃₂ (Subtype.ext (congrArg Subtype.val h).symm), p₂.2, p₃.2⟩
    · by_cases h2 : p₂.1 = (0, 0)
      · exact ⟨⟨p₁.1, h1⟩, ⟨p₃.1, fun h ↦ hp₃₂ (Subtype.ext (h.trans h2.symm))⟩,
          fun h ↦ hp₃₁ (Subtype.ext (congrArg Subtype.val h).symm), p₁.2, p₃.2⟩
      · exact ⟨⟨p₁.1, h1⟩, ⟨p₂.1, h2⟩,
          fun h ↦ hp₂₁ (Subtype.ext (congrArg Subtype.val h).symm), p₁.2, p₂.2⟩

/-- `puncturedZMod3Parallel` is a parallelism on `PuncturedZMod3Point`. -/
theorem isParallelism_puncturedZMod3Parallel :
    IsParallelism PuncturedZMod3Point PuncturedZMod3Line puncturedZMod3Parallel := by
  refine ⟨⟨fun l ↦ ?_, fun {l₁ l₂} h ↦ ?_, fun {l₁ l₂ l₃} h₁₂ h₂₃ ↦ ?_⟩, fun {l₁ l₂} h ↦ ?_⟩
  · by_cases h0 : ((0 : ZMod 3), (0 : ZMod 3)) ∈ l.val
    · exact Or.inl ⟨h0, h0⟩
    · exact Or.inr ⟨h0, h0, Configuration.Parallel.refl l.val⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, hpar⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1, hpar.symm⟩
  · rcases h₁₂ with ⟨h1, h2⟩ | ⟨h1, h2, hpar12⟩
    · rcases h₂₃ with ⟨_, h3⟩ | ⟨h2', _⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact absurd h2 h2'
    · rcases h₂₃ with ⟨h2', _⟩ | ⟨_, h3, hpar23⟩
      · exact absurd h2' h2
      · exact Or.inr ⟨h1, h3, Configuration.Parallel.trans hpar12 hpar23⟩
  · rcases h with ⟨h1, h2⟩ | ⟨_, _, hpar⟩
    · rw [Configuration.parallel_iff]
      by_cases heq : l₁ = l₂
      · exact Or.inl heq
      · refine Or.inr fun p ⟨hp1, hp2⟩ ↦ heq (PuncturedZMod3Line.ext ?_)
        exact Configuration.PartialLinear.eq_of_ne_point (P := ZMod 3 × ZMod 3)
          p.2 hp1 h1 hp2 h2
    · rw [Configuration.parallel_iff] at hpar ⊢
      rcases hpar with heq | hdisj
      · exact Or.inl (PuncturedZMod3Line.ext heq)
      · exact Or.inr fun p ⟨hp1, hp2⟩ ↦ hdisj p.1 ⟨hp1, hp2⟩

/-- `(LS4)` fails on the `thm:drop` construction at `n = 3, k = 1`: every line in the new
parallel class through `(0, 0)` loses `(0, 0)` and retains only `2` points. -/
theorem not_hasLS4_puncturedZMod3 :
    ¬ HasLS4 PuncturedZMod3Point PuncturedZMod3Line puncturedZMod3Parallel := by
  classical
  intro h4
  obtain ⟨l₀, ⟨h0l₀, _⟩, -⟩ := Configuration.AffinePlane.existsUnique_line
    (P := ZMod 3 × ZMod 3) (L := Configuration.AffinePlaneLine (ZMod 3))
    (by decide : ((0 : ZMod 3), (0 : ZMod 3)) ≠ (1, 0))
  rw [hasLS4_iff_quotient isParallelism_puncturedZMod3Parallel] at h4
  obtain ⟨l', hq, p₁, p₂, p₃, h12, h13, h23, hp1, hp2, hp3⟩ :=
    h4 (Quotient.mk (parallelismSetoid isParallelism_puncturedZMod3Parallel) ⟨l₀⟩)
  have hpar : puncturedZMod3Parallel l' ⟨l₀⟩ :=
    (parallelismSetoid_quotient_eq_iff isParallelism_puncturedZMod3Parallel).mp hq
  have h0l' : ((0 : ZMod 3), (0 : ZMod 3)) ∈ l'.val := by
    rcases hpar with ⟨h0, _⟩ | ⟨_, hnot, _⟩
    · exact h0
    · exact absurd h0l₀ hnot
  let s : Finset (ZMod 3 × ZMod 3) := {(0, 0), p₁.1, p₂.1, p₃.1}
  have hs4 : s.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [p₁.2.symm, p₂.2.symm, p₃.2.symm]),
      Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h12,
        Subtype.coe_ne_coe.mpr h13]),
      Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h23]),
      Finset.card_singleton]
  have hle : s.card ≤ (Finset.univ.filter (· ∈ l'.val)).card := by
    refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      first | exact h0l' | exact hp1 | exact hp2 | exact hp3
  have hord : Configuration.AffinePlane.order (ZMod 3 × ZMod 3)
      (Configuration.AffinePlaneLine (ZMod 3)) = 3 :=
    (Configuration.affineOrder_coord_eq_card (ZMod 3)).trans (Nat.card_zmod 3)
  have hpc := Configuration.AffinePlane.pointCount_eq (P := ZMod 3 × ZMod 3) l'.val
  rw [Configuration.pointCount, hord, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
  omega

/-- Combined counterexample to Theorem `thm:drop` at `n = 3, k = 1`: `ZMod 3 × ZMod 3` has
affine order `3` and `|{0}| = 1 ≤ 3 - 2`, yet `(PuncturedZMod3Point, PuncturedZMod3Line,
puncturedZMod3Parallel)` violates `(LS4)` and is not an `AffineLyndonGeometry`. -/
theorem counterexample_drop_three_one :
    Configuration.AffinePlane.order (ZMod 3 × ZMod 3)
        (Configuration.AffinePlaneLine (ZMod 3)) = 3 ∧
      Nat.card ({((0 : ZMod 3), (0 : ZMod 3))} : Set (ZMod 3 × ZMod 3)) ≤ 3 - 2 ∧
      ¬ HasLS4 PuncturedZMod3Point PuncturedZMod3Line puncturedZMod3Parallel ∧
      ¬ AffineLyndonGeometry PuncturedZMod3Point PuncturedZMod3Line puncturedZMod3Parallel := by
  have hord : Configuration.AffinePlane.order (ZMod 3 × ZMod 3)
      (Configuration.AffinePlaneLine (ZMod 3)) = 3 :=
    (Configuration.affineOrder_coord_eq_card (ZMod 3)).trans (Nat.card_zmod 3)
  have hcard : Nat.card ({((0 : ZMod 3), (0 : ZMod 3))} : Set (ZMod 3 × ZMod 3)) = 1 :=
    Nat.card_unique
  exact ⟨hord, by omega, not_hasLS4_puncturedZMod3,
    fun h ↦ not_hasLS4_puncturedZMod3 h.hasLS4⟩

end DropThreeOneCounterexample

/-! ### 4. Corollary `cor:notstrLyndon` (`n = 3`, `n = 1`) and `{1, 2}` finite strong reps -/

section LyndonAndOneTwoCounterexamples

/-- Counterexample to Corollary `cor:notstrLyndon` at `n = 3`: `ChromaticAlg (Fin 3) {1, 3}` is
not qualitatively representable. -/
theorem counterexample_lyndon_three :
    ¬ RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 3) {1, 3}) :=
  not_isQualitativelyRepresentable_lyndon_three

/-- Counterexample to the Summary Table's `n > 3` characterization for `{1, 3}`:
`ChromaticAlg (Fin 1) {1, 3}` is strongly and qualitatively representable on `K_3`. -/
theorem counterexample_lyndon_one :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {1, 3}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 1) {1, 3}) ∧
      ¬ (3 < (1 : ℕ)) :=
  ⟨isStronglyRepresentable_lyndon_one, isQualitativelyRepresentable_lyndon_one, by omega⟩

/-- Constant `1`-coloring on `Fin 3` (`K_3`) is a strong `{1, 2}`-coloring for `n = 1`. -/
theorem isStrongColoring_one_two_finThree :
    IsStrongColoring ({1, 2} : Set ℕ) (constantColoring (Fin 3) (0 : Fin 1)) := by
  rw [isStrongColoring_iff]
  refine ⟨(isSurjectiveColoring_iff _).mpr ⟨⟨0⟩, fun a ↦ ⟨0, 1, by decide, ?_⟩⟩, ?_, ?_⟩
  · simp [Fin.eq_zero a]
  · intro x y z hxz hzy hxy; simp
  · intro a b d _ x y hxy _
    have := x.isLt; have := y.isLt; have : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
    let z : Fin 3 := ⟨if x.val ≠ 0 ∧ y.val ≠ 0 then 0 else
      if x.val ≠ 1 ∧ y.val ≠ 1 then 1 else 2, by split_ifs <;> decide⟩
    refine ⟨z, fun h ↦ ?_, fun h ↦ ?_, by simp [Fin.eq_zero a], by simp [Fin.eq_zero b]⟩ <;>
      · have hv := congrArg Fin.val h; dsimp [z] at hv; split_ifs at hv <;> omega

/-- Finite strong representation of `ChromaticAlg (Fin 1) {1, 2}` on `Fin 3`, refuting the
Summary Table claim `"only infinite rep's"` for `S = {1, 2}` at `n = 1`. -/
theorem isStronglyRepresentable_one_two_one_finite :
    ∃ (V : Type) (_ : Fintype V) (φ : ChromaticAlg (Fin 1) {1, 2} → SetRel V V)
      (E : SetRel V V), RelationAlgebra.IsStrongRepOn φ E :=
  ⟨Fin 3, inferInstance, coloringRep (S := {1, 2}) (constantColoring (Fin 3) (0 : Fin 1)),
    Set.univ, ((coloringRep_isStrongSquareRep_iff (S := {1, 2})
      (constantColoring (Fin 3) (0 : Fin 1))).mpr
        isStrongColoring_one_two_finThree).toIsStrongRepOn⟩

/-- Quadratic-character `2`-coloring on `ZMod 13`: `0` on nonzero squares and `1` otherwise. -/
def paley13Color (d : ZMod 13) : Fin 2 :=
  if ∃ r : ZMod 13, r ≠ 0 ∧ r * r = d then 0 else 1

private lemma paley13Color_neg (d : ZMod 13) : paley13Color (-d) = paley13Color d := by
  revert d; decide

private lemma paley13Color_ext :
    ∀ (a b : Fin 2) (δ : ZMod 13), δ ≠ 0 →
      ∃ w : ZMod 13, w ≠ 0 ∧ w ≠ δ ∧ paley13Color w = a ∧ paley13Color (δ - w) = b := by
  decide

/-- Paley `2`-coloring on `ZMod 13` (`K_{13}`): edge `(x, y)` receives color `0` iff `y - x` is
a nonzero square in `ZMod 13`, and color `1` otherwise. -/
def paley13Coloring : SimpleGraph.TopEdgeLabeling (ZMod 13) (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ paley13Color (y - x))
    (fun x y _ ↦ by rw [← neg_sub y x, paley13Color_neg])

/-- Evaluation of `paley13Coloring`. -/
@[simp] lemma paley13Coloring_get {x y : ZMod 13} (hxy : x ≠ y) :
    paley13Coloring.get x y hxy = paley13Color (y - x) := by
  unfold paley13Coloring
  exact SimpleGraph.EdgeLabeling.get_mk (G := (⊤ : SimpleGraph (ZMod 13))) _ _ x y hxy

/-- `paley13Coloring` on `K_{13}` is a strong `{1, 2}`-coloring for `n = 2`. -/
theorem isStrongColoring_paley13Coloring :
    IsStrongColoring ({1, 2} : Set ℕ) paley13Coloring := by
  rw [isStrongColoring_iff]
  refine ⟨(isSurjectiveColoring_iff _).mpr ⟨⟨0⟩, fun a ↦ ?_⟩, ?_, ?_⟩
  · fin_cases a
    · exact ⟨0, 1, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide⟩
  · intro x y z hxz hzy hxy
    rw [ncard_triple_le_two_iff]
    generalize paley13Coloring.get x z hxz = c₁
    generalize paley13Coloring.get z y hzy = c₂
    generalize paley13Coloring.get x y hxy = c₃
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> simp
  · intro a b d _ x y hxy _
    have hδ : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    obtain ⟨w, hw0, hwδ, hwa, hwb⟩ := paley13Color_ext a b (y - x) hδ
    have hxz : x ≠ x + w := fun h ↦ hw0 (by
      have := congrArg (· - x) h; simpa using this.symm)
    have hzy : x + w ≠ y := fun h ↦ hwδ (by
      have := congrArg (· - x) h; simpa using this)
    refine ⟨x + w, hxz, hzy, ?_, ?_⟩
    · simpa [paley13Coloring_get hxz] using hwa
    · have hyw : y - (x + w) = (y - x) - w := by ring
      simpa [paley13Coloring_get hzy, hyw] using hwb

/-- Finite strong representation of `ChromaticAlg (Fin 2) {1, 2}` on `ZMod 13`, refuting the
Summary Table claim `"only infinite rep's"` for `S = {1, 2}` at `n = 2`. -/
theorem isStronglyRepresentable_one_two_two_finite :
    ∃ (V : Type) (_ : Fintype V) (φ : ChromaticAlg (Fin 2) {1, 2} → SetRel V V)
      (E : SetRel V V), RelationAlgebra.IsStrongRepOn φ E :=
  ⟨ZMod 13, inferInstance, coloringRep (S := {1, 2}) paley13Coloring, Set.univ,
    ((coloringRep_isStrongSquareRep_iff (S := {1, 2}) paley13Coloring).mpr
      isStrongColoring_paley13Coloring).toIsStrongRepOn⟩

end LyndonAndOneTwoCounterexamples

/-! ### 5. Section 8 `L_∞` presentation (`main.tex` L1399, L1425–1431) -/

section AdjoinedLineAtInfCounterexamples

/-- The trivial parallelism `Eq` on the `3`-point near pencil fails `IsResolvingParallelism`
because the base line does not contain point `0`. -/
theorem not_isResolvingParallelism_nearPencil3 :
    ¬ IsResolvingParallelism (NearPencilPoint 3) (NearPencilLine 3) Eq := by
  intro hres
  rw [isResolvingParallelism_iff] at hres
  obtain ⟨l', hl', hp0⟩ := hres ⟨0, by decide⟩ .base
  rw [← hl', mem_nearPencilLine_base_iff] at hp0
  exact absurd hp0 (by decide)

/-- Adjoining `L_∞` and trivial parallel classes to the `3`-point near pencil violates `(LS1)`
and does not form a linear space (`main.tex` L1399). -/
theorem not_linearSpace_adjoined_nearPencil3 :
    ¬ LinearSpace
      (AdjoinedPoint (NearPencilPoint 3) (NearPencilLine 3)
        (isParallelism_eq (NearPencilPoint 3) (NearPencilLine 3)))
      (AdjoinedLine (NearPencilPoint 3) (NearPencilLine 3)
        (isParallelism_eq (NearPencilPoint 3) (NearPencilLine 3))) := by
  let _ := linearSpace_nearPencil (by decide : 3 ≤ 3)
  intro hLS
  exact not_isResolvingParallelism_nearPencil3
    ((linearSpace_adjoined_iff (isParallelism_eq _ _)).mp hLS).1

/-- Dropping `(0, 0)` from the coordinate affine plane over `GaloisField 2 2` (order `4`) yields
an `AffineLyndonGeometry` via `thm:drop`. -/
theorem affineLyndonGeometry_dropped_f4 :
    AffineLyndonGeometry
      (DroppedPoint (GaloisField 2 2 × GaloisField 2 2)
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
      (DroppedLine (Configuration.AffinePlaneLine (GaloisField 2 2))
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
      (droppedParallel (GaloisField 2 2 × GaloisField 2 2)
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite (Configuration.AffinePlaneLine (GaloisField 2 2)) :=
    Configuration.AffinePlane.finite_lines_of_finite_points
      (P := GaloisField 2 2 × GaloisField 2 2)
  have hcardGF : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  have hord : Configuration.AffinePlane.order (GaloisField 2 2 × GaloisField 2 2)
      (Configuration.AffinePlaneLine (GaloisField 2 2)) = 4 :=
    (Configuration.affineOrder_coord_eq_card (GaloisField 2 2)).trans hcardGF
  have hD : Nat.card ({((0 : GaloisField 2 2), (0 : GaloisField 2 2))} :
      Set (GaloisField 2 2 × GaloisField 2 2)) = 1 := Nat.card_unique
  exact affineLyndonGeometry_dropped (GaloisField 2 2 × GaloisField 2 2)
    (Configuration.AffinePlaneLine (GaloisField 2 2)) {((0 : GaloisField 2 2), 0)}
    (by omega) (Or.inl (by omega)) (by omega)

/-- The `AffineLyndonGeometry` obtained by dropping `(0, 0)` over `GaloisField 2 2` has a
non-resolving parallelism: every old parallel class misses its deleted line through `(0, 0)`. -/
theorem not_isResolvingParallelism_dropped_f4 :
    ¬ IsResolvingParallelism
      (DroppedPoint (GaloisField 2 2 × GaloisField 2 2)
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
      (DroppedLine (Configuration.AffinePlaneLine (GaloisField 2 2))
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
      (droppedParallel (GaloisField 2 2 × GaloisField 2 2)
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2))) := by
  classical
  let P := GaloisField 2 2 × GaloisField 2 2
  let L := Configuration.AffinePlaneLine (GaloisField 2 2)
  let d₀ : P := (0, 0); let D : Set P := {d₀}
  intro hres
  rw [isResolvingParallelism_iff] at hres
  have _ : Nontrivial P := Configuration.AffinePlane.nontrivial_points P L
  obtain ⟨p, hp⟩ := exists_ne d₀
  obtain ⟨l₀, ⟨hd₀l₀, hpl₀⟩, -⟩ :=
    Configuration.AffinePlane.existsUnique_line (P := P) (L := L) hp.symm
  obtain ⟨d₁, d₂, _, hd₁₂, _, _⟩ :=
    Configuration.AffinePlane.exists_three_directions (P := P) (L := L)
  let dir := if d₁ = Configuration.directionOf P l₀ then d₂ else d₁
  have hdir : dir ≠ Configuration.directionOf P l₀ := by
    dsimp [dir]; split_ifs with h <;> [exact h ▸ hd₁₂.symm; exact h]
  let l_dir : L := Configuration.parallelThrough p dir
  have hdir_eq : Configuration.directionOf P l_dir = dir :=
    Configuration.directionOf_parallelThrough p dir
  have hd₀_not_dir : d₀ ∉ l_dir := fun hd₀ ↦ hdir <| hdir_eq.symm.trans <|
    congrArg (Configuration.directionOf P) (Configuration.PartialLinear.eq_of_ne_point hp.symm hd₀
      (Configuration.mem_parallelThrough p dir) hd₀l₀ hpl₀)
  let l_x : L := Configuration.parallelThrough d₀ (Configuration.directionOf P l_dir)
  have hd₀l_x : d₀ ∈ l_x := Configuration.mem_parallelThrough d₀ _
  have hpar_x : Configuration.Parallel P l_dir l_x := Configuration.directionOf_eq_iff.mp
    (Configuration.directionOf_parallelThrough d₀ (Configuration.directionOf P l_dir)).symm
  obtain ⟨a, b, hab, ha, hb⟩ := Configuration.AffinePlane.exists_pair_mem_line (P := P) l_x
  obtain ⟨p₀, hp₀D, hp₀l_x⟩ : ∃ p₀ : P, p₀ ∉ D ∧ p₀ ∈ l_x :=
    if had : a = d₀ then ⟨b, fun h ↦ hab (had.trans h.symm), hb⟩ else ⟨a, had, ha⟩
  obtain ⟨l', hpar', hp₀l'⟩ := hres ⟨p₀, hp₀D⟩ ⟨l_dir⟩
  rw [droppedParallel_iff] at hpar'
  rw [mem_droppedLine_iff] at hp₀l'
  have hnu_dir : ¬ (∃! d : P, d ∈ D ∧ d ∈ l_dir) := by
    rintro ⟨d, ⟨hdD, hdl⟩, -⟩; exact hd₀_not_dir (hdD ▸ hdl)
  rcases hpar' with ⟨h1, _⟩ | ⟨_, hnu', hpar_dir'⟩
  · exact hnu_dir h1
  · have hline_eq : l'.val = l_x :=
      ((Configuration.Parallel.trans hpar_x.symm hpar_dir').eq_of_mem hp₀l_x hp₀l').symm
    exact hnu' ⟨d₀, ⟨rfl, hline_eq ▸ hd₀l_x⟩, fun x hx ↦ hx.1⟩

/-- Adjoining parallel classes and `L_∞` to `affineLyndonGeometry_dropped_f4` fails `(LS1)`
and is not a linear space (`main.tex` L1399, L1425–1431). -/
theorem not_linearSpace_adjoined_dropped_f4 :
    ¬ LinearSpace
      (AdjoinedPoint (DroppedPoint (GaloisField 2 2 × GaloisField 2 2)
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
        (DroppedLine (Configuration.AffinePlaneLine (GaloisField 2 2))
          ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
        (isParallelism_droppedParallel (GaloisField 2 2 × GaloisField 2 2)
          (Configuration.AffinePlaneLine (GaloisField 2 2))
          ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2))))
      (AdjoinedLine (DroppedPoint (GaloisField 2 2 × GaloisField 2 2)
        ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
        (DroppedLine (Configuration.AffinePlaneLine (GaloisField 2 2))
          ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))
        (isParallelism_droppedParallel (GaloisField 2 2 × GaloisField 2 2)
          (Configuration.AffinePlaneLine (GaloisField 2 2))
          ({((0 : GaloisField 2 2), 0)} : Set (GaloisField 2 2 × GaloisField 2 2)))) := by
  let _ := affineLyndonGeometry_dropped_f4.toLinearSpace
  intro hLS
  exact not_isResolvingParallelism_dropped_f4
    ((linearSpace_adjoined_iff (isParallelism_droppedParallel _ _ _)).mp hLS).1

end AdjoinedLineAtInfCounterexamples

/-! ### 6. Summary Table Rows `{2}`, `{1}`, and `∅` (`main.tex` L1736, L1741, L1746) -/

section SummaryTableSmallBoundaryCounterexamples

/-- Summary Table Row `{2}` (`main.tex` L1736) asserts `"No | No"` without qualifying `n > 2`,
but `ChromaticAlg (Fin n) {2}` is strongly and qualitatively representable for `n = 0, 1, 2`
(on `Unit`, `K_2`, and the `5`-vertex pentagon `ZMod 5`). -/
theorem counterexample_summary_dichromatic_small :
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 0) {2}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 0) {2})) ∧
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {2}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 1) {2})) ∧
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 2) {2}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 2) {2})) :=
  ⟨⟨isStronglyRepresentable_zero {2},
      isQualitativelyRepresentable_of_isStronglyRepresentable (isStronglyRepresentable_zero {2})⟩,
   ⟨isStronglyRepresentable_dichromatic_one,
      isQualitativelyRepresentable_of_isStronglyRepresentable
        isStronglyRepresentable_dichromatic_one⟩,
   ⟨isStronglyRepresentable_dichromatic_two,
      isQualitativelyRepresentable_of_isStronglyRepresentable
        isStronglyRepresentable_dichromatic_two⟩⟩

/-- Summary Table Rows `{1}` and `∅` (`main.tex` L1741, L1746) assert `"Yes iff n = 1"`
for both qualitative and strong representability, omitting the `n = 0` boundary case:
`ChromaticAlg (Fin 0) {1}` and `ChromaticAlg (Fin 0) ∅` are strongly and qualitatively
representable on `Unit`, yet `0 ≠ 1`. -/
theorem counterexample_summary_zero_colors :
    (0 : ℕ) ≠ 1 ∧
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 0) {1}) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 0) {1})) ∧
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 0) ∅) ∧
      RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 0) ∅)) :=
  ⟨by decide,
   ⟨isStronglyRepresentable_zero {1},
      isQualitativelyRepresentable_of_isStronglyRepresentable (isStronglyRepresentable_zero {1})⟩,
   ⟨isStronglyRepresentable_zero ∅,
      isQualitativelyRepresentable_of_isStronglyRepresentable (isStronglyRepresentable_zero ∅)⟩⟩

/-- Summary Table Row `{1, 3}` (`main.tex` L1718–1720) asserts `"Yes iff ∃ proj. plane of ord.
n-1"` for strong representability without restricting `n ≥ 4`:
- at `n = 1`, `ChromaticAlg (Fin 1) {1, 3}` is strongly representable (`K_3`), yet no finite
  projective plane of order `0` exists;
- at `n = 3`, a finite projective plane of order `2` exists (the Fano plane), yet
  `ChromaticAlg (Fin 3) {1, 3}` is not strongly representable;
- at `n = 0`, `ChromaticAlg (Fin 0) {1, 3}` is strongly representable (`Unit`), yet no finite
  projective plane of order `0` exists. -/
theorem counterexample_summary_lyndon_strong :
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {1, 3}) ∧
      ¬ Configuration.ExistsFiniteProjectivePlane (1 - 1)) ∧
    (Configuration.ExistsFiniteProjectivePlane (3 - 1) ∧
      ¬ RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 3) {1, 3})) ∧
    (RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 0) {1, 3}) ∧
      ¬ Configuration.ExistsFiniteProjectivePlane (0 - 1)) := by
  refine ⟨⟨isStronglyRepresentable_lyndon_one,
      Configuration.not_existsFiniteProjectivePlane_of_lt_two (by decide)⟩,
    ⟨Configuration.existsFiniteProjectivePlane_two, fun h ↦ ?_⟩,
    ⟨isStronglyRepresentable_zero {1, 3},
      Configuration.not_existsFiniteProjectivePlane_of_lt_two (by decide)⟩⟩
  exact not_isQualitativelyRepresentable_lyndon_three
    (isQualitativelyRepresentable_of_isStronglyRepresentable h)

end SummaryTableSmallBoundaryCounterexamples

end

end Papers.arxiv_2201_03098
