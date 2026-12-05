module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Karassev, E. Shchepin, V. Valov, "On
   homogeneity of $\mathbb N^\tau$", arXiv:2205.07105, https://arxiv.org/abs/2205.07105.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Coordinate Projections and Admissible Subsets of Powers of the Naturals

This module formalizes coordinate projections, fibered product projections, $f$-admissible index
subsets, countable coordinate factorization, and the existence of countable $f$-admissible subsets
for homeomorphisms between compact subsets of $Y \times \mathbb{N}^A$ under standard Lean axioms.

Given a topological space `Y`, an index type `A`, compact subsets `P, K : Set (Y × (A → ℕ))`, and a
homeomorphism `f : P ≃ₜ K` preserving the `Y`-coordinate (`(f z).1.1 = z.1.1`), a subset
`B : Set A` is $f$-admissible (`IsAdmissible f B`) if there exists a homeomorphism
`fB : projSet B P ≃ₜ projSet B K` commuting with the product projection `prodProj Y B` and
preserving the `Y`-coordinate. Because `prodProj Y B` maps `P` surjectively onto `projSet B P`,
the induced homeomorphism `admissibleHomeomorph hB` is uniquely determined and satisfies automatic
transition coherence `prodTrans_admissibleHomeomorph` across all inclusions `B ⊆ C` with no
auxiliary choices.

## Main declarations

* `Papers.arxiv_2205_07105.coordProj`, `Papers.arxiv_2205_07105.coordTrans`: restriction and
  transition maps between sub-products `A → ℕ`, `C → ℕ`, and `B → ℕ`.
* `Papers.arxiv_2205_07105.prodProj`, `Papers.arxiv_2205_07105.prodTrans`,
  `Papers.arxiv_2205_07105.projSet`: fibered projections on `Y × (A → ℕ)` and projected subsets
  $P_B = p_B(P)$.
* `Papers.arxiv_2205_07105.prodEmptyHomeomorph`,
  `Papers.arxiv_2205_07105.prodUnivHomeomorph`,
  `Papers.arxiv_2205_07105.prodDiffHomeomorph`: canonical topological splittings at `∅`,
  `Set.univ`, and set differences `C \ B` for `B ⊆ C`.
* `Papers.arxiv_2205_07105.IsAdmissible`, `Papers.arxiv_2205_07105.admissibleHomeomorph`,
  `Papers.arxiv_2205_07105.admissibleHomeomorph_unique`,
  `Papers.arxiv_2205_07105.prodTrans_admissibleHomeomorph`: $f$-admissible index subsets,
  uniqueness of projected homeomorphisms, and transition compatibility.
* `Papers.arxiv_2205_07105.isAdmissible_iUnion`,
  `Papers.arxiv_2205_07105.isAdmissible_sUnion`: closure of $f$-admissible subsets under
  arbitrary unions when `Y` is Hausdorff and `P`, `K` are compact.
* `Papers.arxiv_2205_07105.exists_countable_factorization`,
  `Papers.arxiv_2205_07105.exists_countable_factorization_pair`: countable coordinate
  factorization of continuous maps on compact subsets of `Y × (A → ℕ)`.
* `Papers.arxiv_2205_07105.exists_countable_isAdmissible_mem`: every coordinate `a : A` is
  contained in a countable $f$-admissible subset `B : Set A`.

## Source correspondence

* `arXiv:2205.07105` (`main.tex`, lines 238–242): projections
  $\pi_B$, $p_B$, ${}_B\pi_1$, projected sets $P_B, K_B$, transition projections $p_B^C$, and
  $f$-admissible subsets (`coordProj`, `prodProj`, `prodTrans`, `projSet`, `IsAdmissible`).
* `arXiv:2205.07105` (`main.tex`, Claim 2.3, lines 250–259):
  countable coordinate factorization (`exists_countable_factorization`,
  `exists_countable_factorization_pair`).
* `arXiv:2205.07105` (`main.tex`, Lemma 2.2, lines 243–274):
  existence of countable $f$-admissible subsets containing a given coordinate
  (`exists_countable_isAdmissible_mem`).
* `arXiv:2205.07105` (`main.tex`, line 282): arbitrary unions of
  $f$-admissible subsets remain $f$-admissible (`isAdmissible_iUnion`, `isAdmissible_sUnion`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07105

open Set Topology

/-! ### Coordinate projections, fibered product projections, and canonical splittings -/

section Projections

/-- Coordinate projection $\pi_B : \mathbb{N}^A \to \mathbb{N}^B$ restricting an `A`-indexed
sequence of natural numbers to a subset `B : Set A`. -/
@[expose]
def coordProj {A : Type*} (B : Set A) (x : A → ℕ) : B → ℕ :=
  fun b ↦ x b.1

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def {A : Type*} (B : Set A) (x : A → ℕ) :
    coordProj B x = fun b ↦ x b.1 :=
  rfl

/-- Pointwise evaluation of `coordProj`. -/
@[simp, grind =]
theorem coordProj_apply {A : Type*} (B : Set A) (x : A → ℕ) (b : B) :
    coordProj B x b = x b.1 :=
  rfl

/-- Coordinate projection `coordProj B : (A → ℕ) → (B → ℕ)` is continuous for the product
topologies. -/
@[continuity, fun_prop]
theorem continuous_coordProj {A : Type*} {B : Set A} :
    Continuous (coordProj B) :=
  continuous_pi fun b ↦ continuous_apply b.1

/-- Coordinate transition projection $\pi_B^C : \mathbb{N}^C \to \mathbb{N}^B$ along an inclusion
`hBC : B ⊆ C`. -/
@[expose]
def coordTrans {A : Type*} {B C : Set A} (hBC : B ⊆ C) (x : C → ℕ) : B → ℕ :=
  fun b ↦ x ⟨b.1, hBC b.2⟩

/-- Definitional unfolding of `coordTrans`. -/
theorem coordTrans_def {A : Type*} {B C : Set A} (hBC : B ⊆ C) (x : C → ℕ) :
    coordTrans hBC x = fun b ↦ x ⟨b.1, hBC b.2⟩ :=
  rfl

/-- Pointwise evaluation of `coordTrans`. -/
@[simp, grind =]
theorem coordTrans_apply {A : Type*} {B C : Set A} (hBC : B ⊆ C) (x : C → ℕ) (b : B) :
    coordTrans hBC x b = x ⟨b.1, hBC b.2⟩ :=
  rfl

/-- Coordinate transition `coordTrans hBC : (C → ℕ) → (B → ℕ)` is continuous for the product
topologies. -/
@[continuity, fun_prop]
theorem continuous_coordTrans {A : Type*} {B C : Set A} (hBC : B ⊆ C) :
    Continuous (coordTrans hBC) :=
  continuous_pi fun b ↦ continuous_apply (⟨b.1, hBC b.2⟩ : C)

/-- Composing `coordTrans hBC` with `coordProj C` recovers `coordProj B`. -/
@[simp]
theorem coordTrans_coordProj {A : Type*} {B C : Set A} (hBC : B ⊆ C) (x : A → ℕ) :
    coordTrans hBC (coordProj C x) = coordProj B x :=
  rfl

/-- Coordinate transition along `B ⊆ B` is the identity. -/
@[simp]
theorem coordTrans_refl {A : Type*} {B : Set A} (hBB : B ⊆ B) (x : B → ℕ) :
    coordTrans hBB x = x :=
  rfl

/-- Functoriality of `coordTrans` under composition of inclusions `B ⊆ C` and `C ⊆ D`. -/
@[simp]
theorem coordTrans_comp {A : Type*} {B C D : Set A} (hBC : B ⊆ C) (hCD : C ⊆ D) (x : D → ℕ) :
    coordTrans hBC (coordTrans hCD x) = coordTrans (hBC.trans hCD) x :=
  rfl

/-- Fibered product projection $p_B : Y \times \mathbb{N}^A \to Y \times \mathbb{N}^B$ acting as
the identity on `Y` and `coordProj B` on `A → ℕ`. -/
@[expose]
def prodProj (Y : Type*) {A : Type*} (B : Set A) (z : Y × (A → ℕ)) : Y × (B → ℕ) :=
  (z.1, coordProj B z.2)

/-- Definitional unfolding of `prodProj`. -/
theorem prodProj_def (Y : Type*) {A : Type*} (B : Set A) (z : Y × (A → ℕ)) :
    prodProj Y B z = (z.1, coordProj B z.2) :=
  rfl

/-- Evaluation of `prodProj` on an explicit pair `(y, x)`. -/
@[simp, grind =]
theorem prodProj_apply (Y : Type*) {A : Type*} (B : Set A) (y : Y) (x : A → ℕ) :
    prodProj Y B (y, x) = (y, coordProj B x) :=
  rfl

/-- First component of `prodProj Y B z`. -/
@[simp]
theorem fst_prodProj {Y A : Type*} (B : Set A) (z : Y × (A → ℕ)) :
    (prodProj Y B z).1 = z.1 :=
  rfl

/-- Second component of `prodProj Y B z`. -/
@[simp]
theorem snd_prodProj {Y A : Type*} (B : Set A) (z : Y × (A → ℕ)) :
    (prodProj Y B z).2 = coordProj B z.2 :=
  rfl

/-- Fibered product projection `prodProj Y B` is continuous. -/
@[continuity, fun_prop]
theorem continuous_prodProj {Y A : Type*} [TopologicalSpace Y] {B : Set A} :
    Continuous (prodProj Y B) :=
  continuous_fst.prodMk (continuous_coordProj.comp continuous_snd)

/-- Fibered transition projection $p_B^C : Y \times \mathbb{N}^C \to Y \times \mathbb{N}^B$ along
an inclusion `hBC : B ⊆ C`. -/
@[expose]
def prodTrans (Y : Type*) {A : Type*} {B C : Set A} (hBC : B ⊆ C)
    (z : Y × (C → ℕ)) : Y × (B → ℕ) :=
  (z.1, coordTrans hBC z.2)

/-- Definitional unfolding of `prodTrans`. -/
theorem prodTrans_def (Y : Type*) {A : Type*} {B C : Set A} (hBC : B ⊆ C)
    (z : Y × (C → ℕ)) :
    prodTrans Y hBC z = (z.1, coordTrans hBC z.2) :=
  rfl

/-- Evaluation of `prodTrans` on an explicit pair `(y, x)`. -/
@[simp, grind =]
theorem prodTrans_apply (Y : Type*) {A : Type*} {B C : Set A} (hBC : B ⊆ C)
    (y : Y) (x : C → ℕ) :
    prodTrans Y hBC (y, x) = (y, coordTrans hBC x) :=
  rfl

/-- First component of `prodTrans Y hBC z`. -/
@[simp]
theorem fst_prodTrans {Y A : Type*} {B C : Set A} (hBC : B ⊆ C) (z : Y × (C → ℕ)) :
    (prodTrans Y hBC z).1 = z.1 :=
  rfl

/-- Second component of `prodTrans Y hBC z`. -/
@[simp]
theorem snd_prodTrans {Y A : Type*} {B C : Set A} (hBC : B ⊆ C) (z : Y × (C → ℕ)) :
    (prodTrans Y hBC z).2 = coordTrans hBC z.2 :=
  rfl

/-- Fibered transition projection `prodTrans Y hBC` is continuous. -/
@[continuity, fun_prop]
theorem continuous_prodTrans {Y A : Type*} [TopologicalSpace Y] {B C : Set A} (hBC : B ⊆ C) :
    Continuous (prodTrans Y hBC) :=
  continuous_fst.prodMk ((continuous_coordTrans hBC).comp continuous_snd)

/-- Composing `prodTrans Y hBC` with `prodProj Y C` recovers `prodProj Y B`. -/
@[simp]
theorem prodTrans_prodProj {Y A : Type*} {B C : Set A} (hBC : B ⊆ C) (z : Y × (A → ℕ)) :
    prodTrans Y hBC (prodProj Y C z) = prodProj Y B z :=
  rfl

/-- Fibered transition along `B ⊆ B` is the identity. -/
@[simp]
theorem prodTrans_refl {Y A : Type*} {B : Set A} (hBB : B ⊆ B) (z : Y × (B → ℕ)) :
    prodTrans Y hBB z = z :=
  rfl

/-- Functoriality of `prodTrans` under composition of inclusions `B ⊆ C` and `C ⊆ D`. -/
@[simp]
theorem prodTrans_comp {Y A : Type*} {B C D : Set A} (hBC : B ⊆ C) (hCD : C ⊆ D)
    (z : Y × (D → ℕ)) :
    prodTrans Y hBC (prodTrans Y hCD z) = prodTrans Y (hBC.trans hCD) z :=
  rfl

/-- Projected subset $P_B = p_B(P) \subseteq Y \times \mathbb{N}^B$ of a subset
`P : Set (Y × (A → ℕ))`. -/
@[expose]
def projSet {Y A : Type*} (B : Set A) (P : Set (Y × (A → ℕ))) : Set (Y × (B → ℕ)) :=
  prodProj Y B '' P

/-- Definitional unfolding of `projSet`. -/
theorem projSet_def {Y A : Type*} (B : Set A) (P : Set (Y × (A → ℕ))) :
    projSet B P = prodProj Y B '' P :=
  rfl

/-- Membership characterization for `projSet B P`. -/
@[simp, grind =]
theorem mem_projSet_iff {Y A : Type*} {B : Set A} {P : Set (Y × (A → ℕ))} {w : Y × (B → ℕ)} :
    w ∈ projSet B P ↔ ∃ z ∈ P, prodProj Y B z = w :=
  Iff.rfl

/-- The projected subset `projSet B P` of a compact set `P` is compact. -/
theorem IsCompact.projSet {Y A : Type*} [TopologicalSpace Y] {B : Set A}
    {P : Set (Y × (A → ℕ))} (hP : IsCompact P) :
    IsCompact (projSet B P) :=
  hP.image continuous_prodProj

/-- Transition projection maps `projSet C P` into `projSet B P` whenever `B ⊆ C`. -/
theorem prodTrans_mem_projSet {Y A : Type*} {B C : Set A} {P : Set (Y × (A → ℕ))}
    (hBC : B ⊆ C) {w : Y × (C → ℕ)} (hw : w ∈ projSet C P) :
    prodTrans Y hBC w ∈ projSet B P := by
  rcases hw with ⟨z, hz, rfl⟩
  exact ⟨z, hz, prodTrans_prodProj hBC z⟩

/-- The image of `projSet C P` under `prodTrans Y hBC` equals `projSet B P`. -/
@[simp]
theorem image_prodTrans_projSet {Y A : Type*} {B C : Set A} (hBC : B ⊆ C)
    (P : Set (Y × (A → ℕ))) :
    prodTrans Y hBC '' projSet C P = projSet B P := by
  rw [projSet_def, projSet_def, ← Set.image_comp]
  rfl

/-- Canonical homeomorphism identifying $Y \times \mathbb{N}^\varnothing$ with $Y$ via the first
projection. -/
def prodEmptyHomeomorph (Y A : Type*) [TopologicalSpace Y] :
    (Y × (↑(∅ : Set A) → ℕ)) ≃ₜ Y where
  toFun := Prod.fst
  invFun y := (y, fun b ↦ b.2.elim)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun b ↦ b.2.elim)
  right_inv _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun := continuous_id.prodMk (continuous_pi fun b ↦ b.2.elim)

/-- Evaluation of `prodEmptyHomeomorph`. -/
@[simp]
theorem prodEmptyHomeomorph_apply {Y A : Type*} [TopologicalSpace Y]
    (z : Y × (↑(∅ : Set A) → ℕ)) :
    prodEmptyHomeomorph Y A z = z.1 := by
  rfl

/-- Evaluation of the inverse of `prodEmptyHomeomorph`. -/
@[simp]
theorem prodEmptyHomeomorph_symm_apply {Y A : Type*} [TopologicalSpace Y] (y : Y) :
    (prodEmptyHomeomorph Y A).symm y = (y, fun b ↦ b.2.elim) := by
  rfl

/-- Canonical homeomorphism identifying $Y \times \mathbb{N}^A$ with
$Y \times \mathbb{N}^{\mathrm{univ}}$ via `prodProj Y Set.univ`. -/
def prodUnivHomeomorph (Y A : Type*) [TopologicalSpace Y] :
    (Y × (A → ℕ)) ≃ₜ (Y × (↑(Set.univ : Set A) → ℕ)) where
  toFun := prodProj Y Set.univ
  invFun z := (z.1, fun a ↦ z.2 ⟨a, Set.mem_univ a⟩)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := continuous_prodProj
  continuous_invFun :=
    continuous_fst.prodMk
      (continuous_pi fun a ↦
        (continuous_apply (⟨a, Set.mem_univ a⟩ : ↑(Set.univ : Set A))).comp continuous_snd)

/-- As a function, `prodUnivHomeomorph Y A` equals `prodProj Y Set.univ`. -/
theorem prodUnivHomeomorph_eq_prodProj (Y A : Type*) [TopologicalSpace Y] :
    (prodUnivHomeomorph Y A : Y × (A → ℕ) → Y × (↑(Set.univ : Set A) → ℕ)) =
      prodProj Y Set.univ := by
  rfl

/-- Evaluation of `prodUnivHomeomorph`. -/
@[simp]
theorem prodUnivHomeomorph_apply {Y A : Type*} [TopologicalSpace Y] (z : Y × (A → ℕ)) :
    prodUnivHomeomorph Y A z = prodProj Y Set.univ z := by
  rfl

/-- Evaluation of the inverse of `prodUnivHomeomorph`. -/
@[simp]
theorem prodUnivHomeomorph_symm_apply {Y A : Type*} [TopologicalSpace Y]
    (z : Y × (↑(Set.univ : Set A) → ℕ)) :
    (prodUnivHomeomorph Y A).symm z = (z.1, fun a ↦ z.2 ⟨a, Set.mem_univ a⟩) := by
  rfl

/-- Canonical homeomorphism splitting $Y \times \mathbb{N}^C$ into
$(Y \times \mathbb{N}^B) \times \mathbb{N}^{C \setminus B}$ along an inclusion `hBC : B ⊆ C`,
whose first component is `prodTrans Y hBC`. -/
noncomputable def prodDiffHomeomorph (Y : Type*) [TopologicalSpace Y] {A : Type*}
    {B C : Set A} (hBC : B ⊆ C) :
    (Y × (C → ℕ)) ≃ₜ ((Y × (B → ℕ)) × (↑(C \ B) → ℕ)) where
  toFun z := (prodTrans Y hBC z, coordTrans Set.sdiff_subset z.2)
  invFun p :=
    (p.1.1, by
      classical
      exact fun c ↦ if hb : c.1 ∈ B then p.1.2 ⟨c.1, hb⟩ else p.2 ⟨c.1, ⟨c.2, hb⟩⟩)
  left_inv := fun ⟨y, x⟩ ↦ by
    classical
    refine Prod.ext rfl (funext fun c ↦ ?_)
    dsimp only
    split_ifs with hb <;> rfl
  right_inv := fun ⟨⟨y, xB⟩, xD⟩ ↦ by
    classical
    refine Prod.ext (Prod.ext rfl (funext fun b ↦ ?_)) (funext fun d ↦ ?_)
    · change (if hb : b.1 ∈ B then xB ⟨b.1, hb⟩ else xD ⟨b.1, ⟨hBC b.2, hb⟩⟩) = xB b
      simp [b.2]
    · change (if hb : d.1 ∈ B then xB ⟨d.1, hb⟩ else xD ⟨d.1, ⟨d.2.1, hb⟩⟩) = xD d
      simp [d.2.2]
  continuous_toFun :=
    (continuous_prodTrans hBC).prodMk ((continuous_coordTrans Set.sdiff_subset).comp continuous_snd)
  continuous_invFun := by
    classical
    refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun c ↦ ?_)
    by_cases hb : c.1 ∈ B
    · simp only [hb, ↓reduceDIte]
      exact (continuous_apply (⟨c.1, hb⟩ : B)).comp (continuous_snd.comp continuous_fst)
    · simp only [hb, ↓reduceDIte]
      exact (continuous_apply (⟨c.1, ⟨c.2, hb⟩⟩ : ↑(C \ B))).comp continuous_snd

/-- Definitional unfolding of `prodDiffHomeomorph`. -/
theorem prodDiffHomeomorph_apply {Y : Type*} [TopologicalSpace Y] {A : Type*}
    {B C : Set A} (hBC : B ⊆ C) (z : Y × (C → ℕ)) :
    prodDiffHomeomorph Y hBC z = (prodTrans Y hBC z, coordTrans Set.sdiff_subset z.2) := by
  rfl

/-- First component of `prodDiffHomeomorph Y hBC z` equals `prodTrans Y hBC z`. -/
@[simp]
theorem fst_prodDiffHomeomorph {Y : Type*} [TopologicalSpace Y] {A : Type*}
    {B C : Set A} (hBC : B ⊆ C) (z : Y × (C → ℕ)) :
    (prodDiffHomeomorph Y hBC z).1 = prodTrans Y hBC z := by
  rfl

/-- Second component of `prodDiffHomeomorph Y hBC z` restricts coordinates to `C \ B`. -/
@[simp]
theorem snd_prodDiffHomeomorph {Y : Type*} [TopologicalSpace Y] {A : Type*}
    {B C : Set A} (hBC : B ⊆ C) (z : Y × (C → ℕ)) :
    (prodDiffHomeomorph Y hBC z).2 = coordTrans Set.sdiff_subset z.2 := by
  rfl

/-- The `Y`-component of `(prodDiffHomeomorph Y hBC).symm p` equals `p.1.1`. -/
@[simp]
theorem fst_prodDiffHomeomorph_symm {Y : Type*} [TopologicalSpace Y] {A : Type*}
    {B C : Set A} (hBC : B ⊆ C) (p : (Y × (B → ℕ)) × (↑(C \ B) → ℕ)) :
    ((prodDiffHomeomorph Y hBC).symm p).1 = p.1.1 := by
  rfl

/-- Applying `prodTrans Y hBC` to `(prodDiffHomeomorph Y hBC).symm p` recovers `p.1`. -/
@[simp]
theorem prodTrans_prodDiffHomeomorph_symm {Y : Type*} [TopologicalSpace Y] {A : Type*}
    {B C : Set A} (hBC : B ⊆ C) (p : (Y × (B → ℕ)) × (↑(C \ B) → ℕ)) :
    prodTrans Y hBC ((prodDiffHomeomorph Y hBC).symm p) = p.1 := by
  rw [← fst_prodDiffHomeomorph hBC, Homeomorph.apply_symm_apply]

end Projections

/-! ### Quotient descent along fibered projections -/

section QuotientDescent

/-- Surjective restriction of `prodProj Y D` onto `projSet D P`. -/
private def projRestrict {Y A : Type*} (D : Set A) (P : Set (Y × (A → ℕ))) (z : P) :
    projSet D P :=
  ⟨prodProj Y D z.1, Set.mem_image_of_mem _ z.2⟩

private theorem continuous_projRestrict {Y A : Type*} [TopologicalSpace Y]
    (D : Set A) (P : Set (Y × (A → ℕ))) :
    Continuous (projRestrict D P) :=
  (continuous_prodProj.comp continuous_subtype_val).subtype_mk _

private theorem surjective_projRestrict {Y A : Type*} (D : Set A) (P : Set (Y × (A → ℕ))) :
    Function.Surjective (projRestrict D P) := by
  rintro ⟨_, ⟨z, hz, rfl⟩⟩
  exact ⟨⟨z, hz⟩, rfl⟩

/-- When `P` is compact and `Y` is Hausdorff, any continuous map `k : P → Z` that is constant on
the fibers of `prodProj Y D` descends to a continuous map `g : projSet D P → Z`. -/
private theorem exists_continuous_factor_projSet {Y A Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] {P : Set (Y × (A → ℕ))} (hP : IsCompact P) (D : Set A)
    {k : P → Z} (hk : Continuous k)
    (hconst : ∀ z₁ z₂ : P, prodProj Y D z₁.1 = prodProj Y D z₂.1 → k z₁ = k z₂) :
    ∃ g : projSet D P → Z, Continuous g ∧
      ∀ z : P, g ⟨prodProj Y D z.1, Set.mem_image_of_mem _ z.2⟩ = k z := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have hsurj := surjective_projRestrict D P
  have hquot : IsQuotientMap (projRestrict D P) :=
    IsQuotientMap.of_surjective_continuous hsurj (continuous_projRestrict D P)
  let g : projSet D P → Z := fun w ↦ k (hsurj w).choose
  have hg_eq : ∀ z : P, g (projRestrict D P z) = k z := fun z ↦ by
    apply hconst
    exact congr_arg Subtype.val (hsurj (projRestrict D P z)).choose_spec
  have hg_comp : g ∘ projRestrict D P = k := funext hg_eq
  refine ⟨g, ?_, hg_eq⟩
  rw [hquot.continuous_iff, hg_comp]
  exact hk

end QuotientDescent

/-! ### $f$-admissible subsets, uniqueness, transition coherence, and union permanence -/

section Admissible

/-- A subset `B : Set A` is $f$-admissible for a homeomorphism `f : P ≃ₜ K` if `f` descends along
`prodProj Y B` to a homeomorphism `projSet B P ≃ₜ projSet B K` preserving the `Y`-coordinate. -/
@[expose]
def IsAdmissible {Y A : Type*} [TopologicalSpace Y] {P K : Set (Y × (A → ℕ))}
    (f : P ≃ₜ K) (B : Set A) : Prop :=
  ∃ fB : projSet B P ≃ₜ projSet B K,
    (∀ z : P, (fB ⟨prodProj Y B z.1, Set.mem_image_of_mem _ z.2⟩).1 = prodProj Y B (f z).1) ∧
    (∀ w : projSet B P, (fB w).1.1 = w.1.1)

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def {Y A : Type*} [TopologicalSpace Y] {P K : Set (Y × (A → ℕ))}
    (f : P ≃ₜ K) (B : Set A) :
    IsAdmissible f B =
      ∃ fB : projSet B P ≃ₜ projSet B K,
        (∀ z : P, (fB ⟨prodProj Y B z.1, Set.mem_image_of_mem _ z.2⟩).1 = prodProj Y B (f z).1) ∧
        (∀ w : projSet B P, (fB w).1.1 = w.1.1) :=
  rfl

/-- Characterization of `IsAdmissible f B` in terms of a projected homeomorphism commuting with
`prodProj Y B` and preserving the `Y`-coordinate. -/
theorem isAdmissible_iff {Y A : Type*} [TopologicalSpace Y] {P K : Set (Y × (A → ℕ))}
    (f : P ≃ₜ K) (B : Set A) :
    IsAdmissible f B ↔
      ∃ fB : projSet B P ≃ₜ projSet B K,
        (∀ z : P, (fB ⟨prodProj Y B z.1, Set.mem_image_of_mem _ z.2⟩).1 = prodProj Y B (f z).1) ∧
        (∀ w : projSet B P, (fB w).1.1 = w.1.1) :=
  Iff.rfl

/-- The uniquely determined homeomorphism `projSet B P ≃ₜ projSet B K` induced by `f` on an
$f$-admissible subset `B : Set A`. -/
noncomputable def admissibleHomeomorph {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B) :
    projSet B P ≃ₜ projSet B K :=
  hB.choose

/-- `admissibleHomeomorph hB` commutes with `prodProj Y B` on `P`. -/
@[simp]
theorem admissibleHomeomorph_prodProj {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B) (z : P) :
    admissibleHomeomorph hB ⟨prodProj Y B z.1, Set.mem_image_of_mem _ z.2⟩ =
      ⟨prodProj Y B (f z).1, Set.mem_image_of_mem _ (f z).2⟩ :=
  Subtype.ext (hB.choose_spec.1 z)

/-- `admissibleHomeomorph hB` preserves the `Y`-coordinate on `projSet B P`. -/
@[simp]
theorem fst_admissibleHomeomorph {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B)
    (w : projSet B P) :
    (admissibleHomeomorph hB w).1.1 = w.1.1 :=
  hB.choose_spec.2 w

/-- Uniqueness of the projected map on `projSet B P`: any map `g : projSet B P → projSet B K`
commuting with `prodProj Y B` on `P` coincides with `admissibleHomeomorph hB`. -/
theorem admissibleHomeomorph_unique {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B)
    {g : projSet B P → projSet B K}
    (hg : ∀ z : P, g ⟨prodProj Y B z.1, Set.mem_image_of_mem _ z.2⟩ =
      ⟨prodProj Y B (f z).1, Set.mem_image_of_mem _ (f z).2⟩) :
    g = admissibleHomeomorph hB := by
  funext ⟨_, ⟨z, hz, rfl⟩⟩
  exact (hg ⟨z, hz⟩).trans (admissibleHomeomorph_prodProj hB ⟨z, hz⟩).symm

/-- Uniqueness of the homeomorphism witnessing `IsAdmissible f B`. -/
theorem admissibleHomeomorph_eq_of_proj {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B)
    {fB : projSet B P ≃ₜ projSet B K}
    (hfB : ∀ z : P, (fB ⟨prodProj Y B z.1, Set.mem_image_of_mem _ z.2⟩).1 =
      prodProj Y B (f z).1) :
    fB = admissibleHomeomorph hB := by
  apply DFunLike.coe_injective
  exact admissibleHomeomorph_unique hB fun z ↦ Subtype.ext (hfB z)

/-- `(admissibleHomeomorph hB).symm` commutes with `prodProj Y B` on `K`. -/
@[simp]
theorem admissibleHomeomorph_symm_prodProj {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B) (w : K) :
    (admissibleHomeomorph hB).symm ⟨prodProj Y B w.1, Set.mem_image_of_mem _ w.2⟩ =
      ⟨prodProj Y B (f.symm w).1, Set.mem_image_of_mem _ (f.symm w).2⟩ := by
  have h := admissibleHomeomorph_prodProj hB (f.symm w)
  have h' : (admissibleHomeomorph hB).symm
      ⟨prodProj Y B (f (f.symm w)).1, Set.mem_image_of_mem _ (f (f.symm w)).2⟩ =
      ⟨prodProj Y B (f.symm w).1, Set.mem_image_of_mem _ (f.symm w).2⟩ := by
    rw [← h, Homeomorph.symm_apply_apply]
  simpa only [Homeomorph.apply_symm_apply] using h'

/-- If `B` is $f$-admissible, then `B` is also $f^{-1}$-admissible. -/
theorem IsAdmissible.symm {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B) :
    IsAdmissible f.symm B := by
  refine ⟨(admissibleHomeomorph hB).symm,
    fun w ↦ congr_arg Subtype.val (admissibleHomeomorph_symm_prodProj hB w), fun u ↦ ?_⟩
  have h := fst_admissibleHomeomorph hB ((admissibleHomeomorph hB).symm u)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- The canonical projected homeomorphism for `f.symm` equals the inverse of the canonical
projected homeomorphism for `f`. -/
theorem admissibleHomeomorph_symm_eq {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B : Set A} (hB : IsAdmissible f B) :
    admissibleHomeomorph hB.symm = (admissibleHomeomorph hB).symm :=
  (admissibleHomeomorph_eq_of_proj hB.symm fun w ↦
    congr_arg Subtype.val (admissibleHomeomorph_symm_prodProj hB w)).symm

/-- Automatic transition coherence of projected homeomorphisms: for any inclusion `B ⊆ C` of
$f$-admissible subsets, `admissibleHomeomorph hC` and `admissibleHomeomorph hB` commute with
`prodTrans Y hBC`. -/
theorem prodTrans_admissibleHomeomorph {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} {B C : Set A} (hBC : B ⊆ C)
    (hB : IsAdmissible f B) (hC : IsAdmissible f C) (w : projSet C P) :
    prodTrans Y hBC (admissibleHomeomorph hC w).1 =
      (admissibleHomeomorph hB ⟨prodTrans Y hBC w.1, prodTrans_mem_projSet hBC w.2⟩).1 := by
  rcases w with ⟨_, ⟨z, hz, rfl⟩⟩
  have hsub : (⟨prodTrans Y hBC (prodProj Y C z),
      prodTrans_mem_projSet hBC (Set.mem_image_of_mem _ hz)⟩ : projSet B P) =
      ⟨prodProj Y B z, Set.mem_image_of_mem _ hz⟩ :=
    Subtype.ext (prodTrans_prodProj hBC z)
  rw [hsub, admissibleHomeomorph_prodProj hC ⟨z, hz⟩, admissibleHomeomorph_prodProj hB ⟨z, hz⟩]
  exact prodTrans_prodProj hBC (f ⟨z, hz⟩).1

/-- The empty subset `∅ : Set A` is $f$-admissible whenever `f` preserves the `Y`-coordinate. -/
theorem isAdmissible_empty {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} (hf : ∀ z : P, (f z).1.1 = z.1.1) :
    IsAdmissible f (∅ : Set A) := by
  have hproj_eq : ∀ z : P,
      prodProj Y (∅ : Set A) z.1 = prodProj Y (∅ : Set A) (f z).1 := fun z ↦
    Prod.ext (hf z).symm (funext fun b ↦ b.2.elim)
  have hPK : ∀ u ∈ projSet (∅ : Set A) P, u ∈ projSet (∅ : Set A) K := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(f ⟨z, hz⟩).1, (f ⟨z, hz⟩).2, (hproj_eq ⟨z, hz⟩).symm⟩
  have hKP : ∀ u ∈ projSet (∅ : Set A) K, u ∈ projSet (∅ : Set A) P := by
    rintro _ ⟨w, hw, rfl⟩
    let z := f.symm ⟨w, hw⟩
    have hfz : (f z).1 = w := congr_arg Subtype.val (f.apply_symm_apply ⟨w, hw⟩)
    exact ⟨z.1, z.2, (hproj_eq z).trans (congr_arg (prodProj Y (∅ : Set A)) hfz)⟩
  let fEmpty : projSet (∅ : Set A) P ≃ₜ projSet (∅ : Set A) K :=
    { toFun := fun w ↦ ⟨w.1, hPK w.1 w.2⟩
      invFun := fun w ↦ ⟨w.1, hKP w.1 w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact ⟨fEmpty, fun z ↦ hproj_eq z, fun _ ↦ rfl⟩

/-- Canonical homeomorphism between a subset `P : Set (Y × (A → ℕ))` and its projection onto
`Set.univ : Set A`. -/
private def projSetUnivHomeomorph {Y A : Type*} [TopologicalSpace Y]
    (P : Set (Y × (A → ℕ))) :
    P ≃ₜ projSet (Set.univ : Set A) P where
  toFun z := ⟨prodUnivHomeomorph Y A z.1, Set.mem_image_of_mem _ z.2⟩
  invFun w := ⟨(prodUnivHomeomorph Y A).symm w.1, by
    rcases w with ⟨_, ⟨z, hz, rfl⟩⟩
    exact hz⟩
  left_inv z := Subtype.ext ((prodUnivHomeomorph Y A).symm_apply_apply z.1)
  right_inv w := Subtype.ext ((prodUnivHomeomorph Y A).apply_symm_apply w.1)
  continuous_toFun := ((prodUnivHomeomorph Y A).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((prodUnivHomeomorph Y A).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The full index set `Set.univ : Set A` is $f$-admissible whenever `f` preserves the
`Y`-coordinate. -/
theorem isAdmissible_univ {Y A : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} (hf : ∀ z : P, (f z).1.1 = z.1.1) :
    IsAdmissible f (Set.univ : Set A) := by
  let fU := (projSetUnivHomeomorph P).symm.trans (f.trans (projSetUnivHomeomorph K))
  refine ⟨fU, ?_, ?_⟩
  · intro z
    have hz : (⟨prodProj Y (Set.univ : Set A) z.1, Set.mem_image_of_mem _ z.2⟩ :
        projSet (Set.univ : Set A) P) = projSetUnivHomeomorph P z := by
      rfl
    rw [hz]
    simp [fU, projSetUnivHomeomorph]
  · rintro ⟨_, ⟨z, hz, rfl⟩⟩
    have hw : (⟨prodProj Y (Set.univ : Set A) z, Set.mem_image_of_mem _ hz⟩ :
        projSet (Set.univ : Set A) P) = projSetUnivHomeomorph P ⟨z, hz⟩ := by
      rfl
    rw [hw]
    simpa [fU, projSetUnivHomeomorph] using hf ⟨z, hz⟩

private theorem prodProj_iUnion_const {Y A ι : Type*} [TopologicalSpace Y]
    {P K : Set (Y × (A → ℕ))} {f : P ≃ₜ K} (hf : ∀ z : P, (f z).1.1 = z.1.1)
    {B : ι → Set A} (hB : ∀ i, IsAdmissible f (B i))
    (z₁ z₂ : P) (hEq : prodProj Y (⋃ i, B i) z₁.1 = prodProj Y (⋃ i, B i) z₂.1) :
    prodProj Y (⋃ i, B i) (f z₁).1 = prodProj Y (⋃ i, B i) (f z₂).1 := by
  refine Prod.ext ?_ (funext fun u ↦ ?_)
  · rw [fst_prodProj, fst_prodProj, hf z₁, hf z₂]
    exact congr_arg (fun p ↦ p.1) hEq
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp u.2
    have hBi : prodProj Y (B i) z₁.1 = prodProj Y (B i) z₂.1 := by
      simpa only [prodTrans_prodProj] using congr_arg (prodTrans Y (Set.subset_iUnion B i)) hEq
    have hsub : (⟨prodProj Y (B i) z₁.1, Set.mem_image_of_mem _ z₁.2⟩ : projSet (B i) P) =
        ⟨prodProj Y (B i) z₂.1, Set.mem_image_of_mem _ z₂.2⟩ :=
      Subtype.ext hBi
    have hfBi : prodProj Y (B i) (f z₁).1 = prodProj Y (B i) (f z₂).1 := by
      have := congr_arg (fun w ↦ (admissibleHomeomorph (hB i) w).1) hsub
      simpa only [admissibleHomeomorph_prodProj] using this
    exact congr_fun (congr_arg Prod.snd hfBi) ⟨u.1, hi⟩

/-- Any indexed union of $f$-admissible subsets is $f$-admissible when `Y` is Hausdorff and `P`,
`K` are compact. -/
theorem isAdmissible_iUnion {Y A ι : Type*} [TopologicalSpace Y] [T2Space Y]
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    {f : P ≃ₜ K} (hf : ∀ z : P, (f z).1.1 = z.1.1)
    {B : ι → Set A} (hB : ∀ i, IsAdmissible f (B i)) :
    IsAdmissible f (⋃ i, B i) := by
  let U : Set A := ⋃ i, B i
  have hf_symm : ∀ w : K, (f.symm w).1.1 = w.1.1 := fun w ↦ by
    have h := hf (f.symm w)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  obtain ⟨fU, hfU_cont, hfU_eq⟩ := exists_continuous_factor_projSet hP U
    (k := fun z : P ↦ (⟨prodProj Y U (f z).1, Set.mem_image_of_mem _ (f z).2⟩ : projSet U K))
    ((continuous_prodProj.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _)
    (fun z₁ z₂ hEq ↦ Subtype.ext (prodProj_iUnion_const hf hB z₁ z₂ hEq))
  obtain ⟨gU, hgU_cont, hgU_eq⟩ := exists_continuous_factor_projSet hK U
    (k := fun w : K ↦
      (⟨prodProj Y U (f.symm w).1, Set.mem_image_of_mem _ (f.symm w).2⟩ : projSet U P))
    ((continuous_prodProj.comp (continuous_subtype_val.comp f.symm.continuous)).subtype_mk _)
    (fun w₁ w₂ hEq ↦
      Subtype.ext (prodProj_iUnion_const hf_symm (fun i ↦ (hB i).symm) w₁ w₂ hEq))
  let homeoU : projSet U P ≃ₜ projSet U K :=
    { toFun := fU
      invFun := gU
      left_inv := by
        rintro ⟨_, ⟨z, hz, rfl⟩⟩
        change gU (fU ⟨prodProj Y U z, Set.mem_image_of_mem _ hz⟩) = _
        rw [hfU_eq ⟨z, hz⟩, hgU_eq (f ⟨z, hz⟩)]
        simp only [Homeomorph.symm_apply_apply]
      right_inv := by
        rintro ⟨_, ⟨w, hw, rfl⟩⟩
        change fU (gU ⟨prodProj Y U w, Set.mem_image_of_mem _ hw⟩) = _
        rw [hgU_eq ⟨w, hw⟩, hfU_eq (f.symm ⟨w, hw⟩)]
        simp only [Homeomorph.apply_symm_apply]
      continuous_toFun := hfU_cont
      continuous_invFun := hgU_cont }
  refine ⟨homeoU, ?_, ?_⟩
  · intro z
    exact congr_arg Subtype.val (hfU_eq z)
  · rintro ⟨_, ⟨z, hz, rfl⟩⟩
    change (fU ⟨prodProj Y U z, Set.mem_image_of_mem _ hz⟩).1.1 = z.1
    rw [hfU_eq ⟨z, hz⟩]
    exact hf ⟨z, hz⟩

/-- Any set union `⋃₀ ℬ` of $f$-admissible subsets is $f$-admissible when `Y` is Hausdorff and
`P`, `K` are compact. -/
theorem isAdmissible_sUnion {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    {f : P ≃ₜ K} (hf : ∀ z : P, (f z).1.1 = z.1.1)
    {ℬ : Set (Set A)} (hℬ : ∀ B ∈ ℬ, IsAdmissible f B) :
    IsAdmissible f (⋃₀ ℬ) := by
  rw [Set.sUnion_eq_iUnion]
  exact isAdmissible_iUnion hP hK hf fun B ↦ hℬ B.1 B.2

end Admissible

/-! ### Countable coordinate factorization and existence of countable $f$-admissible subsets -/

section Factorization

/-- Basic clopen cylinder `{x : A → ℕ | ∀ b ∈ I, x b = x₀ b}` determined by a finite coordinate
set `I : Finset A`. -/
private def coordCylinder {A : Type*} (I : Finset A) (x₀ : A → ℕ) : Set (A → ℕ) :=
  (I : Set A).pi fun b ↦ {x₀ b}

private theorem isOpen_coordCylinder {A : Type*} (I : Finset A) (x₀ : A → ℕ) :
    IsOpen (coordCylinder I x₀) :=
  isOpen_set_pi I.finite_toSet fun _ _ ↦ isOpen_discrete _

private theorem self_mem_coordCylinder {A : Type*} (I : Finset A) (x₀ : A → ℕ) :
    x₀ ∈ coordCylinder I x₀ :=
  fun _ _ ↦ rfl

/-- On a compact subset `P : Set (Y × (A → ℕ))`, each fiber `{z : P | φ z = k}` of a continuous
`ℕ`-valued map `φ : P → ℕ` is determined by the `Y`-coordinate together with finitely many
`A`-coordinates. -/
private theorem exists_finset_fiber_determined {Y A : Type*} [TopologicalSpace Y]
    {P : Set (Y × (A → ℕ))} (hP : IsCompact P) {φ : P → ℕ} (hφ : Continuous φ) (k : ℕ) :
    ∃ F : Finset A, ∀ z₁ z₂ : P,
      z₁.1.1 = z₂.1.1 → (∀ b ∈ F, z₁.1.2 b = z₂.1.2 b) → φ z₁ = k → φ z₂ = k := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let G : Set P := φ ⁻¹' {k}
  have hG_open : IsOpen G := (isOpen_discrete {k}).preimage hφ
  have hG_compact : IsCompact G := ((isClosed_discrete {k}).preimage hφ).isCompact
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hG_open
  have hbasis : ∀ z : G, ∃ (O : Set Y) (I : Finset A),
      IsOpen O ∧ z.1.1.1 ∈ O ∧ Subtype.val ⁻¹' (O ×ˢ coordCylinder I z.1.1.2) ⊆ G := by
    intro z
    have hzU : z.1.1 ∈ U := (Set.ext_iff.mp hU_pre z.1).mpr z.2
    obtain ⟨O, V, hO_open, hzO, hV_open, hzV, hOV⟩ := mem_nhds_prod_iff'.mp (hU_open.mem_nhds hzU)
    obtain ⟨I, u, hIu, hpiV⟩ := isOpen_pi_iff.mp hV_open z.1.1.2 hzV
    refine ⟨O, I, hO_open, hzO, fun p hp ↦ (Set.ext_iff.mp hU_pre p).mp ?_⟩
    apply hOV
    refine ⟨hp.1, hpiV fun b hb ↦ ?_⟩
    have hb_eq : p.1.2 b = z.1.1.2 b := hp.2 b hb
    rw [hb_eq]
    exact (hIu b hb).2
  choose O I hO_open hzO hOI_sub using hbasis
  have hcover_open : ∀ z : G,
      IsOpen (Subtype.val ⁻¹' (O z ×ˢ coordCylinder (I z) z.1.1.2) : Set P) :=
    fun z ↦ ((hO_open z).prod (isOpen_coordCylinder (I z) z.1.1.2)).preimage continuous_subtype_val
  have hcover : G ⊆ ⋃ z : G, Subtype.val ⁻¹' (O z ×ˢ coordCylinder (I z) z.1.1.2) := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hzO ⟨p, hp⟩, self_mem_coordCylinder (I ⟨p, hp⟩) p.1.2⟩
  obtain ⟨t, ht⟩ := hG_compact.elim_finite_subcover _ hcover_open hcover
  classical
  refine ⟨t.biUnion I, fun z₁ z₂ hy hx hz₁ ↦ ?_⟩
  have hz₁G : z₁ ∈ G := hz₁
  have hz₁_union := ht hz₁G
  simp only [Set.mem_iUnion, exists_prop] at hz₁_union
  obtain ⟨z, hzt, hz₁O, hz₁I⟩ := hz₁_union
  apply hOI_sub z
  refine ⟨hy ▸ hz₁O, fun b hb ↦ ?_⟩
  have hbF : b ∈ t.biUnion I := Finset.mem_biUnion.mpr ⟨z, hzt, hb⟩
  exact (hx b hbF).symm.trans (hz₁I b hb)

/-- Every continuous map `h : P → (A → ℕ)` on a compact subset `P : Set (Y × (A → ℕ))` over a
Hausdorff space `Y`, followed by projection to a countable coordinate set `C : Set A`, factors
continuously through `projSet D P` for some countable `D : Set A` containing `C`. -/
theorem exists_countable_factorization {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    {P : Set (Y × (A → ℕ))} (hP : IsCompact P) (h : P → (A → ℕ)) (hh : Continuous h)
    {C : Set A} (hC : C.Countable) :
    ∃ (D : Set A) (g : projSet D P → (C → ℕ)),
      C ⊆ D ∧ D.Countable ∧ Continuous g ∧
      ∀ z : P, g ⟨prodProj Y D z.1, Set.mem_image_of_mem _ z.2⟩ = coordProj C (h z) := by
  have : Countable C := hC.to_subtype
  have hfib : ∀ p : C × ℕ, ∃ F : Finset A, ∀ z₁ z₂ : P,
      z₁.1.1 = z₂.1.1 → (∀ b ∈ F, z₁.1.2 b = z₂.1.2 b) →
        h z₁ p.1.1 = p.2 → h z₂ p.1.1 = p.2 :=
    fun p ↦ exists_finset_fiber_determined hP ((continuous_apply p.1.1).comp hh) p.2
  choose F hF using hfib
  let D : Set A := C ∪ ⋃ p : C × ℕ, (F p : Set A)
  have hCD : C ⊆ D := Set.subset_union_left
  have hD_count : D.Countable :=
    hC.union (Set.countable_iUnion fun p ↦ (F p).countable_toSet)
  have hconst : ∀ z₁ z₂ : P, prodProj Y D z₁.1 = prodProj Y D z₂.1 →
      coordProj C (h z₁) = coordProj C (h z₂) := by
    intro z₁ z₂ hEq
    funext c
    symm
    apply hF (c, h z₁ c.1) z₁ z₂ (congr_arg (fun p ↦ p.1) hEq) _ rfl
    intro b hb
    have hbD : b ∈ D := Or.inr (Set.mem_iUnion.mpr ⟨(c, h z₁ c.1), hb⟩)
    exact congr_fun (congr_arg Prod.snd hEq) ⟨b, hbD⟩
  obtain ⟨g, hg_cont, hg_eq⟩ :=
    exists_continuous_factor_projSet hP D (continuous_coordProj.comp hh) hconst
  exact ⟨D, g, hCD, hD_count, hg_cont, hg_eq⟩

/-- Simultaneous countable coordinate factorization for a `Y`-preserving homeomorphism
`f : P ≃ₜ K` and its inverse `f.symm : K ≃ₜ P` over any countable set `C : Set A`. -/
theorem exists_countable_factorization_pair {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (hf : ∀ z : P, (f z).1.1 = z.1.1) {C : Set A} (hC : C.Countable) :
    ∃ (D₁ D₂ : Set A) (g₁ : projSet D₁ P → (C → ℕ)) (g₂ : projSet D₂ K → (C → ℕ)),
      C ⊆ D₁ ∧ D₁.Countable ∧ Continuous g₁ ∧
      (∀ z : P,
        (z.1.1, g₁ ⟨prodProj Y D₁ z.1, Set.mem_image_of_mem _ z.2⟩) = prodProj Y C (f z).1) ∧
      C ⊆ D₂ ∧ D₂.Countable ∧ Continuous g₂ ∧
      (∀ w : K,
        (w.1.1, g₂ ⟨prodProj Y D₂ w.1, Set.mem_image_of_mem _ w.2⟩) =
          prodProj Y C (f.symm w).1) := by
  have hh₁ : Continuous fun z : P ↦ (f z).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp f.continuous)
  have hh₂ : Continuous fun w : K ↦ (f.symm w).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp f.symm.continuous)
  obtain ⟨D₁, g₁, hCD₁, hD₁, hg₁_cont, hg₁_eq⟩ :=
    exists_countable_factorization hP (fun z ↦ (f z).1.2) hh₁ hC
  obtain ⟨D₂, g₂, hCD₂, hD₂, hg₂_cont, hg₂_eq⟩ :=
    exists_countable_factorization hK (fun w ↦ (f.symm w).1.2) hh₂ hC
  refine ⟨D₁, D₂, g₁, g₂, hCD₁, hD₁, hg₁_cont, ?_, hCD₂, hD₂, hg₂_cont, ?_⟩
  · intro z
    exact Prod.ext (hf z).symm (hg₁_eq z)
  · intro w
    have hw : (f.symm w).1.1 = w.1.1 := by
      have h := hf (f.symm w)
      rw [Homeomorph.apply_symm_apply] at h
      exact h.symm
    exact Prod.ext hw.symm (hg₂_eq w)

/-- Combined single-step extension producing a single countable superset `D ⊇ C` over which both
`f` and `f.symm` factor their `C`-coordinates continuously. -/
private theorem exists_common_countable_step {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) {C : Set A} (hC : C.Countable) :
    ∃ (D : Set A) (φ : projSet D P → (C → ℕ)) (ψ : projSet D K → (C → ℕ)),
      C ⊆ D ∧ D.Countable ∧ Continuous φ ∧ Continuous ψ ∧
      (∀ z : P, φ ⟨prodProj Y D z.1, Set.mem_image_of_mem _ z.2⟩ = coordProj C (f z).1.2) ∧
      (∀ w : K, ψ ⟨prodProj Y D w.1, Set.mem_image_of_mem _ w.2⟩ = coordProj C (f.symm w).1.2) := by
  have hh₁ : Continuous fun z : P ↦ (f z).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp f.continuous)
  have hh₂ : Continuous fun w : K ↦ (f.symm w).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp f.symm.continuous)
  obtain ⟨D₁, g₁, hCD₁, hD₁, hg₁_cont, hg₁_eq⟩ :=
    exists_countable_factorization hP (fun z ↦ (f z).1.2) hh₁ hC
  obtain ⟨D₂, g₂, _, hD₂, hg₂_cont, hg₂_eq⟩ :=
    exists_countable_factorization hK (fun w ↦ (f.symm w).1.2) hh₂ hC
  let D : Set A := D₁ ∪ D₂
  let r₁ : projSet D P → projSet D₁ P := fun u ↦
    ⟨prodTrans Y Set.subset_union_left u.1, prodTrans_mem_projSet Set.subset_union_left u.2⟩
  let r₂ : projSet D K → projSet D₂ K := fun v ↦
    ⟨prodTrans Y Set.subset_union_right v.1, prodTrans_mem_projSet Set.subset_union_right v.2⟩
  have hr₁ : Continuous r₁ :=
    ((continuous_prodTrans Set.subset_union_left).comp continuous_subtype_val).subtype_mk _
  have hr₂ : Continuous r₂ :=
    ((continuous_prodTrans Set.subset_union_right).comp continuous_subtype_val).subtype_mk _
  refine ⟨D, g₁ ∘ r₁, g₂ ∘ r₂, hCD₁.trans Set.subset_union_left, hD₁.union hD₂,
    hg₁_cont.comp hr₁, hg₂_cont.comp hr₂, ?_, ?_⟩
  · intro z
    exact hg₁_eq z
  · intro w
    exact hg₂_eq w

/-- Every coordinate `a : A` belongs to a countable $f$-admissible subset `B : Set A` whenever `Y`
is Hausdorff, `P, K : Set (Y × (A → ℕ))` are compact, and `f : P ≃ₜ K` preserves the
`Y`-coordinate. This holds for arbitrary index types `A` (finite, countable, or uncountable) and
any Hausdorff space `Y`. -/
theorem exists_countable_isAdmissible_mem {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (hf : ∀ z : P, (f z).1.1 = z.1.1) (a : A) :
    ∃ B : Set A, a ∈ B ∧ B.Countable ∧ IsAdmissible f B := by
  have hstep := fun S : { S : Set A // S.Countable } ↦
    exists_common_countable_step hP hK f S.2
  choose nextSet φStep ψStep hsub hnextCount hφCont hψCont hφEq hψEq using hstep
  let step : { S : Set A // S.Countable } → { S : Set A // S.Countable } :=
    fun S ↦ ⟨nextSet S, hnextCount S⟩
  let seq : ℕ → { S : Set A // S.Countable } :=
    fun n ↦ step^[n] ⟨{a}, Set.countable_singleton a⟩
  let B : ℕ → Set A := fun n ↦ (seq n).1
  have hB_succ : ∀ n, B (n + 1) = nextSet (seq n) := fun n ↦ by
    simp only [B, seq, Function.iterate_succ_apply']
    rfl
  let BInf : Set A := ⋃ n, B n
  have ha_mem : a ∈ BInf := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton a⟩
  have hBInf_count : BInf.Countable := Set.countable_iUnion fun n ↦ (seq n).2
  let transP : ∀ n, projSet BInf P → projSet (nextSet (seq n)) P := fun n u ↦
    ⟨prodTrans Y (hB_succ n ▸ Set.subset_iUnion B (n + 1)) u.1,
      prodTrans_mem_projSet (hB_succ n ▸ Set.subset_iUnion B (n + 1)) u.2⟩
  let transK : ∀ n, projSet BInf K → projSet (nextSet (seq n)) K := fun n v ↦
    ⟨prodTrans Y (hB_succ n ▸ Set.subset_iUnion B (n + 1)) v.1,
      prodTrans_mem_projSet (hB_succ n ▸ Set.subset_iUnion B (n + 1)) v.2⟩
  have htransP_cont : ∀ n, Continuous (transP n) := fun n ↦
    ((continuous_prodTrans _).comp continuous_subtype_val).subtype_mk _
  have htransK_cont : ∀ n, Continuous (transK n) := fun n ↦
    ((continuous_prodTrans _).comp continuous_subtype_val).subtype_mk _
  let idxOf : BInf → ℕ := fun b ↦ (Set.mem_iUnion.mp b.2).choose
  have hidxOf : ∀ b : BInf, b.1 ∈ B (idxOf b) := fun b ↦ (Set.mem_iUnion.mp b.2).choose_spec
  let φInf : projSet BInf P → (BInf → ℕ) := fun u b ↦
    φStep (seq (idxOf b)) (transP (idxOf b) u) ⟨b.1, hidxOf b⟩
  let ψInf : projSet BInf K → (BInf → ℕ) := fun v b ↦
    ψStep (seq (idxOf b)) (transK (idxOf b) v) ⟨b.1, hidxOf b⟩
  have hφInf_cont : Continuous φInf :=
    continuous_pi fun b ↦
      (continuous_apply (⟨b.1, hidxOf b⟩ : B (idxOf b))).comp
        ((hφCont (seq (idxOf b))).comp (htransP_cont (idxOf b)))
  have hψInf_cont : Continuous ψInf :=
    continuous_pi fun b ↦
      (continuous_apply (⟨b.1, hidxOf b⟩ : B (idxOf b))).comp
        ((hψCont (seq (idxOf b))).comp (htransK_cont (idxOf b)))
  have hφInf_eq : ∀ z : P,
      φInf ⟨prodProj Y BInf z.1, Set.mem_image_of_mem _ z.2⟩ = coordProj BInf (f z).1.2 := by
    intro z
    funext b
    have htr : transP (idxOf b) ⟨prodProj Y BInf z.1, Set.mem_image_of_mem _ z.2⟩ =
        ⟨prodProj Y (nextSet (seq (idxOf b))) z.1, Set.mem_image_of_mem _ z.2⟩ :=
      Subtype.ext (prodTrans_prodProj _ z.1)
    change φStep (seq (idxOf b))
        (transP (idxOf b) ⟨prodProj Y BInf z.1, Set.mem_image_of_mem _ z.2⟩) ⟨b.1, hidxOf b⟩ =
      (f z).1.2 b.1
    rw [htr, hφEq (seq (idxOf b)) z]
    rfl
  have hψInf_eq : ∀ w : K,
      ψInf ⟨prodProj Y BInf w.1, Set.mem_image_of_mem _ w.2⟩ = coordProj BInf (f.symm w).1.2 := by
    intro w
    funext b
    have htr : transK (idxOf b) ⟨prodProj Y BInf w.1, Set.mem_image_of_mem _ w.2⟩ =
        ⟨prodProj Y (nextSet (seq (idxOf b))) w.1, Set.mem_image_of_mem _ w.2⟩ :=
      Subtype.ext (prodTrans_prodProj _ w.1)
    change ψStep (seq (idxOf b))
        (transK (idxOf b) ⟨prodProj Y BInf w.1, Set.mem_image_of_mem _ w.2⟩) ⟨b.1, hidxOf b⟩ =
      (f.symm w).1.2 b.1
    rw [htr, hψEq (seq (idxOf b)) w]
    rfl
  have hf_symm : ∀ w : K, (f.symm w).1.1 = w.1.1 := fun w ↦ by
    have h := hf (f.symm w)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have htoFun_mem : ∀ u : projSet BInf P, (u.1.1, φInf u) ∈ projSet BInf K := by
    rintro ⟨_, ⟨z, hz, rfl⟩⟩
    refine ⟨(f ⟨z, hz⟩).1, (f ⟨z, hz⟩).2, Prod.ext (hf ⟨z, hz⟩) ?_⟩
    exact (hφInf_eq ⟨z, hz⟩).symm
  have hinvFun_mem : ∀ v : projSet BInf K, (v.1.1, ψInf v) ∈ projSet BInf P := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩
    refine ⟨(f.symm ⟨w, hw⟩).1, (f.symm ⟨w, hw⟩).2, Prod.ext (hf_symm ⟨w, hw⟩) ?_⟩
    exact (hψInf_eq ⟨w, hw⟩).symm
  let fBInf : projSet BInf P ≃ₜ projSet BInf K :=
    { toFun := fun u ↦ ⟨(u.1.1, φInf u), htoFun_mem u⟩
      invFun := fun v ↦ ⟨(v.1.1, ψInf v), hinvFun_mem v⟩
      left_inv := by
        rintro ⟨_, ⟨z, hz, rfl⟩⟩
        apply Subtype.ext
        have h1 : (⟨(z.1, φInf ⟨prodProj Y BInf z, Set.mem_image_of_mem _ hz⟩),
            htoFun_mem ⟨prodProj Y BInf z, Set.mem_image_of_mem _ hz⟩⟩ : projSet BInf K) =
            ⟨prodProj Y BInf (f ⟨z, hz⟩).1, Set.mem_image_of_mem _ (f ⟨z, hz⟩).2⟩ :=
          Subtype.ext (Prod.ext (hf ⟨z, hz⟩).symm (hφInf_eq ⟨z, hz⟩))
        change ((⟨(z.1, φInf ⟨prodProj Y BInf z, Set.mem_image_of_mem _ hz⟩), _⟩ :
            projSet BInf K).1.1,
          ψInf ⟨(z.1, φInf ⟨prodProj Y BInf z, Set.mem_image_of_mem _ hz⟩), _⟩) =
          prodProj Y BInf z
        rw [h1, hψInf_eq (f ⟨z, hz⟩)]
        simp only [Homeomorph.symm_apply_apply, fst_prodProj, hf ⟨z, hz⟩]
        rfl
      right_inv := by
        rintro ⟨_, ⟨w, hw, rfl⟩⟩
        apply Subtype.ext
        have h1 : (⟨(w.1, ψInf ⟨prodProj Y BInf w, Set.mem_image_of_mem _ hw⟩),
            hinvFun_mem ⟨prodProj Y BInf w, Set.mem_image_of_mem _ hw⟩⟩ : projSet BInf P) =
            ⟨prodProj Y BInf (f.symm ⟨w, hw⟩).1, Set.mem_image_of_mem _ (f.symm ⟨w, hw⟩).2⟩ :=
          Subtype.ext (Prod.ext (hf_symm ⟨w, hw⟩).symm (hψInf_eq ⟨w, hw⟩))
        change ((⟨(w.1, ψInf ⟨prodProj Y BInf w, Set.mem_image_of_mem _ hw⟩), _⟩ :
            projSet BInf P).1.1,
          φInf ⟨(w.1, ψInf ⟨prodProj Y BInf w, Set.mem_image_of_mem _ hw⟩), _⟩) =
          prodProj Y BInf w
        rw [h1, hφInf_eq (f.symm ⟨w, hw⟩)]
        simp only [Homeomorph.apply_symm_apply, fst_prodProj, hf_symm ⟨w, hw⟩]
        rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk hφInf_cont).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk hψInf_cont).subtype_mk _ }
  refine ⟨BInf, ha_mem, hBInf_count, fBInf, ?_, fun _ ↦ rfl⟩
  intro z
  exact Prod.ext (hf z).symm (hφInf_eq z)

end Factorization

end Papers.arxiv_2205_07105
