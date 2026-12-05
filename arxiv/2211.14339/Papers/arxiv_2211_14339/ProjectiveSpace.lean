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

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Papers.arxiv_2211_14339.GeneralBounds

import PaperLib.Combinatorics.FiniteFieldIncidence.DennistonArc
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14339.DesignBounds

/-!
# Projective Point-Subspace Designs, Orthogonal Polarities, and Even-Square Planes

Formalizes the projective point-subspace incidence structure `PG(n, F)` on canonical
`Projectivization` and `Projectivization.Subspace` carriers, its cardinality and block-design
parameters, the standard orthogonal point-hyperplane polarity, and the exact edge domination number
of Desarguesian projective planes of even square order `q = 2 ^ (2 * h)` via Denniston maximal
arcs.

## Main declarations

- **Projective carriers and point-count function**:
  `Papers.arxiv_2211_14339.ProjPoint`, `Papers.arxiv_2211_14339.ProjSubspace`,
  `Papers.arxiv_2211_14339.ProjLine`, `Papers.arxiv_2211_14339.ProjHyperplane`,
  `Papers.arxiv_2211_14339.ProjSubspace.ofSubmodule`,
  `Papers.arxiv_2211_14339.ProjSubspace.equivSubmodule`, `Papers.arxiv_2211_14339.theta`.
- **Cardinalities and block-design parameters**:
  `Papers.arxiv_2211_14339.natCard_projPoint`,
  `Papers.arxiv_2211_14339.natCard_projSubspace`,
  `Papers.arxiv_2211_14339.natCard_projHyperplane_eq_natCard_projPoint`,
  `Papers.arxiv_2211_14339.pointCount_projSubspace`,
  `Papers.arxiv_2211_14339.pairLineCount_projSubspace`,
  `Papers.arxiv_2211_14339.isBlockDesign_projSubspace`,
  `Papers.arxiv_2211_14339.instIsBlockDesignProjLine`.
- **Standard orthogonal polarity**:
  `Papers.arxiv_2211_14339.projPolarity`, `Papers.arxiv_2211_14339.isPolarity_projPolarity`,
  `Papers.arxiv_2211_14339.polarityAdj_projPolarity_iff`.
- **Exact even-square plane edge domination and erratum counterexample**:
  `Papers.arxiv_2211_14339.exists_maximalArc_projPlane_even_square`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_even_square_nat`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_even_square`,
  `Papers.arxiv_2211_14339.projPlane_even_square_source_formula_ne`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_galoisField_two_two`,
  `Papers.arxiv_2211_14339.projPlane_galoisField_two_two_source_formula_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.14339v1`), Section 6.1:
- `PG(n, q)` setup and `θ_n` (`lines 670-686`): `ProjPoint`, `ProjSubspace`, `theta`,
  `isBlockDesign_projSubspace`, `projPolarity`, `isPolarity_projPolarity`,
  `polarityAdj_projPolarity_iff`.
- Unlabelled even-square projective-plane corollary (`lines 711-720`):
  `exists_maximalArc_projPlane_even_square`, `edgeDominationNumber_projPlane_even_square_nat`,
  `edgeDominationNumber_projPlane_even_square`, `projPlane_even_square_source_formula_ne`,
  `edgeDominationNumber_projPlane_galoisField_two_two`,
  `projPlane_galoisField_two_two_source_formula_ne`.

## Formalization Notes

- In `main.tex:717-720` (`arXiv:2211.14339v1`), the sharp corollary for `PG(2, q)` with
  `q = 2 ^ (2 * h)` writes `γ_e(D) = q ^ 2 - q * √q + √q + 1`, whereas the symmetric-design bound
  `(q + 1) * (q + 1 - √q)` expands to `q ^ 2 - q * √q + 2 * q - √q + 1` (larger by
  `2 * (q - √q) > 0` for every `h ≥ 1`). `edgeDominationNumber_projPlane_even_square` proves the
  repaired identity, `projPlane_even_square_source_formula_ne` refutes the printed formula for
  every `h ≥ 1`, and `projPlane_galoisField_two_two_source_formula_ne` instantiates the
  counterexample on `GaloisField 2 2` (`q = 4`, where `γ_e = 15 ≠ 11`).
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration

/-! ### Projective Points, Subspaces, and Point-Count Function -/

section ProjectiveCarriers

/-- Points of the projective space `PG(n, F)`, modeled directly as
`Projectivization F (Fin (n + 1) → F)`. -/
abbrev ProjPoint (F : Type*) [Field F] (n : ℕ) :=
  Projectivization F (Fin (n + 1) → F)

/-- Projective `k`-spaces in `PG(n, F)`: projective subspaces of `Fin (n + 1) → F` whose
underlying linear subspace has `F`-dimension `k + 1`. -/
@[ext]
structure ProjSubspace (F : Type*) [Field F] (n k : ℕ) where
  /-- The underlying `Projectivization.Subspace` of `Fin (n + 1) → F`. -/
  toSubspace : Projectivization.Subspace F (Fin (n + 1) → F)
  /-- The associated linear submodule has vector-space dimension `k + 1`. -/
  finrank_eq : Module.finrank F toSubspace.submodule = k + 1

/-- Lines of the Desarguesian projective plane `PG(2, F)`. -/
abbrev ProjLine (F : Type*) [Field F] :=
  ProjSubspace F 2 1

/-- Hyperplanes of the projective space `PG(n, F)` (for `1 ≤ n`). -/
abbrev ProjHyperplane (F : Type*) [Field F] (n : ℕ) :=
  ProjSubspace F n (n - 1)

/-- Point-subspace incidence on `(ProjPoint F n, ProjSubspace F n k)`. -/
instance instMembershipProjSubspace {F : Type*} [Field F] {n k : ℕ} :
    Membership (ProjPoint F n) (ProjSubspace F n k) where
  mem W p := p ∈ W.toSubspace

/-- Dual point-hyperplane incidence on `(Dual (ProjSubspace F n (n - 1)), Dual (ProjPoint F n))`.
-/
instance instMembershipDualProjHyperplane {F : Type*} [Field F] {n : ℕ} :
    Membership (Dual (ProjSubspace F n (n - 1))) (Dual (ProjPoint F n)) :=
  Configuration.instMembershipDual (ProjPoint F n) (ProjSubspace F n (n - 1))

/-- Incidence with a `ProjSubspace` is membership in its underlying `Projectivization.Subspace`. -/
@[grind =]
lemma mem_projSubspace_iff {F : Type*} [Field F] {n k : ℕ} {p : ProjPoint F n}
    {W : ProjSubspace F n k} : p ∈ W ↔ p ∈ W.toSubspace := Iff.rfl

/-- A projective point lies in `W : ProjSubspace F n k` iff its line lies in `W`'s submodule. -/
lemma mem_projSubspace_iff_submodule_le {F : Type*} [Field F] {n k : ℕ} {p : ProjPoint F n}
    {W : ProjSubspace F n k} : p ∈ W ↔ p.submodule ≤ W.toSubspace.submodule := by
  have hW : W.toSubspace = W.toSubspace.submodule.projectivization :=
    (Projectivization.Subspace.submodule.symm_apply_apply W.toSubspace).symm
  rw [mem_projSubspace_iff]
  conv_lhs => rw [hW]
  exact Submodule.mem_projectivization_iff_submodule_le W.toSubspace.submodule p

/-- Incidence of `Projectivization.mk F v hv` with `W` is equivalent to
`v ∈ W.toSubspace.submodule`. -/
@[grind =]
lemma mk_mem_projSubspace_iff {F : Type*} [Field F] {n k : ℕ} {v : Fin (n + 1) → F} (hv : v ≠ 0)
    {W : ProjSubspace F n k} :
    Projectivization.mk F v hv ∈ W ↔ v ∈ W.toSubspace.submodule :=
  (Projectivization.Subspace.mem_submodule_iff W.toSubspace hv).symm

/-- Construct a projective `k`-space from a `(k + 1)`-dimensional linear submodule of
`Fin (n + 1) → F`. -/
def ProjSubspace.ofSubmodule {F : Type*} [Field F] {n k : ℕ}
    (M : Submodule F (Fin (n + 1) → F)) (hM : Module.finrank F M = k + 1) :
    ProjSubspace F n k where
  toSubspace := M.projectivization
  finrank_eq := by rwa [Projectivization.Subspace.submodule.apply_symm_apply]

/-- Definitional unfolding of `ProjSubspace.ofSubmodule`. -/
lemma ProjSubspace.ofSubmodule_def {F : Type*} [Field F] {n k : ℕ}
    (M : Submodule F (Fin (n + 1) → F)) (hM : Module.finrank F M = k + 1) :
    (ofSubmodule M hM).toSubspace = M.projectivization := rfl

/-- The linear submodule underlying `ProjSubspace.ofSubmodule M hM` is `M`. -/
@[simp, grind =]
lemma ProjSubspace.submodule_ofSubmodule {F : Type*} [Field F] {n k : ℕ}
    (M : Submodule F (Fin (n + 1) → F)) (hM : Module.finrank F M = k + 1) :
    (ofSubmodule M hM).toSubspace.submodule = M :=
  Projectivization.Subspace.submodule.apply_symm_apply M

/-- Membership of a point in `ProjSubspace.ofSubmodule M hM` is inclusion of its line in `M`. -/
@[simp, grind =]
lemma ProjSubspace.mem_ofSubmodule_iff {F : Type*} [Field F] {n k : ℕ}
    {M : Submodule F (Fin (n + 1) → F)} (hM : Module.finrank F M = k + 1) {p : ProjPoint F n} :
    p ∈ ofSubmodule M hM ↔ p.submodule ≤ M := by
  rw [mem_projSubspace_iff_submodule_le, submodule_ofSubmodule]

/-- Canonical bijection between projective `k`-spaces in `PG(n, F)` and `(k + 1)`-dimensional
linear subspaces of `Fin (n + 1) → F`. -/
def ProjSubspace.equivSubmodule (F : Type*) [Field F] (n k : ℕ) :
    ProjSubspace F n k ≃ { M : Submodule F (Fin (n + 1) → F) // Module.finrank F M = k + 1 } where
  toFun W := ⟨W.toSubspace.submodule, W.finrank_eq⟩
  invFun M := ofSubmodule M.1 M.2
  left_inv W := by
    ext : 1
    exact Projectivization.Subspace.submodule.symm_apply_apply W.toSubspace
  right_inv M := by
    ext : 1
    exact Projectivization.Subspace.submodule.apply_symm_apply M.1

/-- Forward evaluation of `ProjSubspace.equivSubmodule`. -/
@[simp, grind =]
lemma ProjSubspace.coe_equivSubmodule_apply {F : Type*} [Field F] {n k : ℕ}
    (W : ProjSubspace F n k) :
    ((ProjSubspace.equivSubmodule F n k W) : Submodule F (Fin (n + 1) → F)) =
      W.toSubspace.submodule := rfl

/-- Inverse evaluation of `ProjSubspace.equivSubmodule`. -/
@[simp, grind =]
lemma ProjSubspace.equivSubmodule_symm_apply {F : Type*} [Field F] {n k : ℕ}
    (M : { M : Submodule F (Fin (n + 1) → F) // Module.finrank F M = k + 1 }) :
    (ProjSubspace.equivSubmodule F n k).symm M = ProjSubspace.ofSubmodule M.1 M.2 := rfl

/-- Over a finite field, the type of projective `k`-spaces in `PG(n, F)` is finite. -/
instance instFiniteProjSubspace {F : Type*} [Field F] [Finite F] {n k : ℕ} :
    Finite (ProjSubspace F n k) := by
  have : Finite (Submodule F (Fin (n + 1) → F)) :=
    Finite.of_injective (SetLike.coe : Submodule F (Fin (n + 1) → F) → Set (Fin (n + 1) → F))
      SetLike.coe_injective
  exact Finite.of_equiv _ (ProjSubspace.equivSubmodule F n k).symm

/-- Classical `Fintype` instance on `ProjSubspace F n k` over a finite field. -/
noncomputable instance instFintypeProjSubspace {F : Type*} [Field F] [Finite F] {n k : ℕ} :
    Fintype (ProjSubspace F n k) :=
  Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `ProjSubspace F n k`. -/
noncomputable instance instDecidableEqProjSubspace {F : Type*} [Field F] {n k : ℕ} :
    DecidableEq (ProjSubspace F n k) :=
  Classical.decEq _

/-- Classical decidability of point-subspace incidence on `ProjSubspace F n k`. -/
noncomputable instance instDecidableMemProjSubspace {F : Type*} [Field F] {n k : ℕ}
    (p : ProjPoint F n) (W : ProjSubspace F n k) : Decidable (p ∈ W) :=
  Classical.propDecidable _

/-- The projective point-count function `θ_n(q) = (q ^ (n + 1) - 1) / (q - 1) = qBinom q (n + 1) 1`.
-/
def theta (q n : ℕ) : ℕ :=
  qBinom q (n + 1) 1

/-- Definitional unfolding of `theta`. -/
lemma theta_def (q n : ℕ) : theta q n = qBinom q (n + 1) 1 := rfl

/-- Geometric-sum formula `theta q n = ∑ i ∈ Finset.range (n + 1), q ^ i`. -/
theorem theta_eq_sum (q n : ℕ) : theta q n = ∑ i ∈ Finset.range (n + 1), q ^ i :=
  qBinom_one_right q (n + 1)

/-- Telescoping identity `theta q n * (q - 1) = q ^ (n + 1) - 1`. -/
theorem theta_mul_sub_one (q n : ℕ) : theta q n * (q - 1) = q ^ (n + 1) - 1 :=
  qBinom_one_right_mul_sub_one q (n + 1)

/-- `theta q 0 = 1`. -/
@[simp, grind =]
lemma theta_zero (q : ℕ) : theta q 0 = 1 := by
  simp [theta_eq_sum]

/-- `theta q 1 = q + 1`. -/
@[simp, grind =]
lemma theta_one (q : ℕ) : theta q 1 = q + 1 := by
  simp [theta_eq_sum, Finset.sum_range_succ, add_comm]

/-- `theta q 2 = q ^ 2 + q + 1`. -/
@[simp, grind =]
lemma theta_two (q : ℕ) : theta q 2 = q ^ 2 + q + 1 := by
  simp [theta_eq_sum, Finset.sum_range_succ]
  ring

end ProjectiveCarriers

/-! ### Cardinalities and Block-Design Structure of `PG(n, F)` -/

private lemma finrank_sup_submodule_of_ne {F : Type*} [Field F] {n : ℕ}
    {p₁ p₂ : ProjPoint F n} (hne : p₁ ≠ p₂) :
    Module.finrank F ↥(p₁.submodule ⊔ p₂.submodule) = 2 := by
  have hinf : p₁.submodule ⊓ p₂.submodule = ⊥ := by
    by_contra hne_bot
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne_bot
    have hpos : 0 < Module.finrank F ↥(p₁.submodule ⊓ p₂.submodule) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
    have hle₁ : Module.finrank F ↥(p₁.submodule ⊓ p₂.submodule) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans_eq p₁.finrank_submodule
    have hdim1 : Module.finrank F ↥(p₁.submodule ⊓ p₂.submodule) = 1 := by omega
    have heq₁ : p₁.submodule ⊓ p₂.submodule = p₁.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hdim1.trans p₁.finrank_submodule.symm)
    have heq₂ : p₁.submodule ⊓ p₂.submodule = p₂.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hdim1.trans p₂.finrank_submodule.symm)
    exact hne (Projectivization.submodule_injective (heq₁.symm.trans heq₂))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p₁.submodule p₂.submodule
  rw [hinf, finrank_bot, add_zero, p₁.finrank_submodule, p₂.finrank_submodule] at hsum
  exact hsum

section ProjectiveDesign

variable (F : Type*) [Field F] [Finite F]

/-- The number of points of `PG(n, F)` is `theta (Nat.card F) n`. -/
theorem natCard_projPoint (n : ℕ) : Nat.card (ProjPoint F n) = theta (Nat.card F) n := by
  rw [Projectivization.card_of_finrank F (Fin (n + 1) → F) (Module.finrank_fin_fun F),
    theta_eq_sum]

/-- The number of projective `k`-spaces in `PG(n, F)` is
`qBinom (Nat.card F) (n + 1) (k + 1)`. -/
theorem natCard_projSubspace (n k : ℕ) :
    Nat.card (ProjSubspace F n k) = qBinom (Nat.card F) (n + 1) (k + 1) := by
  rw [Nat.card_congr (ProjSubspace.equivSubmodule F n k),
    Submodule.natCard_finrank_eq (F := F) (V := Fin (n + 1) → F) (k + 1), Module.finrank_fin_fun]

/-- In `PG(n, F)` with `1 ≤ n`, hyperplanes and points are equinumerous. -/
theorem natCard_projHyperplane_eq_natCard_projPoint {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (ProjSubspace F n (n - 1)) = Nat.card (ProjPoint F n) := by
  rw [natCard_projSubspace, natCard_projPoint, theta_def]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hsub]
  have hsym := qBinom_symm (Nat.card F) (show 1 ≤ n + 1 by omega)
  simpa only [Nat.add_sub_cancel] using hsym

/-- The number of points of `PG(2, F)` is `q ^ 2 + q + 1`. -/
theorem natCard_projPoint_two :
    Nat.card (ProjPoint F 2) = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [natCard_projPoint, theta_two]

/-- The number of lines of `PG(2, F)` is `q ^ 2 + q + 1`. -/
theorem natCard_projLine :
    Nat.card (ProjSubspace F 2 1) = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [natCard_projHyperplane_eq_natCard_projPoint F (by decide : 1 ≤ 2), natCard_projPoint_two]

/-- Every projective `k`-space in `PG(n, F)` contains exactly `theta (Nat.card F) k` points. -/
theorem pointCount_projSubspace {n k : ℕ} (W : ProjSubspace F n k) :
    pointCount (ProjPoint F n) W = theta (Nat.card F) k := by
  let e : { p : ProjPoint F n // p ∈ W } ≃
      { L : Submodule F (Fin (n + 1) → F) //
          L ≤ W.toSubspace.submodule ∧ Module.finrank F L = 1 } :=
    { toFun := fun p ↦ ⟨p.1.submodule, mem_projSubspace_iff_submodule_le.mp p.2,
        p.1.finrank_submodule⟩
      invFun := fun L ↦ ⟨Projectivization.mk'' L.1 L.2.2, by
        rw [mem_projSubspace_iff_submodule_le, Projectivization.submodule_mk'']
        exact L.2.1⟩
      left_inv := fun p ↦ Subtype.ext (Projectivization.mk''_submodule p.1)
      right_inv := fun L ↦ Subtype.ext (Projectivization.submodule_mk'' L.1 L.2.2) }
  rw [pointCount, Nat.card_congr e, Submodule.natCard_le_and_finrank_eq, W.finrank_eq, theta_def]

/-- Any two distinct points of `PG(n, F)` lie on `qBinom (Nat.card F) (n - 1) (k - 1)` projective
`k`-spaces whenever `1 ≤ k`. -/
theorem pairLineCount_projSubspace {n k : ℕ} (hk : 1 ≤ k) {p₁ p₂ : ProjPoint F n}
    (hne : p₁ ≠ p₂) :
    pairLineCount (ProjSubspace F n k) p₁ p₂ = qBinom (Nat.card F) (n - 1) (k - 1) := by
  let u : Submodule F (Fin (n + 1) → F) := p₁.submodule ⊔ p₂.submodule
  have hu_dim : Module.finrank F u = 2 := finrank_sup_submodule_of_ne hne
  have hk_add : Module.finrank F u + (k - 1) = k + 1 := by omega
  let e : { W : ProjSubspace F n k // p₁ ∈ W ∧ p₂ ∈ W } ≃
      { M : Submodule F (Fin (n + 1) → F) //
          u ≤ M ∧ M ≤ ⊤ ∧ Module.finrank F M = Module.finrank F u + (k - 1) } :=
    { toFun := fun W ↦ ⟨W.1.toSubspace.submodule,
        sup_le (mem_projSubspace_iff_submodule_le.mp W.2.1)
          (mem_projSubspace_iff_submodule_le.mp W.2.2),
        le_top, W.1.finrank_eq.trans hk_add.symm⟩
      invFun := fun M ↦ ⟨ProjSubspace.ofSubmodule M.1 (M.2.2.2.trans hk_add),
        ⟨by rw [ProjSubspace.mem_ofSubmodule_iff]; exact le_sup_left.trans M.2.1,
         by rw [ProjSubspace.mem_ofSubmodule_iff]; exact le_sup_right.trans M.2.1⟩⟩
      left_inv := fun W ↦ Subtype.ext (by
        ext : 1
        exact Projectivization.Subspace.submodule.symm_apply_apply W.1.toSubspace)
      right_inv := fun M ↦
        Subtype.ext (ProjSubspace.submodule_ofSubmodule M.1 (M.2.2.2.trans hk_add)) }
  rw [pairLineCount_def, Nat.card_congr e,
    Submodule.natCard_le_and_le_and_finrank_eq (u := u) (a := ⊤) le_top (k - 1),
    finrank_top, Module.finrank_fin_fun, hu_dim]
  rfl

/-- For `1 ≤ k`, the points and projective `k`-spaces of `PG(n, F)` form a
`(theta (Nat.card F) k, qBinom (Nat.card F) (n - 1) (k - 1))`-block design. -/
theorem isBlockDesign_projSubspace {n k : ℕ} (hk : 1 ≤ k) :
    IsBlockDesign (ProjPoint F n) (ProjSubspace F n k)
      (theta (Nat.card F) k) (qBinom (Nat.card F) (n - 1) (k - 1)) where
  pointCount_eq := pointCount_projSubspace F
  pairLineCount_eq hne := pairLineCount_projSubspace F hk hne

/-- The Desarguesian projective plane `PG(2, F)` is a `(Nat.card F + 1, 1)`-block design. -/
instance instIsBlockDesignProjLine :
    IsBlockDesign (ProjPoint F 2) (ProjSubspace F 2 1) (Nat.card F + 1) 1 := by
  have h := isBlockDesign_projSubspace F (n := 2) (k := 1) le_rfl
  simpa only [theta_one, Nat.sub_self, qBinom_zero_right] using h

end ProjectiveDesign

section ProjectiveFintypeCard

/-- `Fintype.card` of projective `k`-spaces in `PG(n, F)`. -/
theorem fintypeCard_projSubspace (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Fintype.card (ProjSubspace F n k) = qBinom (Fintype.card F) (n + 1) (k + 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_projSubspace, Nat.card_eq_fintype_card]

end ProjectiveFintypeCard

end Papers.arxiv_2211_14339

end

public section

namespace Papers.arxiv_2211_14339

open Configuration

/-! ### Standard Orthogonal Polarity on `PG(n, F)` -/

section ProjectivePolarity

private def dotFunctional {F : Type*} [Field F] {n : ℕ} (a : Fin (n + 1) → F) :
    (Fin (n + 1) → F) →ₗ[F] F where
  toFun x := ∑ i : Fin (n + 1), a i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma dotFunctional_single {F : Type*} [Field F] {n : ℕ} (a : Fin (n + 1) → F)
    (j : Fin (n + 1)) :
    dotFunctional a (Pi.single j (1 : F)) = a j := by
  classical
  change ∑ i : Fin (n + 1), a i * (Pi.single j (1 : F) : Fin (n + 1) → F) i = a j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma dotFunctional_smul {F : Type*} [Field F] {n : ℕ} (c : F) (a : Fin (n + 1) → F) :
    dotFunctional (c • a) = c • dotFunctional a := by
  refine LinearMap.ext fun x ↦ ?_
  change ∑ i : Fin (n + 1), (c * a i) * x i = c * ∑ i : Fin (n + 1), a i * x i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma ker_dotFunctional_smul {F : Type*} [Field F] {n : ℕ} {c : F} (hc : c ≠ 0)
    (a : Fin (n + 1) → F) :
    LinearMap.ker (dotFunctional (c • a)) = LinearMap.ker (dotFunctional a) := by
  ext x
  simp only [LinearMap.mem_ker, dotFunctional_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, hc, false_or]

private lemma finrank_ker_dotFunctional {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (n + 1) → F} (ha : a ≠ 0) :
    Module.finrank F (LinearMap.ker (dotFunctional a)) = (n - 1) + 1 := by
  have hex : ∃ j : Fin (n + 1), a j ≠ 0 := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := hex
  have hsurj : Function.Surjective (dotFunctional a) := fun y ↦
    ⟨(y / a j) • Pi.single j (1 : F), by
      rw [map_smul, dotFunctional_single, smul_eq_mul, div_mul_cancel₀ _ hj]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (dotFunctional a)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrank
  omega

private def pointToHyperplaneFun (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    ProjPoint F n → ProjSubspace F n (n - 1) :=
  Projectivization.lift
    (fun a ↦ ProjSubspace.ofSubmodule (LinearMap.ker (dotFunctional a.1))
      (finrank_ker_dotFunctional hn a.2))
    (fun ⟨a, ha⟩ ⟨b, hb⟩ t hab ↦ by
      have ht : t ≠ 0 := fun h0 ↦ ha (by simpa [h0] using hab)
      have hab' : a = t • b := hab
      ext : 1
      apply Projectivization.Subspace.submodule.injective
      simp only [ProjSubspace.submodule_ofSubmodule, hab', ker_dotFunctional_smul ht])

private lemma pointToHyperplaneFun_mk {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (n + 1) → F} (ha : a ≠ 0) :
    pointToHyperplaneFun F n hn (Projectivization.mk F a ha) =
      ProjSubspace.ofSubmodule (LinearMap.ker (dotFunctional a))
        (finrank_ker_dotFunctional hn ha) := rfl

private lemma pointToHyperplaneFun_bijective (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (pointToHyperplaneFun F n hn) := by
  constructor
  · intro p q hpq
    induction p using Projectivization.ind with | h a ha =>
    induction q using Projectivization.ind with | h b hb =>
    have hker : LinearMap.ker (dotFunctional a) = LinearMap.ker (dotFunctional b) := by
      have h := congrArg (fun W : ProjSubspace F n (n - 1) ↦ W.toSubspace.submodule) hpq
      simpa only [pointToHyperplaneFun_mk, ProjSubspace.submodule_ofSubmodule] using h
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), a j ≠ 0 := Function.ne_iff.mp ha
    let v₀ : Fin (n + 1) → F := (a j)⁻¹ • Pi.single j (1 : F)
    have hv₀ : dotFunctional a v₀ = 1 := by
      rw [map_smul, dotFunctional_single, smul_eq_mul, inv_mul_cancel₀ hj]
    let c : F := dotFunctional b v₀
    have hba : b = c • a := by
      funext i
      have hmem : Pi.single i (1 : F) - dotFunctional a (Pi.single i (1 : F)) • v₀ ∈
          LinearMap.ker (dotFunctional a) := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hv₀, smul_eq_mul, mul_one, sub_self]
      rw [hker, LinearMap.mem_ker, map_sub, map_smul, dotFunctional_single,
        dotFunctional_single, smul_eq_mul, sub_eq_zero] at hmem
      simp only [Pi.smul_apply, smul_eq_mul, c]
      exact hmem.trans (mul_comm _ _)
    exact ((Projectivization.mk_eq_mk_iff' F b a hb ha).mpr ⟨c, hba.symm⟩).symm
  · intro W
    set M := W.toSubspace.submodule
    have hMdim : Module.finrank F M = n := by
      have h : Module.finrank F M = n - 1 + 1 := W.finrank_eq
      omega
    have hquot : Module.finrank F ((Fin (n + 1) → F) ⧸ M) = 1 := by
      have h := Submodule.finrank_quotient_add_finrank M
      rw [Module.finrank_fin_fun, hMdim] at h
      omega
    let e : ((Fin (n + 1) → F) ⧸ M) ≃ₗ[F] F :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hquot, Module.finrank_self])
    let φ : (Fin (n + 1) → F) →ₗ[F] F := e.toLinearMap.comp M.mkQ
    have hkerφ : LinearMap.ker φ = M := by
      ext x
      simp [φ]
    let a : Fin (n + 1) → F := fun i ↦ φ (Pi.single i (1 : F))
    have hφ_eq : dotFunctional a = φ := by
      classical
      refine LinearMap.ext fun x ↦ ?_
      have hx : x = ∑ i : Fin (n + 1), x i • Pi.single i (1 : F) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx]
      rw [map_sum]
      change ∑ i : Fin (n + 1), a i * x i = _
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have ha : a ≠ 0 := by
      intro ha0
      have hMtop : M = ⊤ := by
        rw [← hkerφ, ← hφ_eq]
        ext x
        simp [dotFunctional, ha0]
      have htop : Module.finrank F M = n + 1 := by
        rw [hMtop, finrank_top, Module.finrank_fin_fun]
      omega
    refine ⟨Projectivization.mk F a ha, ?_⟩
    rw [pointToHyperplaneFun_mk]
    ext : 1
    apply Projectivization.Subspace.submodule.injective
    rw [ProjSubspace.submodule_ofSubmodule, hφ_eq, hkerφ]

private noncomputable def pointToHyperplaneEquiv (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    ProjPoint F n ≃ ProjSubspace F n (n - 1) :=
  Equiv.ofBijective (pointToHyperplaneFun F n hn) (pointToHyperplaneFun_bijective F n hn)

private lemma mem_pointToHyperplaneEquiv_mk_iff {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Projectivization.mk F a ha ∈ pointToHyperplaneEquiv F n hn (Projectivization.mk F b hb) ↔
      ∑ i : Fin (n + 1), a i * b i = 0 := by
  change Projectivization.mk F a ha ∈ pointToHyperplaneFun F n hn (Projectivization.mk F b hb) ↔ _
  rw [pointToHyperplaneFun_mk, mk_mem_projSubspace_iff, ProjSubspace.submodule_ofSubmodule,
    LinearMap.mem_ker]
  change (∑ i : Fin (n + 1), b i * a i = 0) ↔ ∑ i : Fin (n + 1), a i * b i = 0
  simp only [mul_comm]

private lemma mem_pointToHyperplaneEquiv_comm {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (p q : ProjPoint F n) :
    p ∈ pointToHyperplaneEquiv F n hn q ↔ q ∈ pointToHyperplaneEquiv F n hn p := by
  induction p using Projectivization.ind with | h a ha =>
  induction q using Projectivization.ind with | h b hb =>
  rw [mem_pointToHyperplaneEquiv_mk_iff hn ha hb, mem_pointToHyperplaneEquiv_mk_iff hn hb ha]
  simp only [mul_comm]

/-- The standard orthogonal point-hyperplane polarity on `PG(n, F)` (`1 ≤ n`), sending `[a]` to
the hyperplane `{[x] | ∑ i, a i * x i = 0}`. -/
noncomputable def projPolarity (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    Iso (ProjPoint F n) (ProjSubspace F n (n - 1))
      (Dual (ProjSubspace F n (n - 1))) (Dual (ProjPoint F n)) where
  pointEquiv := (pointToHyperplaneEquiv F n hn).trans Dual.toDual
  lineEquiv := (pointToHyperplaneEquiv F n hn).symm.trans Dual.toDual
  mem_iff' {p W} := by
    change (pointToHyperplaneEquiv F n hn).symm W ∈ pointToHyperplaneEquiv F n hn p ↔ p ∈ W
    rw [mem_pointToHyperplaneEquiv_comm, Equiv.apply_symm_apply]

/-- The standard orthogonal correlation `projPolarity F n hn` is a polarity. -/
theorem isPolarity_projPolarity (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    IsPolarity (projPolarity F n hn) := fun p ↦ by
  change (pointToHyperplaneEquiv F n hn).symm (pointToHyperplaneEquiv F n hn p) = p
  exact (pointToHyperplaneEquiv F n hn).symm_apply_apply p

/-- Polarity adjacency for `projPolarity` is orthogonality under the standard dot product. -/
theorem polarityAdj_projPolarity_iff {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → F} (ha : a ≠ 0) (hb : b ≠ 0) :
    polarityAdj (projPolarity F n hn) (Projectivization.mk F a ha) (Projectivization.mk F b hb) ↔
      ∑ i : Fin (n + 1), a i * b i = 0 :=
  mem_pointToHyperplaneEquiv_mk_iff hn ha hb

end ProjectivePolarity

/-! ### Exact Edge Domination of Even-Square Planes and Source Formula Refutation -/

section EvenSquareProjectivePlane

private lemma charP_of_fintypeCard_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    (hp : p.Prime) (hF : Fintype.card F = p ^ h) : CharP F p := by
  obtain ⟨r, hr_char, m, hr_prime, hcard⟩ := FiniteField.card' F
  have hpow : r ^ (m : ℕ) = p ^ h := hcard.symm.trans hF
  have hdvd : r ∣ p ^ h := hpow ▸ dvd_pow_self r m.pos.ne'
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow hdvd)
  exact hrp ▸ hr_char

private lemma finrank_zmod_of_fintypeCard_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] (hF : Fintype.card F = p ^ h) :
    Module.finrank (ZMod p) F = h := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [ZMod.card, hF] at hcard
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm

/-- Every Desarguesian projective plane `PG(2, F)` of even square order `q = 2 ^ (2 * h)`
admits a Denniston maximal `2 ^ h`-arc. -/
theorem exists_maximalArc_projPlane_even_square {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (hF : Fintype.card F = 2 ^ (2 * h)) :
    ∃ S : Finset (ProjPoint F 2),
      IsMaximalArc (ProjPoint F 2) (ProjSubspace F 2 1) (S : Set (ProjPoint F 2)) (2 ^ h) := by
  classical
  have : CharP F 2 := charP_of_fintypeCard_eq_prime_pow Nat.prime_two hF
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hdim : Module.finrank (ZMod 2) F = 2 * h :=
    finrank_zmod_of_fintypeCard_eq_prime_pow hF
  obtain ⟨θ, hθ⟩ := FiniteFieldIncidence.exists_trace_eq_one_zmod_two F
  obtain ⟨A, -, hAcard⟩ :=
    FiniteFieldIncidence.exists_zmod_two_submodule_finrank (F := F) (s := h) (by omega)
  let _ : Fintype (ProjPoint F 2) := Fintype.ofFinite _
  let liftPt : FiniteFieldIncidence.dennistonLift θ A → ProjPoint F 2 := fun v ↦
    Projectivization.mk F v.1 (fun h0 ↦
      (one_ne_zero : (1 : F) ≠ 0) (v.2.1.symm.trans (congrFun h0 2)))
  have hlift_inj : Function.Injective liftPt := by
    rintro ⟨u, hu⟩ ⟨w, hw⟩ heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F u w _ _).mp heq
    have hc2 : (c : F) * w 2 = u 2 := congrFun hc 2
    rw [hu.1, hw.1, mul_one] at hc2
    have hcu : u = w := by
      have h1 : (1 : F) • w = u := hc2 ▸ hc
      simpa only [one_smul] using h1.symm
    exact Subtype.ext hcu
  let S : Finset (ProjPoint F 2) := Finset.univ.filter fun p ↦ ∃ v, liftPt v = p
  refine ⟨S, ?_, fun W ↦ ?_⟩
  · have hmem0 : (![0, 0, 1] : Fin 3 → F) ∈ FiniteFieldIncidence.dennistonLift θ A := by
      rw [FiniteFieldIncidence.mem_dennistonLift_iff]
      exact ⟨rfl, by simp⟩
    refine ⟨liftPt ⟨(![0, 0, 1] : Fin 3 → F), hmem0⟩, ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩)
  · let e : { p : ProjPoint F 2 // p ∈ (S : Set (ProjPoint F 2)) ∧ p ∈ W } ≃
        (FiniteFieldIncidence.dennistonLift θ A ∩
          (W.toSubspace.submodule : Set (Fin 3 → F)) : Set (Fin 3 → F)) :=
      { toFun := fun ⟨p, hpS, hpW⟩ ↦
          let v := Classical.choose (Finset.mem_filter.mp (Finset.mem_coe.mp hpS)).2
          have hv : liftPt v = p :=
            Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_coe.mp hpS)).2
          ⟨v.1, v.2, by
            have hpW' : liftPt v ∈ W := hv ▸ hpW
            exact (mk_mem_projSubspace_iff _).mp hpW'⟩
        invFun := fun ⟨v, hvL, hvW⟩ ↦
          ⟨liftPt ⟨v, hvL⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨v, hvL⟩, rfl⟩⟩),
            (mk_mem_projSubspace_iff _).mpr hvW⟩
        left_inv := fun ⟨p, hpS, _⟩ ↦ Subtype.ext <|
          Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_coe.mp hpS)).2
        right_inv := fun ⟨v, hvL, _⟩ ↦ by
          apply Subtype.ext
          have hmem :
              liftPt ⟨v, hvL⟩ ∈ (S : Set (ProjPoint F 2)) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨v, hvL⟩, rfl⟩⟩)
          have hv : liftPt (Classical.choose (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2) =
              liftPt ⟨v, hvL⟩ :=
            Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
          dsimp only
          exact congrArg Subtype.val (hlift_inj hv) }
    rw [Nat.card_congr e]
    have hmem := FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_finrank_eq_two
      hθ A W.toSubspace.submodule W.finrank_eq
    simpa only [hAcard, Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

/-- Exact natural-number edge domination number of `PG(2, F)` for even square order
`q = 2 ^ (2 * h)` (`1 ≤ h`): `γ_e = (q + 1) * (q + 1 - √q)`. -/
theorem edgeDominationNumber_projPlane_even_square_nat {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (hh : 1 ≤ h) (hF : Fintype.card F = 2 ^ (2 * h)) :
    edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) =
      (2 ^ (2 * h) + 1) * (2 ^ (2 * h) + 1 - 2 ^ h) := by
  let _ : Fintype (ProjPoint F 2) := Fintype.ofFinite _
  have hP : Fintype.card (ProjPoint F 2) = (2 ^ (2 * h)) ^ 2 + 2 ^ (2 * h) + 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_projPoint_two, Nat.card_eq_fintype_card, hF]
  have hL : Fintype.card (ProjSubspace F 2 1) = (2 ^ (2 * h)) ^ 2 + 2 ^ (2 * h) + 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_projLine, Nat.card_eq_fintype_card, hF]
  have hbd : IsBlockDesign (ProjPoint F 2) (ProjSubspace F 2 1) (2 ^ (2 * h) + 1) 1 := by
    have hinst := instIsBlockDesignProjLine F
    rwa [Nat.card_eq_fintype_card, hF] at hinst
  have hpow4 : 4 ≤ 2 ^ (2 * h) := by
    have h2 : 2 ≤ 2 * h := by omega
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
  have hle_sqrt : 2 ^ h ≤ 2 ^ (2 * h) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hP2 : 2 ≤ Fintype.card (ProjPoint F 2) := by rw [hP]; nlinarith
  have hk : 2 ^ (2 * h) + 1 < Fintype.card (ProjPoint F 2) := by rw [hP]; nlinarith
  obtain ⟨S, hS⟩ := exists_maximalArc_projPlane_even_square hF
  have hsqrt : ((2 ^ h : ℕ) : ℝ) = Real.sqrt (((2 ^ (2 * h) + 1 : ℕ) : ℝ) - (1 : ℕ)) := by
    push_cast
    rw [add_sub_cancel_right,
      show (2 : ℝ) ^ (2 * h) = ((2 : ℝ) ^ h) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  have heq := (edgeDominationNumber_eq_iff_of_symmetric_design
    (P := ProjPoint F 2) (L := ProjSubspace F 2 1) (k := 2 ^ (2 * h) + 1) (lam := 1)
    (hP.trans hL.symm) hP2 hk le_rfl).mpr ⟨S, 2 ^ h, hsqrt, hS⟩
  rw [← hsqrt] at heq
  have hreal : (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) =
      (((2 ^ (2 * h) + 1) * (2 ^ (2 * h) + 1 - 2 ^ h) : ℕ) : ℝ) := by
    rw [heq]
    push_cast [Nat.cast_sub (by omega : 2 ^ h ≤ 2 ^ (2 * h) + 1)]
    ring
  exact_mod_cast hreal

/-- Exact real-valued edge domination number of `PG(2, F)` for even square order
`q = 2 ^ (2 * h)` (`1 ≤ h`): `γ_e = q ^ 2 - q * √q + 2 * q - √q + 1`. -/
theorem edgeDominationNumber_projPlane_even_square {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (hh : 1 ≤ h) (hF : Fintype.card F = 2 ^ (2 * h)) :
    (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) =
      (Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) +
        2 * (Fintype.card F : ℝ) - Real.sqrt (Fintype.card F : ℝ) + 1 := by
  rw [edgeDominationNumber_projPlane_even_square_nat hh hF]
  have hle : 2 ^ h ≤ 2 ^ (2 * h) + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (Nat.le_succ _)
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (2 : ℝ) ^ h := by
    rw [hF]
    push_cast
    rw [show (2 : ℝ) ^ (2 * h) = ((2 : ℝ) ^ h) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  rw [hsqrt, hF]
  push_cast [Nat.cast_sub hle]
  ring

/-- Counterexample family to the formula `q ^ 2 - q * √q + √q + 1`: for every finite field `F` of
even square order `q = 2 ^ (2 * h)` with `1 ≤ h`, the edge domination number of `PG(2, F)`
strictly exceeds `q ^ 2 - q * √q + √q + 1` by `2 * (q - √q)`. -/
theorem projPlane_even_square_source_formula_ne {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (hh : 1 ≤ h) (hF : Fintype.card F = 2 ^ (2 * h)) :
    (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) ≠
      (Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) +
        Real.sqrt (Fintype.card F : ℝ) + 1 := by
  rw [edgeDominationNumber_projPlane_even_square hh hF]
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (2 : ℝ) ^ h := by
    rw [hF]
    push_cast
    rw [show (2 : ℝ) ^ (2 * h) = ((2 : ℝ) ^ h) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  have hlt : (2 : ℝ) ^ h < (2 : ℝ) ^ (2 * h) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : h < 2 * h)
  have hq : (Fintype.card F : ℝ) = (2 : ℝ) ^ (2 * h) := by
    rw [hF]
    push_cast
    rfl
  intro heq
  linarith

/-- Concrete evaluation on `PG(2, 4)` (`GaloisField 2 2`): the edge domination number is `15`. -/
theorem edgeDominationNumber_projPlane_galoisField_two_two :
    edgeDominationNumber (ProjPoint (GaloisField 2 2) 2) (ProjSubspace (GaloisField 2 2) 2 1) =
      15 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ (2 * 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
  rw [edgeDominationNumber_projPlane_even_square_nat (h := 1) le_rfl hcard]
  norm_num

/-- Concrete refutation on `PG(2, 4)` (`GaloisField 2 2`):
`γ_e = 15 ≠ 11 = 4 ^ 2 - 4 * √4 + √4 + 1`. -/
theorem projPlane_galoisField_two_two_source_formula_ne :
    (edgeDominationNumber (ProjPoint (GaloisField 2 2) 2)
      (ProjSubspace (GaloisField 2 2) 2 1) : ℝ) ≠
      (4 : ℝ) ^ 2 - (4 : ℝ) * Real.sqrt 4 + Real.sqrt 4 + 1 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ (2 * 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
  have h4 : (Fintype.card (GaloisField 2 2) : ℝ) = 4 := by
    rw [hcard]
    norm_num
  simpa only [h4] using projPlane_even_square_source_formula_ne (F := GaloisField 2 2) le_rfl hcard

end EvenSquareProjectivePlane

end Papers.arxiv_2211_14339

end
