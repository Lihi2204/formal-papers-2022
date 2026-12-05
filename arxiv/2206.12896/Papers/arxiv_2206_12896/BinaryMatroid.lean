module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Leichter, Benjamin Moseley, Kirk
   Pruhs, "On the Impossibility of Decomposing Binary Matroids", arXiv:2206.12896 (v1),
   https://arxiv.org/abs/2206.12896. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2206_12896.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Full Binary Vector Matroid, Flat Coloring Numbers, and Flat Enumeration

This module formalizes Section 2 (Definition 2, Lemma 3, and Lemma 4) of Marilena Leichter,
Benjamin Moseley, and Kirk Pruhs, *On the Impossibility of Decomposing Binary Matroids*
(`arXiv:2206.12896v1`):

1. **Definition 2 (`binaryMatroid n`)**:
   - The binary matroid $M = (S, \mathcal{I})$ on ground set
     $S = (\mathbb{F}_2^n) \setminus \{0\}$ (`binaryGround n`), defined via the canonical vector
     matroid carrier `Matroid.vectorMatroid (ZMod 2) id (binaryGround n)`.
   - Canonical isomorphisms `binaryMatroidIsoProjGeom n` to
     `Matroid.projGeomMatroid (ZMod 2) (Fin n → ZMod 2)` and `binaryMatroidThreeIsoFanoMatroid` to
     `Matroid.fanoMatroid`, alongside ground cardinality `2 ^ n - 1`, rank `n`, finiteness,
     simplicity, looplessness, and `IsBinary`.
   - Order isomorphism `binaryMatroidFlatOrderIso n` between bundled flats `(binaryMatroid n).Flat`
     and linear subspaces `Submodule (ZMod 2) (Fin n → ZMod 2)`.
2. **Lemma 3**:
   - Every subset $R$ of a rank-$d$ flat $F$ satisfies $|R| \cdot d \le (2^d - 1) \cdot r(R)$,
     with maximum ratio $|R|/r(R) = (2^d - 1)/d$ attained at $R = F$.
   - `subsetColoringNumber_flat_eq_ceil`: `subsetColoringNumber (binaryMatroid n) F =
     (⌈((2 : ℝ) ^ d - 1) / d⌉₊ : ℕ∞)`, and `.toNat` forms for `ℕ` arithmetic.
   - `chromaticNumber_binaryMatroid_eq_ceil_sub_one`: `(binaryMatroid n).chromaticNumber =
     (⌈((2 : ℝ) ^ n - 1) / n⌉₊ : ℕ∞)` for all `n : ℕ`, agreeing with `⌈2^n / n⌉₊` for all
     `n ≥ 2` (`chromaticNumber_binaryMatroid_eq_ceil` via `not_dvd_two_pow_sub_one`).
   - Boundary case `n = 1` (`binaryMatroid_one_chromaticNumber_ne_ceil`): at `n = 1`,
     `(binaryMatroid 1).chromaticNumber = 1 ≠ ⌈(2 : ℝ) ^ 1 / 1⌉₊ = 2`.
3. **Lemma 4**:
   - Exact `qBinom` enumeration `ncard_rankDFlats_eq_qBinom` (`qBinom 2 n d`), exact
     pair-containment count `ncard_rankDFlats_containing_pair_eq_qBinom`
     (`qBinom 2 (n - 2) (d - 2)`), reduction identities `qBinom_two_mul_pow_sub_one_pred` and
     `qBinom_two_pair_mul_pow_sub_one`, the basis-counting product identity
     `ncard_rankDFlats_mul_prod_eq_prod`, and the lower bounds `pow_div_le_ncard_rankDFlats`,
     `two_pow_le_two_pow_mul_ncard_rankDFlats`, `two_pow_div_le_ncard_rankDFlats`, and
     `two_pow_div_le_ncard_rankDFlats_real`.

## Main declarations

- `Papers.arxiv_2206_12896.binaryGround`
- `Papers.arxiv_2206_12896.binaryMatroid`
- `Papers.arxiv_2206_12896.binaryMatroidIsoProjGeom`
- `Papers.arxiv_2206_12896.binaryMatroidThreeIsoFanoMatroid`
- `Papers.arxiv_2206_12896.binaryMatroidFlatOrderIso`
- `Papers.arxiv_2206_12896.isColorable_flat_iff`
- `Papers.arxiv_2206_12896.subsetColoringNumber_flat_eq_ceil`
- `Papers.arxiv_2206_12896.chromaticNumber_binaryMatroid_eq_ceil_sub_one`
- `Papers.arxiv_2206_12896.chromaticNumber_binaryMatroid_eq_ceil`
- `Papers.arxiv_2206_12896.binaryMatroid_one_chromaticNumber_ne_ceil`
- `Papers.arxiv_2206_12896.rankDFlats`
- `Papers.arxiv_2206_12896.ncard_rankDFlats_eq_qBinom`
- `Papers.arxiv_2206_12896.ncard_rankDFlats_containing_pair_eq_qBinom`
- `Papers.arxiv_2206_12896.qBinom_two_pair_mul_pow_sub_one`
- `Papers.arxiv_2206_12896.two_pow_le_two_pow_mul_ncard_rankDFlats`
- `Papers.arxiv_2206_12896.two_pow_div_le_ncard_rankDFlats_real`

## Source correspondence

- `ArXiVmain.tex` (`arXiv:2206.12896v1`):
  - Section 2, Definition 2 (lines 210–218): `binaryGround`, `binaryMatroid`,
    `binaryMatroid_ground_ncard`, `binaryMatroid_rank`, `binaryMatroidFlatOrderIso`,
    `binaryMatroidIsoProjGeom`, `binaryMatroidThreeIsoFanoMatroid`.
  - Section 2, Lemma 3 (lines 220–230):
    `ncard_mul_rk_flat_le`, `isColorable_flat_iff`, `subsetColoringNumber_flat_eq_ceil`,
    `chromaticNumber_binaryMatroid_eq_ceil_sub_one`, `chromaticNumber_binaryMatroid_eq_ceil`,
    `binaryMatroid_one_chromaticNumber_ne_ceil`.
  - Section 2, Lemma 4 (lines 236–264): `rankDFlats`,
    `ncard_rankDFlats_eq_qBinom`, `ncard_rankDFlats_mul_prod_eq_prod`,
    `pow_div_le_ncard_rankDFlats`, `two_pow_le_two_pow_mul_ncard_rankDFlats`,
    `two_pow_div_le_ncard_rankDFlats`, `two_pow_div_le_ncard_rankDFlats_real`.
-/

public section

namespace Papers.arxiv_2206_12896

open Set Function Submodule Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Definition 2: The Binary Matroid of Nonzero Vectors in `(ZMod 2)^n` -/

section BinaryMatroid

/-- The ground set `S = (Fin n → ZMod 2) \ {0}` of all nonzero `n`-dimensional binary vectors. -/
def binaryGround (n : ℕ) : Set (Fin n → ZMod 2) :=
  ({0}ᶜ : Set (Fin n → ZMod 2))

/-- Unfolded definition of `binaryGround`. -/
theorem binaryGround_def (n : ℕ) :
    binaryGround n = ({0}ᶜ : Set (Fin n → ZMod 2)) := by rfl

/-- A vector `v : Fin n → ZMod 2` belongs to `binaryGround n` if and only if `v ≠ 0`. -/
@[simp, grind =]
theorem mem_binaryGround_iff {n : ℕ} {v : Fin n → ZMod 2} :
    v ∈ binaryGround n ↔ v ≠ 0 := by
  simp [binaryGround]

/-- The binary matroid `M = (S, ℐ)` of Section 2 (Definition 2): ground set `S = binaryGround n`
of all nonzero `n`-dimensional vectors over `ZMod 2`, with `R ⊆ S` independent iff `R` is linearly
independent over `ZMod 2`. -/
def binaryMatroid (n : ℕ) : Matroid (Fin n → ZMod 2) :=
  vectorMatroid (ZMod 2) id (binaryGround n)

/-- Unfolded definition of `binaryMatroid`. -/
theorem binaryMatroid_def (n : ℕ) :
    binaryMatroid n = vectorMatroid (ZMod 2) id (binaryGround n) := by rfl

/-- The ground set of `binaryMatroid n` is `binaryGround n`. -/
@[simp, grind =]
theorem binaryMatroid_ground (n : ℕ) :
    (binaryMatroid n).E = binaryGround n := by rfl

/-- The ground set of `binaryMatroid n` is a flat of `binaryMatroid n`. -/
theorem binaryMatroid_ground_isFlat (n : ℕ) :
    (binaryMatroid n).IsFlat (binaryMatroid n).E :=
  isFlat_iff_closure_eq.mpr (binaryMatroid n).closure_ground

/-- A subset `R` is independent in `binaryMatroid n` if and only if `R ⊆ binaryGround n` and `R`
is linearly independent over `ZMod 2`. -/
@[simp, grind =]
theorem binaryMatroid_indep_iff {n : ℕ} {R : Set (Fin n → ZMod 2)} :
    (binaryMatroid n).Indep R ↔
      R ⊆ binaryGround n ∧ LinearIndependent (ZMod 2) (fun x : R ↦ (x : Fin n → ZMod 2)) := by
  rfl

/-- `LinearIndepOn` characterization of independence in `binaryMatroid n`. -/
theorem binaryMatroid_indep_iff_linearIndepOn {n : ℕ} {R : Set (Fin n → ZMod 2)} :
    (binaryMatroid n).Indep R ↔ R ⊆ binaryGround n ∧ LinearIndepOn (ZMod 2) id R := by
  rfl

/-- `binaryMatroid n` is a finite matroid. -/
instance instFiniteBinaryMatroid (n : ℕ) : (binaryMatroid n).Finite :=
  ⟨toFinite (binaryGround n)⟩

/-- `binaryMatroid n` is a binary matroid (`IsBinary`, i.e., representable over `ZMod 2`). -/
theorem binaryMatroid_isBinary (n : ℕ) : (binaryMatroid n).IsBinary :=
  vectorMatroid_isRepresentableOver (ZMod 2) id (binaryGround n)

/-- In `ZMod 2`, any nonzero scalar equals `1`. -/
private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact (hc rfl).elim
  · rfl

/-- Every unit in `(ZMod 2)ˣ` equals `1`. -/
private lemma zmod_two_unit_eq_one (c : (ZMod 2)ˣ) : c = 1 :=
  Units.ext (zmod_two_eq_one_of_ne_zero c.ne_zero)

/-- `binaryMatroid n` is a simple matroid (no loops or parallel pairs). -/
instance instSimpleBinaryMatroid (n : ℕ) : (binaryMatroid n).Simple := by
  refine simple_iff_loopless_and_forall_pair_indep.mpr ⟨?_, fun e f he hf ↦ ?_⟩
  · rw [loopless_iff_forall_isNonloop]
    intro e he
    rw [binaryMatroid_ground, mem_binaryGround_iff] at he
    exact indep_singleton.mp (binaryMatroid_indep_iff_linearIndepOn.mpr
      ⟨singleton_subset_iff.mpr (mem_binaryGround_iff.mpr he), LinearIndepOn.singleton he⟩)
  · rw [binaryMatroid_ground, mem_binaryGround_iff] at he hf
    by_cases hef : e = f
    · subst hef
      rw [pair_eq_singleton, binaryMatroid_indep_iff_linearIndepOn]
      exact ⟨singleton_subset_iff.mpr (mem_binaryGround_iff.mpr he), LinearIndepOn.singleton he⟩
    · rw [binaryMatroid_indep_iff_linearIndepOn]
      refine ⟨insert_subset (mem_binaryGround_iff.mpr he)
        (singleton_subset_iff.mpr (mem_binaryGround_iff.mpr hf)), ?_⟩
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hef)]
      refine ⟨LinearIndepOn.singleton hf, fun hmem ↦ hef ?_⟩
      rw [image_id, mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      change c • f = e at hc
      have hc0 : c ≠ 0 := fun h0 ↦ he (by rw [← hc, h0, zero_smul])
      rw [← hc, zmod_two_eq_one_of_ne_zero hc0, one_smul]

/-- `binaryMatroid n` is loopless. -/
instance instLooplessBinaryMatroid (n : ℕ) : (binaryMatroid n).Loopless :=
  Simple.toLoopless

/-- The cardinality of `binaryGround n` is `2 ^ n - 1`. -/
@[simp]
theorem binaryGround_ncard (n : ℕ) :
    (binaryGround n).ncard = 2 ^ n - 1 := by
  rw [binaryGround_def]
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    simp [ZMod.card]
  have hadd := ncard_add_ncard_compl ({0} : Set (Fin n → ZMod 2))
  rw [ncard_singleton, Nat.card_eq_fintype_card, hcard] at hadd
  omega

/-- The cardinality of the ground set of `binaryMatroid n` is `2 ^ n - 1`. -/
theorem binaryMatroid_ground_ncard (n : ℕ) :
    (binaryMatroid n).E.ncard = 2 ^ n - 1 :=
  binaryGround_ncard n

/-- Removing `0` from any subset `X` of `(ZMod 2)^n` does not change its linear span. -/
theorem span_inter_binaryGround_eq (n : ℕ) (X : Set (Fin n → ZMod 2)) :
    span (ZMod 2) (X ∩ binaryGround n) = span (ZMod 2) X := by
  refine le_antisymm (span_mono inter_subset_left) (span_le.mpr fun x hx ↦ ?_)
  by_cases hx0 : x = 0
  · subst hx0
    exact zero_mem _
  · exact subset_span ⟨hx, mem_binaryGround_iff.mpr hx0⟩

/-- Removing `0` from the carrier of a submodule `W` spans `W`. -/
theorem span_coe_inter_binaryGround (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    span (ZMod 2) ((W : Set (Fin n → ZMod 2)) ∩ binaryGround n) = W := by
  rw [span_inter_binaryGround_eq, span_coe_eq_restrictScalars, restrictScalars_self]

/-- The span of `binaryGround n` is the entire space `⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)`. -/
theorem span_binaryGround_eq_top (n : ℕ) :
    span (ZMod 2) (binaryGround n) = ⊤ := by
  simpa using span_coe_inter_binaryGround n ⊤

/-- Explicit formula for the closure of a set `X` in `binaryMatroid n`: the set of nonzero vectors
in the `ZMod 2`-linear span of `X`. -/
theorem binaryMatroid_closure_eq (n : ℕ) (X : Set (Fin n → ZMod 2)) :
    (binaryMatroid n).closure X =
      (span (ZMod 2) (X ∩ binaryGround n) : Set (Fin n → ZMod 2)) ∩ binaryGround n := by
  rw [binaryMatroid_def, vectorMatroid_closure_eq, image_id]
  ext v
  simp [and_comm]

/-- For any subset `X ⊆ binaryGround n`, `(binaryMatroid n).closure X` is the set of nonzero
vectors in `span (ZMod 2) X`. -/
theorem binaryMatroid_closure_eq_of_subset {n : ℕ} {X : Set (Fin n → ZMod 2)}
    (hX : X ⊆ binaryGround n) :
    (binaryMatroid n).closure X =
      (span (ZMod 2) X : Set (Fin n → ZMod 2)) ∩ binaryGround n := by
  rw [binaryMatroid_closure_eq, inter_eq_self_of_subset_left hX]

/-- The rank `(binaryMatroid n).rk X` of any subset `X` equals the `ZMod 2`-dimension
`Module.finrank (ZMod 2) (span (ZMod 2) X)`. -/
theorem binaryMatroid_rk_eq_finrank (n : ℕ) (X : Set (Fin n → ZMod 2)) :
    (binaryMatroid n).rk X = Module.finrank (ZMod 2) ↥(span (ZMod 2) X) := by
  rw [binaryMatroid_def, vectorMatroid_rk_eq_finrank (ZMod 2) id (binaryGround n) X,
    image_id, span_inter_binaryGround_eq]

/-- The rank of `binaryMatroid n` is `n`. -/
@[simp]
theorem binaryMatroid_rank (n : ℕ) : (binaryMatroid n).rank = n := by
  rw [← rk_ground, binaryMatroid_ground, binaryMatroid_rk_eq_finrank, span_binaryGround_eq_top,
    finrank_top, Module.finrank_fin_fun]

/-- `binaryMatroid n` is canonically isomorphic to the shared projective geometry matroid
`Matroid.projGeomMatroid (ZMod 2) (Fin n → ZMod 2)`. -/
noncomputable def binaryMatroidIsoProjGeom (n : ℕ) :
    (binaryMatroid n).Iso (projGeomMatroid (ZMod 2) (Fin n → ZMod 2)) := by
  let f : (binaryMatroid n).E ≃ (projGeomMatroid (ZMod 2) (Fin n → ZMod 2)).E :=
    { toFun := fun x ↦ ⟨Projectivization.mk (ZMod 2) x.1 (mem_binaryGround_iff.mp x.2),
        Set.mem_univ _⟩
      invFun := fun q ↦ ⟨q.1.rep, mem_binaryGround_iff.mpr q.1.rep_ne_zero⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) x.1
          (mem_binaryGround_iff.mp x.2)
        rw [zmod_two_unit_eq_one c, one_smul] at hc
        exact hc.symm
      right_inv := fun q ↦ Subtype.ext (Projectivization.mk_rep q.1) }
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  have hsubE : ((↑) '' I : Set (Fin n → ZMod 2)) ⊆ binaryGround n := by
    rintro v ⟨x, _, rfl⟩
    exact x.2
  have hrep : ∀ x : (binaryMatroid n).E, (f x).1.rep = x.1 := fun x ↦ by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) x.1
      (mem_binaryGround_iff.mp x.2)
    rw [zmod_two_unit_eq_one c, one_smul] at hc
    exact hc.symm
  rw [binaryMatroid_indep_iff, and_iff_right hsubE, projGeomMatroid_indep_iff]
  let e₁ : I ≃ ↑((↑) '' I : Set (Fin n → ZMod 2)) :=
    Equiv.Set.image Subtype.val I Subtype.val_injective
  let g : (binaryMatroid n).E → ℙ (ZMod 2) (Fin n → ZMod 2) := fun x ↦ (f x).1
  have hg_inj : Injective g := Subtype.val_injective.comp f.injective
  have himg : ((↑) '' (f '' I) : Set (ℙ (ZMod 2) (Fin n → ZMod 2))) = g '' I :=
    Set.ext fun z ↦
      ⟨fun ⟨q, ⟨x, hx, hqx⟩, hqz⟩ ↦ ⟨x, hx, hqz ▸ congr_arg Subtype.val hqx⟩,
       fun ⟨x, hx, hxz⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxz⟩⟩
  let e₂ : I ≃ ↑(g '' I) := Equiv.Set.image g I hg_inj
  rw [himg, ← linearIndependent_equiv e₁, ← linearIndependent_equiv e₂]
  have hfun : ((fun q : ↑(g '' I) ↦ q.1.rep) ∘ e₂) =
      ((fun v : ↑((↑) '' I : Set (Fin n → ZMod 2)) ↦ v.1) ∘ e₁) :=
    funext fun x ↦ hrep x.1
  rw [hfun]

/-- `binaryMatroid n` is isomorphic (`Matroid.IsIso`) to
`projGeomMatroid (ZMod 2) (Fin n → ZMod 2)`. -/
theorem binaryMatroid_isIso_projGeom (n : ℕ) :
    (binaryMatroid n).IsIso (projGeomMatroid (ZMod 2) (Fin n → ZMod 2)) :=
  ⟨binaryMatroidIsoProjGeom n⟩

private lemma fanoVec_ne_zero (i : Fin 7) : fanoVec i ≠ 0 := fun h0 ↦
  let ⟨j, hj⟩ := (by decide : ∀ x : Fin 7, ∃ j : Fin 3, fanoVec x j ≠ 0) i
  hj (congr_fun h0 j)

private lemma fanoVec_injective : Injective fanoVec := fun a b hab ↦
  (by decide : ∀ x y : Fin 7, (∀ j : Fin 3, fanoVec x j = fanoVec y j) → x = y) a b
    (fun j ↦ congr_fun hab j)

/-- In dimension `n = 3`, `binaryMatroid 3` is isomorphic to the canonical Fano matroid
`Matroid.fanoMatroid`. -/
noncomputable def binaryMatroidThreeIsoFanoMatroid : (binaryMatroid 3).Iso fanoMatroid := by
  classical
  let g : fanoMatroid.E → (binaryMatroid 3).E :=
    fun i ↦ ⟨fanoVec i.1, mem_binaryGround_iff.mpr (fanoVec_ne_zero i.1)⟩
  have hg_inj : Injective g := fun i j hij ↦
    Subtype.ext (fanoVec_injective (congr_arg Subtype.val hij))
  have hg_bij : Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hg_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, fanoMatroid_ground, ncard_univ,
      Nat.card_fin, binaryMatroid_ground_ncard]
    decide
  let f : (binaryMatroid 3).E ≃ fanoMatroid.E := (Equiv.ofBijective g hg_bij).symm
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  have hsubE : ((↑) '' I : Set (Fin 3 → ZMod 2)) ⊆ binaryGround 3 := by
    rintro v ⟨x, _, rfl⟩
    exact x.2
  have hfano : fanoMatroid.Indep ((↑) '' (f '' I)) ↔
      LinearIndependent (ZMod 2) (fun y : ↑((↑) '' (f '' I) : Set (Fin 7)) ↦ fanoVec y.1) :=
    (vectorMatroid_indep_iff (K := ZMod 2) (v := fanoVec) (E := Set.univ)).trans
      (and_iff_right (Set.subset_univ _))
  rw [binaryMatroid_indep_iff, and_iff_right hsubE, hfano]
  let e₁ : I ≃ ↑((↑) '' I : Set (Fin 3 → ZMod 2)) :=
    Equiv.Set.image Subtype.val I Subtype.val_injective
  let h : (binaryMatroid 3).E → Fin 7 := fun x ↦ (f x).1
  have hh_inj : Injective h := Subtype.val_injective.comp f.injective
  have himg : ((↑) '' (f '' I) : Set (Fin 7)) = h '' I :=
    Set.ext fun z ↦
      ⟨fun ⟨q, ⟨x, hx, hqx⟩, hqz⟩ ↦ ⟨x, hx, hqz ▸ congr_arg Subtype.val hqx⟩,
       fun ⟨x, hx, hxz⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxz⟩⟩
  let e₂ : I ≃ ↑(h '' I) := Equiv.Set.image h I hh_inj
  rw [himg, ← linearIndependent_equiv e₁, ← linearIndependent_equiv e₂]
  have hfun : ((fun y : ↑(h '' I) ↦ fanoVec y.1) ∘ e₂) =
      ((fun v : ↑((↑) '' I : Set (Fin 3 → ZMod 2)) ↦ v.1) ∘ e₁) :=
    funext fun x ↦ congr_arg Subtype.val ((Equiv.ofBijective g hg_bij).apply_symm_apply x.1)
  rw [hfun]

/-- `binaryMatroid 3` is isomorphic (`Matroid.IsIso`) to `fanoMatroid`. -/
theorem binaryMatroid_three_isIso_fanoMatroid : (binaryMatroid 3).IsIso fanoMatroid :=
  ⟨binaryMatroidThreeIsoFanoMatroid⟩

end BinaryMatroid

/-! ### 2. Flats of `binaryMatroid n` and Subspaces of `(ZMod 2)^n` -/

section Flats

/-- For every linear subspace `W : Submodule (ZMod 2) (Fin n → ZMod 2)`, its set of nonzero
elements `(W : Set (Fin n → ZMod 2)) ∩ binaryGround n` is a flat of `binaryMatroid n`. -/
theorem isFlat_coe_inter_binaryGround (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (binaryMatroid n).IsFlat ((W : Set (Fin n → ZMod 2)) ∩ binaryGround n) := by
  rw [isFlat_iff_closure_eq, binaryMatroid_closure_eq_of_subset inter_subset_right,
    span_coe_inter_binaryGround]

/-- Every flat `F` of `binaryMatroid n` is the set of nonzero elements of its linear span
`span (ZMod 2) F`. -/
theorem eq_span_inter_binaryGround_of_isFlat {n : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) :
    F = (span (ZMod 2) F : Set (Fin n → ZMod 2)) ∩ binaryGround n := by
  have hsub : F ⊆ binaryGround n := hF.subset_ground
  conv_lhs => rw [← hF.closure]
  exact binaryMatroid_closure_eq_of_subset hsub

/-- Canonical order isomorphism between the lattice of bundled flats `(binaryMatroid n).Flat` and
the lattice of linear subspaces `Submodule (ZMod 2) (Fin n → ZMod 2)`. -/
def binaryMatroidFlatOrderIso (n : ℕ) :
    (binaryMatroid n).Flat ≃o Submodule (ZMod 2) (Fin n → ZMod 2) where
  toFun F := span (ZMod 2) (F : Set (Fin n → ZMod 2))
  invFun W := ⟨(W : Set (Fin n → ZMod 2)) ∩ binaryGround n, isFlat_coe_inter_binaryGround n W⟩
  left_inv F := Flat.ext fun x ↦ by
    change x ∈ (span (ZMod 2) (F : Set (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) ∩
      binaryGround n ↔ x ∈ (F : Set (Fin n → ZMod 2))
    rw [← eq_span_inter_binaryGround_of_isFlat F.coe_isFlat]
  right_inv W := span_coe_inter_binaryGround n W
  map_rel_iff' {F₁ F₂} := ⟨fun h x hx ↦ by
      have hx' : x ∈ (span (ZMod 2) (F₁ : Set (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) ∩
          binaryGround n :=
        ⟨subset_span hx, F₁.subset_ground hx⟩
      have hx2 : x ∈ (span (ZMod 2) (F₂ : Set (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) ∩
          binaryGround n := ⟨h hx'.1, hx'.2⟩
      rwa [← eq_span_inter_binaryGround_of_isFlat F₂.coe_isFlat] at hx2,
    fun h ↦ span_mono h⟩

/-- Applying `binaryMatroidFlatOrderIso n` to a bundled flat `F` sends `F` to `span (ZMod 2) F`. -/
theorem binaryMatroidFlatOrderIso_apply (n : ℕ) (F : (binaryMatroid n).Flat) :
    binaryMatroidFlatOrderIso n F = span (ZMod 2) (F : Set (Fin n → ZMod 2)) := by rfl

/-- Applying `(binaryMatroidFlatOrderIso n).symm` to a subspace `W` yields the flat
`(W : Set (Fin n → ZMod 2)) ∩ binaryGround n`. -/
theorem coe_binaryMatroidFlatOrderIso_symm_apply (n : ℕ)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (((binaryMatroidFlatOrderIso n).symm W : (binaryMatroid n).Flat) : Set (Fin n → ZMod 2)) =
      (W : Set (Fin n → ZMod 2)) ∩ binaryGround n := by rfl

/-- The cardinality of any linear subspace `W : Submodule (ZMod 2) (Fin n → ZMod 2)` is
`2 ^ (Module.finrank (ZMod 2) W)`. -/
theorem ncard_submodule_zmod_two (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (W : Set (Fin n → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  rw [← Nat.card_coe_set_eq]
  change Nat.card W = 2 ^ Module.finrank (ZMod 2) W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]

/-- The cardinality of the nonzero elements of a subspace `W ≤ (Fin n → ZMod 2)` is
`2 ^ (Module.finrank (ZMod 2) W) - 1`. -/
theorem ncard_submodule_inter_binaryGround (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ((W : Set (Fin n → ZMod 2)) ∩ binaryGround n).ncard = 2 ^ Module.finrank (ZMod 2) W - 1 := by
  have hEq : (W : Set (Fin n → ZMod 2)) ∩ binaryGround n = (W : Set (Fin n → ZMod 2)) \ {0} :=
    rfl
  rw [hEq, ncard_sdiff (singleton_subset_iff.mpr W.zero_mem),
    ncard_submodule_zmod_two, ncard_singleton]

/-- Every flat `F` of `binaryMatroid n` has cardinality `2 ^ ((binaryMatroid n).rk F) - 1`. -/
theorem ncard_eq_of_isFlat {n : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) :
    F.ncard = 2 ^ (binaryMatroid n).rk F - 1 := by
  rw [binaryMatroid_rk_eq_finrank, ← ncard_submodule_inter_binaryGround]
  exact congr_arg Set.ncard (eq_span_inter_binaryGround_of_isFlat hF)

/-- Every subset `R ⊆ binaryGround n` satisfies `R.ncard ≤ 2 ^ ((binaryMatroid n).rk R) - 1`. -/
theorem ncard_le_two_pow_rk_sub_one {n : ℕ} {R : Set (Fin n → ZMod 2)}
    (hR : R ⊆ binaryGround n) :
    R.ncard ≤ 2 ^ (binaryMatroid n).rk R - 1 := by
  have hsub : R ⊆ (span (ZMod 2) R : Set (Fin n → ZMod 2)) ∩ binaryGround n :=
    subset_inter subset_span hR
  rw [binaryMatroid_rk_eq_finrank, ← ncard_submodule_inter_binaryGround]
  exact ncard_le_ncard hsub (toFinite _)

/-- Every nonempty subset `R ⊆ binaryGround n` has positive rank `(binaryMatroid n).rk R ≥ 1`. -/
theorem rk_pos_of_nonempty {n : ℕ} {R : Set (Fin n → ZMod 2)} (hR : R ⊆ binaryGround n)
    (hne : R.Nonempty) : 1 ≤ (binaryMatroid n).rk R := by
  obtain ⟨e, heR⟩ := hne
  have he : (binaryMatroid n).IsNonloop e :=
    (binaryMatroid n).isNonloop_of_loopless (hR heR)
  have h1 : (binaryMatroid n).rk {e} = 1 := by
    rw [he.indep.rk_eq_ncard, ncard_singleton]
  rw [← h1]
  exact (binaryMatroid n).rk_mono (singleton_subset_iff.mpr heR)

end Flats

/-! ### 3. Lemma 3: Coloring Numbers of Flats and of `binaryMatroid n` -/

section LemmaOne

/-- Monotonicity of `(2 ^ r - 1) / r` in cross-multiplied natural-number form: for `1 ≤ r ≤ d`,
`(2 ^ r - 1) * d ≤ (2 ^ d - 1) * r`. -/
theorem two_pow_sub_one_mul_le {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    (2 ^ r - 1) * d ≤ (2 ^ d - 1) * r := by
  induction d, hrd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hle ih =>
    have hpow_r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow_d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow_le : 2 ^ r ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hle
    have hstep : (2 ^ d - 1) + (2 ^ r - 1) ≤ 2 ^ (d + 1) - 1 := by
      rw [pow_succ']
      omega
    calc (2 ^ r - 1) * (d + 1)
        = (2 ^ r - 1) * d + (2 ^ r - 1) * 1 := by ring
      _ ≤ (2 ^ d - 1) * r + (2 ^ r - 1) * r :=
          add_le_add ih (Nat.mul_le_mul_left (2 ^ r - 1) hr)
      _ = ((2 ^ d - 1) + (2 ^ r - 1)) * r := by ring
      _ ≤ (2 ^ (d + 1) - 1) * r := Nat.mul_le_mul_right r hstep

/-- Key density inequality from the proof of Lemma 3: for any subset `R ⊆ F` of a flat `F` of
`binaryMatroid n` of rank `d = (binaryMatroid n).rk F`,
`R.ncard * (binaryMatroid n).rk F ≤ (2 ^ (binaryMatroid n).rk F - 1) * (binaryMatroid n).rk R`. -/
theorem ncard_mul_rk_flat_le {n : ℕ} {F R : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hRF : R ⊆ F) :
    R.ncard * (binaryMatroid n).rk F ≤
      (2 ^ (binaryMatroid n).rk F - 1) * (binaryMatroid n).rk R := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hR_ground : R ⊆ binaryGround n := hRF.trans hF.subset_ground
    have hr_pos : 1 ≤ (binaryMatroid n).rk R := rk_pos_of_nonempty hR_ground hne
    have hr_le : (binaryMatroid n).rk R ≤ (binaryMatroid n).rk F :=
      (binaryMatroid n).rk_mono hRF
    calc R.ncard * (binaryMatroid n).rk F
        ≤ (2 ^ (binaryMatroid n).rk R - 1) * (binaryMatroid n).rk F :=
          Nat.mul_le_mul_right _ (ncard_le_two_pow_rk_sub_one hR_ground)
      _ ≤ (2 ^ (binaryMatroid n).rk F - 1) * (binaryMatroid n).rk R :=
          two_pow_sub_one_mul_le hr_pos hr_le

/-- A flat `F` of `binaryMatroid n` of rank `d` is `k`-colorable if and only if
`2 ^ d - 1 ≤ k * d`. -/
theorem isColorable_flat_iff {n d k : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hd : (binaryMatroid n).rk F = d) :
    IsColorable (binaryMatroid n) F k ↔ 2 ^ d - 1 ≤ k * d := by
  rw [isColorable_iff_forall_ncard_le_mul_rk hF.subset_ground]
  refine ⟨fun h ↦ ?_, fun h X hXF ↦ ?_⟩
  · have hFF := h F Subset.rfl
    rwa [ncard_eq_of_isFlat hF, hd] at hFF
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hF0 : F.ncard = 0 := by rw [ncard_eq_of_isFlat hF, hd]; rfl
      have hX0 : X.ncard = 0 :=
        Nat.eq_zero_of_le_zero ((ncard_le_ncard hXF (toFinite F)).trans_eq hF0)
      rw [hX0]
      exact Nat.zero_le _
    · apply Nat.le_of_mul_le_mul_right _ hd_pos
      calc X.ncard * d
          = X.ncard * (binaryMatroid n).rk F := by rw [hd]
        _ ≤ (2 ^ (binaryMatroid n).rk F - 1) * (binaryMatroid n).rk X :=
            ncard_mul_rk_flat_le hF hXF
        _ = (2 ^ d - 1) * (binaryMatroid n).rk X := by rw [hd]
        _ ≤ (k * d) * (binaryMatroid n).rk X := Nat.mul_le_mul_right _ h
        _ = (k * (binaryMatroid n).rk X) * d := by ring

/-- `binaryMatroid n` is `k`-colorable if and only if `2 ^ n - 1 ≤ k * n`. -/
theorem colorable_binaryMatroid_iff {n k : ℕ} :
    (binaryMatroid n).Colorable k ↔ 2 ^ n - 1 ≤ k * n := by
  rw [← isColorable_ground_iff]
  exact isColorable_flat_iff (binaryMatroid_ground_isFlat n) (by rw [rk_ground, binaryMatroid_rank])

/-- Equivalence between `2 ^ d - 1 ≤ k * d` in `ℕ` and `⌈((2 : ℝ) ^ d - 1) / d⌉₊ ≤ k`. -/
theorem ceil_two_pow_sub_one_div_le_iff (d k : ℕ) :
    ⌈((2 : ℝ) ^ d - 1) / (d : ℝ)⌉₊ ≤ k ↔ 2 ^ d - 1 ≤ k * d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hpow : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
    rw [Nat.ceil_le, div_le_iff₀ hdR, ← Nat.cast_mul, ← Nat.cast_two, ← Nat.cast_pow,
      ← Nat.cast_one, ← Nat.cast_sub hpow, Nat.cast_le]

/-- **Lemma 3 (first statement)**: the extended coloring number
`subsetColoringNumber (binaryMatroid n) F` of any rank-`d` flat `F` is
`(⌈((2 : ℝ) ^ d - 1) / (d : ℝ)⌉₊ : ℕ∞)`. -/
theorem subsetColoringNumber_flat_eq_ceil {n d : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hd : (binaryMatroid n).rk F = d) :
    subsetColoringNumber (binaryMatroid n) F = (⌈((2 : ℝ) ^ d - 1) / (d : ℝ)⌉₊ : ℕ∞) := by
  apply le_antisymm
  · rw [subsetColoringNumber_le_iff_isColorable, isColorable_flat_iff hF hd,
      ← ceil_two_pow_sub_one_div_le_iff]
  · rw [subsetColoringNumber_def, le_chromaticNumber_iff]
    intro k hk
    rw [← isColorable_iff_colorable_restrict] at hk
    rw [Nat.cast_le, ceil_two_pow_sub_one_div_le_iff, ← isColorable_flat_iff hF hd]
    exact hk

/-- Natural-number `.toNat` form of `subsetColoringNumber_flat_eq_ceil`. -/
theorem subsetColoringNumber_flat_toNat_eq_ceil {n d : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hd : (binaryMatroid n).rk F = d) :
    (subsetColoringNumber (binaryMatroid n) F).toNat = ⌈((2 : ℝ) ^ d - 1) / (d : ℝ)⌉₊ := by
  rw [subsetColoringNumber_flat_eq_ceil hF hd, ENat.toNat_natCast]

/-- Natural-number ceiling-division form of Lemma 3 for any rank-`d` flat `F` of
`binaryMatroid n`: `(subsetColoringNumber (binaryMatroid n) F).toNat = (2 ^ d - 1 + d - 1) / d`. -/
theorem subsetColoringNumber_flat_toNat_eq_nat_div {n d : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hd : (binaryMatroid n).rk F = d) :
    (subsetColoringNumber (binaryMatroid n) F).toNat = (2 ^ d - 1 + d - 1) / d := by
  have hcol : IsColorable (binaryMatroid n) F (subsetColoringNumber (binaryMatroid n) F).toNat :=
    isColorable_subsetColoringNumber_toNat hF.subset_ground
  have hle₁ : 2 ^ d - 1 ≤ (subsetColoringNumber (binaryMatroid n) F).toNat * d :=
    (isColorable_flat_iff hF hd).mp hcol
  have hle₂ : (subsetColoringNumber (binaryMatroid n) F).toNat ≤ (2 ^ d - 1 + d - 1) / d := by
    have hsub :
        subsetColoringNumber (binaryMatroid n) F ≤ (((2 ^ d - 1 + d - 1) / d : ℕ) : ℕ∞) := by
      rw [subsetColoringNumber_le_iff_isColorable, isColorable_flat_iff hF hd]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hdiv := Nat.div_add_mod (2 ^ d - 1 + d - 1) d
        have hmod : (2 ^ d - 1 + d - 1) % d < d := Nat.mod_lt _ hd_pos
        have hcomm : ((2 ^ d - 1 + d - 1) / d) * d = d * ((2 ^ d - 1 + d - 1) / d) := mul_comm _ _
        omega
    rw [← ENat.natCast_toNat (subsetColoringNumber_ne_top hF.subset_ground), Nat.cast_le] at hsub
    exact hsub
  apply le_antisymm hle₂
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [Nat.div_le_iff_le_mul_add_pred hd_pos, mul_comm d]
    omega

/-- Sharp formula from Lemma 3 for the entire matroid `binaryMatroid n`:
`(binaryMatroid n).chromaticNumber = (⌈((2 : ℝ) ^ n - 1) / (n : ℝ)⌉₊ : ℕ∞)` for every `n : ℕ`. -/
theorem chromaticNumber_binaryMatroid_eq_ceil_sub_one (n : ℕ) :
    (binaryMatroid n).chromaticNumber = (⌈((2 : ℝ) ^ n - 1) / (n : ℝ)⌉₊ : ℕ∞) := by
  rw [← subsetColoringNumber_ground]
  exact subsetColoringNumber_flat_eq_ceil (binaryMatroid_ground_isFlat n)
    (by rw [rk_ground, binaryMatroid_rank])

/-- Natural-number `.toNat` version of `chromaticNumber_binaryMatroid_eq_ceil_sub_one`. -/
theorem chromaticNumber_toNat_binaryMatroid_eq_ceil_sub_one (n : ℕ) :
    (binaryMatroid n).chromaticNumber.toNat = ⌈((2 : ℝ) ^ n - 1) / (n : ℝ)⌉₊ := by
  rw [chromaticNumber_binaryMatroid_eq_ceil_sub_one, ENat.toNat_natCast]

/-- Elementary number-theoretic theorem: for every integer `n ≥ 2`, `n` does not divide
`2 ^ n - 1`. -/
theorem not_dvd_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : ¬ (n ∣ 2 ^ n - 1) := by
  intro hdvd
  let p : ℕ := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := n.minFac_dvd
  have hpdvd : p ∣ 2 ^ n - 1 := dvd_trans hpn hdvd
  have h2_not_dvd : ¬ (2 ∣ 2 ^ n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  have hp_ne_two : p ≠ 2 := fun h2 ↦ h2_not_dvd (h2 ▸ hpdvd)
  have hp_gt_two : 2 < p := lt_of_le_of_ne hp.two_le hp_ne_two.symm
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) h2p
    omega
  have h2n_eq_one : (2 : ZMod p) ^ n = 1 := by
    have hcast0 : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ n - 1) p).mpr hpdvd
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_two, Nat.cast_one, sub_eq_zero] at hcast0
    exact hcast0
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2_ne_zero
  have hu_pow : u ^ n = 1 := Units.ext (by simpa [u] using h2n_eq_one)
  have mord_dvd_n : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hu_pow
  have mord_dvd_p : orderOf u ∣ p - 1 := by
    rw [← ZMod.card_units p]
    exact orderOf_dvd_card
  have mord_pos : 0 < orderOf u := orderOf_pos u
  have mord_lt_p : orderOf u < p :=
    (Nat.le_of_dvd (by omega) mord_dvd_p).trans_lt (by omega)
  have mord_eq_one : orderOf u = 1 := by
    by_contra hne1
    let q : ℕ := (orderOf u).minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hq_le : q ≤ orderOf u := Nat.minFac_le mord_pos
    have hq_dvd_n : q ∣ n := dvd_trans (orderOf u).minFac_dvd mord_dvd_n
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_n
    omega
  have hu1 : u = 1 := orderOf_eq_one_iff.mp mord_eq_one
  have h2_eq_1 : (2 : ZMod p) = 1 := congr_arg Units.val hu1
  have h21 : ((2 - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (by decide), Nat.cast_two, Nat.cast_one, sub_eq_zero]
    exact h2_eq_1
  simp at h21

/-- Because `¬ (n ∣ 2 ^ n - 1)` for `n ≥ 2`, `⌈((2 : ℝ) ^ n - 1) / n⌉₊ = ⌈(2 : ℝ) ^ n / n⌉₊`. -/
theorem ceil_two_pow_sub_one_div_eq_ceil_two_pow_div {n : ℕ} (hn : 2 ≤ n) :
    ⌈((2 : ℝ) ^ n - 1) / (n : ℝ)⌉₊ = ⌈(2 : ℝ) ^ n / (n : ℝ)⌉₊ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_antisymm
  · exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hnR.le)
  · rw [Nat.ceil_le, div_le_iff₀ hnR]
    set k := ⌈((2 : ℝ) ^ n - 1) / (n : ℝ)⌉₊
    have hk : 2 ^ n - 1 ≤ k * n := (ceil_two_pow_sub_one_div_le_iff n k).mp le_rfl
    have hne : 2 ^ n - 1 ≠ k * n := fun hEq ↦
      not_dvd_two_pow_sub_one hn ⟨k, by rw [hEq, mul_comm]⟩
    have hk' : 2 ^ n ≤ k * n := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    exact_mod_cast hk'

/-- **Lemma 3 (repaired for `n ≥ 2`)**: for every `n ≥ 2`, the chromatic
number of `binaryMatroid n` is `(⌈(2 : ℝ) ^ n / (n : ℝ)⌉₊ : ℕ∞)`. -/
theorem chromaticNumber_binaryMatroid_eq_ceil {n : ℕ} (hn : 2 ≤ n) :
    (binaryMatroid n).chromaticNumber = (⌈(2 : ℝ) ^ n / (n : ℝ)⌉₊ : ℕ∞) := by
  rw [chromaticNumber_binaryMatroid_eq_ceil_sub_one,
    ceil_two_pow_sub_one_div_eq_ceil_two_pow_div hn]

/-- Natural-number `.toNat` version of `chromaticNumber_binaryMatroid_eq_ceil`. -/
theorem chromaticNumber_toNat_binaryMatroid_eq_ceil {n : ℕ} (hn : 2 ≤ n) :
    (binaryMatroid n).chromaticNumber.toNat = ⌈(2 : ℝ) ^ n / (n : ℝ)⌉₊ := by
  rw [chromaticNumber_binaryMatroid_eq_ceil hn, ENat.toNat_natCast]

/-- **Boundary case `n = 1` (`ArXiVmain.tex:224`)**: Lemma 3 claims that taking `d = n` gives
coloring number `k = ⌈2 ^ n / n⌉` for `binaryMatroid n`. At `n = 1`, `binaryMatroid 1` is a
1-element independent matroid with `(binaryMatroid 1).chromaticNumber = 1`, whereas
`⌈(2 : ℝ) ^ 1 / (1 : ℝ)⌉₊ = 2`. -/
theorem binaryMatroid_one_chromaticNumber_ne_ceil :
    (binaryMatroid 1).chromaticNumber ≠ (⌈(2 : ℝ) ^ 1 / (1 : ℝ)⌉₊ : ℕ∞) ∧
      (binaryMatroid 1).chromaticNumber = 1 ∧
      ⌈(2 : ℝ) ^ 1 / (1 : ℝ)⌉₊ = 2 := by
  have hchr : (binaryMatroid 1).chromaticNumber = 1 := by
    rw [chromaticNumber_binaryMatroid_eq_ceil_sub_one]
    have hceil : ⌈((2 : ℝ) ^ 1 - 1) / ((1 : ℕ) : ℝ)⌉₊ = 1 := by norm_num
    rw [hceil]
    rfl
  have hceil2 : ⌈(2 : ℝ) ^ 1 / (1 : ℝ)⌉₊ = 2 := by norm_num
  refine ⟨?_, hchr, hceil2⟩
  rw [hchr, hceil2]
  decide

/-- Upper bound `(binaryMatroid n).chromaticNumber.toNat * n ≤ 2 * 2 ^ n` used in Theorem 5
(`k ≤ 2 · 2^n / n`). -/
theorem chromaticNumber_toNat_binaryMatroid_mul_le (n : ℕ) :
    (binaryMatroid n).chromaticNumber.toNat * n ≤ 2 * 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · rw [← subsetColoringNumber_ground,
      subsetColoringNumber_flat_toNat_eq_nat_div (binaryMatroid_ground_isFlat n)
        (by rw [rk_ground, binaryMatroid_rank])]
    have hmul : ((2 ^ n - 1 + n - 1) / n) * n ≤ 2 ^ n - 1 + n - 1 := Nat.div_mul_le_self _ n
    have hn_le : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
    omega

/-- Lower bound `2 ^ n - 1 ≤ (binaryMatroid n).chromaticNumber.toNat * n`. -/
theorem two_pow_sub_one_le_chromaticNumber_toNat_binaryMatroid_mul (n : ℕ) :
    2 ^ n - 1 ≤ (binaryMatroid n).chromaticNumber.toNat * n :=
  colorable_binaryMatroid_iff.mp (colorable_chromaticNumber_toNat (binaryMatroid n))

end LemmaOne

/-! ### 4. Lemma 4: Enumeration of Rank-`d` Flats -/

section FlatCount

/-- The set of all rank-`d` flats of `binaryMatroid n`. -/
def rankDFlats (n d : ℕ) : Set (Set (Fin n → ZMod 2)) :=
  {F | (binaryMatroid n).IsFlat F ∧ (binaryMatroid n).rk F = d}

/-- Unfolded membership in `rankDFlats n d`. -/
@[simp, grind =]
theorem mem_rankDFlats_iff {n d : ℕ} {F : Set (Fin n → ZMod 2)} :
    F ∈ rankDFlats n d ↔ (binaryMatroid n).IsFlat F ∧ (binaryMatroid n).rk F = d := by
  rfl

/-- Bijection between `rankDFlats n d` and the type of `d`-dimensional subspaces of
`Fin n → ZMod 2`. -/
def rankDFlatsEquivSubmodule (n d : ℕ) :
    rankDFlats n d ≃
      {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W = d} where
  toFun F := ⟨span (ZMod 2) F.1, by rw [← binaryMatroid_rk_eq_finrank, F.2.2]⟩
  invFun W := ⟨(W.1 : Set (Fin n → ZMod 2)) ∩ binaryGround n,
    isFlat_coe_inter_binaryGround n W.1,
    by rw [binaryMatroid_rk_eq_finrank, span_coe_inter_binaryGround, W.2]⟩
  left_inv F := Subtype.ext (eq_span_inter_binaryGround_of_isFlat F.2.1).symm
  right_inv W := Subtype.ext (span_coe_inter_binaryGround n W.1)

/-- The number of distinct rank-`d` flats of `binaryMatroid n` equals the Gaussian binomial
coefficient `qBinom 2 n d`. -/
theorem ncard_rankDFlats_eq_qBinom (n d : ℕ) :
    (rankDFlats n d).ncard = qBinom 2 n d := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (rankDFlatsEquivSubmodule n d),
    Submodule.natCard_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) d,
    Nat.card_zmod, Module.finrank_fin_fun]

/-- One-step reduction identity for binary Gaussian binomial coefficients: for `1 ≤ d`,
`qBinom 2 (n - 1) (d - 1) * (2 ^ n - 1) = qBinom 2 n d * (2 ^ d - 1)`. -/
theorem qBinom_two_mul_pow_sub_one_pred {n d : ℕ} (hd : 1 ≤ d) :
    qBinom 2 (n - 1) (d - 1) * (2 ^ n - 1) = qBinom 2 n d * (2 ^ d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qBinom_zero_left_succ]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    by_cases hmk : m ≤ k
    · have hpow1 : 2 ^ (m + 1) ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hmk)
      have hpow2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hpow3 : 1 ≤ 2 ^ (k - m) := Nat.one_le_two_pow
      have hmul_pow : 2 ^ (m + 1) * 2 ^ (k - m) = 2 ^ (k + 1) := by
        rw [← pow_add, (by omega : m + 1 + (k - m) = k + 1)]
      have harith : 2 ^ (m + 1) * (2 ^ (k - m) - 1) + (2 ^ (m + 1) - 1) = 2 ^ (k + 1) - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, hmul_pow]
        omega
      rw [qBinom_succ_succ 2 k m, add_mul, mul_assoc (2 ^ (m + 1)),
        qBinom_mul_pow_sub_one 2 k m, ← mul_assoc (2 ^ (m + 1)), mul_comm (2 ^ (m + 1)),
        mul_assoc (qBinom 2 k m), ← mul_add, harith]
    · have hk1 : k < m := by omega
      have hk2 : k + 1 < m + 1 := by omega
      rw [qBinom_eq_zero_of_lt 2 hk1, qBinom_eq_zero_of_lt 2 hk2, zero_mul, zero_mul]

/-- Two-step pair-counting Gaussian binomial identity: for `2 ≤ d`,
`qBinom 2 (n - 2) (d - 2) * (2 ^ n - 1) * (2 ^ (n - 1) - 1) =
  (rankDFlats n d).ncard * (2 ^ d - 1) * (2 ^ (d - 1) - 1)`. -/
theorem qBinom_two_pair_mul_pow_sub_one {n d : ℕ} (hd2 : 2 ≤ d) :
    qBinom 2 (n - 2) (d - 2) * (2 ^ n - 1) * (2 ^ (n - 1) - 1) =
      (rankDFlats n d).ncard * (2 ^ d - 1) * (2 ^ (d - 1) - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd1' : 1 ≤ d - 1 := by omega
  calc qBinom 2 (n - 2) (d - 2) * (2 ^ n - 1) * (2 ^ (n - 1) - 1)
      = (qBinom 2 (n - 1 - 1) (d - 1 - 1) * (2 ^ (n - 1) - 1)) * (2 ^ n - 1) := by
          rw [Nat.sub_sub n 1 1, Nat.sub_sub d 1 1]
          ring
    _ = (qBinom 2 (n - 1) (d - 1) * (2 ^ (d - 1) - 1)) * (2 ^ n - 1) := by
          rw [qBinom_two_mul_pow_sub_one_pred hd1']
    _ = (qBinom 2 (n - 1) (d - 1) * (2 ^ n - 1)) * (2 ^ (d - 1) - 1) := by ring
    _ = (qBinom 2 n d * (2 ^ d - 1)) * (2 ^ (d - 1) - 1) := by
          rw [qBinom_two_mul_pow_sub_one_pred hd1]
    _ = (rankDFlats n d).ncard * (2 ^ d - 1) * (2 ^ (d - 1) - 1) := by
          rw [ncard_rankDFlats_eq_qBinom]

/-- Exact `qBinom` count of rank-`d` flats containing a pair `{x, y}` of distinct nonzero vectors
in `binaryGround n` (for `2 ≤ d`):
`{F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F}.ncard = qBinom 2 (n - 2) (d - 2)`. -/
theorem ncard_rankDFlats_containing_pair_eq_qBinom {n d : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ (binaryMatroid n).E) (hy : y ∈ (binaryMatroid n).E) (hxy : x ≠ y)
    (hd2 : 2 ≤ d) :
    {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F}.ncard = qBinom 2 (n - 2) (d - 2) := by
  classical
  let u : Submodule (ZMod 2) (Fin n → ZMod 2) := span (ZMod 2) ({x, y} : Set (Fin n → ZMod 2))
  have hu_dim : Module.finrank (ZMod 2) u = 2 := by
    rw [← binaryMatroid_rk_eq_finrank, (pair_indep hx hy).rk_eq_ncard, ncard_pair hxy]
  let equiv : {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F} ≃
      {W : Submodule (ZMod 2) (Fin n → ZMod 2) //
        u ≤ W ∧ W ≤ ⊤ ∧ Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) u + (d - 2)} :=
    { toFun := fun F ↦ ⟨span (ZMod 2) F.1,
        span_le.mpr (insert_subset (subset_span F.2.2.1) (singleton_subset_iff.mpr
          (subset_span F.2.2.2))),
        le_top,
        by rw [← binaryMatroid_rk_eq_finrank, F.2.1.2, hu_dim]; omega⟩
      invFun := fun W ↦ ⟨(W.1 : Set (Fin n → ZMod 2)) ∩ binaryGround n,
        ⟨isFlat_coe_inter_binaryGround n W.1,
          by rw [binaryMatroid_rk_eq_finrank, span_coe_inter_binaryGround, W.2.2.2, hu_dim]; omega⟩,
        ⟨W.2.1 (subset_span (mem_insert x {y})), hx⟩,
        ⟨W.2.1 (subset_span (mem_insert_of_mem x rfl)), hy⟩⟩
      left_inv := fun F ↦ Subtype.ext (eq_span_inter_binaryGround_of_isFlat F.2.1.1).symm
      right_inv := fun W ↦ Subtype.ext (span_coe_inter_binaryGround n W.1) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr equiv,
    Submodule.natCard_le_and_le_and_finrank_eq (u := u) (a := ⊤) le_top (d - 2),
    Nat.card_zmod, finrank_top, Module.finrank_fin_fun, hu_dim]

/-- Product identity for Gaussian binomial coefficients `qBinom 2 n d`:
`qBinom 2 n d * ∏ i ∈ Finset.range d, (2 ^ (i + 1) - 1) = ∏ i ∈ Finset.range d, (2 ^ (n - i) - 1)`.
-/
private lemma qBinom_two_mul_prod_eq_prod (n d : ℕ) :
    qBinom 2 n d * (∏ i ∈ Finset.range d, (2 ^ (i + 1) - 1)) =
      ∏ i ∈ Finset.range d, (2 ^ (n - i) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc,
      mul_right_comm (qBinom 2 n (d + 1)), qBinom_mul_pow_sub_one 2 n d, mul_right_comm, ih]

/-- Scaling identity `(∏ i ∈ range d, 2^i) * (∏ i ∈ range d, (2^(m - i) - 1)) =
∏ i ∈ range d, (2^m - 2^i)` for `d ≤ m`. -/
private lemma prod_two_pow_mul_prod_sub_one (m d : ℕ) (hd : d ≤ m) :
    (∏ i ∈ Finset.range d, 2 ^ i) * (∏ i ∈ Finset.range d, (2 ^ (m - i) - 1)) =
      ∏ i ∈ Finset.range d, (2 ^ m - 2 ^ i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, (by omega : i + (m - i) = m)]

/-- Reversing the product `∏ i ∈ range d, (2 ^ (i + 1) - 1)` yields
`∏ i ∈ range d, (2 ^ (d - i) - 1)`. -/
private lemma prod_two_pow_succ_sub_one_eq_reflect (d : ℕ) :
    (∏ i ∈ Finset.range d, (2 ^ (i + 1) - 1)) =
      ∏ i ∈ Finset.range d, (2 ^ (d - i) - 1) := by
  conv_lhs => rw [← Finset.prod_range_reflect (fun i ↦ 2 ^ (i + 1) - 1) d]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  congr 2
  omega

/-- Basis-counting product formula from the proof of Lemma 4: for
`d ≤ n`, `(rankDFlats n d).ncard * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) =
∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i)`. -/
theorem ncard_rankDFlats_mul_prod_eq_prod {n d : ℕ} (hd : d ≤ n) :
    (rankDFlats n d).ncard * (∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i)) =
      ∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i) := by
  rw [ncard_rankDFlats_eq_qBinom, ← prod_two_pow_mul_prod_sub_one d d le_rfl,
    ← prod_two_pow_mul_prod_sub_one n d hd, ← prod_two_pow_succ_sub_one_eq_reflect,
    ← mul_assoc, mul_comm (qBinom 2 n d), mul_assoc, qBinom_two_mul_prod_eq_prod]

/-- Natural-number form of the intermediate inequality from the proof of Lemma 4: for `d ≤ n`,
`(2 ^ n - 2 ^ d) ^ d ≤ (2 ^ d) ^ d * (rankDFlats n d).ncard`. -/
theorem pow_sub_pow_le_pow_mul_ncard_rankDFlats {n d : ℕ} (hd : d ≤ n) :
    (2 ^ n - 2 ^ d) ^ d ≤ (2 ^ d) ^ d * (rankDFlats n d).ncard := by
  have hnum : (2 ^ n - 2 ^ d) ^ d ≤ ∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i) := by
    calc (2 ^ n - 2 ^ d) ^ d
        = ∏ _i ∈ Finset.range d, (2 ^ n - 2 ^ d) := by simp
      _ ≤ ∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide) (le_of_lt hi)) (2 ^ n)
  have hden : (∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i)) ≤ (2 ^ d) ^ d := by
    calc (∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i))
        ≤ ∏ _i ∈ Finset.range d, 2 ^ d :=
          Finset.prod_le_prod fun i _ ↦ Nat.sub_le (2 ^ d) (2 ^ i)
      _ = (2 ^ d) ^ d := by simp
  calc (2 ^ n - 2 ^ d) ^ d
      ≤ ∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i) := hnum
    _ = (rankDFlats n d).ncard * (∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i)) :=
        (ncard_rankDFlats_mul_prod_eq_prod hd).symm
    _ ≤ (rankDFlats n d).ncard * (2 ^ d) ^ d := Nat.mul_le_mul_left _ hden
    _ = (2 ^ d) ^ d * (rankDFlats n d).ncard := mul_comm _ _

/-- Intermediate real-valued lower bound from the proof of Lemma 4 (line 260): for `d ≤ n`,
`(((2 : ℝ) ^ n - (2 : ℝ) ^ d) / (2 : ℝ) ^ d) ^ d ≤ (rankDFlats n d).ncard`. -/
theorem pow_div_le_ncard_rankDFlats {n d : ℕ} (hd : d ≤ n) :
    (((2 : ℝ) ^ n - (2 : ℝ) ^ d) / (2 : ℝ) ^ d) ^ d ≤ ((rankDFlats n d).ncard : ℝ) := by
  have hpow_le : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hd
  have hnat := pow_sub_pow_le_pow_mul_ncard_rankDFlats hd
  have hreal : (((2 : ℝ) ^ n - (2 : ℝ) ^ d) ^ d : ℝ) ≤
      (((2 : ℝ) ^ d) ^ d : ℝ) * ((rankDFlats n d).ncard : ℝ) := by
    exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 4 (natural-number cleared-denominator form)**: if `d ≤ n / 2`,
then `2 ^ (d * n) ≤ 2 ^ (d ^ 2 + d) * (rankDFlats n d).ncard`. -/
theorem two_pow_le_two_pow_mul_ncard_rankDFlats {n d : ℕ} (hd : d ≤ n / 2) :
    2 ^ (d * n) ≤ 2 ^ (d ^ 2 + d) * (rankDFlats n d).ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [ncard_rankDFlats_eq_qBinom]
    simp
  · have h2d : d * 2 ≤ n := Nat.mul_le_of_le_div 2 d n hd
    have hdn : d ≤ n := by omega
    have hd1 : d + 1 ≤ n := by omega
    have hhalf : 2 ^ n ≤ 2 * (2 ^ n - 2 ^ d) := by
      have hle : 2 * 2 ^ d ≤ 2 ^ n := by
        calc 2 * 2 ^ d = 2 ^ (d + 1) := (pow_succ' 2 d).symm
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hd1
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      omega
    calc 2 ^ (d * n)
        = (2 ^ n) ^ d := by rw [← pow_mul, mul_comm d n]
      _ ≤ (2 * (2 ^ n - 2 ^ d)) ^ d := Nat.pow_le_pow_left hhalf d
      _ = 2 ^ d * (2 ^ n - 2 ^ d) ^ d := by rw [mul_pow]
      _ ≤ 2 ^ d * ((2 ^ d) ^ d * (rankDFlats n d).ncard) :=
          Nat.mul_le_mul_left (2 ^ d) (pow_sub_pow_le_pow_mul_ncard_rankDFlats hdn)
      _ = 2 ^ (d ^ 2 + d) * (rankDFlats n d).ncard := by
          rw [← mul_assoc, ← pow_mul, ← sq, ← pow_add, add_comm d (d ^ 2)]

/-- **Lemma 4**: if `d ≤ n / 2`, then the number of distinct rank-`d`
flats of `binaryMatroid n` is at least `2 ^ (d * n) / 2 ^ (d ^ 2 + d)`. -/
theorem two_pow_div_le_ncard_rankDFlats {n d : ℕ} (hd : d ≤ n / 2) :
    ((2 : ℝ) ^ (d * n)) / ((2 : ℝ) ^ (d ^ 2 + d)) ≤ ((rankDFlats n d).ncard : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h := two_pow_le_two_pow_mul_ncard_rankDFlats hd
  have hreal : ((2 : ℝ) ^ (d * n)) ≤ ((2 : ℝ) ^ (d ^ 2 + d)) * ((rankDFlats n d).ncard : ℝ) := by
    exact_mod_cast h
  linarith

/-- Real-division hypothesis form of Lemma 4 (`(d : ℝ) ≤ (n : ℝ) / 2`). -/
theorem two_pow_div_le_ncard_rankDFlats_real {n d : ℕ} (hd : (d : ℝ) ≤ (n : ℝ) / 2) :
    ((2 : ℝ) ^ (d * n)) / ((2 : ℝ) ^ (d ^ 2 + d)) ≤ ((rankDFlats n d).ncard : ℝ) := by
  apply two_pow_div_le_ncard_rankDFlats
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hreal : ((d * 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

end FlatCount

end Papers.arxiv_2206_12896
