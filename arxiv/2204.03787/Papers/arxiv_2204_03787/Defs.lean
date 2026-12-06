module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The Generalized Reciprocal Distance Matrix of Finite Simple Graphs

This module develops the foundational definitions, matrix identities, ordered reciprocal
transmissions, Harary index, and quadratic forms for the generalized reciprocal distance matrix
$RD_\alpha(G) = \alpha RT(G) + (1 - \alpha) RD(G)$ under standard Lean axioms.

## Main declarations

- **Reciprocal distance matrix, reciprocal transmissions, and Harary index**:
  `reciprocalDistMatrix`, `reciprocalTransmission`, `IsReciprocalTransmissionRegular`,
  `IsReciprocalTransmissionRegularGraph`, `sortedReciprocalTransmission`,
  `maxReciprocalTransmission`, `minReciprocalTransmission`, `hararyIndex`.
- **Reciprocal distance Laplacian, signless Laplacian, and convex combinations**:
  `reciprocalTransMatrix`, `reciprocalLapMatrix`, `reciprocalSignlessLapMatrix`,
  `genReciprocalDistMatrix`, together with row-sum, symmetry/Hermiticity, isomorphism-conjugation,
  and quadratic-form identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`):
- Section 1 (Lines 46–62): `reciprocalDistMatrix`, `reciprocalTransmission`,
  `IsReciprocalTransmissionRegular`, `IsReciprocalTransmissionRegularGraph`,
  `reciprocalTransMatrix`, `reciprocalLapMatrix`, `reciprocalSignlessLapMatrix`,
  `genReciprocalDistMatrix`.
- Section 3 (Lines 370, 387–397, 412, 584): `genReciprocalDistMatrix_sub_eq`,
  `sortedReciprocalTransmission`, `maxReciprocalTransmission`, `minReciprocalTransmission`,
  `genReciprocalDistMatrix_add_sub_one`, `hararyIndex`.
- Section 4 opening (Lines 604–615): `dotProduct_genReciprocalDistMatrix_mulVec`,
  `dotProduct_genReciprocalDistMatrix_sub`, `dotProduct_genReciprocalDistMatrix_sub_sym2`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_03787

/-! ### 1. Reciprocal Distance Matrix, Reciprocal Transmissions, and Harary Index -/

private lemma two_mul_sum_sym2 {V : Type*} [Fintype V] (f : V → V → ℝ)
    (hsym : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    2 * ∑ e : Sym2 V, Sym2.lift ⟨f, hsym⟩ e = ∑ u : V, ∑ v : V, f u v := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨f, hsym⟩
  have hg_diag : ∀ e : Sym2 V, e.IsDiag → g e = 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp he; exact hdiag u
  have hfilt : ∑ e : Sym2 V, g e =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), g e :=
    (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
      fun e _ hne h ↦ hne (hg_diag e h)).symm
  rw [hfilt, Finset.mul_sum, ← Fintype.sum_prod_type', ← Finset.univ_product_univ,
    ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag, f p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun p h ↦ by rw [(Finset.mem_diag.mp h).2, hdiag]
  rw [hdiag0, zero_add]
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      s(p.1, p.2) ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_isDiag_mk_of_mem_offDiag hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
    have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨And.right, fun h ↦
        ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm], h⟩⟩
    rw [hfib, Finset.sum_pair (by simp [hne])]
    dsimp only [g, Sym2.lift_mk]; rw [hsym b a, two_mul]

section ReciprocalDistanceAndTransmission

variable {V : Type*}

/-- The *reciprocal distance matrix* (or *Harary matrix*) $RD(G)$ of a simple graph `G`, whose
`(u, v)`-entry is `(G.dist u v : ℝ)⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalDistMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ((G.dist u v : ℝ))⁻¹

theorem reciprocalDistMatrix_def (G : SimpleGraph V) :
    reciprocalDistMatrix G = Matrix.of fun u v ↦ ((G.dist u v : ℝ))⁻¹ := by rfl
@[simp, grind =] theorem reciprocalDistMatrix_apply (G : SimpleGraph V) (u v : V) :
    reciprocalDistMatrix G u v = ((G.dist u v : ℝ))⁻¹ := by rfl
theorem reciprocalDistMatrix_apply_self (G : SimpleGraph V) (v : V) :
    reciprocalDistMatrix G v v = 0 := by simp

theorem reciprocalDistMatrix_apply_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    reciprocalDistMatrix G u v = 1 := by
  rw [reciprocalDistMatrix_apply, G.dist_eq_one_iff_adj.mpr h, Nat.cast_one, inv_one]

theorem reciprocalDistMatrix_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ reciprocalDistMatrix G u v := inv_nonneg.mpr (Nat.cast_nonneg _)

/-- In a connected simple graph, every off-diagonal entry of `reciprocalDistMatrix G` is positive.
-/
theorem Connected.reciprocalDistMatrix_pos_of_ne {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (huv : u ≠ v) : 0 < reciprocalDistMatrix G u v :=
  inv_pos.mpr (Nat.cast_pos.mpr (hG.pos_dist_of_ne huv))

@[simp] theorem reciprocalDistMatrix_bot : reciprocalDistMatrix (⊥ : SimpleGraph V) = 0 := by
  ext u v; simp [reciprocalDistMatrix_apply]
theorem isSymm_reciprocalDistMatrix (G : SimpleGraph V) : (reciprocalDistMatrix G).IsSymm := by
  ext u v; simp [Matrix.transpose_apply, G.dist_comm]
theorem isHermitian_reciprocalDistMatrix (G : SimpleGraph V) :
    (reciprocalDistMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reciprocalDistMatrix G)

/-- A graph isomorphism `e : G ≃g H` conjugates `reciprocalDistMatrix G` to
`reciprocalDistMatrix H`. -/
theorem reindex_reciprocalDistMatrix {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (reciprocalDistMatrix G).reindex e.toEquiv e.toEquiv = reciprocalDistMatrix H := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, reciprocalDistMatrix_apply,
    reciprocalDistMatrix_apply]
  have h := e.dist_eq (e.symm u) (e.symm v)
  change ((G.dist (e.symm u) (e.symm v) : ℝ))⁻¹ = ((H.dist u v : ℝ))⁻¹
  rw [e.apply_symm_apply, e.apply_symm_apply] at h; rw [h]

end ReciprocalDistanceAndTransmission

section TransmissionAndHarary

variable {V : Type*} [Fintype V]

/-- The *reciprocal transmission* $RTr_G(u) = \sum_v RD(G)_{u,v}$ of a vertex `u` in `G`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalTransmission (G : SimpleGraph V) (u : V) : ℝ :=
  ∑ v : V, reciprocalDistMatrix G u v

theorem reciprocalTransmission_def (G : SimpleGraph V) (u : V) :
    reciprocalTransmission G u = ∑ v : V, reciprocalDistMatrix G u v := by rfl

/-- Off-diagonal sum expression: `RTr_G(u) = ∑ v ∈ univ.erase u, 1 / d_G(u, v)`. -/
theorem reciprocalTransmission_eq_sum_erase [DecidableEq V] (G : SimpleGraph V) (u : V) :
    reciprocalTransmission G u = ∑ v ∈ Finset.univ.erase u, 1 / (G.dist u v : ℝ) := by
  rw [reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    reciprocalDistMatrix_apply_self, zero_add]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [reciprocalDistMatrix_apply, one_div]

theorem reciprocalTransmission_nonneg (G : SimpleGraph V) (u : V) :
    0 ≤ reciprocalTransmission G u :=
  Finset.sum_nonneg fun v _ ↦ reciprocalDistMatrix_nonneg G u v

theorem reciprocalTransmission_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (u : V) : reciprocalTransmission G u = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim v u, reciprocalDistMatrix_apply_self]

theorem Connected.reciprocalTransmission_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (u : V) : 0 < reciprocalTransmission G u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  exact lt_of_lt_of_le (Connected.reciprocalDistMatrix_pos_of_ne hG hvu.symm) <|
    Finset.single_le_sum (fun w _ ↦ reciprocalDistMatrix_nonneg G u w) (Finset.mem_univ v)

@[simp] theorem reciprocalTransmission_bot (u : V) :
    reciprocalTransmission (⊥ : SimpleGraph V) u = 0 := by simp [reciprocalTransmission_def]

theorem reciprocalTransmission_top_natCast (u : V) :
    reciprocalTransmission (⊤ : SimpleGraph V) u = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  classical
  rw [reciprocalTransmission_eq_sum_erase]
  have hterm : ∀ v ∈ Finset.univ.erase u,
      (1 : ℝ) / ((⊤ : SimpleGraph V).dist u v : ℝ) = 1 := fun v hv ↦ by
    rw [SimpleGraph.dist_top, ite_eq_right (fun h ↦ (Finset.mem_erase.mp hv).1 h.symm),
      Nat.cast_one, div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem reciprocalTransmission_top [Nonempty V] (u : V) :
    reciprocalTransmission (⊤ : SimpleGraph V) u = (Fintype.card V : ℝ) - 1 := by
  rw [reciprocalTransmission_top_natCast, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem Iso.reciprocalTransmission_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    reciprocalTransmission H (e u) = reciprocalTransmission G u := by
  refine (Fintype.sum_equiv e.toEquiv (fun v ↦ reciprocalDistMatrix G u v)
    (fun w ↦ reciprocalDistMatrix H (e u) w) fun v ↦ ?_).symm
  simp only [reciprocalDistMatrix_apply]
  exact congrArg (fun d : ℕ ↦ ((d : ℝ))⁻¹) (e.dist_eq u v).symm

/-- A finite simple graph `G` is *$r$-reciprocal transmission regular* if every vertex has
reciprocal transmission equal to `r`. -/
@[nolint defsWithUnderscore]
def IsReciprocalTransmissionRegular (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ v : V, reciprocalTransmission G v = r

theorem isReciprocalTransmissionRegular_def (G : SimpleGraph V) (r : ℝ) :
    IsReciprocalTransmissionRegular G r = ∀ v : V, reciprocalTransmission G v = r := by rfl
@[simp, grind =] theorem isReciprocalTransmissionRegular_iff (G : SimpleGraph V) (r : ℝ) :
    IsReciprocalTransmissionRegular G r ↔ ∀ v : V, reciprocalTransmission G v = r := by rfl

/-- A finite simple graph `G` is *reciprocal transmission regular* if there exists `r : ℝ` such
that every vertex has reciprocal transmission `r`. -/
@[nolint defsWithUnderscore]
def IsReciprocalTransmissionRegularGraph (G : SimpleGraph V) : Prop :=
  ∃ r : ℝ, IsReciprocalTransmissionRegular G r

theorem isReciprocalTransmissionRegularGraph_def (G : SimpleGraph V) :
    IsReciprocalTransmissionRegularGraph G = ∃ r : ℝ, IsReciprocalTransmissionRegular G r := by rfl
@[simp, grind =] theorem isReciprocalTransmissionRegularGraph_iff (G : SimpleGraph V) :
    IsReciprocalTransmissionRegularGraph G ↔ ∃ r : ℝ, ∀ v : V, reciprocalTransmission G v = r := by
  rfl

theorem isReciprocalTransmissionRegularGraph_iff_forall_eq [Nonempty V] (G : SimpleGraph V) :
    IsReciprocalTransmissionRegularGraph G ↔
      ∀ u v : V, reciprocalTransmission G u = reciprocalTransmission G v := by
  refine ⟨fun ⟨r, hr⟩ u v ↦ (hr u).trans (hr v).symm, fun h ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›; exact ⟨reciprocalTransmission G v₀, fun v ↦ h v v₀⟩

theorem Iso.isReciprocalTransmissionRegular_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℝ) :
    IsReciprocalTransmissionRegular G r ↔ IsReciprocalTransmissionRegular H r :=
  ⟨fun h w ↦ by
    have he := Iso.reciprocalTransmission_eq e (e.symm w)
    rw [e.apply_symm_apply] at he; exact he.trans (h (e.symm w)),
   fun h v ↦ (Iso.reciprocalTransmission_eq e v).symm.trans (h (e v))⟩

theorem Iso.isReciprocalTransmissionRegularGraph_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsReciprocalTransmissionRegularGraph G ↔ IsReciprocalTransmissionRegularGraph H :=
  exists_congr fun r ↦ Iso.isReciprocalTransmissionRegular_iff e r

/-- The *Harary index* $H(G) = (\sum_u RTr_G(u)) / 2$ of a finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def hararyIndex (G : SimpleGraph V) : ℝ :=
  (∑ u : V, reciprocalTransmission G u) / 2

theorem hararyIndex_def (G : SimpleGraph V) :
    hararyIndex G = (∑ u : V, reciprocalTransmission G u) / 2 := by rfl
theorem two_mul_hararyIndex (G : SimpleGraph V) :
    2 * hararyIndex G = ∑ u : V, reciprocalTransmission G u := mul_div_cancel₀ _ two_ne_zero

/-- Unordered-pair formula for the Harary index as a sum over `Sym2 V`. -/
theorem hararyIndex_eq_sum_sym2 (G : SimpleGraph V) :
    hararyIndex G =
      ∑ e : Sym2 V,
        e.lift ⟨fun u v ↦ reciprocalDistMatrix G u v,
          fun u v ↦ by simp [reciprocalDistMatrix_apply, G.dist_comm]⟩ := by
  have h2 := two_mul_sum_sym2 (fun u v ↦ reciprocalDistMatrix G u v)
    (fun u v ↦ by simp [reciprocalDistMatrix_apply, G.dist_comm])
    (reciprocalDistMatrix_apply_self G)
  have hsum : ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v = 2 * hararyIndex G := by
    simp only [← reciprocalTransmission_def, two_mul_hararyIndex]
  linarith

theorem hararyIndex_nonneg (G : SimpleGraph V) : 0 ≤ hararyIndex G :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ reciprocalTransmission_nonneg G u) zero_le_two

theorem Iso.hararyIndex_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : hararyIndex G = hararyIndex H := by
  rw [hararyIndex_def, hararyIndex_def]; congr 1
  exact Fintype.sum_equiv e.toEquiv (reciprocalTransmission G) (reciprocalTransmission H)
    fun u ↦ (Iso.reciprocalTransmission_eq e u).symm

/-- Maximum vertex reciprocal transmission $RTr_1(G)$ on a nonempty finite graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def maxReciprocalTransmission [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (reciprocalTransmission G)
/-- Minimum vertex reciprocal transmission $RTr_n(G)$ on a nonempty finite graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def minReciprocalTransmission [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (reciprocalTransmission G)

theorem maxReciprocalTransmission_def [Nonempty V] (G : SimpleGraph V) :
    maxReciprocalTransmission G =
      Finset.univ.sup' Finset.univ_nonempty (reciprocalTransmission G) := by rfl
theorem minReciprocalTransmission_def [Nonempty V] (G : SimpleGraph V) :
    minReciprocalTransmission G =
      Finset.univ.inf' Finset.univ_nonempty (reciprocalTransmission G) := by rfl
theorem le_maxReciprocalTransmission [Nonempty V] (G : SimpleGraph V) (u : V) :
    reciprocalTransmission G u ≤ maxReciprocalTransmission G :=
  Finset.le_sup' (reciprocalTransmission G) (Finset.mem_univ u)
theorem minReciprocalTransmission_le [Nonempty V] (G : SimpleGraph V) (u : V) :
    minReciprocalTransmission G ≤ reciprocalTransmission G u :=
  Finset.inf'_le (reciprocalTransmission G) (Finset.mem_univ u)

theorem minReciprocalTransmission_le_maxReciprocalTransmission [Nonempty V] (G : SimpleGraph V) :
    minReciprocalTransmission G ≤ maxReciprocalTransmission G := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (minReciprocalTransmission_le G u).trans (le_maxReciprocalTransmission G u)

theorem exists_eq_maxReciprocalTransmission [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, reciprocalTransmission G u = maxReciprocalTransmission G := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (reciprocalTransmission G)
  exact ⟨u, hu.symm⟩
theorem exists_eq_minReciprocalTransmission [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, reciprocalTransmission G u = minReciprocalTransmission G := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (reciprocalTransmission G)
  exact ⟨u, hu.symm⟩

theorem minReciprocalTransmission_eq_maxReciprocalTransmission_iff [Nonempty V]
    (G : SimpleGraph V) :
    minReciprocalTransmission G = maxReciprocalTransmission G ↔
      IsReciprocalTransmissionRegularGraph G := by
  rw [isReciprocalTransmissionRegularGraph_iff_forall_eq]
  refine ⟨fun heq u v ↦ by
    linarith [minReciprocalTransmission_le G u, le_maxReciprocalTransmission G u,
      minReciprocalTransmission_le G v, le_maxReciprocalTransmission G v], fun hall ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_eq_minReciprocalTransmission G
  obtain ⟨v, hv⟩ := exists_eq_maxReciprocalTransmission G
  rw [← hu, ← hv, hall u v]

theorem Iso.maxReciprocalTransmission_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxReciprocalTransmission G = maxReciprocalTransmission H := by
  refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ ?_) (Finset.sup'_le _ _ fun w _ ↦ ?_)
  · rw [← Iso.reciprocalTransmission_eq e u]; exact le_maxReciprocalTransmission H (e u)
  · have h := Iso.reciprocalTransmission_eq e (e.symm w)
    rw [e.apply_symm_apply] at h; rw [h]; exact le_maxReciprocalTransmission G (e.symm w)

theorem Iso.minReciprocalTransmission_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minReciprocalTransmission G = minReciprocalTransmission H := by
  refine le_antisymm (Finset.le_inf' _ _ fun w _ ↦ ?_) (Finset.le_inf' _ _ fun u _ ↦ ?_)
  · have h := Iso.reciprocalTransmission_eq e (e.symm w)
    rw [e.apply_symm_apply] at h; rw [h]; exact minReciprocalTransmission_le G (e.symm w)
  · rw [← Iso.reciprocalTransmission_eq e u]; exact minReciprocalTransmission_le H (e u)

end TransmissionAndHarary

/-! ### 2. Matrices `RT(G)`, `RL(G)`, `RQ(G)`, `RD_α(G)`, Ordered Transmissions, and Quadratics -/

section MatricesAndQuadratics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The diagonal matrix $RT(G)$ of vertex reciprocal transmissions of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalTransMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (reciprocalTransmission G)

theorem reciprocalTransMatrix_def (G : SimpleGraph V) :
    reciprocalTransMatrix G = Matrix.diagonal (reciprocalTransmission G) := by rfl
@[simp, grind =] theorem reciprocalTransMatrix_apply_self (G : SimpleGraph V) (v : V) :
    reciprocalTransMatrix G v v = reciprocalTransmission G v := by simp [reciprocalTransMatrix_def]
@[simp, grind =] theorem reciprocalTransMatrix_apply_ne (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    reciprocalTransMatrix G u v = 0 := by simp [reciprocalTransMatrix_def, h]
theorem isSymm_reciprocalTransMatrix (G : SimpleGraph V) : (reciprocalTransMatrix G).IsSymm :=
  Matrix.diagonal_transpose _
theorem isHermitian_reciprocalTransMatrix (G : SimpleGraph V) :
    (reciprocalTransMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reciprocalTransMatrix G)

/-- The reciprocal transmissions of `G` arranged in nonincreasing order
$RTr_1(G) \ge RTr_2(G) \ge \dots \ge RTr_n(G)$, defined as the sorted eigenvalues of `RT(G)`. -/
@[nolint defsWithUnderscore]
noncomputable def sortedReciprocalTransmission (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℝ := (isHermitian_reciprocalTransMatrix G).eigenvalues₀

theorem sortedReciprocalTransmission_def (G : SimpleGraph V) :
    sortedReciprocalTransmission G = (isHermitian_reciprocalTransMatrix G).eigenvalues₀ := by rfl
theorem sortedReciprocalTransmission_antitone (G : SimpleGraph V) :
    Antitone (sortedReciprocalTransmission G) :=
  (isHermitian_reciprocalTransMatrix G).eigenvalues₀_antitone
theorem charpoly_reciprocalTransMatrix (G : SimpleGraph V) :
    (reciprocalTransMatrix G).charpoly =
      ∏ v : V, (Polynomial.X - Polynomial.C (reciprocalTransmission G v)) := by
  rw [reciprocalTransMatrix_def, Matrix.charpoly_diagonal]

theorem multiset_sortedReciprocalTransmission (G : SimpleGraph V) :
    Multiset.map (sortedReciprocalTransmission G) Finset.univ.val =
      Finset.univ.val.map (reciprocalTransmission G) := by
  have h := (isHermitian_reciprocalTransMatrix G).roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h
  rw [sortedReciprocalTransmission_def, ← h, charpoly_reciprocalTransMatrix,
    ← Multiset.map_id (Finset.univ.val.map (reciprocalTransmission G)),
    Finset.prod_eq_multiset_prod,
    show Multiset.map (fun v : V ↦ Polynomial.X - Polynomial.C (reciprocalTransmission G v))
        Finset.univ.val =
      (Finset.univ.val.map (reciprocalTransmission G)).map
        fun r : ℝ ↦ Polynomial.X - Polynomial.C r by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_id]

theorem exists_reciprocalTransmission_eq_sorted (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    ∃ v : V, reciprocalTransmission G v = sortedReciprocalTransmission G i := by
  have hmem : sortedReciprocalTransmission G i ∈
      Multiset.map (sortedReciprocalTransmission G) Finset.univ.val :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [multiset_sortedReciprocalTransmission] at hmem
  obtain ⟨v, -, hv⟩ := Multiset.mem_map.mp hmem; exact ⟨v, hv⟩

theorem exists_sortedReciprocalTransmission_eq (G : SimpleGraph V) (v : V) :
    ∃ i : Fin (Fintype.card V), sortedReciprocalTransmission G i = reciprocalTransmission G v := by
  have hmem : reciprocalTransmission G v ∈ Finset.univ.val.map (reciprocalTransmission G) :=
    Multiset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
  rw [← multiset_sortedReciprocalTransmission] at hmem
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem; exact ⟨i, hi⟩

theorem sortedReciprocalTransmission_zero_eq_max [Nonempty V] (G : SimpleGraph V) :
    sortedReciprocalTransmission G ⟨0, Fintype.card_pos⟩ = maxReciprocalTransmission G := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun v _ ↦ ?_)
  · obtain ⟨v, hv⟩ := exists_reciprocalTransmission_eq_sorted G ⟨0, Fintype.card_pos⟩
    exact hv ▸ le_maxReciprocalTransmission G v
  · obtain ⟨i, hi⟩ := exists_sortedReciprocalTransmission_eq G v
    exact hi ▸ sortedReciprocalTransmission_antitone G (Fin.zero_le i)

theorem sortedReciprocalTransmission_last_eq_min [Nonempty V] (G : SimpleGraph V) :
    sortedReciprocalTransmission G
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      minReciprocalTransmission G := by
  refine le_antisymm (Finset.le_inf' _ _ fun v _ ↦ ?_) ?_
  · obtain ⟨i, hi⟩ := exists_sortedReciprocalTransmission_eq G v
    exact hi ▸ sortedReciprocalTransmission_antitone G
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
  · obtain ⟨v, hv⟩ := exists_reciprocalTransmission_eq_sorted G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    exact hv ▸ minReciprocalTransmission_le G v

/-- The *reciprocal distance Laplacian matrix* $RL(G) = RT(G) - RD(G)$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalLapMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  reciprocalTransMatrix G - reciprocalDistMatrix G

theorem reciprocalLapMatrix_def (G : SimpleGraph V) :
    reciprocalLapMatrix G = reciprocalTransMatrix G - reciprocalDistMatrix G := by rfl
@[simp, grind =] theorem reciprocalLapMatrix_apply_self (G : SimpleGraph V) (v : V) :
    reciprocalLapMatrix G v v = reciprocalTransmission G v := by simp [reciprocalLapMatrix_def]
@[simp, grind =] theorem reciprocalLapMatrix_apply_ne (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    reciprocalLapMatrix G u v = -reciprocalDistMatrix G u v := by simp [reciprocalLapMatrix_def, h]
theorem isSymm_reciprocalLapMatrix (G : SimpleGraph V) : (reciprocalLapMatrix G).IsSymm :=
  (isSymm_reciprocalTransMatrix G).sub (isSymm_reciprocalDistMatrix G)
theorem isHermitian_reciprocalLapMatrix (G : SimpleGraph V) :
    (reciprocalLapMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reciprocalLapMatrix G)

/-- The *reciprocal distance signless Laplacian matrix* $RQ(G) = RT(G) + RD(G)$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalSignlessLapMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  reciprocalTransMatrix G + reciprocalDistMatrix G

theorem reciprocalSignlessLapMatrix_def (G : SimpleGraph V) :
    reciprocalSignlessLapMatrix G = reciprocalTransMatrix G + reciprocalDistMatrix G := by rfl
@[simp, grind =] theorem reciprocalSignlessLapMatrix_apply_self (G : SimpleGraph V) (v : V) :
    reciprocalSignlessLapMatrix G v v = reciprocalTransmission G v := by
  simp [reciprocalSignlessLapMatrix_def]
@[simp, grind =] theorem reciprocalSignlessLapMatrix_apply_ne (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) :
    reciprocalSignlessLapMatrix G u v = reciprocalDistMatrix G u v := by
  simp [reciprocalSignlessLapMatrix_def, h]
theorem isSymm_reciprocalSignlessLapMatrix (G : SimpleGraph V) :
    (reciprocalSignlessLapMatrix G).IsSymm :=
  (isSymm_reciprocalTransMatrix G).add (isSymm_reciprocalDistMatrix G)
theorem isHermitian_reciprocalSignlessLapMatrix (G : SimpleGraph V) :
    (reciprocalSignlessLapMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reciprocalSignlessLapMatrix G)

theorem reciprocalSignlessLapMatrix_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ reciprocalSignlessLapMatrix G u v := by
  by_cases h : u = v
  · subst h; simp [reciprocalTransmission_nonneg]
  · simp [h]

/-- The *generalized reciprocal distance matrix* $RD_\alpha(G) = \alpha RT(G) + (1 - \alpha) RD(G)$
of a finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def genReciprocalDistMatrix (α : ℝ) (G : SimpleGraph V) : Matrix V V ℝ :=
  α • reciprocalTransMatrix G + (1 - α) • reciprocalDistMatrix G

theorem genReciprocalDistMatrix_def (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistMatrix α G =
      α • reciprocalTransMatrix G + (1 - α) • reciprocalDistMatrix G := by rfl
@[simp, grind =] theorem genReciprocalDistMatrix_apply_self (α : ℝ) (G : SimpleGraph V) (v : V) :
    genReciprocalDistMatrix α G v v = α * reciprocalTransmission G v := by
  simp [genReciprocalDistMatrix_def]
@[simp, grind =] theorem genReciprocalDistMatrix_apply_ne (α : ℝ) (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) :
    genReciprocalDistMatrix α G u v = (1 - α) * reciprocalDistMatrix G u v := by
  simp [genReciprocalDistMatrix_def, h]

theorem isSymm_genReciprocalDistMatrix (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistMatrix α G).IsSymm := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp [Matrix.transpose_apply, h, Ne.symm h, G.dist_comm]
theorem isHermitian_genReciprocalDistMatrix (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistMatrix α G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_genReciprocalDistMatrix α G)

theorem genReciprocalDistMatrix_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V)
    (u v : V) : 0 ≤ genReciprocalDistMatrix α G u v := by
  by_cases h : u = v
  · subst h; rw [genReciprocalDistMatrix_apply_self]
    exact mul_nonneg hα0 (reciprocalTransmission_nonneg G u)
  · rw [genReciprocalDistMatrix_apply_ne α G h]
    exact mul_nonneg (sub_nonneg.mpr hα1) (reciprocalDistMatrix_nonneg G u v)

@[simp] theorem genReciprocalDistMatrix_bot (α : ℝ) :
    genReciprocalDistMatrix α (⊥ : SimpleGraph V) = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]
@[simp] theorem genReciprocalDistMatrix_zero (G : SimpleGraph V) :
    genReciprocalDistMatrix 0 G = reciprocalDistMatrix G := by simp [genReciprocalDistMatrix_def]
@[simp] theorem genReciprocalDistMatrix_one (G : SimpleGraph V) :
    genReciprocalDistMatrix 1 G = reciprocalTransMatrix G := by simp [genReciprocalDistMatrix_def]
theorem two_smul_genReciprocalDistMatrix_half (G : SimpleGraph V) :
    (2 : ℝ) • genReciprocalDistMatrix (1 / 2) G = reciprocalSignlessLapMatrix G := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp [h]; ring
theorem genReciprocalDistMatrix_half (G : SimpleGraph V) :
    genReciprocalDistMatrix (1 / 2) G = (1 / 2 : ℝ) • reciprocalSignlessLapMatrix G := by
  rw [← two_smul_genReciprocalDistMatrix_half G, smul_smul]; norm_num
theorem genReciprocalDistMatrix_add_sub_one (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistMatrix α G + genReciprocalDistMatrix (1 - α) G =
      reciprocalSignlessLapMatrix G := by
  ext u v; by_cases h : u = v
  · subst h; simp; ring
  · simp [h]; ring
theorem genReciprocalDistMatrix_sub_eq (α β : ℝ) (G : SimpleGraph V) :
    genReciprocalDistMatrix α G - genReciprocalDistMatrix β G =
      (α - β) • reciprocalLapMatrix G := by
  ext u v; by_cases h : u = v
  · subst h; simp; ring
  · simp [h]; ring

theorem sum_genReciprocalDistMatrix_row (α : ℝ) (G : SimpleGraph V) (u : V) :
    ∑ v : V, genReciprocalDistMatrix α G u v = reciprocalTransmission G u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), genReciprocalDistMatrix_apply_self]
  have hoff : ∑ v ∈ Finset.univ.erase u, genReciprocalDistMatrix α G u v =
      (1 - α) * ∑ v ∈ Finset.univ.erase u, reciprocalDistMatrix G u v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦
      genReciprocalDistMatrix_apply_ne α G (Finset.mem_erase.mp hv).1.symm
  have herase : ∑ v ∈ Finset.univ.erase u, reciprocalDistMatrix G u v =
      reciprocalTransmission G u := by
    rw [reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      reciprocalDistMatrix_apply_self, zero_add]
  rw [hoff, herase]; ring

theorem genReciprocalDistMatrix_mulVec_const (α : ℝ) (G : SimpleGraph V) (c : ℝ) (u : V) :
    (genReciprocalDistMatrix α G *ᵥ Function.const V c) u = c * reciprocalTransmission G u := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [Function.const_apply]
  rw [← Finset.sum_mul, sum_genReciprocalDistMatrix_row, mul_comm]

theorem trace_genReciprocalDistMatrix (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistMatrix α G).trace = 2 * α * hararyIndex G := by
  simp only [Matrix.trace, Matrix.diag_apply, genReciprocalDistMatrix_apply_self,
    ← Finset.mul_sum, ← two_mul_hararyIndex]; ring

theorem reindex_reciprocalTransMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (reciprocalTransMatrix G).reindex e.toEquiv e.toEquiv = reciprocalTransMatrix H := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change reciprocalTransMatrix G (e.symm u) (e.symm v) = reciprocalTransMatrix H u v
  by_cases huv : u = v
  · subst huv; simp only [reciprocalTransMatrix_apply_self]
    have h := (Iso.reciprocalTransmission_eq e (e.symm u)).symm
    rwa [e.apply_symm_apply] at h
  · rw [reciprocalTransMatrix_apply_ne G fun h ↦ huv (e.symm.injective h),
      reciprocalTransMatrix_apply_ne H huv]

theorem reindex_reciprocalLapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (reciprocalLapMatrix G).reindex e.toEquiv e.toEquiv = reciprocalLapMatrix H := by
  ext u v
  simpa only [reciprocalLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply] using congrArg₂ (· - ·)
      (congrFun (congrFun (reindex_reciprocalTransMatrix e) u) v)
      (congrFun (congrFun (reindex_reciprocalDistMatrix e) u) v)

theorem reindex_reciprocalSignlessLapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (reciprocalSignlessLapMatrix G).reindex e.toEquiv e.toEquiv =
      reciprocalSignlessLapMatrix H := by
  ext u v
  simpa only [reciprocalSignlessLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply] using congrArg₂ (· + ·)
      (congrFun (congrFun (reindex_reciprocalTransMatrix e) u) v)
      (congrFun (congrFun (reindex_reciprocalDistMatrix e) u) v)

theorem reindex_genReciprocalDistMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    (genReciprocalDistMatrix α G).reindex e.toEquiv e.toEquiv = genReciprocalDistMatrix α H := by
  ext u v
  simpa only [genReciprocalDistMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.smul_apply] using
      congrArg₂ (fun a b ↦ α • a + (1 - α) • b)
        (congrFun (congrFun (reindex_reciprocalTransMatrix e) u) v)
        (congrFun (congrFun (reindex_reciprocalDistMatrix e) u) v)

omit [DecidableEq V] in
private lemma dotProduct_symm_pair_sq (G : SimpleGraph V) (s : ℝ) (x : V → ℝ) :
    (∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u * (x u + s * x v))) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u + s * x v) ^ 2
        - ((s ^ 2 - 1) / 2) * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * x v ^ 2 := by
  have h2 : 2 * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u * (x u + s * x v)) =
      (∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u + s * x v) ^ 2) -
        (s ^ 2 - 1) * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * x v ^ 2 := by
    rw [two_mul]; conv_lhs => enter [2]; rw [Finset.sum_comm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show reciprocalDistMatrix G v u = reciprocalDistMatrix G u v by
      simp [reciprocalDistMatrix_apply, G.dist_comm]]; ring
  linarith

theorem reciprocalLapMatrix_mulVec_apply (G : SimpleGraph V) (x : V → ℝ) (u : V) :
    (reciprocalLapMatrix G *ᵥ x) u = ∑ v : V, reciprocalDistMatrix G u v * (x u - x v) := by
  rw [reciprocalLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, reciprocalTransMatrix_def,
    Matrix.mulVec_diagonal, reciprocalTransmission_def, Finset.sum_mul, Matrix.mulVec, dotProduct,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form identity: `x ⬝ᵥ (RL(G) *ᵥ x) = (1 / 2) * ∑ u, ∑ v, RD_{u,v} * (x u - x v) ^ 2`.
-/
theorem dotProduct_reciprocalLapMatrix_mulVec (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (reciprocalLapMatrix G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u - x v) ^ 2 := by
  have h := dotProduct_symm_pair_sq G (-1) x
  simp only [neg_one_sq, sub_self, zero_div, zero_mul, sub_zero, neg_one_mul,
    ← sub_eq_add_neg] at h
  refine (?_ : x ⬝ᵥ (reciprocalLapMatrix G *ᵥ x) = _).trans h
  simp only [dotProduct, reciprocalLapMatrix_mulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem posSemidef_reciprocalLapMatrix (G : SimpleGraph V) :
    (reciprocalLapMatrix G).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_reciprocalLapMatrix G) fun x ↦ ?_
  rw [star_trivial, dotProduct_reciprocalLapMatrix_mulVec]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (reciprocalDistMatrix_nonneg G u v) (sq_nonneg _))

/-- For a connected finite simple graph `G`, `RL(G) *ᵥ x = 0` iff `x` is constant. -/
theorem Connected.reciprocalLapMatrix_mulVec_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected)
    (x : V → ℝ) :
    reciprocalLapMatrix G *ᵥ x = 0 ↔ ∃ c : ℝ, x = Function.const V c := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; ext u; simp [reciprocalLapMatrix_mulVec_apply]⟩
  have hdot : x ⬝ᵥ (reciprocalLapMatrix G *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [dotProduct_reciprocalLapMatrix_mulVec] at hdot
  have hsum0 : ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u - x v) ^ 2 = 0 := by linarith
  have hterm : ∀ u v : V, reciprocalDistMatrix G u v * (x u - x v) ^ 2 = 0 := fun u v ↦ by
    have hu := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (reciprocalDistMatrix_nonneg G a b) (sq_nonneg _)).mp hsum0 u (Finset.mem_univ u)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (reciprocalDistMatrix_nonneg G u b) (sq_nonneg _)).mp hu v (Finset.mem_univ v)
  obtain ⟨v₀⟩ := hG.nonempty; refine ⟨x v₀, funext fun u ↦ ?_⟩
  by_cases huv : u = v₀
  · subst huv; rfl
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm u v₀)).resolve_left
      (Connected.reciprocalDistMatrix_pos_of_ne hG huv).ne'))

theorem reciprocalSignlessLapMatrix_mulVec_apply (G : SimpleGraph V) (x : V → ℝ) (u : V) :
    (reciprocalSignlessLapMatrix G *ᵥ x) u =
      ∑ v : V, reciprocalDistMatrix G u v * (x u + x v) := by
  rw [reciprocalSignlessLapMatrix_def, Matrix.add_mulVec, Pi.add_apply, reciprocalTransMatrix_def,
    Matrix.mulVec_diagonal, reciprocalTransmission_def, Finset.sum_mul, Matrix.mulVec, dotProduct,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form identity: `x ⬝ᵥ (RQ(G) *ᵥ x) = (1 / 2) * ∑ u, ∑ v, RD_{u,v} * (x u + x v) ^ 2`.
-/
theorem dotProduct_reciprocalSignlessLapMatrix_mulVec (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (reciprocalSignlessLapMatrix G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u + x v) ^ 2 := by
  have h := dotProduct_symm_pair_sq G 1 x
  simp only [one_pow, sub_self, zero_div, zero_mul, sub_zero, one_mul] at h
  refine (?_ : x ⬝ᵥ (reciprocalSignlessLapMatrix G *ᵥ x) = _).trans h
  simp only [dotProduct, reciprocalSignlessLapMatrix_mulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem posSemidef_reciprocalSignlessLapMatrix (G : SimpleGraph V) :
    (reciprocalSignlessLapMatrix G).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_reciprocalSignlessLapMatrix G) fun x ↦ ?_
  rw [star_trivial, dotProduct_reciprocalSignlessLapMatrix_mulVec]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (reciprocalDistMatrix_nonneg G u v) (sq_nonneg _))

theorem posSemidef_genReciprocalDistMatrix_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α)
    (G : SimpleGraph V) : (genReciprocalDistMatrix α G).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_genReciprocalDistMatrix α G) fun x ↦ ?_
  have hdecomp : genReciprocalDistMatrix α G =
      (1 / 2 : ℝ) • reciprocalSignlessLapMatrix G + (α - 1 / 2) • reciprocalLapMatrix G := by
    ext u v; by_cases h : u = v
    · subst h; simp; ring
    · simp [h]; ring
  rw [star_trivial, hdecomp, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_reciprocalSignlessLapMatrix_mulVec, dotProduct_reciprocalLapMatrix_mulVec]
  have hs1 : 0 ≤ ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u + x v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (reciprocalDistMatrix_nonneg G u v) (sq_nonneg _)
  have hs2 : 0 ≤ ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * (x u - x v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (reciprocalDistMatrix_nonneg G u v) (sq_nonneg _)
  nlinarith

/-- Full double-sum quadratic form of `genReciprocalDistMatrix α G`. -/
theorem dotProduct_genReciprocalDistMatrix_mulVec (α : ℝ) (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
      α * ∑ u : V, reciprocalTransmission G u * x u ^ 2 +
        (1 - α) * ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * x u * x v := by
  rw [genReciprocalDistMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  · simp only [dotProduct, reciprocalTransMatrix_def, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unordered-pair (`Sym2 V`) quadratic form of `genReciprocalDistMatrix α G`. -/
theorem dotProduct_genReciprocalDistMatrix_mulVec_sym2 (α : ℝ) (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
      α * ∑ u : V, reciprocalTransmission G u * x u ^ 2 +
        2 * (1 - α) *
          ∑ e : Sym2 V,
            e.lift ⟨fun u v ↦ reciprocalDistMatrix G u v * x u * x v,
              fun u v ↦ by
                dsimp only
                rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, G.dist_comm]
                ring⟩ := by
  have h2 := two_mul_sum_sym2 (fun u v ↦ reciprocalDistMatrix G u v * x u * x v)
    (fun u v ↦ by
      rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, G.dist_comm]; ring)
    (fun _ ↦ by simp)
  rw [dotProduct_genReciprocalDistMatrix_mulVec, ← h2]; ring

/-- Quadratic-form difference identity for two graphs `G'` and `G` on `V` (double-sum form). -/
theorem dotProduct_genReciprocalDistMatrix_sub (α : ℝ) (G' G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
      α * ∑ u : V, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 +
        (1 - α) * ∑ u : V, ∑ v : V,
          (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v := by
  rw [dotProduct_genReciprocalDistMatrix_mulVec α G', dotProduct_genReciprocalDistMatrix_mulVec α G]
  have h1 : ∑ u : V, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 =
      (∑ u : V, reciprocalTransmission G' u * x u ^ 2) -
        ∑ u : V, reciprocalTransmission G u * x u ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ u : V, ∑ v : V,
        (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v =
      (∑ u : V, ∑ v : V, reciprocalDistMatrix G' u v * x u * x v) -
        ∑ u : V, ∑ v : V, reciprocalDistMatrix G u v * x u * x v := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Unordered-pair (`Sym2 V`) quadratic-form difference identity for two graphs `G'` and `G` on `V`.
-/
theorem dotProduct_genReciprocalDistMatrix_sub_sym2 (α : ℝ) (G' G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
      α * ∑ u : V, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 +
        2 * (1 - α) *
          ∑ e : Sym2 V,
            e.lift ⟨fun u v ↦
              (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v,
              fun u v ↦ by
                dsimp only
                rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
                  reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
                  G'.dist_comm, G.dist_comm]; ring⟩ := by
  have h2 := two_mul_sum_sym2
    (fun u v ↦ (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v)
    (fun u v ↦ by
      rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
        reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
        G'.dist_comm, G.dist_comm]; ring)
    (fun _ ↦ by simp)
  rw [dotProduct_genReciprocalDistMatrix_sub, ← h2]; ring

end MatricesAndQuadratics

end Papers.arxiv_2204_03787
