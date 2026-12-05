module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.Multilinear
public import PaperLib.AlgebraicGeometry.Variety.FiberDimension
public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Topology.Constructible.Basic

/-!
# Upper Bounds on Generic Subrank

Existence, constructibility, dimension characterization, fiber-dimension upper bounds, and
polynomial-root upper bounds for generic subrank from Section 1.2 and Section 2 of Harm Derksen,
Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to
generic tensors* (`main-arxiv.tex`, `arXiv:2205.15168`), formalized
under standard Lean axioms.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Theorem 1.2 (`\label{thm:subrank-upper-3-tensor}`, lines 247–251 & 590–592):
  `genericSubrank3_sq_add_two_le`, `genericSubrank3_le_sqrt_real`,
  `genericSubrank3_le_floor_sqrt`, `genericSubrank3_le_natSqrt`, `genericSubrank3_three_le_two`,
  `genericSubrank3_rat_three_and_four`, `exists_zariskiOpen_coordSubrank_complex_three`.
- Theorem 1.5 (`\label{thm:subrank-upper-k-tensor}`, lines 296–302 & 597–611):
  `genericSubrank_pow_add_le_sum`, `genericSubrank_pow_le_sum`, `genericSubrank_le_rpow_sum_sub`,
  `genericSubrankK_le_rpow`.
- Proposition 2.1 (`\label{prop:gen-subrank-exists}`, lines 484–489 & 541–543):
  `isOffDiagSubtensor`, `not_isOffDiagSubtensor_diag`, `psiAmbientIndex`,
  `natCard_psiAmbientIndex`, `psiNonvanishingPoly`, `psiNonvanishingPoly_def`, `psiPolyMap`,
  `aeval_psiNonvanishingPoly`, `aeval_psiPolyMap`, `psiNonvanishingPoly_ne_zero`,
  `image_psiPolyMap_basicOpen_eq_coordSubrankLocus`, `isConstructible_coordSubrankLocus`,
  `isConstructible_coordSubrank_eq`, `coordSubrank_eq_of_isOpen_nonempty`,
  `eq_genericSubrank_of_isOpen_nonempty`, `exists_isOpen_nonempty_coordSubrank_eq_genericSubrank`,
  `exists_isOpen_nonempty_coordSubrank_eq_three`,
  `exists_isOpen_nonempty_coordSubrank_eq_genericSubrank3`.
- Lemma 2.2 (`\label{lem:Cr-as-image}`, lines 501–537 & 595): `psiParamMap`, `psiParamMap3`,
  `subrankSupportSpace_subset_coordSubrankLocus`, `range_psiParamMap_eq_coordSubrankLocus`,
  `range_psiParamMap3_eq_coordSubrankLocus`.
- Lemma 2.3 (`\label{lem:dimC-subrank}`, lines 547–553):
  `topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq_iff`,
  `isGreatest_topologicalKrullDim_zariskiClosure_coordSubrankLocus`,
  `topologicalKrullDim_coordSubrankLocus_eq_iff`,
  `isGreatest_topologicalKrullDim_coordSubrankLocus`,
  `genericSubrank_eq_sSup_topologicalKrullDim`,
  `topologicalKrullDim_coordSubrankLocus_three_eq_iff`,
  `isGreatest_topologicalKrullDim_coordSubrankLocus_three`,
  `genericSubrank3_eq_sSup_topologicalKrullDim`.
- Proposition 2.4 (`\label{prop:dim-upper}`, lines 559–587 & 598–601):
  `topologicalKrullDim_coordSubrankLocus_add_le`,
  `topologicalKrullDim_zariskiClosure_coordSubrankLocus_add_le`,
  `existsUnique_nat_topologicalKrullDim_coordSubrankLocus`,
  `existsUnique_nat_topologicalKrullDim_zariskiClosure_coordSubrankLocus`,
  `coordSubrankLocus_dim_int_identity`, `coordSubrankLocus_dim_int_identity_three`,
  `topologicalKrullDim_coordSubrankLocus_le_int`,
  `topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_int`,
  `topologicalKrullDim_coordSubrankLocus_three_le_int`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

/-! ### Basis-change parametrization $\psi_r$ of $\mathcal{C}_r$ -/

/-- Basis-change parametrization `(∏_i GL_{n_i}(K)) × X_r → K^{n_1, ..., n_k}`. -/
noncomputable def psiParamMap (K : Type*) [Field K] {ι : Type*} [Finite ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) :
    (∀ i, GL (Fin (n i)) K) × subrankSupportSpace K n r hr → ((∀ i, Fin (n i)) → K) :=
  fun p ↦ glPiAction K p.1 p.2.1

theorem psiParamMap_def (K : Type*) [Field K] {ι : Type*} [Finite ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : psiParamMap K n r hr = fun p ↦ glPiAction K p.1 p.2.1 := by rfl
@[simp, grind =] theorem psiParamMap_apply {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (p : (∀ i, GL (Fin (n i)) K) × subrankSupportSpace K n r hr) :
    psiParamMap K n r hr p = glPiAction K p.1 p.2.1 := by rfl

/-- Equidimensional `3`-tensor specialization `GL_n × GL_n × GL_n × X_r → K^{n, n, n}`. -/
noncomputable def psiParamMap3 (K : Type*) [Field K] (n r : ℕ) (hr : r ≤ n) :
    GL (Fin n) K × GL (Fin n) K × GL (Fin n) K ×
      subrankSupportSpace K (fun _ : Fin 3 ↦ n) r (fun _ ↦ hr) → ((Fin 3 → Fin n) → K) :=
  fun p ↦ glPiAction K ![p.1, p.2.1, p.2.2.1] p.2.2.2.1

theorem psiParamMap3_def (K : Type*) [Field K] (n r : ℕ) (hr : r ≤ n) :
    psiParamMap3 K n r hr = fun p ↦ glPiAction K ![p.1, p.2.1, p.2.2.1] p.2.2.2.1 := by rfl
@[simp, grind =] theorem psiParamMap3_apply {K : Type*} [Field K] {n r : ℕ} {hr : r ≤ n}
    (p : GL (Fin n) K × GL (Fin n) K × GL (Fin n) K ×
      subrankSupportSpace K (fun _ : Fin 3 ↦ n) r (fun _ ↦ hr)) :
    psiParamMap3 K n r hr p = glPiAction K ![p.1, p.2.1, p.2.2.1] p.2.2.2.1 := by rfl

/-- Every tensor in the support space `X_r` has coordinate subrank at least `r`. -/
theorem subrankSupportSpace_subset_coordSubrankLocus {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    subrankSupportSpace K n r hr ⊆ coordSubrankLocus K n r := fun T hT ↦
  (mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr T).mpr
    ⟨1, T, hT, by simp⟩

/-- The image of `psiParamMap` is `coordSubrankLocus K n r`. -/
theorem range_psiParamMap_eq_coordSubrankLocus {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    Set.range (psiParamMap K n r hr) = coordSubrankLocus K n r := by
  ext T; rw [Set.mem_range,
    mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
  exact ⟨fun ⟨⟨A, S, hS⟩, h⟩ ↦ ⟨A, S, hS, h⟩, fun ⟨A, S, hS, h⟩ ↦ ⟨(A, ⟨S, hS⟩), h⟩⟩

/-- The image of `psiParamMap3` is the `3`-tensor locus `coordSubrankLocus K (fun _ ↦ n) r`. -/
theorem range_psiParamMap3_eq_coordSubrankLocus {K : Type*} [Field K] {n r : ℕ} (hr : r ≤ n) :
    Set.range (psiParamMap3 K n r hr) = coordSubrankLocus K (fun _ : Fin 3 ↦ n) r := by
  rw [← range_psiParamMap_eq_coordSubrankLocus (by decide : 2 ≤ Fintype.card (Fin 3)) fun _ ↦ hr]
  ext T; refine ⟨fun ⟨⟨A, B, C, S⟩, h⟩ ↦ ⟨(![A, B, C], S), h⟩, fun ⟨⟨g, S⟩, h⟩ ↦ ?_⟩
  refine ⟨(g 0, g 1, g 2, S), ?_⟩
  have hg : (![g 0, g 1, g 2] : Fin 3 → GL (Fin n) K) = g := by ext i; fin_cases i <;> rfl
  simpa [hg] using h

/-! ### Affine basic-open model, constructibility, and generic subrank existence -/

/-- Off-diagonal indices inside `[r]^ι`: every slot is `< r` and the tuple is non-constant. -/
def isOffDiagSubtensor {ι : Type*} (n : ι → ℕ) (r : ℕ) (x : ∀ i, Fin (n i)) : Prop :=
  (∀ i, (x i : ℕ) < r) ∧ ¬ ∃ a : Fin r, ∀ i, (x i : ℕ) = a

theorem isOffDiagSubtensor_def {ι : Type*} (n : ι → ℕ) (r : ℕ) (x : ∀ i, Fin (n i)) :
    isOffDiagSubtensor n r x = ((∀ i, (x i : ℕ) < r) ∧ ¬ ∃ a : Fin r, ∀ i, (x i : ℕ) = a) := by
  rfl
@[simp, grind =] theorem isOffDiagSubtensor_iff {ι : Type*} {n : ι → ℕ} {r : ℕ}
    {x : ∀ i, Fin (n i)} :
    isOffDiagSubtensor n r x ↔ (∀ i, (x i : ℕ) < r) ∧ ¬ ∃ a : Fin r, ∀ i, (x i : ℕ) = a := by rfl

theorem not_isOffDiagSubtensor_diag {ι : Type*} {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (a : Fin r) : ¬ isOffDiagSubtensor n r (fun i ↦ Fin.castLE (hr i) a) :=
  fun h ↦ h.2 ⟨a, fun _ ↦ rfl⟩

/-- Ambient coordinate index type for the affine polynomial parametrization of `psiParamMap`. -/
abbrev psiAmbientIndex {ι : Type*} (n : ι → ℕ) (r : ℕ) : Type _ :=
  (Σ i : ι, Fin (n i) × Fin (n i)) ⊕ {x : ∀ i, Fin (n i) // ¬ isOffDiagSubtensor n r x}

private lemma isOffDiagSubtensor_iff_exists {ι : Type*} [Nonempty ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (y : ∀ i, Fin (n i)) :
    isOffDiagSubtensor n r y ↔
      ∃ x : ι → Fin r, ¬(∀ i j, x i = x j) ∧ y = fun i ↦ Fin.castLE (hr i) (x i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun ⟨hlt, hnd⟩ ↦ ⟨fun i ↦ ⟨(y i : ℕ), hlt i⟩, fun hall ↦ hnd ⟨⟨(y i₀ : ℕ), hlt i₀⟩,
    fun i ↦ congrArg Fin.val (hall i i₀)⟩, funext fun _ ↦ Fin.ext rfl⟩, ?_⟩
  rintro ⟨x, hneq, rfl⟩
  exact ⟨fun i ↦ (x i).isLt, fun ⟨a, ha⟩ ↦ hneq fun i j ↦ Fin.ext ((ha i).trans (ha j).symm)⟩

/-- Cardinality `(∑_i n_i^2) + ((∏_i n_i) - r^|ι| + r)` of `psiAmbientIndex n r`. -/
theorem natCard_psiAmbientIndex {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    Nat.card (psiAmbientIndex n r) =
      (∑ i : ι, n i ^ 2) + ((∏ i : ι, n i) - r ^ Fintype.card ι + r) := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [psiAmbientIndex, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_subtype_compl]
  have hleft : Fintype.card (Σ i : ι, Fin (n i) × Fin (n i)) = ∑ i : ι, n i ^ 2 := by
    simp [Fintype.card_sigma, sq]
  have heq1 : Fintype.card {x : ∀ i, Fin (n i) // isOffDiagSubtensor n r x} =
      Fintype.card {z : ι → Fin r // ¬ ∃ a : Fin r, ∀ i, z i = a} := Fintype.card_congr
    { toFun := fun x ↦ ⟨fun i ↦ ⟨x.1 i, x.2.1 i⟩,
        fun ⟨a, ha⟩ ↦ x.2.2 ⟨a, fun i ↦ congrArg Fin.val (ha i)⟩⟩
      invFun := fun z ↦ ⟨fun i ↦ Fin.castLE (hr i) (z.1 i),
        fun i ↦ (z.1 i).isLt, fun ⟨a, ha⟩ ↦ z.2 ⟨a, fun i ↦ Fin.ext (ha i)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl) }
  have heq2 : Fintype.card {z : ι → Fin r // ∃ a : Fin r, ∀ i, z i = a} = r := by
    simpa using Fintype.card_congr
      { toFun := fun z : {z : ι → Fin r // ∃ a : Fin r, ∀ i, z i = a} ↦ z.1 i₀
        invFun := fun a ↦ ⟨fun _ ↦ a, a, fun _ ↦ rfl⟩
        left_inv := fun ⟨z, _, ha⟩ ↦ Subtype.ext (funext fun i ↦ (ha i₀).trans (ha i).symm)
        right_inv := fun _ ↦ rfl }
  rw [hleft, heq1, Fintype.card_subtype_compl, heq2]
  have hr_pow : r ≤ r ^ Fintype.card ι := by
    rcases eq_or_ne r 0 with rfl | hr0; · simp
    exact (pow_one r).symm.trans_le (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr0) (by omega))
  have hpow_prod : r ^ Fintype.card ι ≤ ∏ i : ι, n i := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ ↦ r) fun i _ ↦ hr i
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; omega

/-- Nonvanishing polynomial `(∏_i det(A_i)) * (∏_a Y_{a, ..., a})` cutting out the open domain. -/
noncomputable def psiNonvanishingPoly (K : Type*) [CommRing K] {ι : Type*} [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) : MvPolynomial (psiAmbientIndex n r) K :=
  (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦ MvPolynomial.X (Sum.inl ⟨i, a, b⟩)).det) *
    (∏ a : Fin r,
      MvPolynomial.X (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, not_isOffDiagSubtensor_diag hr a⟩))

theorem psiNonvanishingPoly_def (K : Type*) [CommRing K] {ι : Type*} [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    psiNonvanishingPoly K hr =
      (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦ MvPolynomial.X (Sum.inl ⟨i, a, b⟩)).det) *
        (∏ a : Fin r, MvPolynomial.X
          (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, not_isOffDiagSubtensor_diag hr a⟩)) := by rfl

/-- Polynomial map evaluating `(⨂_i A_i) • Y` from `psiAmbientIndex n r` to `(∀ i, Fin (n i))`. -/
noncomputable def psiPolyMap (K : Type*) [CommRing K] {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (r : ℕ) : (∀ i, Fin (n i)) → MvPolynomial (psiAmbientIndex n r) K :=
  fun x ↦
    let _ : DecidableEq ι := Classical.decEq ι
    ∑ y : ∀ i, Fin (n i), (∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, x i, y i⟩)) *
      @dite _ (isOffDiagSubtensor n r y) (Classical.dec _)
        (fun _ ↦ 0) (fun hy ↦ MvPolynomial.X (Sum.inr ⟨y, hy⟩))

theorem aeval_psiNonvanishingPoly {K ι : Type*} [CommRing K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (u : psiAmbientIndex n r → K) :
    MvPolynomial.aeval u (psiNonvanishingPoly K hr) =
      (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦ u (Sum.inl ⟨i, a, b⟩)).det) *
        (∏ a : Fin r,
          u (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, not_isOffDiagSubtensor_diag hr a⟩)) := by
  rw [psiNonvanishingPoly, map_mul, map_prod, map_prod]; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (MvPolynomial.aeval u).toRingHom _ = _
    rw [RingHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun _ _ ↦ by simp)
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp

theorem aeval_psiPolyMap {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (u : psiAmbientIndex n r → K) (x : ∀ i, Fin (n i)) :
    MvPolynomial.aeval u (psiPolyMap K n r x) =
      ∑ y : ∀ i, Fin (n i), (∏ i : ι, u (Sum.inl ⟨i, x i, y i⟩)) *
        @dite _ (isOffDiagSubtensor n r y) (Classical.dec _)
          (fun _ ↦ 0) (fun hy ↦ u (Sum.inr ⟨y, hy⟩)) := by
  have hsum : psiPolyMap K n r x = ∑ y : ∀ i, Fin (n i),
      (∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, x i, y i⟩)) * @dite _ (isOffDiagSubtensor n r y)
        (Classical.dec _) (fun _ ↦ 0) (fun hy ↦ MvPolynomial.X (Sum.inr ⟨y, hy⟩)) := by
    dsimp [psiPolyMap]; convert rfl
  rw [hsum, map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_mul, map_prod]; congr 1
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp
  · split_ifs <;> simp

private def psiBasePoint (K : Type*) [Zero K] [One K] {ι : Type*} (n : ι → ℕ) (r : ℕ) :
    psiAmbientIndex n r → K := Sum.elim (fun ⟨_, a, b⟩ ↦ if a = b then 1 else 0) (fun _ ↦ 1)

private lemma aeval_psiBasePoint_psiNonvanishingPoly {K ι : Type*} [CommRing K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    MvPolynomial.aeval (psiBasePoint K n r) (psiNonvanishingPoly K hr) = 1 := by
  rw [aeval_psiNonvanishingPoly]
  have hmat (i : ι) : (Matrix.of fun a b : Fin (n i) ↦ psiBasePoint K n r (Sum.inl ⟨i, a, b⟩)) =
      1 := by ext a b; simp [psiBasePoint, Matrix.one_apply]
  simp_rw [hmat]; simp [psiBasePoint]

theorem psiNonvanishingPoly_ne_zero {K ι : Type*} [CommRing K] [Nontrivial K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) : psiNonvanishingPoly K hr ≠ 0 := fun hzero ↦ by
  have hev := aeval_psiBasePoint_psiNonvanishingPoly (K := K) hr
  rw [hzero, map_zero] at hev; exact zero_ne_one hev

/-- `psiPolyMap` maps `{u | aeval u h ≠ 0}` onto `coordSubrankLocus K n r`. -/
theorem image_psiPolyMap_basicOpen_eq_coordSubrankLocus {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    (fun u x ↦ MvPolynomial.aeval u (psiPolyMap K n r x)) ''
        {u : psiAmbientIndex n r → K | MvPolynomial.aeval u (psiNonvanishingPoly K hr) ≠ 0} =
      coordSubrankLocus K n r := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  ext T; rw [mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [Set.mem_ofPred_eq, aeval_psiNonvanishingPoly] at hu
    refine ⟨fun i ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of fun a b : Fin (n i) ↦ u (Sum.inl ⟨i, a, b⟩))
        (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).1 i (Finset.mem_univ i)),
      fun y ↦ @dite _ (isOffDiagSubtensor n r y) (Classical.dec _)
        (fun _ ↦ 0) (fun hy ↦ u (Sum.inr ⟨y, hy⟩)), ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩, ?_⟩
    · simp only [(isOffDiagSubtensor_iff_exists hr _).mpr ⟨x, hx, rfl⟩, ↓reduceDIte]
    · simpa [not_isOffDiagSubtensor_diag hr a] using
        Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2 a (Finset.mem_univ a)
    · ext x; dsimp only; rw [glPiAction_apply, aeval_psiPolyMap]; rfl
  · rintro ⟨A, T', hT', rfl⟩
    let u : psiAmbientIndex n r → K :=
      Sum.elim (fun ⟨i, a, b⟩ ↦ (A i : Matrix (Fin (n i)) (Fin (n i)) K) a b) (fun p ↦ T' p.1)
    have hu : MvPolynomial.aeval u (psiNonvanishingPoly K hr) ≠ 0 := by
      rw [aeval_psiNonvanishingPoly]
      have hmat (i : ι) : (Matrix.of fun a b : Fin (n i) ↦ u (Sum.inl ⟨i, a, b⟩)) =
          (A i : Matrix (Fin (n i)) (Fin (n i)) K) := by ext; rfl
      simp_rw [hmat]; simp only [u, Sum.elim_inr]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (A i).det_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hT'.2 a)
    refine ⟨u, hu, ?_⟩; ext x; dsimp only; rw [aeval_psiPolyMap, glPiAction_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs with hy
    · obtain ⟨z, hz, rfl⟩ := (isOffDiagSubtensor_iff_exists hr y).mp hy; simp [hT'.1 z hz]
    · simp [u]

/-- Over an algebraically closed field `K`, every `coordSubrankLocus K n r` is constructible. -/
theorem isConstructible_coordSubrankLocus {K ι : Type*} [Field K] [IsAlgClosed K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) (r : ℕ) :
    @Topology.IsConstructible ((∀ i, Fin (n i)) → K)
      (affineZariskiTopology K (∀ i, Fin (n i))) (coordSubrankLocus K n r) := by
  by_cases hr : ∀ i, r ≤ n i
  · rw [← image_psiPolyMap_basicOpen_eq_coordSubrankLocus hι hr]
    refine isConstructible_affineZariski_image_polynomialMap (psiPolyMap K n r)
      (isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_iff.mpr ?_))
    exact ⟨Ideal.span {psiNonvanishingPoly K hr}, by ext u; simp [MvPolynomial.zeroLocus_span]⟩
  · push Not at hr; obtain ⟨i₀, hlt⟩ := hr; rw [coordSubrankLocus_eq_empty_of_lt hι i₀ hlt]
    exact @Topology.IsConstructible.empty _ (affineZariskiTopology K _)

/-- Over an algebraically closed field `K`, `{T | coordSubrank K T = r}` is constructible. -/
theorem isConstructible_coordSubrank_eq {K ι : Type*} [Field K] [IsAlgClosed K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) (r : ℕ) :
    @Topology.IsConstructible ((∀ i, Fin (n i)) → K)
      (affineZariskiTopology K (∀ i, Fin (n i))) {T | coordSubrank K T = r} := by
  have heq : ({T : (∀ i, Fin (n i)) → K | coordSubrank K T = r}) =
      coordSubrankLocus K n r \ coordSubrankLocus K n (r + 1) := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_coordSubrankLocus_iff]; omega
  rw [heq]; exact @Topology.IsConstructible.sdiff _ (affineZariskiTopology K _) _ _
    (isConstructible_coordSubrankLocus hι n r) (isConstructible_coordSubrankLocus hι n (r + 1))

private lemma nonempty_inter_affineZariski_open {K σ : Type*} [Field K] [Infinite K]
    {U₁ U₂ : Set (σ → K)} (hU₁ : @IsOpen _ (affineZariskiTopology K σ) U₁) (hne₁ : U₁.Nonempty)
    (hU₂ : @IsOpen _ (affineZariskiTopology K σ) U₂) (hne₂ : U₂.Nonempty) :
    (U₁ ∩ U₂).Nonempty := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hirr : IsIrreducible (Set.univ : Set (σ → K)) := by
    simpa using isIrreducible_affineZariski_submodule (K := K) (⊤ : Submodule K (σ → K))
  obtain ⟨x, _, hx₁, hx₂⟩ := hirr.isPreirreducible U₁ U₂ hU₁ hU₂
    (by simpa using hne₁) (by simpa using hne₂)
  exact ⟨x, hx₁, hx₂⟩

/-- Any two nonempty Zariski-open subsets with constant `coordSubrank` values agree. -/
theorem coordSubrank_eq_of_isOpen_nonempty {K ι : Type*} [Field K] [Infinite K] [Finite ι]
    {n : ι → ℕ} {U₁ U₂ : Set ((∀ i, Fin (n i)) → K)} {r₁ r₂ : ℕ}
    (hU₁ : @IsOpen _ (affineZariskiTopology K (∀ i, Fin (n i))) U₁) (hne₁ : U₁.Nonempty)
    (hr₁ : ∀ T ∈ U₁, coordSubrank K T = r₁)
    (hU₂ : @IsOpen _ (affineZariskiTopology K (∀ i, Fin (n i))) U₂) (hne₂ : U₂.Nonempty)
    (hr₂ : ∀ T ∈ U₂, coordSubrank K T = r₂) : r₁ = r₂ := by
  obtain ⟨T, hT₁, hT₂⟩ := nonempty_inter_affineZariski_open hU₁ hne₁ hU₂ hne₂
  exact (hr₁ T hT₁).symm.trans (hr₂ T hT₂)

/-- If `coordSubrank` equals `r` on a nonempty Zariski-open `U`, then `r = genericSubrank K n`. -/
theorem eq_genericSubrank_of_isOpen_nonempty {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {U : Set ((∀ i, Fin (n i)) → K)} {r : ℕ}
    (hU : @IsOpen _ (affineZariskiTopology K (∀ i, Fin (n i))) U) (hne : U.Nonempty)
    (hr : ∀ T ∈ U, coordSubrank K T = r) : r = genericSubrank K n := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  have hU_dense : Dense U :=
    dense_iff_inter_open.mpr fun _ hV hVne ↦ nonempty_inter_affineZariski_open hV hVne hU hne
  refine le_antisymm
    ((le_genericSubrank_iff hι n).mpr (hU_dense.mono fun T hT ↦ (hr T hT).symm.le)) ?_
  by_contra hlt
  obtain ⟨T, hTU, hTloc⟩ :=
    ((le_genericSubrank_iff hι n).mp (by omega : r + 1 ≤ genericSubrank K n)).inter_open_nonempty
      U hU hne
  have hle : r + 1 ≤ coordSubrank K T := hTloc
  have heq := hr T hTU; omega

/-- Over an algebraically closed field `K`, some nonempty Zariski-open `U` has constant subrank
`genericSubrank K n`. -/
theorem exists_isOpen_nonempty_coordSubrank_eq_genericSubrank {K ι : Type*} [Field K]
    [IsAlgClosed K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    ∃ U : Set ((∀ i, Fin (n i)) → K),
      @IsOpen _ (affineZariskiTopology K (∀ i, Fin (n i))) U ∧ U.Nonempty ∧
        ∀ T ∈ U, coordSubrank K T = genericSubrank K n := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  set t := genericSubrank K n
  have ht_dense : Dense (coordSubrankLocus K n t) := (le_genericSubrank_iff hι n).mp le_rfl
  have htsucc_nd : ¬ Dense (coordSubrankLocus K n (t + 1)) :=
    (le_genericSubrank_iff hι n).not.mp (by omega)
  have huniv : closure {T : (∀ i, Fin (n i)) → K | coordSubrank K T = t} ∪
      closure (coordSubrankLocus K n (t + 1)) = Set.univ := by
    rw [← closure_union, show {T : (∀ i, Fin (n i)) → K | coordSubrank K T = t} ∪
        coordSubrankLocus K n (t + 1) = coordSubrankLocus K n t by
      ext T; simp only [Set.mem_union, Set.mem_ofPred_eq, mem_coordSubrankLocus_iff]; omega,
      ht_dense.closure_eq]
  have hfib_dense : Dense {T : (∀ i, Fin (n i)) → K | coordSubrank K T = t} := by
    by_contra hnd
    have hc₁ := Set.nonempty_compl.mpr (hnd ∘ dense_iff_closure_eq.mpr)
    have hc₂ := Set.nonempty_compl.mpr (htsucc_nd ∘ dense_iff_closure_eq.mpr)
    obtain ⟨T, hT₁, hT₂⟩ := nonempty_inter_affineZariski_open
      isClosed_closure.isOpen_compl hc₁ isClosed_closure.isOpen_compl hc₂
    exact (huniv.symm ▸ Set.mem_univ T).elim hT₁ hT₂
  exact ⟨interior _, isOpen_interior,
    (Topology.IsConstructible.dense_interior (isConstructible_coordSubrank_eq hι n t)
      hfib_dense).nonempty, interior_subset⟩

/-- For every `n`, some nonempty Zariski-open `U ⊆ K^{n, n, n}` has constant `coordSubrank`. -/
theorem exists_isOpen_nonempty_coordSubrank_eq_three {K : Type*} [Field K] [IsAlgClosed K]
    (n : ℕ) : ∃ (U : Set ((Fin 3 → Fin n) → K)) (r : ℕ),
      @IsOpen _ (affineZariskiTopology K (Fin 3 → Fin n)) U ∧ U.Nonempty ∧
        ∀ T ∈ U, coordSubrank K T = r := by
  obtain ⟨U, hU, hne, hsub⟩ := exists_isOpen_nonempty_coordSubrank_eq_genericSubrank
    (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ : Fin 3 ↦ n)
  exact ⟨U, genericSubrank K (fun _ : Fin 3 ↦ n), hU, hne, hsub⟩

/-- For every `n`, some nonempty Zariski-open `U ⊆ K^{n, n, n}` has `coordSubrank = Q(n)`. -/
theorem exists_isOpen_nonempty_coordSubrank_eq_genericSubrank3 {K : Type*} [Field K]
    [IsAlgClosed K] (n : ℕ) : ∃ U : Set ((Fin 3 → Fin n) → K),
      @IsOpen _ (affineZariskiTopology K (Fin 3 → Fin n)) U ∧ U.Nonempty ∧
        ∀ T ∈ U, coordSubrank K T = genericSubrank3 K n := by
  rw [genericSubrank3_def]
  exact exists_isOpen_nonempty_coordSubrank_eq_genericSubrank
    (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ : Fin 3 ↦ n)

/-! ### Dimension characterization of generic subrank -/

theorem topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq_iff {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) (r : ℕ) :
    @topologicalKrullDim {T // T ∈ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      ((∏ i : ι, n i : ℕ) : WithBot ℕ∞) ↔ r ≤ genericSubrank K n := by
  have hcard : Nat.card (∀ i : ι, Fin (n i)) = ∏ i : ι, n i := by
    classical
    simp [Nat.card_eq_fintype_card]
  rw [← hcard, le_genericSubrank_iff hι]; refine ⟨fun hdim ↦ ?_, fun hdense ↦ ?_⟩
  · by_contra hnd; exact (ne_of_lt (topologicalKrullDim_zariskiClosure_lt_of_not_dense hnd)) hdim
  · rw [dense_affineZariski_iff_zariskiClosure_eq_univ.mp hdense]
    exact topologicalKrullDim_affineZariski_open_eq
      (@isOpen_univ _ (affineZariskiTopology K _)) ⟨0, Set.mem_univ _⟩

theorem isGreatest_topologicalKrullDim_zariskiClosure_coordSubrankLocus {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    IsGreatest {r : ℕ | @topologicalKrullDim
        {T // T ∈ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      ((∏ i : ι, n i : ℕ) : WithBot ℕ∞)} (genericSubrank K n) :=
  ⟨by rw [Set.mem_ofPred_eq, topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq_iff hι],
    fun _ hr ↦ (topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq_iff hι n _).mp hr⟩

theorem topologicalKrullDim_coordSubrankLocus_eq_iff {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) (r : ℕ) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      ((∏ i : ι, n i : ℕ) : WithBot ℕ∞) ↔ r ≤ genericSubrank K n := by
  have hcard : Nat.card (∀ i : ι, Fin (n i)) = ∏ i : ι, n i := by
    classical
    simp [Nat.card_eq_fintype_card]
  rw [← hcard, topologicalKrullDim_eq_natCard_iff_dense_of_isConstructible
    (isConstructible_coordSubrankLocus hι n r), le_genericSubrank_iff hι]

theorem isGreatest_topologicalKrullDim_coordSubrankLocus {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    IsGreatest {r : ℕ | @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      ((∏ i : ι, n i : ℕ) : WithBot ℕ∞)} (genericSubrank K n) :=
  ⟨by rw [Set.mem_ofPred_eq, topologicalKrullDim_coordSubrankLocus_eq_iff hι],
    fun _ hr ↦ (topologicalKrullDim_coordSubrankLocus_eq_iff hι n _).mp hr⟩

theorem genericSubrank_eq_sSup_topologicalKrullDim {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    genericSubrank K n = sSup {r : ℕ | @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      ((∏ i : ι, n i : ℕ) : WithBot ℕ∞)} :=
  (isGreatest_topologicalKrullDim_coordSubrankLocus hι n).csSup_eq.symm

/-- Over an algebraically closed field `K`, `dim(C_r) = n^3 ↔ r ≤ genericSubrank3 K n`. -/
theorem topologicalKrullDim_coordSubrankLocus_three_eq_iff {K : Type*} [Field K] [IsAlgClosed K]
    (n r : ℕ) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K (fun _ : Fin 3 ↦ n) r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin 3 → Fin n))) =
      (n ^ 3 : WithBot ℕ∞) ↔ r ≤ genericSubrank3 K n := by
  have hpow : (((∏ _ : Fin 3, n : ℕ) : WithBot ℕ∞)) = (n ^ 3 : WithBot ℕ∞) := by simp
  rw [← hpow, genericSubrank3_def]
  exact topologicalKrullDim_coordSubrankLocus_eq_iff (by decide : 2 ≤ Fintype.card (Fin 3)) _ r

/-- Over an algebraically closed field `K`, `genericSubrank3 K n = max {r | dim(C_r) = n^3}`. -/
theorem isGreatest_topologicalKrullDim_coordSubrankLocus_three {K : Type*} [Field K]
    [IsAlgClosed K] (n : ℕ) :
    IsGreatest {r : ℕ | @topologicalKrullDim {T // T ∈ coordSubrankLocus K (fun _ : Fin 3 ↦ n) r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin 3 → Fin n))) =
      (n ^ 3 : WithBot ℕ∞)} (genericSubrank3 K n) :=
  ⟨by rw [Set.mem_ofPred_eq, topologicalKrullDim_coordSubrankLocus_three_eq_iff],
    fun _ hr ↦ (topologicalKrullDim_coordSubrankLocus_three_eq_iff n _).mp hr⟩

/-- Over an algebraically closed field `K`, `genericSubrank3 K n = sSup {r | dim(C_r) = n^3}`. -/
theorem genericSubrank3_eq_sSup_topologicalKrullDim {K : Type*} [Field K] [IsAlgClosed K]
    (n : ℕ) : genericSubrank3 K n = sSup {r : ℕ |
      @topologicalKrullDim {T // T ∈ coordSubrankLocus K (fun _ : Fin 3 ↦ n) r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin 3 → Fin n))) =
      (n ^ 3 : WithBot ℕ∞)} :=
  (isGreatest_topologicalKrullDim_coordSubrankLocus_three n).csSup_eq.symm

/-! ### Fiber-dimension upper bounds on $\dim(\mathcal{C}_r)$ -/

private def finBlockEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
private lemma finBlockEquiv_inl {n r : ℕ} (hr : r ≤ n) (a : Fin r) :
    finBlockEquiv hr (Sum.inl a) = Fin.castLE hr a := Fin.ext (by simp [finBlockEquiv])
private abbrev stabParamIndex {ι : Type*} (n : ι → ℕ) (r : ℕ) : Type _ :=
  Σ i : ι, (Fin r ⊕ (Fin (n i - r) × Fin r) ⊕ (Fin (n i - r) × Fin (n i - r)))

private lemma natCard_stabParamIndex {ι : Type*} [Fintype ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) : Nat.card (stabParamIndex n r) = ∑ i : ι, (n i * (n i - r) + r) := by
  classical
  rw [stabParamIndex, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := hr i; zify [h]; ring

private def stabBlockMat {R ι : Type*} [CommRing R] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (v : stabParamIndex n r → R) (i : ι) : Matrix (Fin (n i)) (Fin (n i)) R :=
  Matrix.reindex (finBlockEquiv (hr i)) (finBlockEquiv (hr i))
    (Matrix.fromBlocks (Matrix.diagonal fun a : Fin r ↦ v ⟨i, Sum.inl a⟩) 0
      (Matrix.of fun p q ↦ v ⟨i, Sum.inr (Sum.inl (p, q))⟩)
      (Matrix.of fun p q ↦ v ⟨i, Sum.inr (Sum.inr (p, q))⟩))

private def stabRowCol {ι : Type*} {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (s : stabParamIndex n r) : Fin (n s.1) × Fin (n s.1) :=
  match s.2 with
  | Sum.inl a => (finBlockEquiv (hr s.1) (Sum.inl a), finBlockEquiv (hr s.1) (Sum.inl a))
  | Sum.inr (Sum.inl (p, q)) =>
      (finBlockEquiv (hr s.1) (Sum.inr p), finBlockEquiv (hr s.1) (Sum.inl q))
  | Sum.inr (Sum.inr (p, q)) =>
      (finBlockEquiv (hr s.1) (Sum.inr p), finBlockEquiv (hr s.1) (Sum.inr q))

private lemma stabBlockMat_stabRowCol {R ι : Type*} [CommRing R] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (v : stabParamIndex n r → R) (s : stabParamIndex n r) :
    stabBlockMat hr v s.1 (stabRowCol hr s).1 (stabRowCol hr s).2 = v s := by
  rcases s with ⟨i, a | ⟨p, q⟩ | ⟨p, q⟩⟩ <;> simp [stabBlockMat, stabRowCol]

private lemma stabBlockMat_castLE_apply {R ι : Type*} [CommRing R] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (v : stabParamIndex n r → R) (i : ι) (a : Fin r) (y : Fin (n i)) :
    stabBlockMat hr v i (Fin.castLE (hr i) a) y =
      if y = Fin.castLE (hr i) a then v ⟨i, Sum.inl a⟩ else 0 := by
  rw [← finBlockEquiv_inl (hr i) a]; obtain ⟨b | q, rfl⟩ := (finBlockEquiv (hr i)).surjective y
  · simp only [stabBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · simp [stabBlockMat]

private lemma det_stabBlockMat {R ι : Type*} [CommRing R] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (v : stabParamIndex n r → R) (i : ι) :
    (stabBlockMat hr v i).det = (∏ a : Fin r, v ⟨i, Sum.inl a⟩) *
      (Matrix.of fun p q : Fin (n i - r) ↦ v ⟨i, Sum.inr (Sum.inr (p, q))⟩).det := by
  rw [stabBlockMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]

private lemma mapMatrix_aeval_stabBlockMat {K ι : Type*} [CommRing K] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (v : stabParamIndex n r → K) (i : ι) :
    (MvPolynomial.aeval v).toRingHom.mapMatrix (stabBlockMat hr (MvPolynomial.X (R := K)) i) =
      stabBlockMat hr v i := by
  ext a b; obtain ⟨a₁ | a₂, rfl⟩ := (finBlockEquiv (hr i)).surjective a <;>
    obtain ⟨b₁ | b₂, rfl⟩ := (finBlockEquiv (hr i)).surjective b
  · by_cases h : a₁ = b₁ <;> simp [stabBlockMat, h]
  all_goals simp [stabBlockMat]

private lemma adjugate_mul_div_det_gl {K : Type*} [Field K] {m : ℕ} (B G : GL (Fin m) K)
    (r₀ c₀ : Fin m) :
    (∑ c : Fin m, (B : Matrix (Fin m) (Fin m) K).adjugate r₀ c *
        (G : Matrix (Fin m) (Fin m) K) c c₀) / (B : Matrix (Fin m) (Fin m) K).det =
      (((B⁻¹ * G : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) r₀ c₀ := by
  have hB : (B : Matrix (Fin m) (Fin m) K)⁻¹ =
      (B : Matrix (Fin m) (Fin m) K).det⁻¹ • (B : Matrix (Fin m) (Fin m) K).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [Units.val_mul, Matrix.coe_units_inv, hB]
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fiber_dim_ge_stabParamIndex {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (T : (∀ i, Fin (n i)) → K)
    (hT : T ∈ (fun u x ↦ MvPolynomial.aeval u (psiPolyMap K n r x)) ''
      {u : psiAmbientIndex n r → K | MvPolynomial.aeval u (psiNonvanishingPoly K hr) ≠ 0}) :
    ((∑ i : ι, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {u : psiAmbientIndex n r → K //
          u ∈ {u | MvPolynomial.aeval u (psiNonvanishingPoly K hr) ≠ 0} ∧
            (fun u x ↦ MvPolynomial.aeval u (psiPolyMap K n r x)) u = T}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (psiAmbientIndex n r))) := by
  classical
  rw [image_psiPolyMap_basicOpen_eq_coordSubrankLocus hι hr,
    mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr] at hT
  obtain ⟨g, S, hS, rfl⟩ := hT
  let M_poly (i : ι) := stabBlockMat hr (MvPolynomial.X (R := K)) i
  let H_L : MvPolynomial (stabParamIndex n r) K := ∏ i : ι, (M_poly i).det
  let U_L : Set (stabParamIndex n r → K) := {v | MvPolynomial.aeval v H_L ≠ 0}
  have hdet_eval (v : stabParamIndex n r → K) (i : ι) :
      MvPolynomial.aeval v (M_poly i).det = (stabBlockMat hr v i).det := by
    change (MvPolynomial.aeval v).toRingHom (M_poly i).det = _
    rw [RingHom.map_det, mapMatrix_aeval_stabBlockMat]
  have hadj_eval (v : stabParamIndex n r → K) (i : ι) (a b : Fin (n i)) :
      MvPolynomial.aeval v ((M_poly i).adjugate a b) = (stabBlockMat hr v i).adjugate a b := by
    change ((MvPolynomial.aeval v).toRingHom.mapMatrix (M_poly i).adjugate) a b = _
    rw [RingHom.map_adjugate, mapMatrix_aeval_stabBlockMat]
  have hU_L_open : @IsOpen _ (affineZariskiTopology K (stabParamIndex n r)) U_L :=
    isOpen_affineZariski_iff.mpr
      ⟨Ideal.span {H_L}, by ext v; simp [U_L, MvPolynomial.zeroLocus_span]⟩
  have hU_L_ne : U_L.Nonempty := by
    let v₀ : stabParamIndex n r → K := fun s ↦ match s.2 with
      | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (p, q)) => if p = q then 1 else 0
    refine ⟨v₀, ?_⟩
    simp only [U_L, Set.mem_ofPred_eq, H_L, map_prod, hdet_eval, det_stabBlockMat]
    have hC (i : ι) : (Matrix.of fun p q : Fin (n i - r) ↦ v₀ ⟨i, Sum.inr (Sum.inr (p, q))⟩) =
        1 := Matrix.ext fun p q ↦ by simp [v₀, Matrix.one_apply]
    simp [v₀, hC]
  have hv_det {v : stabParamIndex n r → K} (hv : v ∈ U_L) (i : ι) :
      (stabBlockMat hr v i).det ≠ 0 := by
    have hp : ∏ j : ι, (stabBlockMat hr v j).det ≠ 0 := by
      simpa [U_L, H_L, map_prod, hdet_eval] using hv
    exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  have hv_diag {v : stabParamIndex n r → K} (hv : v ∈ U_L) (i : ι) (a : Fin r) :
      v ⟨i, Sum.inl a⟩ ≠ 0 := by
    have hd := hv_det hv i; rw [det_stabBlockMat] at hd
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1 a (Finset.mem_univ a)
  let M_gl (v : U_L) (i : ι) : GL (Fin (n i)) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (stabBlockMat hr v.1 i) (hv_det v.2 i)
  have hact_sub (v : U_L) (x : ι → Fin r) :
      glPiAction K (M_gl v) S (fun i ↦ Fin.castLE (hr i) (x i)) =
        (∏ i : ι, v.1 ⟨i, Sum.inl (x i)⟩) * S (fun i ↦ Fin.castLE (hr i) (x i)) := by
    rw [glPiAction_apply, Finset.sum_eq_single (fun i ↦ Fin.castLE (hr i) (x i))]
    · congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      change stabBlockMat hr v.1 i _ _ = _; rw [stabBlockMat_castLE_apply]; simp
    · intro y _ hy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      change stabBlockMat hr v.1 i _ _ = 0; rw [stabBlockMat_castLE_apply]; simp [hi]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  have hS'_mem (v : U_L) : glPiAction K (M_gl v) S ∈ subrankSupportSpace K n r hr :=
    ⟨fun x hx ↦ by rw [hact_sub, hS.1 x hx, mul_zero], fun a ↦ by
      rw [hact_sub]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv_diag v.2 i a) (hS.2 a)⟩
  let P_f : psiAmbientIndex n r → MvPolynomial (stabParamIndex n r) K := Sum.elim
    (fun ⟨i, a, b⟩ ↦ ∑ c : Fin (n i),
      MvPolynomial.C ((g i : Matrix (Fin (n i)) (Fin (n i)) K) a c) * (M_poly i).adjugate c b)
    (fun y ↦ ∑ z : ∀ i, Fin (n i), (∏ i : ι, M_poly i (y.1 i) (z i)) * MvPolynomial.C (S z))
  let Q_f : psiAmbientIndex n r → MvPolynomial (stabParamIndex n r) K :=
    Sum.elim (fun ⟨i, _, _⟩ ↦ (M_poly i).det) (fun _ ↦ 1)
  have hQ_f : ∀ v ∈ U_L, ∀ j, MvPolynomial.aeval v (Q_f j) ≠ 0 := by
    rintro v hv (⟨i, _, _⟩ | _); · simpa [Q_f, hdet_eval] using hv_det hv i
    simp [Q_f]
  let f_raw : U_L → (psiAmbientIndex n r → K) :=
    fun v j ↦ MvPolynomial.aeval v.1 (P_f j) / MvPolynomial.aeval v.1 (Q_f j)
  have hf_gl_mat (v : U_L) (i : ι) :
      (Matrix.of fun a b : Fin (n i) ↦ f_raw v (Sum.inl ⟨i, a, b⟩)) =
        ((g i * (M_gl v i)⁻¹ : GL (Fin (n i)) K) : Matrix (Fin (n i)) (Fin (n i)) K) := by
    rw [Units.val_mul, Matrix.coe_units_inv]; ext a b
    have hinv : ((M_gl v i : Matrix (Fin (n i)) (Fin (n i)) K))⁻¹ =
        (stabBlockMat hr v.1 i).det⁻¹ • (stabBlockMat hr v.1 i).adjugate := by
      change (stabBlockMat hr v.1 i)⁻¹ = _; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv]; simp only [Matrix.of_apply, f_raw, P_f, Q_f, Sum.elim_inl, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hadj_eval, hdet_eval,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hf_ten (v : U_L) (y : {x : ∀ i, Fin (n i) // ¬ isOffDiagSubtensor n r x}) :
      f_raw v (Sum.inr y) = glPiAction K (M_gl v) S y.1 := by
    have hentry (i : ι) (a b : Fin (n i)) :
        MvPolynomial.aeval v.1 (M_poly i a b) = stabBlockMat hr v.1 i a b := by
      simpa using congrFun (congrFun (mapMatrix_aeval_stabBlockMat hr v.1 i) a) b
    simp only [f_raw, P_f, Q_f, Sum.elim_inr, map_one, div_one, map_sum, map_mul, map_prod,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hentry, glPiAction_apply]
    rfl
  let F_set : Set (psiAmbientIndex n r → K) :=
    {u | MvPolynomial.aeval u (psiNonvanishingPoly K hr) ≠ 0 ∧
      (fun u x ↦ MvPolynomial.aeval u (psiPolyMap K n r x)) u = glPiAction K g S}
  have hf_mem (v : U_L) : f_raw v ∈ F_set := by
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    refine ⟨?_, ?_⟩
    · rw [aeval_psiNonvanishingPoly]; simp only [hf_gl_mat, hf_ten]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (g i * (M_gl v i)⁻¹).det_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hS'_mem v).2 a)
    · have hmul : (fun i ↦ g i * (M_gl v i)⁻¹) * M_gl v = g := by
        ext i a b; simp only [Pi.mul_apply, inv_mul_cancel_right]
      conv_rhs => rw [← hmul, ← glPiAction_mul]
      ext x; dsimp only; rw [aeval_psiPolyMap, glPiAction_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hprod_eq : (∏ i : ι, f_raw v (Sum.inl ⟨i, x i, y i⟩)) = ∏ i : ι,
          ((g i * (M_gl v i)⁻¹ : GL (Fin (n i)) K) : Matrix _ _ K) (x i) (y i) :=
        Finset.prod_congr rfl fun i _ ↦ by
          simpa using congrFun (congrFun (hf_gl_mat v i) (x i)) (y i)
      rw [hprod_eq]; split_ifs with hy
      · obtain ⟨z, hz, rfl⟩ := (isOffDiagSubtensor_iff_exists hr y).mp hy
        simp [(hS'_mem v).1 z hz]
      · simp [hf_ten v ⟨y, hy⟩]
  let _ : TopologicalSpace (stabParamIndex n r → K) := affineZariskiTopology K _
  let _ : TopologicalSpace (psiAmbientIndex n r → K) := affineZariskiTopology K _
  let f : U_L → F_set := fun v ↦ ⟨f_raw v, hf_mem v⟩
  have hf_cont : Continuous f := (continuous_rationalMap_affineZariski P_f Q_f hQ_f).subtype_mk _
  let A_poly (i : ι) : Matrix (Fin (n i)) (Fin (n i)) (MvPolynomial (psiAmbientIndex n r) K) :=
    Matrix.of fun a b ↦ MvPolynomial.X (Sum.inl ⟨i, a, b⟩)
  have hA_map (u : psiAmbientIndex n r → K) (i : ι) :
      (MvPolynomial.aeval u).toRingHom.mapMatrix (A_poly i) =
        Matrix.of fun a b : Fin (n i) ↦ u (Sum.inl ⟨i, a, b⟩) := by ext; simp [A_poly]
  let P_r : stabParamIndex n r → MvPolynomial (psiAmbientIndex n r) K := fun s ↦
    ∑ c : Fin (n s.1), (A_poly s.1).adjugate (stabRowCol hr s).1 c *
      MvPolynomial.C ((g s.1 : Matrix (Fin (n s.1)) (Fin (n s.1)) K) c (stabRowCol hr s).2)
  let Q_r : stabParamIndex n r → MvPolynomial (psiAmbientIndex n r) K := fun s ↦ (A_poly s.1).det
  have hQ_r : ∀ u ∈ F_set, ∀ s, MvPolynomial.aeval u (Q_r s) ≠ 0 := by
    intro u hu s
    have hdet : MvPolynomial.aeval u (Q_r s) =
        (Matrix.of fun a b : Fin (n s.1) ↦ u (Sum.inl ⟨s.1, a, b⟩)).det := by
      change (MvPolynomial.aeval u).toRingHom (A_poly s.1).det = _; rw [RingHom.map_det, hA_map]
    rw [hdet]; have hne := hu.1; rw [aeval_psiNonvanishingPoly] at hne
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1 s.1 (Finset.mem_univ s.1)
  let r_inv : F_set → (stabParamIndex n r → K) :=
    fun u s ↦ MvPolynomial.aeval u.1 (P_r s) / MvPolynomial.aeval u.1 (Q_r s)
  have hr_cont : Continuous r_inv := continuous_rationalMap_affineZariski P_r Q_r hQ_r
  have hcomp : r_inv ∘ f = Subtype.val := by
    ext v s; simp only [Function.comp_apply, r_inv, f, P_r, Q_r, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    have hadj_A (c : Fin (n s.1)) :
        MvPolynomial.aeval (f_raw v) ((A_poly s.1).adjugate (stabRowCol hr s).1 c) =
          ((g s.1 * (M_gl v s.1)⁻¹ : GL (Fin (n s.1)) K) :
            Matrix (Fin (n s.1)) (Fin (n s.1)) K).adjugate (stabRowCol hr s).1 c := by
      change ((MvPolynomial.aeval (f_raw v)).toRingHom.mapMatrix (A_poly s.1).adjugate) _ c = _
      rw [RingHom.map_adjugate, hA_map, hf_gl_mat]
    have hdet_A : MvPolynomial.aeval (f_raw v) (A_poly s.1).det =
        ((g s.1 * (M_gl v s.1)⁻¹ : GL (Fin (n s.1)) K) :
          Matrix (Fin (n s.1)) (Fin (n s.1)) K).det := by
      change (MvPolynomial.aeval (f_raw v)).toRingHom (A_poly s.1).det = _
      rw [RingHom.map_det, hA_map, hf_gl_mat]
    simp_rw [hadj_A, hdet_A]; rw [adjugate_mul_div_det_gl (g s.1 * (M_gl v s.1)⁻¹) (g s.1)]
    rw [show (g s.1 * (M_gl v s.1)⁻¹)⁻¹ * g s.1 = M_gl v s.1 by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]]
    exact stabBlockMat_stabRowCol hr v.1 s
  rw [← natCard_stabParamIndex hr, ← topologicalKrullDim_affineZariski_open_eq hU_L_open hU_L_ne]
  exact (Topology.IsInducing.of_comp hf_cont hr_cont
    (hcomp.symm ▸ Topology.IsInducing.subtypeVal)).topologicalKrullDim_le

/-- Additive `WithBot ℕ∞` upper bound on `topologicalKrullDim (coordSubrankLocus K n r)`. -/
theorem topologicalKrullDim_coordSubrankLocus_add_le {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) +
      ((∑ i : ι, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞) ≤
      (((∑ i : ι, n i ^ 2) + ((∏ i : ι, n i) - r ^ Fintype.card ι + r) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  have himg := image_psiPolyMap_basicOpen_eq_coordSubrankLocus (K := K) hι hr
  rw [(Homeomorph.setCongr himg.symm).isHomeomorph.topologicalKrullDim_eq,
    ← natCard_psiAmbientIndex hι hr]
  exact topologicalKrullDim_image_poly_basicOpen_add_le_of_fiber_ge
    (psiPolyMap K n r) (psiNonvanishingPoly_ne_zero hr) (fiber_dim_ge_stabParamIndex hι hr)

/-- Additive `WithBot ℕ∞` upper bound on the Krull dimension of the Zariski closure of `C_r`. -/
theorem topologicalKrullDim_zariskiClosure_coordSubrankLocus_add_le {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    @topologicalKrullDim {T // T ∈ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) +
      ((∑ i : ι, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞) ≤
      (((∑ i : ι, n i ^ 2) + ((∏ i : ι, n i) - r ^ Fintype.card ι + r) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  have hclos := congrArg (MvPolynomial.zariskiClosure K)
    (image_psiPolyMap_basicOpen_eq_coordSubrankLocus (K := K) hι hr).symm
  rw [(Homeomorph.setCongr hclos).isHomeomorph.topologicalKrullDim_eq,
    ← natCard_psiAmbientIndex hι hr]
  exact topologicalKrullDim_zariskiClosure_image_poly_basicOpen_add_le_of_fiber_ge
    (psiPolyMap K n r) (psiNonvanishingPoly_ne_zero hr) (fiber_dim_ge_stabParamIndex hι hr)

private lemma existsUnique_nat_of_nonempty_add_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    {c N : ℕ} (hle : topologicalKrullDim X + (c : WithBot ℕ∞) ≤ (N : WithBot ℕ∞)) :
    ∃! d : ℕ, topologicalKrullDim X = (d : WithBot ℕ∞) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hnbot : topologicalKrullDim X ≠ ⊥ := by
    change Order.krullDim (TopologicalSpace.IrreducibleCloseds X) ≠ ⊥
    rw [ne_eq, Order.krullDim_eq_bot_iff]
    exact fun hE ↦ hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  lift topologicalKrullDim X to ℕ∞ using hnbot with k hk
  cases k with
  | top => exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
  | coe d => exact ⟨d, rfl, fun _ hd' ↦ Nat.cast_injective (WithBot.coe_injective hd'.symm)⟩

private lemma coordSubrankLocus_nonempty_of_le {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    (coordSubrankLocus K n r).Nonempty := by
  rw [← image_psiPolyMap_basicOpen_eq_coordSubrankLocus hι hr]
  exact Set.Nonempty.image _ ⟨psiBasePoint K n r, by
    rw [Set.mem_ofPred_eq, aeval_psiBasePoint_psiNonvanishingPoly]; exact one_ne_zero⟩

theorem existsUnique_nat_topologicalKrullDim_coordSubrankLocus {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    ∃! d : ℕ, @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
        (d : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  have : Nonempty {T // T ∈ coordSubrankLocus K n r} :=
    (coordSubrankLocus_nonempty_of_le hι hr).to_subtype
  exact existsUnique_nat_of_nonempty_add_le (topologicalKrullDim_coordSubrankLocus_add_le hι hr)

theorem existsUnique_nat_topologicalKrullDim_zariskiClosure_coordSubrankLocus {K ι : Type*}
    [Field K] [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) :
    ∃! d : ℕ, @topologicalKrullDim
      {T // T ∈ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r)}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
        (d : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  have hsub : coordSubrankLocus K n r ⊆ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r) :=
    closure_affineZariski_eq_zariskiClosure (coordSubrankLocus K n r) ▸ subset_closure
  have : Nonempty {T // T ∈ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r)} :=
    ((coordSubrankLocus_nonempty_of_le hι hr).mono hsub).to_subtype
  exact existsUnique_nat_of_nonempty_add_le
    (topologicalKrullDim_zariskiClosure_coordSubrankLocus_add_le hι hr)

theorem coordSubrankLocus_dim_int_identity {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) (r : ℕ) :
    (∑ i : ι, (n i : ℤ) ^ 2) + ((∏ i : ι, (n i : ℤ)) - (r : ℤ) ^ Fintype.card ι + (r : ℤ)) -
        ∑ i : ι, ((n i : ℤ) * ((n i : ℤ) - (r : ℤ)) + (r : ℤ)) =
      (∏ i : ι, (n i : ℤ)) - (r : ℤ) * ((r : ℤ) ^ (Fintype.card ι - 1) - (∑ i : ι, (n i : ℤ)) +
        ((Fintype.card ι : ℤ) - 1)) := by
  have hk : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hpow : (r : ℤ) ^ Fintype.card ι = (r : ℤ) * (r : ℤ) ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [hk, pow_succ']
  have hsum : (∑ i : ι, (n i : ℤ) ^ 2) - ∑ i : ι, ((n i : ℤ) * ((n i : ℤ) - (r : ℤ)) + (r : ℤ)) =
      (r : ℤ) * (∑ i : ι, (n i : ℤ)) - (Fintype.card ι : ℤ) * (r : ℤ) := by
    rw [← Finset.sum_sub_distrib, show (∑ i : ι, ((n i : ℤ) ^ 2 -
        ((n i : ℤ) * ((n i : ℤ) - (r : ℤ)) + (r : ℤ)))) =
      ∑ i : ι, ((r : ℤ) * (n i : ℤ) - (r : ℤ)) from Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

theorem coordSubrankLocus_dim_int_identity_three (n r : ℕ) :
    3 * (n : ℤ) ^ 2 + ((n : ℤ) ^ 3 - (r : ℤ) ^ 3 + (r : ℤ)) -
        3 * ((n : ℤ) * ((n : ℤ) - (r : ℤ)) + (r : ℤ)) =
      (n : ℤ) ^ 3 - (r : ℤ) * ((r : ℤ) ^ 2 - 3 * (n : ℤ) + 2) := by ring

private lemma int_le_of_add_le_dim {ι : Type*} [Fintype ι] {n : ι → ℕ} {r d : ℕ}
    (hr : ∀ i, r ≤ n i)
    (hle : (d : WithBot ℕ∞) + ((∑ i : ι, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞) ≤
      (((∑ i : ι, n i ^ 2) + ((∏ i : ι, n i) - r ^ Fintype.card ι + r) : ℕ) : WithBot ℕ∞)) :
    (d : ℤ) ≤ (∑ i : ι, (n i : ℤ) ^ 2) +
        ((∏ i : ι, (n i : ℤ)) - (r : ℤ) ^ Fintype.card ι + (r : ℤ)) -
        ∑ i : ι, ((n i : ℤ) * ((n i : ℤ) - (r : ℤ)) + (r : ℤ)) := by
  have hle_enat : ((d + ∑ i : ι, (n i * (n i - r) + r) : ℕ) : ℕ∞) ≤
      (((∑ i : ι, n i ^ 2) + ((∏ i : ι, n i) - r ^ Fintype.card ι + r) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]; exact WithBot.coe_le_coe.mp hle
  have hnat := Nat.cast_le.mp hle_enat
  have hp : r ^ Fintype.card ι ≤ ∏ i : ι, n i := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ ↦ r) fun i _ ↦ hr i
  zify [hr, hp] at hnat; linarith

/-- Integer upper bound on the topological Krull dimension `d` of `coordSubrankLocus K n r`. -/
theorem topologicalKrullDim_coordSubrankLocus_le_int {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r d : ℕ} (hr : ∀ i, r ≤ n i)
    (hd : @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      (d : WithBot ℕ∞)) :
    (d : ℤ) ≤ (∑ i : ι, (n i : ℤ) ^ 2) +
        ((∏ i : ι, (n i : ℤ)) - (r : ℤ) ^ Fintype.card ι + (r : ℤ)) -
        ∑ i : ι, ((n i : ℤ) * ((n i : ℤ) - (r : ℤ)) + (r : ℤ)) ∧
      (d : ℤ) ≤ (∏ i : ι, (n i : ℤ)) -
        (r : ℤ) * ((r : ℤ) ^ (Fintype.card ι - 1) - (∑ i : ι, (n i : ℤ)) +
          ((Fintype.card ι : ℤ) - 1)) := by
  have h1 := int_le_of_add_le_dim hr (hd ▸ topologicalKrullDim_coordSubrankLocus_add_le hι hr)
  exact ⟨h1, h1.trans_eq (coordSubrankLocus_dim_int_identity hι n r)⟩

/-- Integer upper bound on the Krull dimension `d` of the Zariski closure of `C_r`. -/
theorem topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_int {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r d : ℕ} (hr : ∀ i, r ≤ n i)
    (hd : @topologicalKrullDim {T // T ∈ MvPolynomial.zariskiClosure K (coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (∀ i, Fin (n i)))) =
      (d : WithBot ℕ∞)) :
    (d : ℤ) ≤ (∑ i : ι, (n i : ℤ) ^ 2) +
        ((∏ i : ι, (n i : ℤ)) - (r : ℤ) ^ Fintype.card ι + (r : ℤ)) -
        ∑ i : ι, ((n i : ℤ) * ((n i : ℤ) - (r : ℤ)) + (r : ℤ)) ∧
      (d : ℤ) ≤ (∏ i : ι, (n i : ℤ)) -
        (r : ℤ) * ((r : ℤ) ^ (Fintype.card ι - 1) - (∑ i : ι, (n i : ℤ)) +
          ((Fintype.card ι : ℤ) - 1)) := by
  have h1 := int_le_of_add_le_dim hr
    (hd ▸ topologicalKrullDim_zariskiClosure_coordSubrankLocus_add_le hι hr)
  exact ⟨h1, h1.trans_eq (coordSubrankLocus_dim_int_identity hι n r)⟩

/-- `3`-tensor dimension upper bound `d ≤ n^3 - r(r^2 - 3n + 2)` over an infinite field `K`. -/
theorem topologicalKrullDim_coordSubrankLocus_three_le_int {K : Type*} [Field K] [Infinite K]
    {n r d : ℕ} (hr : r ≤ n)
    (hd : @topologicalKrullDim {T // T ∈ coordSubrankLocus K (fun _ : Fin 3 ↦ n) r}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin 3 → Fin n))) =
      (d : WithBot ℕ∞)) :
    (d : ℤ) ≤ 3 * (n : ℤ) ^ 2 + ((n : ℤ) ^ 3 - (r : ℤ) ^ 3 + (r : ℤ)) -
        3 * ((n : ℤ) * ((n : ℤ) - (r : ℤ)) + (r : ℤ)) ∧
      (d : ℤ) ≤ (n : ℤ) ^ 3 - (r : ℤ) * ((r : ℤ) ^ 2 - 3 * (n : ℤ) + 2) := by
  obtain ⟨h1, _⟩ := topologicalKrullDim_coordSubrankLocus_le_int
    (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ : Fin 3 ↦ hr) hd
  have h1' : (d : ℤ) ≤ 3 * (n : ℤ) ^ 2 + ((n : ℤ) ^ 3 - (r : ℤ) ^ 3 + (r : ℤ)) -
      3 * ((n : ℤ) * ((n : ℤ) - (r : ℤ)) + (r : ℤ)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  exact ⟨h1', h1'.trans_eq (coordSubrankLocus_dim_int_identity_three n r)⟩

/-! ### Explicit upper bounds on generic subrank and concrete witnesses -/

theorem genericSubrank_pow_add_le_sum {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (ht : 1 ≤ genericSubrank K n) :
    genericSubrank K n ^ (k - 1) + (k - 1) ≤ ∑ i : Fin k, n i := by
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  set t := genericSubrank K n
  have hfull := (topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq_iff (K := K) hι n t).mpr
    le_rfl
  obtain ⟨_, hbound⟩ := topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_int hι
    (fun i ↦ genericSubrank_le_dim hι n i) hfull
  simp only [Fintype.card_fin] at hbound
  rw [show (((∏ i : Fin k, n i : ℕ) : ℤ)) = ∏ i : Fin k, (n i : ℤ) by push_cast; rfl] at hbound
  have hfac := nonpos_of_mul_nonpos_right (by linarith :
    (t : ℤ) * ((t : ℤ) ^ (k - 1) - (∑ i : Fin k, (n i : ℤ)) + ((k : ℤ) - 1)) ≤ 0)
    (by exact_mod_cast ht : (0 : ℤ) < (t : ℤ))
  have hz : ((t ^ (k - 1) + (k - 1) : ℕ) : ℤ) ≤ ((∑ i : Fin k, n i : ℕ) : ℤ) := by
    push_cast; rw [show (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 by omega]; linarith
  exact_mod_cast hz

theorem genericSubrank_pow_le_sum {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (ht : 1 ≤ genericSubrank K n) :
    genericSubrank K n ^ (k - 1) ≤ (∑ i : Fin k, n i) - (k - 1) := by
  have h := genericSubrank_pow_add_le_sum hk ht; omega

/-- General `k`-tensor upper bound `genericSubrank K n ≤ (∑_i n_i - (k - 1))^{1 / (k - 1)}`. -/
theorem genericSubrank_le_rpow_sum_sub {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (genericSubrank K n : ℝ) ≤
      ((∑ i : Fin k, (n i : ℝ)) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) := by
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have hpow_nat := genericSubrank_pow_add_le_sum hk (genericSubrank_pos_of_pos (K := K) hι hn)
  set t := genericSubrank K n
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_real : (t : ℝ) ^ (k - 1) ≤ (∑ i : Fin k, (n i : ℝ)) - ((k : ℝ) - 1) := by
    have hcast : ((t ^ (k - 1) + (k - 1) : ℕ) : ℝ) ≤ ((∑ i : Fin k, n i : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    push_cast at hcast; linarith
  have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg t) _) hpow_real
    (div_nonneg zero_le_one hk1_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t), hk1_cast,
    mul_one_div_cancel hk1_pos.ne', Real.rpow_one] at hrpow

/-- Equidimensional `k`-tensor bound `genericSubrankK K k n ≤ (kn - (k - 1))^{1 / (k - 1)}`. -/
theorem genericSubrankK_le_rpow {K : Type*} [Field K] [Infinite K] {k n : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) : (genericSubrankK K k n : ℝ) ≤
      ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) := by
  rw [genericSubrankK_def]; simpa [Finset.sum_const, nsmul_eq_mul] using
    genericSubrank_le_rpow_sum_sub (K := K) hk (n := fun _ : Fin k ↦ n) (fun _ ↦ hn)

theorem genericSubrank3_sq_add_two_le {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    genericSubrank3 K n ^ 2 + 2 ≤ 3 * n := by
  have ht : 1 ≤ genericSubrank K (fun _ : Fin 3 ↦ n) :=
    genericSubrank3_def K n ▸ one_le_genericSubrank3 hn
  simpa [genericSubrank3_def, Finset.sum_const] using
    genericSubrank_pow_add_le_sum (K := K) (by decide : 2 ≤ 3) ht

/-- Real square-root upper bound `(genericSubrank3 K n : ℝ) ≤ √(3n - 2)` for `1 ≤ n`. -/
theorem genericSubrank3_le_sqrt_real {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    (genericSubrank3 K n : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) := by
  have hcast : ((genericSubrank3 K n ^ 2 + 2 : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
    exact_mod_cast genericSubrank3_sq_add_two_le (K := K) hn
  push_cast at hcast
  exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Integer floor upper bound `(genericSubrank3 K n : ℤ) ≤ ⌊√(3n - 2)⌋` for `1 ≤ n`. -/
theorem genericSubrank3_le_floor_sqrt {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    (genericSubrank3 K n : ℤ) ≤ ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ := by
  rw [Int.le_floor]; simpa using genericSubrank3_le_sqrt_real (K := K) hn

/-- Natural-number square-root upper bound `genericSubrank3 K n ≤ Nat.sqrt (3 * n - 2)`. -/
theorem genericSubrank3_le_natSqrt {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    genericSubrank3 K n ≤ Nat.sqrt (3 * n - 2) := by
  rw [Nat.le_sqrt]; have hsq := genericSubrank3_sq_add_two_le (K := K) hn
  have hm : genericSubrank3 K n * genericSubrank3 K n = genericSubrank3 K n ^ 2 := (sq _).symm
  omega

/-- Over any infinite field `K`, `1 ≤ genericSubrank3 K 3 ≤ 2`. -/
theorem genericSubrank3_three_le_two (K : Type*) [Field K] [Infinite K] :
    1 ≤ genericSubrank3 K 3 ∧ genericSubrank3 K 3 ≤ 2 := by
  refine ⟨one_le_genericSubrank3 (by decide : 1 ≤ 3), ?_⟩
  have hsq := genericSubrank3_sq_add_two_le (K := K) (by decide : 1 ≤ 3); nlinarith

/-- Concrete witness over `ℚ`: `1 ≤ genericSubrank3 ℚ 3 ≤ 2` and `genericSubrank3 ℚ 4 ≤ 3`. -/
theorem genericSubrank3_rat_three_and_four :
    1 ≤ genericSubrank3 ℚ 3 ∧ genericSubrank3 ℚ 3 ≤ 2 ∧ genericSubrank3 ℚ 4 ≤ 3 := by
  obtain ⟨h1, h2⟩ := genericSubrank3_three_le_two ℚ
  have hsq4 := genericSubrank3_sq_add_two_le (K := ℚ) (by decide : 1 ≤ 4)
  exact ⟨h1, h2, by nlinarith⟩

/-- Concrete witness over `ℂ`: a nonempty Zariski-open subset of `ℂ^{3, 3, 3}` on which every
tensor has constant subrank `genericSubrank3 ℂ 3 ∈ {1, 2}`. -/
theorem exists_zariskiOpen_coordSubrank_complex_three :
    ∃ U : Set ((Fin 3 → Fin 3) → ℂ),
      @IsOpen _ (affineZariskiTopology ℂ (Fin 3 → Fin 3)) U ∧ U.Nonempty ∧
        (∀ T ∈ U, coordSubrank ℂ T = genericSubrank3 ℂ 3) ∧
          1 ≤ genericSubrank3 ℂ 3 ∧ genericSubrank3 ℂ 3 ≤ 2 := by
  obtain ⟨U, hU, hne, hsub⟩ := exists_isOpen_nonempty_coordSubrank_eq_genericSubrank3 (K := ℂ) 3
  obtain ⟨h1, h2⟩ := genericSubrank3_three_le_two ℂ
  exact ⟨U, hU, hne, hsub, h1, h2⟩

end Papers.arxiv_2205_15168
