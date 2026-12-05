module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_9.Defs
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Structured Tensor Space Decompositions and Generic Subrank Bases

Formalization of Section 4.1 (Zariski openness and closure properties of `𝒮`) from Harm Derksen,
Visu Makam, and Jeroen Zuiddam, *Subrank and Optimal Reduction of Scalar Multiplications to
Generic Tensors* (LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`).
-/

public section

namespace Papers.lipics_ccc_2022_9

open PiTensorProduct
open scoped PiTensorProduct TensorProduct

/-! ### Zariski-openness characterization of `HasGenericSliceCover` and `HasGenericTensorDecomp` -/

section ZariskiOpenness

private lemma isOpen_affineZariski_basicOpen {K σ : Type*} [Field K]
    (p : MvPolynomial σ K) :
    @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      {x : σ → K | MvPolynomial.aeval x p ≠ 0} := by
  rw [AlgebraicGeometry.isOpen_affineZariski_iff]
  refine ⟨Ideal.span {p}, ?_⟩
  ext x
  simp [MvPolynomial.zeroLocus_span]

private lemma mulVec_surjective_iff_exists_det_submatrix_ne_zero
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (M : Matrix τ σ K) :
    M.mulVec.Surjective ↔ ∃ cIdx : τ ↪ σ, (M.submatrix id cIdx).det ≠ 0 := by
  rw [← Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  constructor
  · intro h
    have hrank : M.rank = Fintype.card τ := Matrix.mulVec_surjective_iff_rank_eq_card.1 h
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    exact linearIndependent_iff_card_eq_finrank_span.2 hrank.symm
  · intro h
    exact h.mulVec_surjective

/-- For finite index types `α` and `β`, the locus of matrices `B : (α × β) → K` whose rows are
`K`-linearly independent is open in the affine Zariski topology. -/
theorem isOpen_affineZariski_linearIndependent {K α β : Type*} [Field K]
    [Finite α] [Finite β] :
    @IsOpen ((α × β) → K) (AlgebraicGeometry.affineZariskiTopology K (α × β))
      {B : (α × β) → K | LinearIndependent K (fun a b ↦ B (a, b))} := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  let _ : TopologicalSpace ((α × β) → K) := AlgebraicGeometry.affineZariskiTopology K (α × β)
  have heq :
      {B : (α × β) → K | LinearIndependent K (fun a b ↦ B (a, b))} =
        ⋃ c : α ↪ β, {B : (α × β) → K |
          MvPolynomial.aeval B
            (Matrix.of fun a₁ a₂ : α ↦
              (MvPolynomial.X (a₁, c a₂) : MvPolynomial (α × β) K)).det ≠ 0} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    change LinearIndependent K (Matrix.of fun a b ↦ B (a, b)).row ↔ _
    rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    refine exists_congr fun c ↦ ?_
    have hmat :
        (Matrix.of fun a b ↦ B (a, b)).submatrix id c =
          (MvPolynomial.aeval B).toRingHom.mapMatrix
            (Matrix.of fun a₁ a₂ : α ↦
              (MvPolynomial.X (a₁, c a₂) : MvPolynomial (α × β) K)) := by
      ext a₁ a₂
      simp
    rw [hmat, ← RingHom.map_det]
    rfl
  rw [heq]
  exact isOpen_iUnion fun c ↦ isOpen_affineZariski_basicOpen _

/-- Whenever `Fintype.card α ≤ Fintype.card β`, there exists a matrix `B : (α × β) → K` with
linearly independent rows. -/
theorem nonempty_linearIndependent_of_card_le {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) :
    {B : (α × β) → K | LinearIndependent K (fun a b ↦ B (a, b))}.Nonempty := by
  classical
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun p ↦ if c p.1 = p.2 then 1 else 0, ?_⟩
  change LinearIndependent K (Matrix.of fun a b ↦ if c a = b then (1 : K) else 0).row
  rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  refine ⟨c, ?_⟩
  have h1 : (Matrix.of fun a b ↦ if c a = b then (1 : K) else 0).submatrix id c =
      (1 : Matrix α α K) := by
    ext a₁ a₂
    simp [Matrix.one_apply, c.injective.eq_iff]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

private noncomputable def sliceGenTensor (K : Type*) [Field K] {d : ℕ} {n a : Fin d → ℕ}
    (B : DecompTupleIdx n a → K) (p : (i : Fin d) × Fin (a i) × Fin (n i)) :
    (∀ j, Fin (n j)) → K :=
  fun x ↦ if x p.1 = p.2.2 then decompTupleGen B p.1 p.2.1 (fun j ↦ x j.1) else 0

private lemma sliceLift_decompTupleSubmodule_eq_span {K : Type*} [Field K] {d : ℕ}
    {n a : Fin d → ℕ} (B : DecompTupleIdx n a → K) (i : Fin d) :
    sliceLift K i (decompTupleSubmodule K B i) =
      Submodule.span K (Set.range fun q : Fin (a i) × Fin (n i) ↦
        sliceGenTensor K B ⟨i, q⟩) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · intro U hU
    have hcoeff : ∀ c : Fin (n i), ∃ f : Fin (a i) → K,
        sliceAt K i c U = ∑ t : Fin (a i), f t • decompTupleGen B i t := by
      intro c
      have hc := (mem_sliceLift_iff (K := K)).1 hU c
      rw [decompTupleSubmodule_eq_span, Submodule.mem_span_range_iff_exists_fun] at hc
      obtain ⟨f, hf⟩ := hc
      exact ⟨f, hf.symm⟩
    choose f hf using hcoeff
    have hUeq : U = ∑ c : Fin (n i), ∑ t : Fin (a i),
        f c t • sliceGenTensor K B ⟨i, (t, c)⟩ := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceGenTensor]
      rw [Finset.sum_eq_single (x i)]
      · have hpt := congrFun (hf (x i)) (fun j : ({i}ᶜ : Set (Fin d)) ↦ x j.1)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceAt_apply] at hpt
        have hlift : Function.subtypeNeLift i (fun j : ({i}ᶜ : Set (Fin d)) ↦ x j.1) (x i) =
            x := by
          funext j
          by_cases hj : j = i
          · subst hj; exact Function.subtypeNeLift_compl_self j _ _
          · exact Function.subtypeNeLift_compl_of_ne i _ _ j hj
        rw [hlift] at hpt
        rw [hpt]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp
      · intro c _ hc
        simp [Ne.symm hc]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    rw [hUeq]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.sum_mem _ fun t _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(t, c), rfl⟩)
  · rintro _ ⟨⟨t, c⟩, rfl⟩
    rw [SetLike.mem_coe, mem_sliceLift_iff]
    intro c'
    have hslice : sliceAt K i c' (sliceGenTensor K B ⟨i, (t, c)⟩) =
        if c' = c then decompTupleGen B i t else 0 := by
      ext y
      simp only [sliceAt_apply, sliceGenTensor, Function.subtypeNeLift_compl_self]
      split_ifs with h
      · congr 1
        funext j
        exact Function.subtypeNeLift_coe (M := fun k ↦ Fin (n k)) i y c' j
      · rfl
    rw [hslice, decompTupleSubmodule_eq_span]
    split_ifs
    · exact Submodule.subset_span ⟨t, rfl⟩
    · exact Submodule.zero_mem _

private lemma iSup_sliceLift_eq_top_iff_mulVec_surjective {K : Type*} [Field K] {d : ℕ}
    {n a : Fin d → ℕ} (B : DecompTupleIdx n a → K) :
    ⨆ i, sliceLift K i (decompTupleSubmodule K B i) = ⊤ ↔
      (Matrix.of fun (x : ∀ j, Fin (n j)) (p : (i : Fin d) × Fin (a i) × Fin (n i)) ↦
        sliceGenTensor K B p x).mulVec.Surjective := by
  have hspan :
      ⨆ i, sliceLift K i (decompTupleSubmodule K B i) =
        Submodule.span K (Set.range (sliceGenTensor K B)) := by
    simp_rw [sliceLift_decompTupleSubmodule_eq_span]
    refine le_antisymm (iSup_le fun i ↦ Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨q, rfl⟩
      exact ⟨⟨i, q⟩, rfl⟩
    · rintro _ ⟨⟨i, q⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨q, rfl⟩)
  rw [hspan]
  let M : Matrix (∀ j, Fin (n j)) ((i : Fin d) × Fin (a i) × Fin (n i)) K :=
    Matrix.of fun x p ↦ sliceGenTensor K B p x
  have hrange : LinearMap.range M.mulVecLin =
    Submodule.span K (Set.range (sliceGenTensor K B)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hvec : M.mulVecLin v = ∑ p, v p • sliceGenTensor K B p := by
        ext x
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, M]
      rw [hvec]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      ext x
      simp [Matrix.mulVec, dotProduct, M, Pi.single_apply]
  rw [← hrange, LinearMap.range_eq_top]
  rfl

/-- The locus of generator tuples `B : DecompTupleIdx n a → K` whose slice-lifts span the ambient
tensor space is open in the affine Zariski topology. -/
theorem isOpen_affineZariski_sliceCover {K : Type*} [Field K] {d : ℕ} (n a : Fin d → ℕ) :
    @IsOpen (DecompTupleIdx n a → K)
      (AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx n a))
      {B : DecompTupleIdx n a → K | ⨆ i, sliceLift K i (decompTupleSubmodule K B i) = ⊤} := by
  classical
  let _ : TopologicalSpace (DecompTupleIdx n a → K) :=
    AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx n a)
  let polyEntry (x : ∀ j, Fin (n j)) (p : (i : Fin d) × Fin (a i) × Fin (n i)) :
      MvPolynomial (DecompTupleIdx n a) K :=
    if x p.1 = p.2.2 then MvPolynomial.X ⟨p.1, (p.2.1, fun j ↦ x j.1)⟩ else 0
  have heq :
      {B : DecompTupleIdx n a → K | ⨆ i, sliceLift K i (decompTupleSubmodule K B i) = ⊤} =
        ⋃ c : (∀ j, Fin (n j)) ↪ (i : Fin d) × Fin (a i) × Fin (n i),
          {B : DecompTupleIdx n a → K |
            MvPolynomial.aeval B
              (Matrix.of fun x y : ∀ j, Fin (n j) ↦ polyEntry x (c y)).det ≠ 0} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, iSup_sliceLift_eq_top_iff_mulVec_surjective,
      mulVec_surjective_iff_exists_det_submatrix_ne_zero]
    refine exists_congr fun c ↦ ?_
    have hmat :
        (Matrix.of fun x p ↦ sliceGenTensor K B p x).submatrix id c =
          (MvPolynomial.aeval B).toRingHom.mapMatrix
            (Matrix.of fun x y ↦ polyEntry x (c y)) := by
      ext x y
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyEntry, sliceGenTensor,
        decompTupleGen_apply]
      split_ifs <;> simp
    rw [hmat, ← RingHom.map_det]
    rfl
  rw [heq]
  exact isOpen_iUnion fun c ↦ isOpen_affineZariski_basicOpen _

/-- Over any field `K`, `HasGenericSliceCover K n a` holds if and only if there exist subspaces
`W i` of exact dimension `a i` whose slice-lifts cover the tensor space. -/
theorem hasGenericSliceCover_iff_exists_submodules {K : Type*} [Field K] {d : ℕ}
    {n a : Fin d → ℕ} :
    HasGenericSliceCover K n a ↔
      ∃ W : ∀ i : Fin d, Submodule K ((∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) → K),
        (∀ i, Module.finrank K (W i) = a i) ∧ ⨆ i, sliceLift K i (W i) = ⊤ := by
  rw [hasGenericSliceCover_iff]
  constructor
  · rintro ⟨U, _, ⟨B, hB⟩, hprop⟩
    obtain ⟨hli, hcov⟩ := hprop B hB
    refine ⟨fun i ↦ decompTupleSubmodule K B i, fun i ↦ ?_, hcov⟩
    change Module.finrank K (decompTupleSubmodule K B i) = a i
    rw [decompTupleSubmodule_eq_span, finrank_span_eq_card (hli i), Fintype.card_fin]
  · rintro ⟨W, hdim, hcov⟩
    let _ : TopologicalSpace (DecompTupleIdx n a → K) :=
      AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx n a)
    let U : Set (DecompTupleIdx n a → K) :=
      (⋂ i : Fin d, {B | LinearIndependent K (decompTupleGen B i)}) ∩
        {B | ⨆ i, sliceLift K i (decompTupleSubmodule K B i) = ⊤}
    refine ⟨U, ?_, ?_, fun B hB ↦ ⟨by simpa [U] using hB.1, hB.2⟩⟩
    · refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_affineZariski_sliceCover n a)
      classical
      let idxMap : (Fin (a i) × (∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j))) → DecompTupleIdx n a :=
        fun p ↦ ⟨i, p⟩
      have heq :
          {B : DecompTupleIdx n a → K | LinearIndependent K (decompTupleGen B i)} =
            ⋃ c : Fin (a i) ↪ (∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)),
              {B : DecompTupleIdx n a → K |
                MvPolynomial.aeval B
                  (Matrix.of fun t₁ t₂ : Fin (a i) ↦
                    (MvPolynomial.X (idxMap (t₁, c t₂)) :
                      MvPolynomial (DecompTupleIdx n a) K)).det ≠ 0} := by
        ext B
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        change LinearIndependent K (Matrix.of fun t y ↦ decompTupleGen B i t y).row ↔ _
        rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
        refine exists_congr fun c ↦ ?_
        have hmat :
            (Matrix.of fun t y ↦ decompTupleGen B i t y).submatrix id c =
              (MvPolynomial.aeval B).toRingHom.mapMatrix
                (Matrix.of fun t₁ t₂ : Fin (a i) ↦
                  (MvPolynomial.X (idxMap (t₁, c t₂)) :
                    MvPolynomial (DecompTupleIdx n a) K)) := by
          ext t₁ t₂
          simp [idxMap]
        rw [hmat, ← RingHom.map_det]
        rfl
      rw [heq]
      exact isOpen_iUnion fun c ↦ isOpen_affineZariski_basicOpen _
    · let b := fun i ↦ Module.finBasisOfFinrankEq K (W i) (hdim i)
      let B₀ : DecompTupleIdx n a → K := fun ⟨i, (t, y)⟩ ↦ (b i t).1 y
      refine ⟨B₀, Set.mem_inter (Set.mem_iInter.2 fun i ↦ ?_) ?_⟩
      · have hgen : decompTupleGen B₀ i = (W i).subtype ∘ (b i) := by
          ext t y; simp [B₀]
        change LinearIndependent K (decompTupleGen B₀ i)
        rw [hgen]
        exact (b i).linearIndependent.map' (W i).subtype (Submodule.ker_subtype (W i))
      · have hsub : ∀ i, decompTupleSubmodule K B₀ i = W i := by
          intro i
          rw [decompTupleSubmodule_eq_span]
          have hgen : decompTupleGen B₀ i = (W i).subtype ∘ (b i) := by
            ext t y; simp [B₀]
          rw [hgen, Set.range_comp, ← Submodule.map_span, (b i).span_eq, Submodule.map_top,
            Submodule.range_subtype]
        simpa [hsub] using hcov

/-- Over any field `K`, `HasGenericTensorDecomp K n a` holds if and only if `(n, a) ∈ 𝒞` and
there exist subspaces `W i` of dimension `a i` whose slice-lifts cover the tensor space. -/
theorem hasGenericTensorDecomp_iff_exists_submodules {K : Type*} [Field K] {d : ℕ}
    {n a : Fin d → ℕ} :
    HasGenericTensorDecomp K n a ↔
      IsDecompParam n a ∧
      ∃ W : ∀ i : Fin d, Submodule K ((∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) → K),
        (∀ i, Module.finrank K (W i) = a i) ∧ ⨆ i, sliceLift K i (W i) = ⊤ := by
  rw [hasGenericTensorDecomp_iff]
  exact and_congr_right fun _ ↦ hasGenericSliceCover_iff_exists_submodules

/-- The coordinate slice-lift `sliceLift K i W` corresponds under `PiTensorProduct.piFunEquiv` to
the abstract tensor image `Φ_i(V_i ⊗ W_i)` via `PiTensorProduct.singleSlotInsertEquiv`. -/
theorem sliceLift_eq_piFunEquiv_singleSlotInsert
    {K : Type*} [Field K] {ι : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → ℕ} (i : ι)
    (W : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)) :
    sliceLift K i W =
      Submodule.map
        (PiTensorProduct.piFunEquiv (R := K) (fun j ↦ Fin (n j))).toLinearMap
        (Submodule.map
          (PiTensorProduct.singleSlotInsertEquiv K (fun j ↦ Fin (n j) → K) i).toLinearMap
          (LinearMap.range (TensorProduct.map
            (LinearMap.id : (Fin (n i) → K) →ₗ[K] (Fin (n i) → K))
            (W.comap (PiTensorProduct.piFunEquiv (R := K)
              (fun j : ({i}ᶜ : Set ι) ↦ Fin (n j))).toLinearMap).subtype))) := by
  classical
  cases nonempty_fintype ι
  let eAll := PiTensorProduct.piFunEquiv (R := K) (fun j ↦ Fin (n j))
  let eCompl := PiTensorProduct.piFunEquiv (R := K) (fun j : ({i}ᶜ : Set ι) ↦ Fin (n j))
  let ins := PiTensorProduct.singleSlotInsertEquiv K (fun j ↦ Fin (n j) → K) i
  let W' : Submodule K (⨂[K] j : ({i}ᶜ : Set ι), (Fin (n j) → K)) :=
    W.comap eCompl.toLinearMap
  have hformula : ∀ (v : Fin (n i) → K) (z : ⨂[K] j : ({i}ᶜ : Set ι), (Fin (n j) → K))
      (x : ∀ j, Fin (n j)),
      eAll (ins (v ⊗ₜ[K] z)) x = v (x i) * eCompl z (fun j ↦ x j.1) := by
    intro v z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      intro x
      simp only [TensorProduct.tmul_smul, map_smul, Pi.smul_apply, smul_eq_mul,
        ins, PiTensorProduct.singleSlotInsertEquiv_tmul_tprod, eAll, eCompl,
        PiTensorProduct.piFunEquiv_tprod_apply]
      rw [← Finset.mul_prod_erase (s := Finset.univ) (a := i)
        (f := fun j ↦ Function.subtypeNeLift (M := fun k ↦ Fin (n k) → K) i f v j (x j))
        (Finset.mem_univ i)]
      rw [Function.subtypeNeLift_compl_self]
      have hprod :
          (∏ j ∈ Finset.univ.erase i,
              Function.subtypeNeLift (M := fun k ↦ Fin (n k) → K) i f v j (x j)) =
            ∏ j : ({i}ᶜ : Set ι), f j (x j.1) := by
        refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ ?_)
        rw [Function.subtypeNeLift_compl_of_ne (M := fun k ↦ Fin (n k) → K)
          i f v j (Finset.ne_of_mem_erase hj)]
      rw [hprod]
      ring
    | add z₁ z₂ ih₁ ih₂ =>
      intro x
      simp only [TensorProduct.tmul_add, map_add, Pi.add_apply]
      rw [ih₁ x, ih₂ x, mul_add]
  refine le_antisymm ?_ ?_
  · intro T hT
    have hmem : ∀ a : Fin (n i), eCompl.symm (sliceAt K i a T) ∈ W' := fun a ↦ by
      simp [W', (mem_sliceLift_iff (K := K)).1 hT a]
    refine ⟨ins (∑ a : Fin (n i),
        (Pi.single a (1 : K)) ⊗ₜ[K] (eCompl.symm (sliceAt K i a T))),
        Submodule.mem_map_of_mem ⟨∑ a : Fin (n i),
          (Pi.single a (1 : K)) ⊗ₜ[K] (⟨eCompl.symm (sliceAt K i a T), hmem a⟩ : W'), ?_⟩, ?_⟩
    · simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]
    · ext x
      change eAll (ins (∑ a : Fin (n i),
          (Pi.single a (1 : K)) ⊗ₜ[K] (eCompl.symm (sliceAt K i a T)))) x = T x
      simp only [map_sum, Finset.sum_apply]
      have hterm : ∀ a : Fin (n i),
          eAll (ins ((Pi.single a (1 : K)) ⊗ₜ[K] (eCompl.symm (sliceAt K i a T)))) x =
            if a = x i then T x else 0 := by
        intro a
        rw [hformula, LinearEquiv.apply_symm_apply, sliceAt_apply]
        by_cases hax : a = x i
        · subst hax
          have hlift : Function.subtypeNeLift i (fun j : ({i}ᶜ : Set ι) ↦ x j.1) (x i) = x := by
            funext j
            by_cases hj : j = i
            · subst hj; exact Function.subtypeNeLift_compl_self j _ _
            · exact Function.subtypeNeLift_compl_of_ne i _ _ j hj
          simp [hlift]
        · rw [Pi.single_eq_of_ne (Ne.symm hax), zero_mul]
          exact (ite_eq_right_iff.mpr fun h ↦ (hax h).elim).symm
      simp [hterm]
  · rintro _ ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul v w =>
      rw [mem_sliceLift_iff]
      intro a
      have hslice : sliceAt K i a (eAll (ins (v ⊗ₜ[K] w.1))) = v a • eCompl w.1 := by
        funext y
        simp only [sliceAt_apply, hformula, Function.subtypeNeLift_compl_self, Pi.smul_apply,
          smul_eq_mul]
        simp only [Function.subtypeNeLift_coe]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]
      change sliceAt K i a (eAll (ins (v ⊗ₜ[K] w.1))) ∈ W
      rw [hslice]
      exact W.smul_mem _ w.2
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add]
      exact Submodule.add_mem _ ih₁ ih₂

end ZariskiOpenness

/-! ### Closure properties of `𝒮` (§4.1) -/

section ClosureProperties

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩

@[simp]
private lemma finCastEquiv_apply {a b : ℕ} (h : a = b) (x : Fin a) :
    finCastEquiv h x = Fin.cast h x := rfl

private def piLinEquiv (K : Type*) [Field K] {α β : Type*} (e : β ≃ α) :
    (α → K) ≃ₗ[K] (β → K) where
  toFun f b := f (e b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g a := g (e.symm a)
  left_inv f := funext fun a ↦ congrArg f (e.apply_symm_apply a)
  right_inv g := funext fun b ↦ congrArg g (e.symm_apply_apply b)

@[simp]
private lemma piLinEquiv_apply {K : Type*} [Field K] {α β : Type*} (e : β ≃ α)
    (f : α → K) (b : β) : piLinEquiv K e f b = f (e b) := rfl

@[simp]
private lemma piLinEquiv_symm_apply {K : Type*} [Field K] {α β : Type*} (e : β ≃ α)
    (g : β → K) (a : α) : (piLinEquiv K e).symm g a = g (e.symm a) := rfl

private lemma sliceLift_map_of_sliceAt {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] {n₁ : ι₁ → ℕ} {n₂ : ι₂ → ℕ}
    {i₁ : ι₁} {i₂ : ι₂}
    (Φ : ((∀ j, Fin (n₁ j)) → K) ≃ₗ[K] ((∀ j, Fin (n₂ j)) → K))
    (Φc : ((∀ j : ({i₁}ᶜ : Set ι₁), Fin (n₁ j)) → K) ≃ₗ[K]
      ((∀ j : ({i₂}ᶜ : Set ι₂), Fin (n₂ j)) → K))
    (eIdx : Fin (n₂ i₂) ≃ Fin (n₁ i₁))
    (hslice : ∀ T c, sliceAt K i₂ c (Φ T) = Φc (sliceAt K i₁ (eIdx c) T))
    (W : Submodule K ((∀ j : ({i₁}ᶜ : Set ι₁), Fin (n₁ j)) → K)) :
    sliceLift K i₂ (W.map Φc.toLinearMap) = (sliceLift K i₁ W).map Φ.toLinearMap := by
  refine le_antisymm ?_ ?_
  · intro T hT
    refine ⟨Φ.symm T, (mem_sliceLift_iff (K := K)).2 fun c ↦ ?_, Φ.apply_symm_apply T⟩
    have hc := (mem_sliceLift_iff (K := K)).1 hT (eIdx.symm c)
    rw [← Φ.apply_symm_apply T, hslice, eIdx.apply_symm_apply] at hc
    obtain ⟨u, hu, hu_eq⟩ := hc
    exact (Φc.injective hu_eq.symm) ▸ hu
  · rintro _ ⟨T, hT, rfl⟩
    rw [mem_sliceLift_iff]; intro c
    change sliceAt K i₂ c (Φ T) ∈ _
    rw [hslice]; exact ⟨_, (mem_sliceLift_iff (K := K)).1 hT _, rfl⟩

private lemma exists_superset_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (M : Submodule K V) {k : ℕ} (hM : Module.finrank K M ≤ k)
    (hk : k ≤ Module.finrank K V) :
    ∃ N : Submodule K V, M ≤ N ∧ Module.finrank K N = k := by
  obtain ⟨C, hC⟩ := M.exists_isCompl
  let m := k - Module.finrank K M
  have hm : m ≤ Module.finrank K C := by
    have := Submodule.finrank_add_eq_of_isCompl hC; omega
  let bC := Module.finBasis K C
  let Csub : Submodule K V :=
    (Submodule.span K (Set.range fun j : Fin m ↦ bC ⟨j.val, by omega⟩)).map C.subtype
  have hCsub_dim : Module.finrank K Csub = m := by
    rw [← (Submodule.equivMapOfInjective C.subtype C.injective_subtype _).finrank_eq,
      finrank_span_eq_card, Fintype.card_fin]
    exact bC.linearIndependent.comp (fun j : Fin m ↦ ⟨j.val, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  refine ⟨M ⊔ Csub, le_sup_left, ?_⟩
  have hdisj : Disjoint M Csub := hC.disjoint.mono_right (Submodule.map_subtype_le C _)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq M Csub
  rw [hdisj.eq_bot, finrank_bot, add_zero, hCsub_dim] at hsum
  omega

private lemma hasGenericTensorDecomp_equiv {K : Type*} [Field K] {d₁ d₂ : ℕ}
    (e : Fin d₁ ≃ Fin d₂) {n₁ a₁ : Fin d₁ → ℕ} {n₂ a₂ : Fin d₂ → ℕ}
    (hn : ∀ j, n₂ j = n₁ (e.symm j)) (ha : ∀ j, a₂ j = a₁ (e.symm j))
    (h : HasGenericTensorDecomp K n₁ a₁) :
    HasGenericTensorDecomp K n₂ a₂ := by
  rw [hasGenericTensorDecomp_iff_exists_submodules] at h ⊢
  obtain ⟨hp1, W₁, hdim1, hcov1⟩ := h
  rw [isDecompParam_iff] at hp1 ⊢
  obtain ⟨hn1pos, hsum1⟩ := hp1
  have hsum2 : ∑ j, a₂ j * n₂ j = ∏ j, n₂ j := by
    simp_rw [ha, hn]; rw [e.symm.sum_comp (fun i ↦ a₁ i * n₁ i), e.symm.prod_comp n₁, hsum1]
  refine ⟨⟨fun j ↦ hn j ▸ hn1pos (e.symm j), hsum2⟩, ?_⟩
  let eAll : (∀ j, Fin (n₂ j)) ≃ (∀ i, Fin (n₁ i)) :=
    { toFun := fun x i ↦ Fin.cast (by rw [hn, e.symm_apply_apply]) (x (e i))
      invFun := fun y j ↦ Fin.cast (hn j).symm (y (e.symm j))
      left_inv := fun x ↦ funext fun j ↦ Fin.ext (by
        simpa [Fin.val_cast] using congrArg (fun a ↦ (x a).val) (e.apply_symm_apply j))
      right_inv := fun y ↦ funext fun i ↦ Fin.ext (by
        simpa [Fin.val_cast] using congrArg (fun a ↦ (y a).val) (e.symm_apply_apply i)) }
  let eCompl (j : Fin d₂) :
      (∀ k : ({j}ᶜ : Set (Fin d₂)), Fin (n₂ k)) ≃
        (∀ i : ({e.symm j}ᶜ : Set (Fin d₁)), Fin (n₁ i)) :=
    { toFun := fun y i ↦ Fin.cast (by rw [hn, e.symm_apply_apply])
        (y ⟨e i.1, fun h ↦ i.2 (by simpa using congrArg e.symm h)⟩)
      invFun := fun z k ↦ Fin.cast (hn k.1).symm
        (z ⟨e.symm k.1, fun h ↦ k.2 (by simpa using congrArg e h)⟩)
      left_inv := fun y ↦ funext fun k ↦ Fin.ext (by
        have he : (⟨e (e.symm k.1), fun h ↦ k.2 (by
            simpa using e.symm.injective (congrArg e.symm h))⟩ :
            ({j}ᶜ : Set (Fin d₂))) = k := Subtype.ext (e.apply_symm_apply k.1)
        simpa [Fin.val_cast] using congrArg (fun a ↦ (y a).val) he)
      right_inv := fun z ↦ funext fun i ↦ Fin.ext (by
        have he : (⟨e.symm (e i.1), fun h ↦ i.2 (by simpa using h)⟩ :
            ({e.symm j}ᶜ : Set (Fin d₁))) = i := Subtype.ext (e.symm_apply_apply i.1)
        simpa [Fin.val_cast] using congrArg (fun a ↦ (z a).val) he) }
  let Φ := piLinEquiv K eAll
  let ΦCompl (j : Fin d₂) := piLinEquiv K (eCompl j)
  let W₂ := fun j : Fin d₂ ↦ (W₁ (e.symm j)).map (ΦCompl j).toLinearMap
  refine ⟨W₂, fun j ↦ by rw [LinearEquiv.finrank_map_eq, hdim1, ha], ?_⟩
  have hmap (j : Fin d₂) : sliceLift K j (W₂ j) =
      (sliceLift K (e.symm j) (W₁ (e.symm j))).map Φ.toLinearMap := by
    refine sliceLift_map_of_sliceAt Φ (ΦCompl j) (finCastEquiv (hn j)) (fun T c ↦ ?_) _
    funext y
    simp only [Φ, ΦCompl, sliceAt_apply, piLinEquiv_apply, finCastEquiv_apply]
    congr 1; funext i; by_cases hi : i = e.symm j
    · subst hi; apply Fin.ext
      simp only [eAll, Equiv.coe_fn_mk, Fin.val_cast]
      have hval : ∀ k, k = j →
          (Function.subtypeNeLift (M := fun a ↦ Fin (n₂ a)) j y c k).val = c.val := by
        rintro k rfl; simp [Function.subtypeNeLift_compl_self]
      rw [Function.subtypeNeLift_compl_self, Fin.val_cast]
      exact hval _ (e.apply_symm_apply j)
    · apply Fin.ext
      have hne : e i ≠ j := fun h ↦ hi (by simpa using congrArg e.symm h)
      simp [eAll, eCompl, Function.subtypeNeLift_compl_of_ne _ _ _ _ hi,
        Function.subtypeNeLift_compl_of_ne _ _ _ _ hne]
  simp_rw [hmap]
  rw [← Submodule.map_iSup, e.symm.surjective.iSup_comp (fun i ↦ sliceLift K i (W₁ i)),
    hcov1, Submodule.map_top, LinearEquiv.range]

/-- Permuting the columns of a matrix in `𝒮` preserves membership in `𝒮` (§4.1, line 652). -/
theorem hasGenericTensorDecomp_permute {K : Type*} [Field K] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) {n a : Fin d → ℕ} (h : HasGenericTensorDecomp K n a) :
    HasGenericTensorDecomp K (n ∘ σ) (a ∘ σ) :=
  hasGenericTensorDecomp_equiv σ.symm (fun _ ↦ rfl) (fun _ ↦ rfl) h

private abbrev snocNat {d : ℕ} (n : Fin d → ℕ) (x : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc (α := fun _ ↦ ℕ) n x

private lemma snocNat_castSucc {d : ℕ} (n : Fin d → ℕ) (x : ℕ) (i : Fin d) :
    snocNat n x i.castSucc = n i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) x n i

private lemma snocNat_last {d : ℕ} (n : Fin d → ℕ) (x : ℕ) :
    snocNat n x (Fin.last d) = x :=
  Fin.snoc_last (α := fun _ ↦ ℕ) x n

private def snocOneEquiv (K : Type*) [Field K] {d : ℕ} (n : Fin d → ℕ) :
    ((∀ i : Fin d, Fin (n i)) → K) ≃ₗ[K]
      ((∀ j : Fin (d + 1), Fin (snocNat n 1 j)) → K) :=
  piLinEquiv K
    { toFun := fun x i ↦ Fin.cast (snocNat_castSucc n 1 i) (x i.castSucc)
      invFun := fun y ↦ Fin.snoc (α := fun j ↦ Fin (snocNat n 1 j))
        (fun i ↦ Fin.cast (snocNat_castSucc n 1 i).symm (y i))
        (Fin.cast (snocNat_last n 1).symm (0 : Fin 1))
      left_inv := fun x ↦ funext fun j ↦ Fin.lastCases (Fin.ext (by
        have hlt : (x (Fin.last d)).val < 1 := by
          simpa [snocNat_last] using (x (Fin.last d)).isLt
        simp only [Fin.snoc_last, Fin.val_cast]; omega))
        (fun i ↦ Fin.ext (by simp)) j
      right_inv := fun y ↦ funext fun i ↦ Fin.ext (by simp) }

private def snocOneComplEquiv (K : Type*) [Field K] {d : ℕ} (n : Fin d → ℕ) (i : Fin d) :
    ((∀ l : ({i}ᶜ : Set (Fin d)), Fin (n l)) → K) ≃ₗ[K]
      ((∀ k : ({i.castSucc}ᶜ : Set (Fin (d + 1))), Fin (snocNat n 1 k)) → K) :=
  piLinEquiv K
    { toFun := fun y l ↦ Fin.cast (snocNat_castSucc n 1 l.1)
        (y ⟨l.1.castSucc, fun h ↦ l.2 (Fin.castSucc_injective d h)⟩)
      invFun := fun z k ↦
        if hk : k.1 = Fin.last d then Fin.cast (by rw [hk, snocNat_last]) (0 : Fin 1)
        else
          let l : Fin d := ⟨k.1.val, Nat.lt_of_le_of_ne (Fin.is_le k.1) (Fin.val_ne_of_ne hk)⟩
          have hli : l ∈ ({i}ᶜ : Set (Fin d)) :=
            fun h ↦ k.2 (by ext; simpa [l] using congrArg Fin.val h)
          have hcast : snocNat n 1 k.1 = n l := by
            rw [show k.1 = l.castSucc from Fin.ext rfl, snocNat_castSucc]
          Fin.cast hcast.symm (z ⟨l, hli⟩)
      left_inv := fun y ↦ funext fun ⟨k, hk⟩ ↦ by
        dsimp only; split_ifs with hkd
        · apply Fin.ext
          have hlt : (y ⟨k, hk⟩).val < 1 := by
            simpa [hkd, snocNat_last] using (y ⟨k, hk⟩).isLt
          simp only [Fin.val_cast]; omega
        · apply Fin.ext; simp
      right_inv := fun z ↦ funext fun ⟨l, _⟩ ↦ Fin.ext (by simp [Fin.castSucc_ne_last l]) }

private def snocOneLastEquiv (K : Type*) [Field K] {d : ℕ} (n : Fin d → ℕ) :
    ((∀ i : Fin d, Fin (n i)) → K) ≃ₗ[K]
      ((∀ k : ({Fin.last d}ᶜ : Set (Fin (d + 1))), Fin (snocNat n 1 k)) → K) :=
  piLinEquiv K
    { toFun := fun y i ↦
        Fin.cast (snocNat_castSucc n 1 i) (y ⟨i.castSucc, Fin.castSucc_ne_last i⟩)
      invFun := fun z k ↦
        let i : Fin d := ⟨k.1.val, Nat.lt_of_le_of_ne (Fin.is_le k.1) (Fin.val_ne_of_ne k.2)⟩
        have hcast : snocNat n 1 k.1 = n i := by
          rw [show k.1 = i.castSucc from Fin.ext rfl, snocNat_castSucc]
        Fin.cast hcast.symm (z i)
      left_inv := fun _ ↦ funext fun _ ↦ Fin.ext (by simp)
      right_inv := fun _ ↦ funext fun _ ↦ Fin.ext (by simp) }

private lemma sliceLift_snocOne_castSucc {K : Type*} [Field K] {d : ℕ} (n : Fin d → ℕ)
    (i : Fin d) (W : Submodule K ((∀ l : ({i}ᶜ : Set (Fin d)), Fin (n l)) → K)) :
    sliceLift K i.castSucc (W.map (snocOneComplEquiv K n i).toLinearMap) =
      (sliceLift K i W).map (snocOneEquiv K n).toLinearMap := by
  refine sliceLift_map_of_sliceAt (snocOneEquiv K n) (snocOneComplEquiv K n i)
    (finCastEquiv (snocNat_castSucc n 1 i)) (fun T c ↦ ?_) W
  funext y
  simp only [snocOneEquiv, snocOneComplEquiv, sliceAt_apply, piLinEquiv_apply, finCastEquiv_apply]
  congr 1; funext l; by_cases hl : l = i
  · subst hl; apply Fin.ext; simp [Function.subtypeNeLift_compl_self]
  · apply Fin.ext
    have hne : l.castSucc ≠ i.castSucc := fun h ↦ hl (Fin.castSucc_injective d h)
    simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ hl,
      Function.subtypeNeLift_compl_of_ne _ _ _ _ hne]

private lemma sliceLift_snocOne_last {K : Type*} [Field K] {d : ℕ} (n : Fin d → ℕ)
    (W : Submodule K ((∀ i : Fin d, Fin (n i)) → K)) :
    sliceLift K (Fin.last d) (W.map (snocOneLastEquiv K n).toLinearMap) =
      W.map (snocOneEquiv K n).toLinearMap := by
  have hslice : ∀ (T : (∀ i : Fin d, Fin (n i)) → K) (c : Fin (snocNat n 1 (Fin.last d))),
      sliceAt K (Fin.last d) c (snocOneEquiv K n T) = snocOneLastEquiv K n T := by
    intro T c; funext y
    simp only [snocOneEquiv, snocOneLastEquiv, sliceAt_apply, piLinEquiv_apply]
    congr 1; funext i; apply Fin.ext
    simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ (Fin.castSucc_ne_last i)]
  refine le_antisymm ?_ ?_
  · intro T hT
    have hc := (mem_sliceLift_iff (K := K)).1 hT (Fin.cast (snocNat_last n 1).symm (0 : Fin 1))
    rw [← (snocOneEquiv K n).apply_symm_apply T, hslice] at hc
    obtain ⟨u, hu, hu_eq⟩ := hc
    exact ⟨u, hu, by rw [← (snocOneLastEquiv K n).injective hu_eq.symm,
      LinearEquiv.coe_coe, (snocOneEquiv K n).apply_symm_apply]⟩
  · rintro _ ⟨T, hT, rfl⟩
    rw [mem_sliceLift_iff]; intro c
    change sliceAt K (Fin.last d) c (snocOneEquiv K n T) ∈ _
    rw [hslice]; exact ⟨T, hT, rfl⟩

/-- Appending a column `(1, 0)^T` preserves membership in `𝒮` (§4.1, line 652). -/
theorem hasGenericTensorDecomp_snoc_one_zero {K : Type*} [Field K] {d : ℕ}
    (n a : Fin d → ℕ) :
    HasGenericTensorDecomp K n a ↔
      HasGenericTensorDecomp K (Fin.snoc n 1) (Fin.snoc a 0) := by
  change HasGenericTensorDecomp K n a ↔ HasGenericTensorDecomp K (snocNat n 1) (snocNat a 0)
  rw [hasGenericTensorDecomp_iff_exists_submodules,
    hasGenericTensorDecomp_iff_exists_submodules, isDecompParam_iff, isDecompParam_iff]
  have hparam : ((∀ i, 0 < n i) ∧ ∑ i, a i * n i = ∏ i, n i) ↔
      ((∀ j, 0 < snocNat n 1 j) ∧ ∑ j, snocNat a 0 j * snocNat n 1 j = ∏ j, snocNat n 1 j) := by
    simp only [snocNat, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, add_zero, mul_one]
    exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using h i) j, hs⟩,
      fun ⟨h, hs⟩ ↦ ⟨fun i ↦ by simpa using h i.castSucc, hs⟩⟩
  have hbot : sliceLift K (Fin.last d)
      (⊥ : Submodule K ((∀ k : ({Fin.last d}ᶜ : Set (Fin (d + 1))), Fin (snocNat n 1 k)) → K)) =
      ⊥ := by
    have h := sliceLift_snocOne_last (K := K) n ⊥
    rwa [Submodule.map_bot, Submodule.map_bot] at h
  have hsplit (W : ∀ j : Fin (d + 1),
      Submodule K ((∀ k : ({j}ᶜ : Set (Fin (d + 1))), Fin (snocNat n 1 k)) → K)) :
      (⨆ j : Fin (d + 1), sliceLift K j (W j)) =
        (⨆ i : Fin d, sliceLift K i.castSucc (W i.castSucc)) ⊔
          sliceLift K (Fin.last d) (W (Fin.last d)) :=
    le_antisymm (iSup_le fun j ↦ Fin.lastCases le_sup_right
      (fun i ↦ le_trans (le_iSup (fun i ↦ sliceLift K i.castSucc (W i.castSucc)) i) le_sup_left) j)
      (sup_le (iSup_le fun i ↦ le_iSup (fun j ↦ sliceLift K j (W j)) i.castSucc)
        (le_iSup (fun j ↦ sliceLift K j (W j)) (Fin.last d)))
  constructor
  · rintro ⟨hp, W, hdim, hcov⟩
    refine ⟨hparam.1 hp,
      Fin.lastCases ⊥ fun i ↦ (W i).map (snocOneComplEquiv K n i).toLinearMap,
      fun j ↦ ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last => simp
      | cast i => rw [(LinearEquiv.ofEq _ _ (Fin.lastCases_castSucc i)).finrank_eq,
          LinearEquiv.finrank_map_eq, hdim i, snocNat_castSucc]
    · rw [hsplit]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hbot, sup_bot_eq,
        sliceLift_snocOne_castSucc, ← Submodule.map_iSup, hcov, Submodule.map_top,
        LinearEquiv.range]
  · rintro ⟨hp, W', hdim', hcov'⟩
    have hlast_bot : W' (Fin.last d) = ⊥ :=
      Submodule.finrank_eq_zero.1 (by simpa using hdim' (Fin.last d))
    let W := fun i : Fin d ↦ (W' i.castSucc).map (snocOneComplEquiv K n i).symm.toLinearMap
    refine ⟨hparam.2 hp, W,
      fun i ↦ by rw [LinearEquiv.finrank_map_eq]; simpa using hdim' i.castSucc, ?_⟩
    have hW' (i : Fin d) : (W i).map (snocOneComplEquiv K n i).toLinearMap = W' i.castSucc := by
      dsimp only [W]; rw [← Submodule.map_comp]; simp [LinearEquiv.comp_coe]
    rw [hsplit, hlast_bot, hbot, sup_bot_eq] at hcov'
    have hsup : (⨆ i : Fin d, (sliceLift K i (W i)).map (snocOneEquiv K n).toLinearMap) = ⊤ := by
      simpa [← sliceLift_snocOne_castSucc, hW'] using hcov'
    rw [← Submodule.map_iSup] at hsup
    exact Submodule.map_injective_of_injective (snocOneEquiv K n).injective
      (by simpa [Submodule.map_top, LinearEquiv.range] using hsup)

/-- A single column `(n, 1)^T` lies in `𝒮` for every `n > 0` (§4.1, line 652). -/
theorem hasGenericTensorDecomp_finOne {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    HasGenericTensorDecomp K ![n] ![1] := by
  rw [hasGenericTensorDecomp_iff_exists_submodules, isDecompParam_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; exact hn, by simp⟩, fun _ ↦ ⊤, fun i ↦ ?_, ?_⟩
  · have : IsEmpty ({i}ᶜ : Set (Fin 1)) := ⟨fun ⟨a, ha⟩ ↦ ha (by fin_cases i; fin_cases a; rfl)⟩
    dsimp only; rw [finrank_top, Module.finrank_pi_fintype]; simp
  · exact le_antisymm le_top
      (le_iSup_of_le 0 fun T _ ↦ (mem_sliceLift_iff (K := K)).2 fun _ ↦ trivial)

/-- Equation (4) of §4.1: splitting a `(1, b₁ + b₂)^T` column into `(1, b₁)^T` and `(1, b₂)^T`
preserves membership in `𝒮`. -/
theorem hasGenericTensorDecomp_split_one_one {K : Type*} [Field K] {d : ℕ}
    (n a : Fin d → ℕ) (b₁ b₂ : ℕ) :
    HasGenericTensorDecomp K (Fin.snoc (Fin.snoc n 1) 1) (Fin.snoc (Fin.snoc a b₁) b₂) ↔
      HasGenericTensorDecomp K (Fin.snoc n 1) (Fin.snoc a (b₁ + b₂)) := by
  change HasGenericTensorDecomp K (snocNat (snocNat n 1) 1) (snocNat (snocNat a b₁) b₂) ↔
    HasGenericTensorDecomp K (snocNat n 1) (snocNat a (b₁ + b₂))
  rw [hasGenericTensorDecomp_iff_exists_submodules,
    hasGenericTensorDecomp_iff_exists_submodules, isDecompParam_iff, isDecompParam_iff]
  let n₁ := snocNat n 1; let a₁ := snocNat a (b₁ + b₂)
  let n₂ := snocNat n₁ 1; let a₂ := snocNat (snocNat a b₁) b₂
  let Φ₁ := snocOneEquiv K n₁; let ΦCompl := snocOneComplEquiv K n₁
  let ΦLast := snocOneLastEquiv K n₁
  have hparam : ((∀ j, 0 < n₂ j) ∧ ∑ j, a₂ j * n₂ j = ∏ j, n₂ j) ↔
      ((∀ i, 0 < n₁ i) ∧ ∑ i, a₁ i * n₁ i = ∏ i, n₁ i) := by
    simp only [n₂, a₂, n₁, a₁, snocNat, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    exact ⟨fun ⟨h, _hs⟩ ↦ ⟨fun i ↦ Fin.lastCases (by simp)
      (fun j ↦ by simpa using h j.castSucc.castSucc) i, by linarith⟩,
      fun ⟨h, _hs⟩ ↦ ⟨fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using h i) j, by linarith⟩⟩
  let lastToPenult :
      ((∀ i : Fin (d + 1), Fin (n₁ i)) → K) ≃ₗ[K]
        ((∀ l : ({Fin.last d}ᶜ : Set (Fin (d + 1))), Fin (n₁ l)) → K) :=
    (snocOneEquiv K n).symm.trans (snocOneLastEquiv K n)
  have hpenult_eq (W : Submodule K ((∀ i : Fin (d + 1), Fin (n₁ i)) → K)) :
      sliceLift K (Fin.last d) (W.map lastToPenult.toLinearMap) = W := by
    have h1 := sliceLift_snocOne_last (K := K) n (W.map (snocOneEquiv K n).symm.toLinearMap)
    rw [← Submodule.map_comp, ← Submodule.map_comp] at h1
    simpa [lastToPenult, LinearEquiv.comp_coe] using h1
  constructor
  · rintro ⟨hp2, W₂, hdim₂, hcov₂⟩
    have hp1 := hparam.1 hp2
    let Wd1 := (W₂ (Fin.last d).castSucc).map (ΦCompl (Fin.last d)).symm.toLinearMap
    let Wd2 := ((W₂ (Fin.last (d + 1))).map ΦLast.symm.toLinearMap).map lastToPenult.toLinearMap
    have hle_sum : Module.finrank K ↥(Wd1 ⊔ Wd2) ≤ b₁ + b₂ := by
      have h1 : Module.finrank K Wd1 = b₁ := by
        rw [LinearEquiv.finrank_map_eq]; simpa [a₂, snocNat] using hdim₂ (Fin.last d).castSucc
      have h2 : Module.finrank K Wd2 = b₂ := by
        rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
        simpa [a₂, snocNat] using hdim₂ (Fin.last (d + 1))
      have := Submodule.finrank_sup_add_finrank_inf_eq Wd1 Wd2; omega
    have hsum_le_amb : b₁ + b₂ ≤
        Module.finrank K ((∀ l : ({Fin.last d}ᶜ : Set (Fin (d + 1))), Fin (n₁ l)) → K) := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Fintype.card_pi, Fintype.card_fin]
      let e : ({Fin.last d}ᶜ : Set (Fin (d + 1))) ≃ Fin d :=
        { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val, Nat.lt_of_le_of_ne (Fin.is_le j) (Fin.val_ne_of_ne hj)⟩
          invFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hprod_amb : (∏ l : ({Fin.last d}ᶜ : Set (Fin (d + 1))), n₁ l) = ∏ i : Fin d, n i :=
        Fintype.prod_equiv e _ _ fun ⟨j, hj⟩ ↦ by
          have hlt : j.val < d := Nat.lt_of_le_of_ne (Fin.is_le j) (Fin.val_ne_of_ne hj)
          have h1 : n₁ j = snocNat n 1 (⟨j.val, hlt⟩ : Fin d).castSucc :=
            congrArg n₁ (Fin.ext rfl).symm
          rw [h1, snocNat_castSucc]; rfl
      have hprod_eq := hp1.2
      simp only [n₁, a₁, snocNat, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, mul_one] at hprod_eq
      omega
    obtain ⟨Wd, hWd_le, hWd_dim⟩ := exists_superset_finrank_eq (Wd1 ⊔ Wd2) hle_sum hsum_le_amb
    let W₁ : ∀ i : Fin (d + 1),
        Submodule K ((∀ l : ({i}ᶜ : Set (Fin (d + 1))), Fin (n₁ l)) → K) :=
      Fin.lastCases Wd fun j ↦ (W₂ j.castSucc.castSucc).map (ΦCompl j.castSucc).symm.toLinearMap
    refine ⟨hp1, W₁, fun i ↦ Fin.lastCases
      (by rw [(LinearEquiv.ofEq _ _ Fin.lastCases_last).finrank_eq, hWd_dim, snocNat_last])
      (fun j ↦ by
        rw [(LinearEquiv.ofEq _ _ (Fin.lastCases_castSucc j)).finrank_eq,
          LinearEquiv.finrank_map_eq, snocNat_castSucc]
        simpa [a₂, snocNat] using hdim₂ j.castSucc.castSucc) i, ?_⟩
    have hcov_lift : (⨆ i : Fin (d + 1), (sliceLift K i (W₁ i)).map Φ₁.toLinearMap) = ⊤ := by
      refine le_antisymm le_top ?_; rw [← hcov₂]
      refine iSup_le (Fin.lastCases ?_ (Fin.lastCases ?_ fun m ↦ ?_))
      · have hsub : W₂ (Fin.last (d + 1)) ≤
            ((W₁ (Fin.last d)).map lastToPenult.symm.toLinearMap).map ΦLast.toLinearMap := by
          have h1 : (Wd2.map lastToPenult.symm.toLinearMap).map ΦLast.toLinearMap =
              W₂ (Fin.last (d + 1)) := by
            ext u; simp [Wd2]
          rw [← h1]; exact Submodule.map_mono (Submodule.map_mono (le_trans le_sup_right
            (by simpa [W₁] using hWd_le)))
        refine (sliceLift_mono K _ hsub).trans ?_
        rw [sliceLift_snocOne_last n₁ _]
        have h2 := hpenult_eq ((W₁ (Fin.last d)).map lastToPenult.symm.toLinearMap)
        rw [← Submodule.map_comp] at h2
        simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, Submodule.map_id] at h2
        rw [← h2]; exact le_iSup (fun i ↦ (sliceLift K i (W₁ i)).map Φ₁.toLinearMap) (Fin.last d)
      · have hsub : W₂ (Fin.last d).castSucc ≤
            (W₁ (Fin.last d)).map (ΦCompl (Fin.last d)).toLinearMap := by
          have h1 : W₂ (Fin.last d).castSucc = Wd1.map (ΦCompl (Fin.last d)).toLinearMap := by
            rw [← Submodule.map_comp]; simp [LinearEquiv.comp_coe]
          rw [h1]; exact Submodule.map_mono (le_trans le_sup_left (by simpa [W₁] using hWd_le))
        exact (sliceLift_mono K _ hsub).trans (by
          rw [sliceLift_snocOne_castSucc n₁ (Fin.last d)]
          exact le_iSup (fun k ↦ (sliceLift K k (W₁ k)).map Φ₁.toLinearMap) (Fin.last d))
      · have h1 : W₂ m.castSucc.castSucc = (W₁ m.castSucc).map (ΦCompl m.castSucc).toLinearMap := by
          have hW1 : W₁ m.castSucc =
              (W₂ m.castSucc.castSucc).map (ΦCompl m.castSucc).symm.toLinearMap :=
            Fin.lastCases_castSucc m
          rw [hW1, ← Submodule.map_comp]; simp [LinearEquiv.comp_coe]
        rw [h1, sliceLift_snocOne_castSucc n₁ m.castSucc]
        exact le_iSup (fun k ↦ (sliceLift K k (W₁ k)).map Φ₁.toLinearMap) m.castSucc
    rw [← Submodule.map_iSup] at hcov_lift
    exact Submodule.map_injective_of_injective Φ₁.injective
      (by simpa [Submodule.map_top, LinearEquiv.range] using hcov_lift)
  · rintro ⟨hp1, W₁, hdim₁, hcov₁⟩
    have hlast_dim : Module.finrank K (W₁ (Fin.last d)) = b₁ + b₂ := by
      simpa [a₁, snocNat] using hdim₁ (Fin.last d)
    let b := Module.finBasisOfFinrankEq K (W₁ (Fin.last d)) hlast_dim
    let Wd1 := (Submodule.span K (Set.range fun j : Fin b₁ ↦ b (Fin.castAdd b₂ j))).map
      (W₁ (Fin.last d)).subtype
    let Wd2 := (Submodule.span K (Set.range fun j : Fin b₂ ↦ b (Fin.natAdd b₁ j))).map
      (W₁ (Fin.last d)).subtype
    have hWd1_dim : Module.finrank K Wd1 = b₁ := by
      rw [← (Submodule.equivMapOfInjective _ (W₁ (Fin.last d)).injective_subtype _).finrank_eq,
        finrank_span_eq_card, Fintype.card_fin]
      exact b.linearIndependent.comp (Fin.castAdd b₂) (Fin.castAdd_injective _ _)
    have hWd2_dim : Module.finrank K Wd2 = b₂ := by
      rw [← (Submodule.equivMapOfInjective _ (W₁ (Fin.last d)).injective_subtype _).finrank_eq,
        finrank_span_eq_card, Fintype.card_fin]
      exact b.linearIndependent.comp (Fin.natAdd b₁) (Fin.natAdd_injective _ _)
    have hWd_sup : Wd1 ⊔ Wd2 = W₁ (Fin.last d) := by
      rw [← Submodule.map_sup, ← Submodule.span_union]
      have hunion : Set.range (fun j : Fin b₁ ↦ b (Fin.castAdd b₂ j)) ∪
          Set.range (fun j : Fin b₂ ↦ b (Fin.natAdd b₁ j)) = Set.range b := by
        ext x; simp only [Set.mem_union, Set.mem_range]
        refine ⟨by rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
        by_cases h : i.val < b₁
        · exact Or.inl ⟨⟨i.val, h⟩, hi⟩
        · exact Or.inr ⟨⟨i.val - b₁, by omega⟩, by rw [← hi]; congr 1; ext; simp; omega⟩
      rw [hunion, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    let W₂ : ∀ j : Fin (d + 1 + 1),
        Submodule K ((∀ k : ({j}ᶜ : Set (Fin (d + 1 + 1))), Fin (n₂ k)) → K) :=
      Fin.lastCases ((Wd2.map lastToPenult.symm.toLinearMap).map ΦLast.toLinearMap) fun i ↦
        Fin.lastCases (Wd1.map (ΦCompl (Fin.last d)).toLinearMap)
          (fun m ↦ (W₁ m.castSucc).map (ΦCompl m.castSucc).toLinearMap) i
    refine ⟨hparam.2 hp1, W₂, Fin.lastCases
      (by rw [(LinearEquiv.ofEq _ _ Fin.lastCases_last).finrank_eq,
        LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hWd2_dim, snocNat_last])
      (Fin.lastCases
        (by rw [(LinearEquiv.ofEq _ _ ((Fin.lastCases_castSucc _).trans
              Fin.lastCases_last)).finrank_eq, LinearEquiv.finrank_map_eq, hWd1_dim,
            snocNat_castSucc, snocNat_last])
        (fun m ↦ by
          rw [(LinearEquiv.ofEq _ _ ((Fin.lastCases_castSucc _).trans
                (Fin.lastCases_castSucc _))).finrank_eq,
            LinearEquiv.finrank_map_eq, snocNat_castSucc, snocNat_castSucc]
          simpa [a₁, snocNat] using hdim₁ m.castSucc)), ?_⟩
    have h1 : sliceLift K (Fin.last d).castSucc (W₂ (Fin.last d).castSucc) =
        (sliceLift K (Fin.last d) Wd1).map Φ₁.toLinearMap := by
      dsimp only [W₂]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact sliceLift_snocOne_castSucc n₁ (Fin.last d) Wd1
    have h2 : sliceLift K (Fin.last (d + 1)) (W₂ (Fin.last (d + 1))) =
        (sliceLift K (Fin.last d) Wd2).map Φ₁.toLinearMap := by
      dsimp only [W₂]; rw [Fin.lastCases_last]
      have hlast := sliceLift_snocOne_last (K := K) n₁ (Wd2.map lastToPenult.symm.toLinearMap)
      have hpen := hpenult_eq (Wd2.map lastToPenult.symm.toLinearMap)
      rw [← Submodule.map_comp] at hpen
      simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, Submodule.map_id] at hpen
      exact hpen ▸ hlast
    have hcov' : (⨆ i : Fin (d + 1), (sliceLift K i (W₁ i)).map Φ₁.toLinearMap) = ⊤ := by
      rw [← Submodule.map_iSup, hcov₁, Submodule.map_top, LinearEquiv.range]
    refine le_antisymm le_top ?_; rw [← hcov']
    refine iSup_le (Fin.lastCases ?_ fun m ↦ ?_)
    · rw [← hWd_sup, sliceLift_sup, Submodule.map_sup, ← h1, ← h2]
      exact sup_le (le_iSup (fun j ↦ sliceLift K j (W₂ j)) (Fin.last d).castSucc)
        (le_iSup (fun j ↦ sliceLift K j (W₂ j)) (Fin.last (d + 1)))
    · have hm : sliceLift K m.castSucc.castSucc (W₂ m.castSucc.castSucc) =
          (sliceLift K m.castSucc (W₁ m.castSucc)).map Φ₁.toLinearMap := by
        dsimp only [W₂]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact sliceLift_snocOne_castSucc n₁ m.castSucc (W₁ m.castSucc)
      exact hm ▸ le_iSup (fun j ↦ sliceLift K j (W₂ j)) m.castSucc.castSucc

/-- Putting the full complementary space at a single coordinate `i₀` and `0` elsewhere gives an
element of `𝒮`. -/
theorem hasGenericTensorDecomp_single_full {K : Type*} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (i₀ : Fin d) :
    HasGenericTensorDecomp K n
      (fun i ↦ if i = i₀ then ∏ j : ({i₀}ᶜ : Set (Fin d)), n j else 0) := by
  rw [hasGenericTensorDecomp_iff_exists_submodules, isDecompParam_iff]
  have hprod_eq : (∏ j : ({i₀}ᶜ : Set (Fin d)), n j) * n i₀ = ∏ j : Fin d, n j := by
    have h := Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i₀)
    have herase : (∏ j ∈ Finset.univ.erase i₀, n j) = ∏ j : ({i₀}ᶜ : Set (Fin d)), n j :=
      Finset.prod_bij (t := (Finset.univ : Finset ({i₀}ᶜ : Set (Fin d))))
        (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Subtype.ext_iff.mp heq)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [herase, mul_comm] at h; exact h
  refine ⟨⟨hn, by simp [Finset.sum_ite_eq', hprod_eq]⟩,
    fun i ↦ if i = i₀ then ⊤ else ⊥, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      have hif : (if i = i then
          (⊤ : Submodule K ((∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) → K)) else ⊥) = ⊤ :=
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
      rw [(LinearEquiv.ofEq _ _ hif).finrank_eq, finrank_top, Module.finrank_pi_fintype]
      simp [Fintype.card_pi]
    · have hif : (if i = i₀ then
          (⊤ : Submodule K ((∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) → K)) else ⊥) = ⊥ :=
        ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)
      rw [(LinearEquiv.ofEq _ _ hif).finrank_eq, finrank_bot,
        ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
  · exact le_antisymm le_top
      (le_iSup_of_le i₀ fun T _ ↦ (mem_sliceLift_iff (K := K)).2 fun _ ↦ by simp)

/-- Explicit 3-tensor family `![n, n, 1] / ![k, 0, n^2 - k * n] ∈ 𝒮` for `0 < n` and `k ≤ n`. -/
theorem hasGenericTensorDecomp_three_one {K : Type*} [Field K] {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    HasGenericTensorDecomp K ![n, n, 1] ![k, 0, n ^ 2 - k * n] := by
  rw [hasGenericTensorDecomp_iff_exists_submodules, isDecompParam_iff]
  have hk_le : k * n ≤ n ^ 2 := (Nat.mul_le_mul_right n hk).trans_eq (sq n).symm
  have hparam : (∀ i : Fin 3, 0 < ![n, n, 1] i) ∧
      ∑ i : Fin 3, ![k, 0, n ^ 2 - k * n] i * ![n, n, 1] i = ∏ i : Fin 3, ![n, n, 1] i := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [hn], ?_⟩
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, add_zero]
    simp only [Matrix.tail_cons, Matrix.head_cons, mul_one]
    rw [Nat.add_sub_of_le hk_le, sq]
  refine ⟨hparam, ?_⟩
  let V0 := ((∀ j : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![n, n, 1] j)) → K)
  let V2 := ((∀ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![n, n, 1] j)) → K)
  have hdimV0 : Module.finrank K V0 = n := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_pi, Fintype.card_fin]
    let e : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val - 1, by fin_cases j <;> simp_all⟩
        invFun := fun i ↦ ⟨i.succ, by fin_cases i <;> decide⟩
        left_inv := fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact (hj rfl).elim; rfl; rfl]
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [Fintype.prod_equiv e _ (fun i ↦ ![n, n, 1] i.succ) (fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> [exact (hj rfl).elim; rfl; rfl])]
    simp [Fin.prod_univ_two]
  let b0 := Module.finBasisOfFinrankEq K V0 hdimV0
  let W0 : Submodule K V0 := Submodule.span K (Set.range fun t : Fin k ↦ b0 ⟨t.val, by omega⟩)
  have hW0_dim : Module.finrank K W0 = k := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    exact b0.linearIndependent.comp (fun t : Fin k ↦ ⟨t.val, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  let z2 : Fin (![n, n, 1] 2) := ⟨0, by simp⟩
  let e2 : ((∀ j : Fin 3, Fin (![n, n, 1] j)) → K) ≃ₗ[K] V2 :=
    piLinEquiv K
      { toFun := fun (y : ∀ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![n, n, 1] j)) ↦
          Function.subtypeNeLift (M := fun k ↦ Fin (![n, n, 1] k)) (2 : Fin 3) y z2
        invFun := fun (x : ∀ j : Fin 3, Fin (![n, n, 1] j)) j ↦ x j.1
        left_inv := fun y ↦ funext fun j ↦ Fin.ext (congrArg Fin.val
          (Function.subtypeNeLift_coe (M := fun k ↦ Fin (![n, n, 1] k)) (2 : Fin 3) y z2 j))
        right_inv := fun x ↦ funext fun j ↦ by
          by_cases hj : j = 2
          · subst hj; have hlt := (x 2).isLt
            have h0 : z2 = x 2 := Fin.ext (by simp [z2] at hlt ⊢; omega)
            rw [← h0]
            exact Function.subtypeNeLift_compl_self (M := fun k ↦ Fin (![n, n, 1] k))
              (2 : Fin 3) (fun j ↦ x j.1) z2
          · exact Function.subtypeNeLift_compl_of_ne (M := fun k ↦ Fin (![n, n, 1] k))
              (2 : Fin 3) _ _ j hj }
  let L0 := (sliceLift K 0 W0).map e2.toLinearMap
  have hL0_dim : Module.finrank K L0 = k * n := by
    rw [LinearEquiv.finrank_map_eq, finrank_sliceLift, hW0_dim]; simp [mul_comm]
  obtain ⟨W2, hW2_compl⟩ := L0.exists_isCompl
  have hV2_dim : Module.finrank K V2 = n ^ 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_pi, Fintype.card_fin]
    let e : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val, by fin_cases j <;> simp_all⟩
        invFun := fun i ↦ ⟨i.castSucc, by fin_cases i <;> decide⟩
        left_inv := fun ⟨j, hj⟩ ↦ by fin_cases j <;> [rfl; rfl; exact (hj rfl).elim]
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [Fintype.prod_equiv e _ (fun i ↦ ![n, n, 1] i.castSucc) (fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> [rfl; rfl; exact (hj rfl).elim])]
    simp [Fin.prod_univ_two, sq]
  have hW2_dim : Module.finrank K W2 = n ^ 2 - k * n := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW2_compl
    rw [hL0_dim, hV2_dim] at hadd; omega
  let W : ∀ i : Fin 3, Submodule K ((∀ j : ({i}ᶜ : Set (Fin 3)), Fin (![n, n, 1] j)) → K)
    | 0 => W0 | 1 => ⊥ | 2 => W2
  refine ⟨W, fun i ↦ by fin_cases i <;> [exact hW0_dim; simp [W]; exact hW2_dim], ?_⟩
  have hslice2 : sliceLift K 2 W2 = W2.map e2.symm.toLinearMap := by
    refine le_antisymm ?_ ?_
    · intro T hT
      refine ⟨e2 T, ?_, e2.symm_apply_apply T⟩
      have hs : e2 T = sliceAt K 2 z2 T := by
        ext y; simp only [sliceAt_apply]; rfl
      rw [hs]; exact (mem_sliceLift_iff (K := K)).1 hT z2
    · rintro _ ⟨f, hf, rfl⟩
      rw [mem_sliceLift_iff]; intro c
      have hc0 : c = z2 := Fin.ext (by have := c.isLt; simp only [Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at this; simp only [z2]; omega)
      subst hc0
      have heq : sliceAt K 2 z2 (e2.symm.toLinearMap f) = f := by
        ext y; simp only [sliceAt_apply]
        change f (fun j ↦ Function.subtypeNeLift (M := fun k ↦ Fin (![n, n, 1] k))
          (2 : Fin 3) y z2 j.1) = f y
        simp only [Function.subtypeNeLift_coe]
      change sliceAt K 2 z2 (e2.symm.toLinearMap f) ∈ W2
      rw [heq]; exact hf
  have hcov02 : sliceLift K 0 W0 ⊔ sliceLift K 2 W2 = ⊤ := by
    rw [hslice2]
    have h2 := congrArg (Submodule.map e2.symm.toLinearMap) hW2_compl.sup_eq_top
    dsimp only [L0] at h2
    rw [Submodule.map_sup, Submodule.map_top, LinearEquiv.range, ← Submodule.map_comp] at h2
    simpa [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
      Submodule.map_id] using h2
  refine le_antisymm le_top ?_; rw [← hcov02]
  exact sup_le (le_iSup (fun i ↦ sliceLift K i (W i)) 0)
    (le_iSup (fun i ↦ sliceLift K i (W i)) 2)

end ClosureProperties

end Papers.lipics_ccc_2022_9
