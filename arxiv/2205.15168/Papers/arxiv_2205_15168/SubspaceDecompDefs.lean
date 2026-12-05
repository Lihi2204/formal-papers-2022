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

public import Papers.arxiv_2205_15168.Defs
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import PaperLib.AlgebraicGeometry.Variety.DominantJacobian

/-!
# Slot-Tensored Subspaces, Grassmannian Zariski Topology, and Decomposition Matrices

Subspace-decomposition definitions and Zariski-genericity equivalences from Harm Derksen, Visu
Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic
tensors* (`main-arxiv.tex`, `arXiv:2205.15168`), formalized under
standard Lean axioms.

## Source correspondence

- Section 1.3, lines 318–328 (`thm:space-decomp-333`, Footnote 5): `matSlotSubmodule1/2/3`,
  `exists_isOpen_nonempty_grassmannianTuple_span_iff_exists`.
- Section 3, lines 628–637 and 805–816 (`thm:technical-lower-bound`,
  `thm:technical-lower-bound-strong`): slice characterization and `+ Z₀` span-locus openness.
- Section 4, lines 958–966 and 1054–1068 ($\mathcal{C}$, $\mathcal{S}$, $\Phi_i$, $\odot$, and
  $M^{\odot k}$): `hatTensorSpace`, `slotInsertLinearEquiv`, `slotSubmodule`, `decompMat`,
  `decompDimSet`, `decompSet`, `mem_decompSet_iff_exists_coord`, `decompConcat`, `decompRepeat`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

universe u

/-! ### Abstract, coordinate, and 3-tensor slot-tensored subspaces -/

/-- Scoped `FiniteDimensional` synthesis for finite indexed tensor products over a field. -/
scoped instance instFiniteDimensionalPiTensorProduct (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (V : ι → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] : FiniteDimensional K (⨂[K] j, V j) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun j ↦ Module.finBasis K (V j))

/-- Complementary tensor product `⨂[K] j : {i}ᶜ, V j` omitting factor `i`. -/
abbrev hatTensorSpace (K : Type*) [CommSemiring K] {ι : Type*} (V : ι → Type*)
    [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)] (i : ι) : Type _ :=
  ⨂[K] j : ({i}ᶜ : Set ι), V j

/-- Canonical `K`-linear isomorphism `(⨂[K] j : {i}ᶜ, V j) ⊗[K] V i ≃ₗ[K] ⨂[K] j, V j`. -/
noncomputable def slotInsertLinearEquiv (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)] (i : ι) :
    (hatTensorSpace K V i ⊗[K] V i) ≃ₗ[K] (⨂[K] j, V j) :=
  (TensorProduct.comm K (hatTensorSpace K V i) (V i)).trans (singleSlotInsertEquiv K V i)

theorem slotInsertLinearEquiv_def (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)] (i : ι) :
    slotInsertLinearEquiv K V i =
      (TensorProduct.comm K _ (V i)).trans (singleSlotInsertEquiv K V i) := by rfl

section AbstractSlot

variable {K ι : Type*} [CommSemiring K] {V : ι → Type*}
  [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)]

@[simp, grind =] theorem slotInsertLinearEquiv_tmul_tprod [DecidableEq ι] (i : ι)
    (m : ∀ j : ({i}ᶜ : Set ι), V j) (v : V i) :
    slotInsertLinearEquiv K V i ((⨂ₜ[K] j : ({i}ᶜ : Set ι), m j) ⊗ₜ[K] v) =
      ⨂ₜ[K] j, Function.subtypeNeLift i m v j := by simp [slotInsertLinearEquiv_def]

@[simp, grind =] theorem slotInsertLinearEquiv_symm_tprod [DecidableEq ι] (i : ι) (f : ∀ j, V j) :
    (slotInsertLinearEquiv K V i).symm (⨂ₜ[K] j, f j) =
      (⨂ₜ[K] j : ({i}ᶜ : Set ι), f j) ⊗ₜ[K] f i := by simp [slotInsertLinearEquiv_def]

private lemma subtypeNeLift_congr_dec {M : ι → Type*} (inst₁ inst₂ : DecidableEq ι)
    (i : ι) (m : ∀ j : ({i}ᶜ : Set ι), M j) (v : M i) :
    @Function.subtypeNeLift ι inst₁ M i m v = @Function.subtypeNeLift ι inst₂ M i m v := by
  ext j; by_cases hj : j = i
  · subst hj
    rw [@Function.subtypeNeLift_compl_self ι inst₁, @Function.subtypeNeLift_compl_self ι inst₂]
  · rw [@Function.subtypeNeLift_compl_of_ne ι inst₁ _ _ _ _ _ hj,
      @Function.subtypeNeLift_compl_of_ne ι inst₂ _ _ _ _ _ hj]

private lemma slotInsertLinearEquiv_congr_dec (inst₁ inst₂ : DecidableEq ι) (i : ι) :
    @slotInsertLinearEquiv K _ ι inst₁ V _ _ i = @slotInsertLinearEquiv K _ ι inst₂ V _ _ i := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦
    LinearMap.ext fun v ↦ ?_)
  simp [slotInsertLinearEquiv_tmul_tprod, subtypeNeLift_congr_dec inst₁ inst₂]

/-- Submodule of `⨂[K] j, V j` spanned by inserting `W ⊗[K] V i` into slot `i`. -/
noncomputable def slotSubmodule (i : ι) (W : Submodule K (hatTensorSpace K V i)) :
    Submodule K (⨂[K] j, V j) :=
  let _ : DecidableEq ι := Classical.decEq ι
  LinearMap.range ((slotInsertLinearEquiv K V i).toLinearMap.comp (W.subtype.rTensor (V i)))

theorem slotSubmodule_def [DecidableEq ι] (i : ι) (W : Submodule K (hatTensorSpace K V i)) :
    slotSubmodule i W = LinearMap.range
      ((slotInsertLinearEquiv K V i).toLinearMap.comp (W.subtype.rTensor (V i))) := by
  dsimp [slotSubmodule]; rw [slotInsertLinearEquiv_congr_dec (Classical.decEq ι) _]

theorem slotSubmodule_eq_span [DecidableEq ι] (i : ι) (W : Submodule K (hatTensorSpace K V i)) :
    slotSubmodule i W =
      Submodule.span K {t | ∃ w ∈ W, ∃ v : V i, slotInsertLinearEquiv K V i (w ⊗ₜ[K] v) = t} := by
  rw [slotSubmodule_def]; refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul w v => exact Submodule.subset_span ⟨w.1, w.2, v, rfl⟩
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨w, hw, v, rfl⟩; exact ⟨⟨w, hw⟩ ⊗ₜ[K] v, rfl⟩

theorem slotInsertLinearEquiv_tmul_mem_slotSubmodule [DecidableEq ι] {i : ι}
    {W : Submodule K (hatTensorSpace K V i)} {w : hatTensorSpace K V i} (hw : w ∈ W) (v : V i) :
    slotInsertLinearEquiv K V i (w ⊗ₜ[K] v) ∈ slotSubmodule i W := by
  rw [slotSubmodule_eq_span]; exact Submodule.subset_span ⟨w, hw, v, rfl⟩

@[simp] theorem slotSubmodule_bot (i : ι) :
    slotSubmodule i (⊥ : Submodule K (hatTensorSpace K V i)) = ⊥ := by
  classical
  rw [slotSubmodule_eq_span, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨w, hw, v, rfl⟩; simp [(Submodule.mem_bot K).1 hw]

@[simp] theorem slotSubmodule_top (i : ι) :
    slotSubmodule i (⊤ : Submodule K (hatTensorSpace K V i)) = ⊤ := by
  classical
  rw [slotSubmodule_eq_span, eq_top_iff]; rintro t -
  obtain ⟨z, rfl⟩ := (slotInsertLinearEquiv K V i).surjective t
  induction z using TensorProduct.inductionOn with
  | tmul w v => exact Submodule.subset_span ⟨w, trivial, v, rfl⟩
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

theorem slotSubmodule_mono {i : ι} {W₁ W₂ : Submodule K (hatTensorSpace K V i)} (h : W₁ ≤ W₂) :
    slotSubmodule i W₁ ≤ slotSubmodule i W₂ := by
  classical
  rw [slotSubmodule_eq_span, slotSubmodule_eq_span]
  exact Submodule.span_mono fun _ ⟨w, hw, v, ht⟩ ↦ ⟨w, h hw, v, ht⟩

theorem slotSubmodule_sup (i : ι) (W₁ W₂ : Submodule K (hatTensorSpace K V i)) :
    slotSubmodule i (W₁ ⊔ W₂) = slotSubmodule i W₁ ⊔ slotSubmodule i W₂ := by
  classical
  refine le_antisymm ?_
    (sup_le (slotSubmodule_mono le_sup_left) (slotSubmodule_mono le_sup_right))
  rw [slotSubmodule_eq_span, Submodule.span_le]; rintro _ ⟨w, hw, v, rfl⟩
  rcases Submodule.mem_sup.1 hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [TensorProduct.add_tmul, map_add]
  exact Submodule.add_mem_sup (slotInsertLinearEquiv_tmul_mem_slotSubmodule hw₁ v)
    (slotInsertLinearEquiv_tmul_mem_slotSubmodule hw₂ v)

theorem slotSubmodule_map_congr {V' : ι → Type*} [∀ j, AddCommMonoid (V' j)]
    [∀ j, Module K (V' j)] (e : ∀ j, V j ≃ₗ[K] V' j) (i : ι)
    (W : Submodule K (hatTensorSpace K V i)) :
    (slotSubmodule i W).map (PiTensorProduct.congr e).toLinearMap =
      slotSubmodule i
        (W.map (PiTensorProduct.congr (fun j : ({i}ᶜ : Set ι) ↦ e j)).toLinearMap) := by
  classical
  have hcomm : (PiTensorProduct.congr e).toLinearMap.comp
      (slotInsertLinearEquiv K V i).toLinearMap =
      (slotInsertLinearEquiv K V' i).toLinearMap.comp
        (TensorProduct.map (PiTensorProduct.congr (fun j : ({i}ᶜ : Set ι) ↦ e j)).toLinearMap
          (e i).toLinearMap) := by
    refine TensorProduct.ext (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦
      LinearMap.ext fun v ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      slotInsertLinearEquiv_tmul_tprod, PiTensorProduct.congr_tprod]
    congr 1; ext j; by_cases hj : j = i
    · subst hj; simp [Function.subtypeNeLift_compl_self]
    · simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ hj]
  rw [slotSubmodule_eq_span, slotSubmodule_eq_span, Submodule.map_span]
  congr 1; ext t'; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, v, rfl⟩, rfl⟩
    exact ⟨PiTensorProduct.congr (fun j : ({i}ᶜ : Set ι) ↦ e j) w, ⟨w, hw, rfl⟩, e i v,
      (LinearMap.congr_fun hcomm (w ⊗ₜ[K] v)).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, v', rfl⟩
    refine ⟨slotInsertLinearEquiv K V i (w ⊗ₜ[K] (e i).symm v'), ⟨w, hw, (e i).symm v', rfl⟩, ?_⟩
    simpa [LinearEquiv.apply_symm_apply] using LinearMap.congr_fun hcomm (w ⊗ₜ[K] (e i).symm v')

end AbstractSlot

theorem finrank_slotSubmodule {K ι : Type*} [Field K] {V : ι → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module K (V j)] (i : ι) (W : Submodule K (hatTensorSpace K V i)) :
    Module.finrank K (slotSubmodule i W) = Module.finrank K W * Module.finrank K (V i) := by
  classical
  rw [slotSubmodule_def]
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  have hinj_r : Function.Injective (W.subtype.rTensor (V i)) := fun x y hxy ↦ by
    simpa [← LinearMap.rTensor_comp_apply, hr] using congrArg (r.rTensor (V i)) hxy
  have hinj : Function.Injective
      ((slotInsertLinearEquiv K V i).toLinearMap.comp (W.subtype.rTensor (V i))) :=
    (slotInsertLinearEquiv K V i).injective.comp hinj_r
  rw [(LinearEquiv.ofInjective _ hinj).symm.finrank_eq, Module.finrank_tensorProduct]

/-- Coordinate complementary tensor space `(∀ j : {i}ᶜ, Fin (n j)) → K`. -/
abbrev coordHatSpace (K : Type*) {ι : Type*} (n : ι → ℕ) (i : ι) : Type _ :=
  (∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K

/-- Bilinear map multiplying a complementary slice `S` by a vector `v` along mode `i`. -/
def coordSlotBilin (K : Type*) [CommSemiring K] {ι : Type*} (n : ι → ℕ) (i : ι) :
    coordHatSpace K n i →ₗ[K] (Fin (n i) → K) →ₗ[K] ((∀ j, Fin (n j)) → K) :=
  LinearMap.mk₂ K (fun S v x ↦ v (x i) * S (fun j : ({i}ᶜ : Set ι) ↦ x j))
    (fun _ _ _ ↦ funext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ by simp [smul_eq_mul, mul_left_comm])
    (fun _ _ _ ↦ funext fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ by simp [smul_eq_mul, mul_assoc])

section CoordSlot

variable {K ι : Type*} [CommSemiring K]

@[simp, grind =] theorem coordSlotBilin_apply {n : ι → ℕ} {i : ι}
    (S : coordHatSpace K n i) (v : Fin (n i) → K) (x : ∀ j, Fin (n j)) :
    coordSlotBilin K n i S v x = v (x i) * S (fun j : ({i}ᶜ : Set ι) ↦ x j) := by rfl

/-- Coordinate slot-tensored submodule defined by slice membership along mode `i`. -/
def coordSlotSubmodule (n : ι → ℕ) (i : ι) (W : Submodule K (coordHatSpace K n i)) :
    Submodule K ((∀ j, Fin (n j)) → K) where
  carrier := {T | ∀ a : Fin (n i), (fun y : ∀ j : ({i}ᶜ : Set ι), Fin (n j) ↦
    T (let _ := Classical.decEq ι; Function.subtypeNeLift i y a)) ∈ W}
  add_mem' {_ _} h₁ h₂ a := add_mem (h₁ a) (h₂ a)
  zero_mem' _ := W.zero_mem
  smul_mem' c {_} hT a := W.smul_mem c (hT a)

theorem coordSlotSubmodule_def (n : ι → ℕ) (i : ι) (W : Submodule K (coordHatSpace K n i)) :
    (coordSlotSubmodule n i W : Set ((∀ j, Fin (n j)) → K)) =
      {T | ∀ a : Fin (n i), (fun y : ∀ j : ({i}ᶜ : Set ι), Fin (n j) ↦
        T (let _ := Classical.decEq ι; Function.subtypeNeLift i y a)) ∈ W} := by rfl

@[simp, grind =] theorem mem_coordSlotSubmodule_iff {n : ι → ℕ} {i : ι}
    {W : Submodule K (coordHatSpace K n i)} {T : (∀ j, Fin (n j)) → K} :
    T ∈ coordSlotSubmodule n i W ↔ ∀ a : Fin (n i),
      (fun y : ∀ j : ({i}ᶜ : Set ι), Fin (n j) ↦
        T (let _ := Classical.decEq ι; Function.subtypeNeLift i y a)) ∈ W := by rfl

theorem mem_coordSlotSubmodule_iff_subtypeNeLift [DecidableEq ι] {n : ι → ℕ} {i : ι}
    {W : Submodule K (coordHatSpace K n i)} {T : (∀ j, Fin (n j)) → K} :
    T ∈ coordSlotSubmodule n i W ↔ ∀ a : Fin (n i),
      (fun y : ∀ j : ({i}ᶜ : Set ι), Fin (n j) ↦ T (Function.subtypeNeLift i y a)) ∈ W := by
  rw [mem_coordSlotSubmodule_iff]
  refine forall_congr' fun a ↦ Eq.to_iff (congrArg (· ∈ W) (funext fun y ↦ ?_))
  rw [subtypeNeLift_congr_dec (Classical.decEq ι) _]

@[simp] theorem coordSlotSubmodule_bot (n : ι → ℕ) (i : ι) :
    coordSlotSubmodule n i (⊥ : Submodule K (coordHatSpace K n i)) = ⊥ := by
  classical
  ext T; rw [mem_coordSlotSubmodule_iff_subtypeNeLift, Submodule.mem_bot]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ fun _ ↦ (Submodule.mem_bot K).2 rfl⟩
  simpa [Function.subtypeNeLift_restriction_eq_update] using
    congrFun ((Submodule.mem_bot K).1 (h (x i))) (fun j : ({i}ᶜ : Set ι) ↦ x j)

@[simp] theorem coordSlotSubmodule_top (n : ι → ℕ) (i : ι) :
    coordSlotSubmodule n i (⊤ : Submodule K (coordHatSpace K n i)) = ⊤ := by ext T; simp

theorem coordSlotSubmodule_mono {n : ι → ℕ} {i : ι}
    {W₁ W₂ : Submodule K (coordHatSpace K n i)} (h : W₁ ≤ W₂) :
    coordSlotSubmodule n i W₁ ≤ coordSlotSubmodule n i W₂ := fun _ hT a ↦ h (hT a)

theorem coordSlotSubmodule_sup (n : ι → ℕ) (i : ι)
    (W₁ W₂ : Submodule K (coordHatSpace K n i)) :
    coordSlotSubmodule n i (W₁ ⊔ W₂) = coordSlotSubmodule n i W₁ ⊔ coordSlotSubmodule n i W₂ := by
  classical
  refine le_antisymm ?_
    (sup_le (coordSlotSubmodule_mono le_sup_left) (coordSlotSubmodule_mono le_sup_right))
  intro T hT; rw [mem_coordSlotSubmodule_iff_subtypeNeLift] at hT
  choose u hu v hv huv using fun a ↦ Submodule.mem_sup.1 (hT a)
  let T₁ : (∀ j, Fin (n j)) → K := fun x ↦ u (x i) (fun j : ({i}ᶜ : Set ι) ↦ x j)
  let T₂ : (∀ j, Fin (n j)) → K := fun x ↦ v (x i) (fun j : ({i}ᶜ : Set ι) ↦ x j)
  have hT₁ : T₁ ∈ coordSlotSubmodule n i W₁ :=
    mem_coordSlotSubmodule_iff_subtypeNeLift.2 fun a ↦ by
      simpa [T₁, Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe] using hu a
  have hT₂ : T₂ ∈ coordSlotSubmodule n i W₂ :=
    mem_coordSlotSubmodule_iff_subtypeNeLift.2 fun a ↦ by
      simpa [T₂, Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe] using hv a
  have heq : T = T₁ + T₂ := funext fun x ↦ by
    simpa [T₁, T₂, Function.subtypeNeLift_restriction_eq_update] using
      (congrFun (huv (x i)) (fun j : ({i}ᶜ : Set ι) ↦ x j)).symm
  exact heq ▸ Submodule.add_mem_sup hT₁ hT₂

theorem coordSlotSubmodule_eq_span (n : ι → ℕ) (i : ι) (W : Submodule K (coordHatSpace K n i)) :
    coordSlotSubmodule n i W =
      Submodule.span K {T | ∃ S ∈ W, ∃ v : Fin (n i) → K, coordSlotBilin K n i S v = T} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · intro T hT; rw [mem_coordSlotSubmodule_iff_subtypeNeLift] at hT
    have heq : T = ∑ a : Fin (n i),
        coordSlotBilin K n i (fun y ↦ T (Function.subtypeNeLift i y a)) (Pi.single a 1) := by
      ext x; simp only [Finset.sum_apply, coordSlotBilin_apply]
      rw [Finset.sum_eq_single (x i)]
      · rw [Pi.single_eq_same, one_mul]; simp [Function.subtypeNeLift_restriction_eq_update]
      · intro a _ ha; simp [Pi.single_eq_of_ne' ha]
      · exact fun hx ↦ (hx (Finset.mem_univ _)).elim
    exact heq ▸ sum_mem fun a _ ↦ Submodule.subset_span ⟨_, hT a, Pi.single a 1, rfl⟩
  · rintro _ ⟨S, hS, v, rfl⟩; refine mem_coordSlotSubmodule_iff_subtypeNeLift.2 fun a ↦ ?_
    have hslice : (fun y : ∀ j : ({i}ᶜ : Set ι), Fin (n j) ↦
        coordSlotBilin K n i S v (Function.subtypeNeLift i y a)) = v a • S := by
      ext y; simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe]
    exact hslice ▸ W.smul_mem (v a) hS

private lemma piFunEquiv_slotInsertLinearEquiv_tmul_eq [Finite ι] [DecidableEq ι] (n : ι → ℕ)
    (i : ι) (w : hatTensorSpace K (fun j ↦ Fin (n j) → K) i) (v : Fin (n i) → K) :
    piFunEquiv (R := K) (fun j : ι ↦ Fin (n j))
      (slotInsertLinearEquiv K (fun j ↦ Fin (n j) → K) i (w ⊗ₜ[K] v)) =
      coordSlotBilin K n i
        (piFunEquiv (R := K) (fun j : ({i}ᶜ : Set ι) ↦ Fin (n j)) w) v := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ({i}ᶜ : Set ι) := Fintype.ofFinite _
  have hlin : (piFunEquiv (R := K) (fun j : ι ↦ Fin (n j))).toLinearMap.comp
      ((slotInsertLinearEquiv K (fun j ↦ Fin (n j) → K) i).toLinearMap.comp
        ((TensorProduct.mk K _ _).flip v)) =
      (coordSlotBilin K n i).flip v ∘ₗ
        (piFunEquiv (R := K) (fun j : ({i}ᶜ : Set ι) ↦ Fin (n j))).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ funext fun x ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.flip_apply, TensorProduct.mk_apply, slotInsertLinearEquiv_tmul_tprod,
      piFunEquiv_tprod_apply, coordSlotBilin_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
    · rw [Function.subtypeNeLift_compl_self]
    · refine (Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ∈ ({i}ᶜ : Set ι))
        (by simp)
        (fun j : ι ↦ @Function.subtypeNeLift ι _ (fun j ↦ Fin (n j) → K) i m v j (x j))).trans
        (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [Function.subtypeNeLift_compl_of_ne _ _ _ _ j.2]
  exact LinearMap.congr_fun hlin w

theorem slotSubmodule_map_piFunEquiv_eq_coordSlotSubmodule [Finite ι] (n : ι → ℕ) (i : ι)
    (W : Submodule K (hatTensorSpace K (fun j ↦ Fin (n j) → K) i)) :
    (slotSubmodule i W).map (piFunEquiv (R := K) (fun j : ι ↦ Fin (n j))).toLinearMap =
      coordSlotSubmodule n i
        (W.map (piFunEquiv (R := K) (fun j : ({i}ᶜ : Set ι) ↦ Fin (n j))).toLinearMap) := by
  classical
  rw [slotSubmodule_eq_span, coordSlotSubmodule_eq_span, Submodule.map_span]
  congr 1; ext T; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, v, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, v, (piFunEquiv_slotInsertLinearEquiv_tmul_eq n i w v).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, v, rfl⟩
    exact ⟨_, ⟨w, hw, v, rfl⟩, piFunEquiv_slotInsertLinearEquiv_tmul_eq n i w v⟩

end CoordSlot

theorem finrank_coordSlotSubmodule {K ι : Type*} [Field K] [Finite ι] (n : ι → ℕ) (i : ι)
    (W : Submodule K (coordHatSpace K n i)) :
    Module.finrank K (coordSlotSubmodule n i W) = Module.finrank K W * n i := by
  let eHat := piFunEquiv (R := K) (fun j : ({i}ᶜ : Set ι) ↦ Fin (n j))
  let eFull := piFunEquiv (R := K) (fun j : ι ↦ Fin (n j))
  have heq : coordSlotSubmodule n i W =
      (slotSubmodule i (W.map eHat.symm.toLinearMap)).map eFull.toLinearMap := by
    rw [slotSubmodule_map_piFunEquiv_eq_coordSlotSubmodule]; congr 1; ext f; simp [eHat]
  rw [heq, LinearEquiv.finrank_map_eq, finrank_slotSubmodule, LinearEquiv.finrank_map_eq,
    Module.finrank_fin_fun]

/-- Family of complementary slice matrix spaces for 3-tensors of format `n : Fin 3 → ℕ`. -/
abbrev matHatSpace3 (K : Type*) (n : Fin 3 → ℕ) (i : Fin 3) : Type _ :=
  Matrix (Fin (n (if i = 0 then 1 else 0))) (Fin (n (if i = 2 then 1 else 2))) K

/-- `K`-linear equivalence `Matrix (Fin (n 1)) (Fin (n 2)) K ≃ₗ[K] coordHatSpace K n 0`. -/
def matEquivCoordHat1 (K : Type*) [CommSemiring K] (n : Fin 3 → ℕ) :
    Matrix (Fin (n 1)) (Fin (n 2)) K ≃ₗ[K] coordHatSpace K n 0 where
  toFun M y := M (y ⟨1, by decide⟩) (y ⟨2, by decide⟩)
  invFun f := Matrix.of fun j k ↦ f fun s ↦
    Fin.cases (motive := fun s : Fin 3 ↦ s ≠ 0 → Fin (n s)) (fun h ↦ (h rfl).elim)
      (Fin.cases (fun _ ↦ j) (Fin.cases (fun _ ↦ k) finZeroElim)) s.1 s.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Matrix.ext fun _ _ ↦ rfl
  right_inv f := funext fun y ↦ congrArg f <| funext fun ⟨s, hs⟩ ↦ by
    fin_cases s <;> first | exact (hs rfl).elim | rfl

/-- `K`-linear equivalence `Matrix (Fin (n 0)) (Fin (n 2)) K ≃ₗ[K] coordHatSpace K n 1`. -/
def matEquivCoordHat2 (K : Type*) [CommSemiring K] (n : Fin 3 → ℕ) :
    Matrix (Fin (n 0)) (Fin (n 2)) K ≃ₗ[K] coordHatSpace K n 1 where
  toFun M y := M (y ⟨0, by decide⟩) (y ⟨2, by decide⟩)
  invFun f := Matrix.of fun i k ↦ f fun s ↦
    Fin.cases (motive := fun s : Fin 3 ↦ s ≠ 1 → Fin (n s)) (fun _ ↦ i)
      (Fin.cases (fun h ↦ (h rfl).elim) (Fin.cases (fun _ ↦ k) finZeroElim)) s.1 s.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Matrix.ext fun _ _ ↦ rfl
  right_inv f := funext fun y ↦ congrArg f <| funext fun ⟨s, hs⟩ ↦ by
    fin_cases s <;> first | exact (hs rfl).elim | rfl

/-- `K`-linear equivalence `Matrix (Fin (n 0)) (Fin (n 1)) K ≃ₗ[K] coordHatSpace K n 2`. -/
def matEquivCoordHat3 (K : Type*) [CommSemiring K] (n : Fin 3 → ℕ) :
    Matrix (Fin (n 0)) (Fin (n 1)) K ≃ₗ[K] coordHatSpace K n 2 where
  toFun M y := M (y ⟨0, by decide⟩) (y ⟨1, by decide⟩)
  invFun f := Matrix.of fun i j ↦ f fun s ↦
    Fin.cases (motive := fun s : Fin 3 ↦ s ≠ 2 → Fin (n s)) (fun _ ↦ i)
      (Fin.cases (fun _ ↦ j) (Fin.cases (fun h ↦ (h rfl).elim) finZeroElim)) s.1 s.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Matrix.ext fun _ _ ↦ rfl
  right_inv f := funext fun y ↦ congrArg f <| funext fun ⟨s, hs⟩ ↦ by
    fin_cases s <;> first | exact (hs rfl).elim | rfl

section MatSlots

variable {K : Type*} [CommSemiring K]

/-- First-mode matrix-slice submodule of `(∀ i : Fin 3, Fin (n i)) → K`. -/
def matSlotSubmodule1 (n : Fin 3 → ℕ) (W : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K)) :
    Submodule K ((∀ i : Fin 3, Fin (n i)) → K) where
  carrier := {T | ∀ i : Fin (n 0), Matrix.of (fun j k ↦ T (vec3Dep i j k)) ∈ W}
  add_mem' {_ _} h₁ h₂ i := add_mem (h₁ i) (h₂ i)
  zero_mem' _ := W.zero_mem
  smul_mem' c {_} hT i := W.smul_mem c (hT i)

theorem matSlotSubmodule1_def (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K)) :
    (matSlotSubmodule1 n W : Set ((∀ i : Fin 3, Fin (n i)) → K)) =
      {T | ∀ i : Fin (n 0), Matrix.of (fun j k ↦ T (vec3Dep i j k)) ∈ W} := by rfl

@[simp, grind =] theorem mem_matSlotSubmodule1_iff {n : Fin 3 → ℕ}
    {W : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K)} {T : (∀ i : Fin 3, Fin (n i)) → K} :
    T ∈ matSlotSubmodule1 n W ↔
      ∀ i : Fin (n 0), Matrix.of (fun j k ↦ T (vec3Dep i j k)) ∈ W := by rfl

/-- Second-mode matrix-slice submodule of `(∀ i : Fin 3, Fin (n i)) → K`. -/
def matSlotSubmodule2 (n : Fin 3 → ℕ) (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K)) :
    Submodule K ((∀ i : Fin 3, Fin (n i)) → K) where
  carrier := {T | ∀ j : Fin (n 1), Matrix.of (fun i k ↦ T (vec3Dep i j k)) ∈ W}
  add_mem' {_ _} h₁ h₂ j := add_mem (h₁ j) (h₂ j)
  zero_mem' _ := W.zero_mem
  smul_mem' c {_} hT j := W.smul_mem c (hT j)

theorem matSlotSubmodule2_def (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K)) :
    (matSlotSubmodule2 n W : Set ((∀ i : Fin 3, Fin (n i)) → K)) =
      {T | ∀ j : Fin (n 1), Matrix.of (fun i k ↦ T (vec3Dep i j k)) ∈ W} := by rfl

@[simp, grind =] theorem mem_matSlotSubmodule2_iff {n : Fin 3 → ℕ}
    {W : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K)} {T : (∀ i : Fin 3, Fin (n i)) → K} :
    T ∈ matSlotSubmodule2 n W ↔
      ∀ j : Fin (n 1), Matrix.of (fun i k ↦ T (vec3Dep i j k)) ∈ W := by rfl

/-- Third-mode matrix-slice submodule of `(∀ i : Fin 3, Fin (n i)) → K`. -/
def matSlotSubmodule3 (n : Fin 3 → ℕ) (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)) :
    Submodule K ((∀ i : Fin 3, Fin (n i)) → K) where
  carrier := {T | ∀ k : Fin (n 2), Matrix.of (fun i j ↦ T (vec3Dep i j k)) ∈ W}
  add_mem' {_ _} h₁ h₂ k := add_mem (h₁ k) (h₂ k)
  zero_mem' _ := W.zero_mem
  smul_mem' c {_} hT k := W.smul_mem c (hT k)

theorem matSlotSubmodule3_def (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)) :
    (matSlotSubmodule3 n W : Set ((∀ i : Fin 3, Fin (n i)) → K)) =
      {T | ∀ k : Fin (n 2), Matrix.of (fun i j ↦ T (vec3Dep i j k)) ∈ W} := by rfl

@[simp, grind =] theorem mem_matSlotSubmodule3_iff {n : Fin 3 → ℕ}
    {W : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)} {T : (∀ i : Fin 3, Fin (n i)) → K} :
    T ∈ matSlotSubmodule3 n W ↔
      ∀ k : Fin (n 2), Matrix.of (fun i j ↦ T (vec3Dep i j k)) ∈ W := by rfl

@[simp, grind =] theorem matEquivCoordHat1_apply {n : Fin 3 → ℕ}
    (M : Matrix (Fin (n 1)) (Fin (n 2)) K)
    (y : ∀ j : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), Fin (n j)) :
    matEquivCoordHat1 K n M y = M (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) := by rfl

@[simp, grind =] theorem matEquivCoordHat2_apply {n : Fin 3 → ℕ}
    (M : Matrix (Fin (n 0)) (Fin (n 2)) K)
    (y : ∀ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), Fin (n j)) :
    matEquivCoordHat2 K n M y = M (y ⟨0, by decide⟩) (y ⟨2, by decide⟩) := by rfl

@[simp, grind =] theorem matEquivCoordHat3_apply {n : Fin 3 → ℕ}
    (M : Matrix (Fin (n 0)) (Fin (n 1)) K)
    (y : ∀ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), Fin (n j)) :
    matEquivCoordHat3 K n M y = M (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) := by rfl

private lemma mem_coordSlotSubmodule_map_equiv {n : Fin 3 → ℕ} {idx : Fin 3} {M : Type*}
    [AddCommMonoid M] [Module K M] (e : M ≃ₗ[K] coordHatSpace K n idx) (W : Submodule K M)
    (T : (∀ s : Fin 3, Fin (n s)) → K) (slice : Fin (n idx) → M)
    (hslice : ∀ a (y : ∀ s : ({idx}ᶜ : Set (Fin 3)), Fin (n s)),
      T (Function.subtypeNeLift idx y a) = e (slice a) y) :
    T ∈ coordSlotSubmodule n idx (W.map e.toLinearMap) ↔ ∀ a, slice a ∈ W := by
  rw [mem_coordSlotSubmodule_iff_subtypeNeLift]; refine forall_congr' fun a ↦ ?_
  have heq : (fun y : ∀ s : ({idx}ᶜ : Set (Fin 3)), Fin (n s) ↦
    T (Function.subtypeNeLift idx y a)) = e (slice a) := funext (hslice a)
  exact heq ▸ ⟨fun ⟨_, hm, h⟩ ↦ e.injective h ▸ hm, fun h ↦ ⟨_, h, rfl⟩⟩

theorem matSlotSubmodule1_eq_coordSlotSubmodule (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K)) :
    matSlotSubmodule1 n W =
      coordSlotSubmodule n 0 (W.map (matEquivCoordHat1 K n).toLinearMap) := by
  ext T; symm; refine mem_coordSlotSubmodule_map_equiv (matEquivCoordHat1 K n) W T _ fun i y ↦ ?_
  rw [matEquivCoordHat1_apply, Matrix.of_apply]; congr 1; ext s
  fin_cases s <;> simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne]

theorem matSlotSubmodule2_eq_coordSlotSubmodule (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K)) :
    matSlotSubmodule2 n W =
      coordSlotSubmodule n 1 (W.map (matEquivCoordHat2 K n).toLinearMap) := by
  ext T; symm; refine mem_coordSlotSubmodule_map_equiv (matEquivCoordHat2 K n) W T _ fun j y ↦ ?_
  rw [matEquivCoordHat2_apply, Matrix.of_apply]; congr 1; ext s
  fin_cases s <;> simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne]

theorem matSlotSubmodule3_eq_coordSlotSubmodule (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)) :
    matSlotSubmodule3 n W =
      coordSlotSubmodule n 2 (W.map (matEquivCoordHat3 K n).toLinearMap) := by
  ext T; symm; refine mem_coordSlotSubmodule_map_equiv (matEquivCoordHat3 K n) W T _ fun k y ↦ ?_
  rw [matEquivCoordHat3_apply, Matrix.of_apply]; congr 1; ext s
  fin_cases s <;> simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne]

end MatSlots

theorem finrank_matSlotSubmodule1 {K : Type*} [Field K] (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K)) :
    Module.finrank K (matSlotSubmodule1 n W) = Module.finrank K W * n 0 := by
  rw [matSlotSubmodule1_eq_coordSlotSubmodule, finrank_coordSlotSubmodule,
    LinearEquiv.finrank_map_eq]

theorem finrank_matSlotSubmodule2 {K : Type*} [Field K] (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K)) :
    Module.finrank K (matSlotSubmodule2 n W) = Module.finrank K W * n 1 := by
  rw [matSlotSubmodule2_eq_coordSlotSubmodule, finrank_coordSlotSubmodule,
    LinearEquiv.finrank_map_eq]

theorem finrank_matSlotSubmodule3 {K : Type*} [Field K] (n : Fin 3 → ℕ)
    (W : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)) :
    Module.finrank K (matSlotSubmodule3 n W) = Module.finrank K W * n 2 := by
  rw [matSlotSubmodule3_eq_coordSlotSubmodule, finrank_coordSlotSubmodule,
    LinearEquiv.finrank_map_eq]

/-! ### Zariski topology on Grassmannian tuples and span-locus openness -/

private lemma isOpen_zariski_det_linear_ne_zero {K X τ : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] [Fintype τ] [DecidableEq τ]
    (φ : τ → τ → Module.Dual K X) :
    @IsOpen X (Module.zariskiTopology K X)
      {x : X | (Matrix.of fun r c : τ ↦ φ r c x).det ≠ 0} := by
  let bX := Module.finBasis K X
  let P : Matrix τ τ (MvPolynomial (Fin (Module.finrank K X)) K) :=
    Matrix.of fun r c ↦ ∑ s, MvPolynomial.C (φ r c (bX s)) * MvPolynomial.X s
  have heq : {x : X | (Matrix.of fun r c : τ ↦ φ r c x).det ≠ 0} =
      {x : X | MvPolynomial.eval (bX.equivFun x) P.det ≠ 0} := by
    ext x; have hmat : (Matrix.of fun r c : τ ↦ φ r c x) =
        (MvPolynomial.eval (bX.equivFun x)).mapMatrix P := Matrix.ext fun r c ↦ by
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, P]
      conv_lhs => rw [← bX.sum_equivFun x]
      rw [map_sum]; simp [map_sum, smul_eq_mul, mul_comm]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmat, ← RingHom.map_det]
  exact heq ▸ Module.isOpen_zariski_principal bX P.det

private lemma isOpen_zariski_mulVec_surjective_linear {K X σ τ : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] [Fintype σ] [Finite τ] (φ : τ → σ → Module.Dual K X) :
    @IsOpen X (Module.zariskiTopology K X)
      {x : X | (Matrix.of fun r c ↦ φ r c x).mulVec.Surjective} := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  let _ : TopologicalSpace X := Module.zariskiTopology K X
  have heq : {x : X | (Matrix.of fun r c ↦ φ r c x).mulVec.Surjective} =
      ⋃ cIdx : τ ↪ σ, {x : X | (Matrix.of fun r c : τ ↦ φ r (cIdx c) x).det ≠ 0} := by
    ext x; simp [mulVec_surjective_iff_exists_det_submatrix_ne_zero, Matrix.submatrix]
  exact heq ▸ isOpen_iUnion fun cIdx ↦ isOpen_zariski_det_linear_ne_zero fun r c ↦ φ r (cIdx c)

private lemma continuous_add_left_zariski {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (x₀ : X) :
    @Continuous X X (Module.zariskiTopology K X) (Module.zariskiTopology K X) (x₀ + ·) := by
  let _ : TopologicalSpace X := Module.zariskiTopology K X
  let _ : TopologicalSpace (Fin (Module.finrank K X) → K) := affineZariskiTopology K _
  let e := (Module.finBasis K X).equivFun
  rw [Module.zariskiTopology_def K X, continuous_induced_rng]
  have hcomp : e ∘ (x₀ + ·) =
      (fun u i ↦ MvPolynomial.aeval u (MvPolynomial.C (e x₀ i) + MvPolynomial.X i)) ∘ e := by
    ext x i; simp [e]
  exact hcomp ▸ (AlgebraicGeometry.continuous_affineZariski_poly _).comp
    (Module.isHomeomorph_zariski_of_linearEquiv e).continuous

/-- Set of linearly independent `k`-frames in `V`. -/
def fullRankFrameSet (K : Type*) [Field K] (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    Set (Fin k → V) := {f | LinearIndependent K f}

/-- Subtype of linearly independent `k`-frames in `V`. -/
abbrev FullRankFrame (K : Type*) [Field K] (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    Type _ := ↥(fullRankFrameSet K k V)

/-- Set of factorwise linearly independent frame tuples in `∀ i, Fin (a i) → U i`. -/
def fullRankFrameTupleSet (K : Type*) [Field K] {ι : Type*} (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] : Set (∀ i, Fin (a i) → U i) :=
  {F | ∀ i, LinearIndependent K (F i)}

/-- Subtype of factorwise linearly independent frame tuples in `∀ i, Fin (a i) → U i`. -/
abbrev FullRankFrameTuple (K : Type*) [Field K] {ι : Type*} (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] : Type _ := ↥(fullRankFrameTupleSet K a U)

/-- Span quotient map sending a linearly independent `k`-frame in `V` to `Grassmannian K k V`. -/
def frameSpan (K : Type*) [Field K] (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
    (f : FullRankFrame K k V) : Grassmannian K k V :=
  ⟨Submodule.span K (Set.range f.1), (Submodule.isGrassmannianSubspace_iff k _).2
    ⟨FiniteDimensional.span_of_finite K (Set.finite_range f.1),
      by simpa using finrank_span_eq_card f.2⟩⟩

/-- Factorwise span map from `FullRankFrameTuple K a U` to `∀ i, Grassmannian K (a i) (U i)`. -/
def frameTupleSpan (K : Type*) [Field K] {ι : Type*} (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] (F : FullRankFrameTuple K a U) :
    ∀ i, Grassmannian K (a i) (U i) :=
  fun i ↦ frameSpan K (a i) (U i) ⟨F.1 i, F.2 i⟩

/-- Zariski quotient topology on `Grassmannian K k V` coinduced from `FullRankFrame K k V`. -/
@[instance_reducible]
noncomputable def grassmannianZariskiTopology (K : Type*) [Field K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    TopologicalSpace (Grassmannian K k V) :=
  TopologicalSpace.coinduced (frameSpan K k V)
    (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K (Fin k → V)))

/-- Zariski quotient topology on `∀ i, Grassmannian K (a i) (U i)` coinduced from
`FullRankFrameTuple K a U`. -/
@[instance_reducible]
noncomputable def grassmannianTupleZariskiTopology (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (a : ι → ℕ) (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, FiniteDimensional K (U i)] : TopologicalSpace (∀ i, Grassmannian K (a i) (U i)) :=
  TopologicalSpace.coinduced (frameTupleSpan K a U)
    (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K (∀ i, Fin (a i) → U i)))

section FrameExplicitK

variable (K : Type*) [Field K]

theorem fullRankFrameSet_def (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    fullRankFrameSet K k V = {f | LinearIndependent K f} := by rfl

theorem fullRankFrameTupleSet_def {ι : Type*} (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] :
    fullRankFrameTupleSet K a U = {F | ∀ i, LinearIndependent K (F i)} := by rfl

theorem grassmannianZariskiTopology_def (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    grassmannianZariskiTopology K k V = TopologicalSpace.coinduced (frameSpan K k V)
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K (Fin k → V))) := by rfl

theorem grassmannianTupleZariskiTopology_def {ι : Type*} [Finite ι] (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)] :
    grassmannianTupleZariskiTopology K a U = TopologicalSpace.coinduced (frameTupleSpan K a U)
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K (∀ i, Fin (a i) → U i))) := by
  rfl

theorem isOpen_zariski_fullRankFrameSet (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    @IsOpen (Fin k → V) (Module.zariskiTopology K (Fin k → V)) (fullRankFrameSet K k V) := by
  let bV := Module.finBasis K V
  let φ (r : Fin k) (c : Fin (Module.finrank K V)) : Module.Dual K (Fin k → V) :=
    (LinearMap.proj c).comp (bV.equivFun.toLinearMap.comp (LinearMap.proj r))
  have heq : fullRankFrameSet K k V =
      {f : Fin k → V | (Matrix.of fun r c ↦ φ r c f).mulVec.Surjective} := by
    ext f; rw [fullRankFrameSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      ← LinearMap.linearIndependent_iff bV.equivFun.toLinearMap bV.equivFun.ker]
    let M : Matrix (Fin k) (Fin (Module.finrank K V)) K := Matrix.of fun r c ↦ φ r c f
    change LinearIndependent K M.row ↔ M.mulVec.Surjective
    refine ⟨fun h ↦ h.mulVec_surjective, fun h ↦ ?_⟩
    have hrank := Matrix.mulVec_surjective_iff_rank_eq_card.1 h
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    exact linearIndependent_iff_card_eq_finrank_span.2 hrank.symm
  exact heq ▸ isOpen_zariski_mulVec_surjective_linear φ

theorem isOpen_zariski_fullRankFrameTupleSet {ι : Type*} [Finite ι] (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)] :
    @IsOpen (∀ i, Fin (a i) → U i) (Module.zariskiTopology K (∀ i, Fin (a i) → U i))
      (fullRankFrameTupleSet K a U) := by
  let _ : TopologicalSpace (∀ j, Fin (a j) → U j) := Module.zariskiTopology K _
  have heq : fullRankFrameTupleSet K a U =
      ⋂ i : ι, (fun F : ∀ j, Fin (a j) → U j ↦ F i) ⁻¹' fullRankFrameSet K (a i) (U i) := by
    ext F; simp [fullRankFrameTupleSet_def, fullRankFrameSet_def]
  rw [heq]; refine isOpen_iInter_of_finite fun i ↦ ?_
  let _ : TopologicalSpace (Fin (a i) → U i) := Module.zariskiTopology K (Fin (a i) → U i)
  exact (isOpen_zariski_fullRankFrameSet K (a i) (U i)).preimage
    (LinearMap.continuous_zariski (LinearMap.proj (R := K) (φ := fun j ↦ Fin (a j) → U j) i))

theorem nonempty_fullRankFrameSet_iff (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    (fullRankFrameSet K k V).Nonempty ↔ k ≤ Module.finrank K V := by
  rw [fullRankFrameSet_def]
  refine ⟨fun ⟨f, hf⟩ ↦ by simpa using hf.fintype_card_le_finrank, fun hk ↦ ?_⟩
  let bV := Module.finBasis K V
  exact ⟨fun r ↦ bV (Fin.castLE hk r), bV.linearIndependent.comp _ (Fin.castLEEmb hk).injective⟩

theorem nonempty_fullRankFrameTupleSet_iff {ι : Type*} (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)] :
    (fullRankFrameTupleSet K a U).Nonempty ↔ ∀ i, a i ≤ Module.finrank K (U i) := by
  simp_rw [← nonempty_fullRankFrameSet_iff K, fullRankFrameTupleSet_def, fullRankFrameSet_def]
  exact ⟨fun ⟨F, hF⟩ i ↦ ⟨F i, hF i⟩, fun h ↦ by choose F hF using h; exact ⟨F, hF⟩⟩

theorem frameSpan_surjective (k : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    Function.Surjective (frameSpan K k V) := fun W ↦ by
  let bW := (Module.finBasis K W.submodule).reindex (finCongr W.finrank_submodule)
  refine ⟨⟨fun r ↦ (bW r : V), bW.linearIndependent.map' W.submodule.subtype
    W.submodule.ker_subtype⟩, Grassmannian.ext ?_⟩
  have hrng : Set.range (fun r : Fin k ↦ (bW r : V)) = W.submodule.subtype '' Set.range bW := by
    ext v; simp
  change Submodule.span K (Set.range fun r : Fin k ↦ (bW r : V)) = W.submodule
  rw [hrng, ← Submodule.map_span, bW.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem frameTupleSpan_surjective {ι : Type*} (a : ι → ℕ) (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] :
    Function.Surjective (frameTupleSpan K a U) := fun W ↦ by
  choose f hf using fun i ↦ frameSpan_surjective K (a i) (U i) (W i)
  exact ⟨⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩, funext hf⟩

end FrameExplicitK

section GrassmannianAPI

variable {K ι : Type*} [Field K]

@[simp, grind =] theorem mem_fullRankFrameSet_iff {k : ℕ} {V : Type*} [AddCommGroup V]
    [Module K V] {f : Fin k → V} : f ∈ fullRankFrameSet K k V ↔ LinearIndependent K f := by rfl

@[simp, grind =] theorem mem_fullRankFrameTupleSet_iff {a : ι → ℕ} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] {F : ∀ i, Fin (a i) → U i} :
    F ∈ fullRankFrameTupleSet K a U ↔ ∀ i, LinearIndependent K (F i) := by rfl

@[simp, grind =] theorem frameSpan_submodule {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (f : FullRankFrame K k V) :
    (frameSpan K k V f).submodule = Submodule.span K (Set.range f.1) := by rfl

@[simp, grind =] theorem frameTupleSpan_apply {a : ι → ℕ} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] (F : FullRankFrameTuple K a U) (i : ι) :
    frameTupleSpan K a U F i = frameSpan K (a i) (U i)
      ⟨F.1 i, mem_fullRankFrameSet_iff.2 ((mem_fullRankFrameTupleSet_iff.1 F.2) i)⟩ := by rfl

theorem frameTupleSpan_submodule {a : ι → ℕ} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] (F : FullRankFrameTuple K a U) (i : ι) :
    (frameTupleSpan K a U F i).submodule = Submodule.span K (Set.range (F.1 i)) := by rfl

theorem isOpen_grassmannianZariskiTopology_iff {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {𝒢 : Set (Grassmannian K k V)} :
    @IsOpen _ (grassmannianZariskiTopology K k V) 𝒢 ↔
      @IsOpen (Fin k → V) (Module.zariskiTopology K (Fin k → V))
        {f | ∃ hf : f ∈ fullRankFrameSet K k V, frameSpan K k V ⟨f, hf⟩ ∈ 𝒢} := by
  let _ : TopologicalSpace (Fin k → V) := Module.zariskiTopology K (Fin k → V)
  rw [grassmannianZariskiTopology_def, isOpen_coinduced]
  have himg : Subtype.val '' (frameSpan K k V ⁻¹' 𝒢) =
      {f | ∃ hf : f ∈ fullRankFrameSet K k V, frameSpan K k V ⟨f, hf⟩ ∈ 𝒢} := by ext f; simp
  rw [← himg]
  exact ⟨(isOpen_zariski_fullRankFrameSet K k V).isOpenMap_subtype_val _, fun h ↦
    Set.preimage_image_eq (frameSpan K k V ⁻¹' 𝒢) Subtype.val_injective ▸
      h.preimage continuous_subtype_val⟩

theorem irreducibleSpace_grassmannianZariski [Infinite K] {k : ℕ} {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hk : k ≤ Module.finrank K V) :
    @IrreducibleSpace (Grassmannian K k V) (grassmannianZariskiTopology K k V) := by
  let _ : TopologicalSpace (Grassmannian K k V) := grassmannianZariskiTopology K k V
  obtain ⟨f₀, hf₀⟩ := (nonempty_fullRankFrameSet_iff K k V).2 hk
  refine { toNonempty := ⟨frameSpan K k V ⟨f₀, hf₀⟩⟩, isPreirreducible_univ := ?_ }
  intro U₁ U₂ hU₁ hU₂ ⟨W₁, _, hW₁⟩ ⟨W₂, _, hW₂⟩
  rw [isOpen_grassmannianZariskiTopology_iff] at hU₁ hU₂
  obtain ⟨f₁, rfl⟩ := frameSpan_surjective K k V W₁
  obtain ⟨f₂, rfl⟩ := frameSpan_surjective K k V W₂
  obtain ⟨f, ⟨hf, h₁⟩, _, h₂⟩ := Module.nonempty_inter_of_isOpen_zariski hU₁ hU₂
    ⟨f₁.1, f₁.2, hW₁⟩ ⟨f₂.1, f₂.2, hW₂⟩
  exact ⟨frameSpan K k V ⟨f, hf⟩, trivial, h₁, h₂⟩

section TupleAPI

variable [Finite ι] {a : ι → ℕ} {U : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]

theorem isOpen_grassmannianTupleZariskiTopology_iff {𝒢 : Set (∀ i, Grassmannian K (a i) (U i))} :
    @IsOpen _ (grassmannianTupleZariskiTopology K a U) 𝒢 ↔
      @IsOpen (∀ i, Fin (a i) → U i) (Module.zariskiTopology K (∀ i, Fin (a i) → U i))
        {F | ∃ hF : F ∈ fullRankFrameTupleSet K a U, frameTupleSpan K a U ⟨F, hF⟩ ∈ 𝒢} := by
  let _ : TopologicalSpace (∀ i, Fin (a i) → U i) := Module.zariskiTopology K _
  rw [grassmannianTupleZariskiTopology_def, isOpen_coinduced]
  have himg : Subtype.val '' (frameTupleSpan K a U ⁻¹' 𝒢) =
      {F | ∃ hF : F ∈ fullRankFrameTupleSet K a U, frameTupleSpan K a U ⟨F, hF⟩ ∈ 𝒢} := by
    ext F; simp
  rw [← himg]
  exact ⟨(isOpen_zariski_fullRankFrameTupleSet K a U).isOpenMap_subtype_val _, fun h ↦
    Set.preimage_image_eq (frameTupleSpan K a U ⁻¹' 𝒢) Subtype.val_injective ▸
      h.preimage continuous_subtype_val⟩

theorem irreducibleSpace_grassmannianTupleZariski [Infinite K]
    (ha : ∀ i, a i ≤ Module.finrank K (U i)) :
    @IrreducibleSpace (∀ i, Grassmannian K (a i) (U i))
      (grassmannianTupleZariskiTopology K a U) := by
  let _ : TopologicalSpace (∀ i, Grassmannian K (a i) (U i)) :=
    grassmannianTupleZariskiTopology K a U
  obtain ⟨F₀, hF₀⟩ := (nonempty_fullRankFrameTupleSet_iff K a U).2 ha
  refine { toNonempty := ⟨frameTupleSpan K a U ⟨F₀, hF₀⟩⟩, isPreirreducible_univ := ?_ }
  intro U₁ U₂ hU₁ hU₂ ⟨W₁, _, hW₁⟩ ⟨W₂, _, hW₂⟩
  rw [isOpen_grassmannianTupleZariskiTopology_iff] at hU₁ hU₂
  obtain ⟨F₁, rfl⟩ := frameTupleSpan_surjective K a U W₁
  obtain ⟨F₂, rfl⟩ := frameTupleSpan_surjective K a U W₂
  obtain ⟨F, ⟨hF, h₁⟩, _, h₂⟩ := Module.nonempty_inter_of_isOpen_zariski hU₁ hU₂
    ⟨F₁.1, F₁.2, hW₁⟩ ⟨F₂.1, F₂.2, hW₂⟩
  exact ⟨frameTupleSpan K a U ⟨F, hF⟩, trivial, h₁, h₂⟩

theorem nonempty_inter_of_isOpen_grassmannianTupleZariski [Infinite K]
    {𝒢₁ 𝒢₂ : Set (∀ i, Grassmannian K (a i) (U i))}
    (h₁ : @IsOpen _ (grassmannianTupleZariskiTopology K a U) 𝒢₁)
    (h₂ : @IsOpen _ (grassmannianTupleZariskiTopology K a U) 𝒢₂)
    (hne₁ : 𝒢₁.Nonempty) (hne₂ : 𝒢₂.Nonempty) : (𝒢₁ ∩ 𝒢₂).Nonempty := by
  rcases hne₁ with ⟨W₁, hW₁⟩; obtain ⟨F₁, rfl⟩ := frameTupleSpan_surjective K a U W₁
  let _ : TopologicalSpace (∀ i, Grassmannian K (a i) (U i)) :=
    grassmannianTupleZariskiTopology K a U
  have : IrreducibleSpace (∀ i, Grassmannian K (a i) (U i)) :=
    irreducibleSpace_grassmannianTupleZariski
      ((nonempty_fullRankFrameTupleSet_iff K a U).1 ⟨F₁.1, F₁.2⟩)
  exact (PreirreducibleSpace.isPreirreducible_univ 𝒢₁ 𝒢₂ h₁ h₂
    (by simpa using ⟨_, hW₁⟩) (by simpa using hne₂)).imp fun _ hx ↦ hx.2

theorem isOpen_grassmannianZariski_image_proj (i₀ : ι)
    {𝒢 : Set (∀ i, Grassmannian K (a i) (U i))}
    (h𝒢 : @IsOpen _ (grassmannianTupleZariskiTopology K a U) 𝒢) :
    @IsOpen _ (grassmannianZariskiTopology K (a i₀) (U i₀)) ((fun W ↦ W i₀) '' 𝒢) := by
  classical
  rw [isOpen_grassmannianTupleZariskiTopology_iff] at h𝒢
  rw [isOpen_grassmannianZariskiTopology_iff]
  let _ : TopologicalSpace (Fin (a i₀) → U i₀) := Module.zariskiTopology K _
  let _ : TopologicalSpace (∀ i, Fin (a i) → U i) := Module.zariskiTopology K _
  let O := {F : ∀ i, Fin (a i) → U i |
    ∃ hF : F ∈ fullRankFrameTupleSet K a U, frameTupleSpan K a U ⟨F, hF⟩ ∈ 𝒢}
  have heq : {f₀ : Fin (a i₀) → U i₀ | ∃ hf₀ : f₀ ∈ fullRankFrameSet K (a i₀) (U i₀),
      frameSpan K (a i₀) (U i₀) ⟨f₀, hf₀⟩ ∈ (fun W ↦ W i₀) '' 𝒢} =
      ⋃ F₀ : ∀ i, Fin (a i) → U i, (fun f₀ ↦ Function.update F₀ i₀ f₀) ⁻¹' O := by
    ext f₀; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Set.mem_preimage, O]
    refine ⟨fun ⟨hf₀, W, hW, hWi₀⟩ ↦ ?_, fun ⟨F₀, hF, hW⟩ ↦
      ⟨by simpa using hF i₀, frameTupleSpan K a U ⟨Function.update F₀ i₀ f₀, hF⟩, hW,
        Grassmannian.ext (by simp)⟩⟩
    obtain ⟨⟨F₀, hF₀⟩, rfl⟩ := frameTupleSpan_surjective K a U W
    have hupd : Function.update F₀ i₀ f₀ ∈ fullRankFrameTupleSet K a U := fun i ↦ by
      by_cases hi : i = i₀ <;> [subst hi; skip] <;> [simpa using hf₀; simpa [hi] using hF₀ i]
    have hspan : frameTupleSpan K a U ⟨Function.update F₀ i₀ f₀, hupd⟩ =
        frameTupleSpan K a U ⟨F₀, hF₀⟩ := funext fun i ↦ Grassmannian.ext <| by
      by_cases hi : i = i₀ <;> [subst hi; skip] <;>
        [simpa using (congrArg Grassmannian.submodule hWi₀).symm; simp [hi]]
    exact ⟨F₀, hupd, hspan.symm ▸ hW⟩
  rw [heq]; refine isOpen_iUnion fun F₀ ↦ h𝒢.preimage ?_
  have hfun : (fun f₀ : Fin (a i₀) → U i₀ ↦ Function.update F₀ i₀ f₀) =
      (Function.update F₀ i₀ 0 + ·) ∘ LinearMap.single K (fun i ↦ Fin (a i) → U i) i₀ := by
    ext f₀ i; by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*]
  exact hfun ▸ (continuous_add_left_zariski _).comp (LinearMap.continuous_zariski _)

theorem isOpen_grassmannianTupleZariski_mapEquiv_iff {U' : ι → Type*}
    [∀ i, AddCommGroup (U' i)] [∀ i, Module K (U' i)] [∀ i, FiniteDimensional K (U' i)]
    (e : ∀ i, U i ≃ₗ[K] U' i) {𝒢' : Set (∀ i, Grassmannian K (a i) (U' i))} :
    @IsOpen _ (grassmannianTupleZariskiTopology K a U)
        ((fun W i ↦ Grassmannian.mapEquiv (e i) (W i)) ⁻¹' 𝒢') ↔
      @IsOpen _ (grassmannianTupleZariskiTopology K a U') 𝒢' := by
  let L : (∀ i, Fin (a i) → U i) ≃ₗ[K] (∀ i, Fin (a i) → U' i) :=
    LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun _ ↦ e i
  have hspan (F : ∀ i, Fin (a i) → U i) (hF : F ∈ fullRankFrameTupleSet K a U) :
      L F ∈ fullRankFrameTupleSet K a U' ∧ ∀ hLF, frameTupleSpan K a U' ⟨L F, hLF⟩ =
        fun i ↦ Grassmannian.mapEquiv (e i) (frameTupleSpan K a U ⟨F, hF⟩ i) :=
    ⟨fun i ↦ (LinearMap.linearIndependent_iff (e i).toLinearMap (e i).ker).2 (hF i),
      fun _ ↦ funext fun i ↦ Grassmannian.ext <| by
        rw [frameTupleSpan_submodule, Grassmannian.mapEquiv_submodule, frameTupleSpan_submodule,
          Submodule.map_span]; congr 1; ext u'; simp [L]⟩
  rw [isOpen_grassmannianTupleZariskiTopology_iff, isOpen_grassmannianTupleZariskiTopology_iff]
  let _ : TopologicalSpace (∀ i, Fin (a i) → U i) := Module.zariskiTopology K _
  let _ : TopologicalSpace (∀ i, Fin (a i) → U' i) := Module.zariskiTopology K _
  let S' := {F' : ∀ i, Fin (a i) → U' i |
    ∃ hF' : F' ∈ fullRankFrameTupleSet K a U', frameTupleSpan K a U' ⟨F', hF'⟩ ∈ 𝒢'}
  have hpre : {F : ∀ i, Fin (a i) → U i | ∃ hF : F ∈ fullRankFrameTupleSet K a U,
      (fun i ↦ Grassmannian.mapEquiv (e i) (frameTupleSpan K a U ⟨F, hF⟩ i)) ∈ 𝒢'} =
      L ⁻¹' S' := by
    ext F; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S']
    refine ⟨fun ⟨hF, hW⟩ ↦ ⟨(hspan F hF).1, by rwa [(hspan F hF).2]⟩, fun ⟨hLF, hW⟩ ↦ ?_⟩
    have hF : F ∈ fullRankFrameTupleSet K a U := fun i ↦
      (LinearMap.linearIndependent_iff (e i).toLinearMap (e i).ker).1 (hLF i)
    exact ⟨hF, by rwa [← (hspan F hF).2 hLF]⟩
  change IsOpen {F | ∃ hF,
    (fun i ↦ Grassmannian.mapEquiv (e i) (frameTupleSpan K a U ⟨F, hF⟩ i)) ∈ 𝒢'} ↔ IsOpen S'
  rw [hpre]
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage (LinearMap.continuous_zariski L.toLinearMap)⟩
  have hpre_inv : L.symm ⁻¹' (L ⁻¹' S') = S' := by ext F'; simp
  exact hpre_inv ▸ h.preimage (LinearMap.continuous_zariski L.symm.toLinearMap)

theorem isOpen_grassmannianTupleZariski_bilinearSpan_sup_eq_top {Z : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (B : ∀ i, U i →ₗ[K] V i →ₗ[K] Z) (Z₀ : Submodule K Z) :
    @IsOpen _ (grassmannianTupleZariskiTopology K a U)
      {W : ∀ i, Grassmannian K (a i) (U i) |
        (⨆ i, Submodule.span K {z | ∃ u ∈ (W i).submodule, ∃ v : V i, B i u v = z}) ⊔
          Z₀ = ⊤} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [isOpen_grassmannianTupleZariskiTopology_iff]
  let bV := fun i ↦ Module.finBasis K (V i)
  let bQ := Module.finBasis K (Z ⧸ Z₀)
  let σ := Σ i : ι, Fin (a i) × Fin (Module.finrank K (V i))
  let evalF (g : σ) : (∀ i, Fin (a i) → U i) →ₗ[K] U g.1 :=
    (LinearMap.proj (R := K) (φ := fun _ : Fin (a g.1) ↦ U g.1) g.2.1).comp
      (LinearMap.proj (R := K) (φ := fun i ↦ Fin (a i) → U i) g.1)
  let φ (t : Fin (Module.finrank K (Z ⧸ Z₀))) (g : σ) : Module.Dual K (∀ i, Fin (a i) → U i) :=
    (LinearMap.proj t).comp <| bQ.equivFun.toLinearMap.comp <| Z₀.mkQ.comp <|
      ((B g.1).flip (bV g.1 g.2.2)).comp (evalF g)
  have hspan_frame (F : ∀ i, Fin (a i) → U i) :
      ((⨆ i, Submodule.span K
        {z | ∃ u ∈ Submodule.span K (Set.range (F i)), ∃ v : V i, B i u v = z}) ⊔ Z₀ = ⊤) ↔
      (Matrix.of fun t g ↦ φ t g F).mulVec.Surjective := by
    have hgen (i : ι) : Submodule.span K
        {z | ∃ u ∈ Submodule.span K (Set.range (F i)), ∃ v : V i, B i u v = z} =
        Submodule.span K (Set.range fun p : Fin (a i) × Fin (Module.finrank K (V i)) ↦
          B i (F i p.1) (bV i p.2)) := le_antisymm
      (Submodule.span_le.2 <| by
        rintro _ ⟨u, hu, v, rfl⟩; rw [← (bV i).sum_repr v, map_sum]
        refine sum_mem fun c _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
        have hle : Submodule.span K (Set.range (F i)) ≤
            (Submodule.span K (Set.range fun p : Fin (a i) × Fin (Module.finrank K (V i)) ↦
              B i (F i p.1) (bV i p.2))).comap ((B i).flip (bV i c)) :=
          Submodule.span_le.2 (by rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨(r, c), rfl⟩)
        exact hle hu)
      (Submodule.span_le.2 <| by
        rintro _ ⟨⟨r, c⟩, rfl⟩
        exact Submodule.subset_span ⟨F i r, Submodule.subset_span ⟨r, rfl⟩, bV i c, rfl⟩)
    have hsup_eq : (⨆ i, Submodule.span K (Set.range fun p : Fin (a i) ×
        Fin (Module.finrank K (V i)) ↦ B i (F i p.1) (bV i p.2))) =
        Submodule.span K (Set.range fun g : σ ↦ B g.1 (F g.1 g.2.1) (bV g.1 g.2.2)) := by
      rw [← Submodule.span_iUnion]; congr 1; ext z; simp [σ]
    simp_rw [hgen]; rw [hsup_eq, sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span,
      ← Set.range_comp]
    let genQ : σ → Z ⧸ Z₀ := Z₀.mkQ ∘ fun g : σ ↦ B g.1 (F g.1 g.2.1) (bV g.1 g.2.2)
    refine ⟨fun htop w ↦ ?_, fun hsurj ↦ eq_top_iff.2 fun q _ ↦ ?_⟩
    · have hw : bQ.equivFun.symm w ∈ Submodule.span K (Set.range genQ) := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
      have hc' : bQ.equivFun (∑ g : σ, c g • genQ g) = w := by
        rw [hc, bQ.equivFun.apply_symm_apply]
      exact ⟨c, funext fun t ↦ by
        simpa [genQ, Matrix.mulVec, dotProduct, φ, evalF, map_sum, Finset.sum_apply, mul_comm]
          using congrFun hc' t⟩
    · obtain ⟨c, hc⟩ := hsurj (bQ.equivFun q)
      refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨c, bQ.equivFun.injective <|
        funext fun t ↦ by
          simpa [genQ, Matrix.mulVec, dotProduct, φ, evalF, map_sum, Finset.sum_apply, mul_comm]
            using congrFun hc t⟩
  let _ : TopologicalSpace (∀ i, Fin (a i) → U i) := Module.zariskiTopology K _
  have heq : {F : ∀ i, Fin (a i) → U i | ∃ hF : F ∈ fullRankFrameTupleSet K a U,
      (⨆ i, Submodule.span K
        {z | ∃ u ∈ (frameTupleSpan K a U ⟨F, hF⟩ i).submodule, ∃ v : V i, B i u v = z}) ⊔
        Z₀ = ⊤} =
      fullRankFrameTupleSet K a U ∩ {F | (Matrix.of fun t g ↦ φ t g F).mulVec.Surjective} := by
    ext F; simp [hspan_frame]
  change IsOpen {F | ∃ hF, (⨆ i, Submodule.span K
    {z | ∃ u ∈ (frameTupleSpan K a U ⟨F, hF⟩ i).submodule, ∃ v : V i, B i u v = z}) ⊔ Z₀ = ⊤}
  exact heq ▸ (isOpen_zariski_fullRankFrameTupleSet K a U).inter
    (isOpen_zariski_mulVec_surjective_linear φ)

theorem exists_isOpen_nonempty_grassmannianTuple_span_iff_exists {Z : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (B : ∀ i, U i →ₗ[K] V i →ₗ[K] Z) (Z₀ : Submodule K Z) :
    (∃ 𝒢 : Set (∀ i, Grassmannian K (a i) (U i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K a U) 𝒢 ∧ 𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        (⨆ i, Submodule.span K {z | ∃ u ∈ (W i).submodule, ∃ v : V i, B i u v = z}) ⊔ Z₀ = ⊤) ↔
    (∃ W : ∀ i, Grassmannian K (a i) (U i),
      (⨆ i, Submodule.span K {z | ∃ u ∈ (W i).submodule, ∃ v : V i, B i u v = z}) ⊔ Z₀ = ⊤) :=
  ⟨fun ⟨_, _, ⟨W, hW⟩, h⟩ ↦ ⟨W, h W hW⟩,
    fun ⟨W, hW⟩ ↦ ⟨_, isOpen_grassmannianTupleZariski_bilinearSpan_sup_eq_top B Z₀, ⟨W, hW⟩,
      fun _ h ↦ h⟩⟩

end TupleAPI

theorem isOpen_grassmannianTupleZariski_slotSubmodule_sup_eq_top [Finite ι] {a : ι → ℕ}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (Z₀ : Submodule K (⨂[K] j, V j)) :
    @IsOpen _ (grassmannianTupleZariskiTopology K a (fun i ↦ hatTensorSpace K V i))
      {W : ∀ i, Grassmannian K (a i) (hatTensorSpace K V i) |
        (⨆ i, slotSubmodule i (W i).submodule) ⊔ Z₀ = ⊤} := by
  classical
  let B : ∀ i, hatTensorSpace K V i →ₗ[K] V i →ₗ[K] (⨂[K] j, V j) := fun i ↦
    LinearMap.compr₂ (TensorProduct.mk K (hatTensorSpace K V i) (V i))
      (slotInsertLinearEquiv K V i).toLinearMap
  have heq : {W : ∀ i, Grassmannian K (a i) (hatTensorSpace K V i) |
      (⨆ i, slotSubmodule i (W i).submodule) ⊔ Z₀ = ⊤} =
      {W | (⨆ i, Submodule.span K {z | ∃ u ∈ (W i).submodule, ∃ v : V i, B i u v = z}) ⊔
        Z₀ = ⊤} := by ext W; simp only [Set.mem_ofPred_eq, slotSubmodule_eq_span, B]; rfl
  exact heq ▸ isOpen_grassmannianTupleZariski_bilinearSpan_sup_eq_top B Z₀

theorem exists_isOpen_nonempty_slotSubmodule_sup_eq_top_iff_exists [Finite ι] {a : ι → ℕ}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (Z₀ : Submodule K (⨂[K] j, V j)) :
    (∃ 𝒢 : Set (∀ i, Grassmannian K (a i) (hatTensorSpace K V i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K a (fun i ↦ hatTensorSpace K V i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢, (⨆ i, slotSubmodule i (W i).submodule) ⊔ Z₀ = ⊤) ↔
    (∃ W : ∀ i, Grassmannian K (a i) (hatTensorSpace K V i),
      (⨆ i, slotSubmodule i (W i).submodule) ⊔ Z₀ = ⊤) :=
  ⟨fun ⟨_, _, ⟨W, hW⟩, h⟩ ↦ ⟨W, h W hW⟩,
    fun ⟨W, hW⟩ ↦ ⟨_, isOpen_grassmannianTupleZariski_slotSubmodule_sup_eq_top Z₀, ⟨W, hW⟩,
      fun _ h ↦ h⟩⟩

theorem isOpen_grassmannianTupleZariski_coordSlotSubmodule_sup_eq_top [Finite ι] (n a : ι → ℕ)
    (Z₀ : Submodule K ((∀ j, Fin (n j)) → K)) :
    @IsOpen _ (grassmannianTupleZariskiTopology K a (fun i ↦ coordHatSpace K n i))
      {W : ∀ i, Grassmannian K (a i) (coordHatSpace K n i) |
        (⨆ i, coordSlotSubmodule n i (W i).submodule) ⊔ Z₀ = ⊤} := by
  have heq : {W : ∀ i, Grassmannian K (a i) (coordHatSpace K n i) |
      (⨆ i, coordSlotSubmodule n i (W i).submodule) ⊔ Z₀ = ⊤} =
      {W | (⨆ i, Submodule.span K {T | ∃ S ∈ (W i).submodule, ∃ v : Fin (n i) → K,
        coordSlotBilin K n i S v = T}) ⊔ Z₀ = ⊤} := by
    ext W; simp_rw [Set.mem_ofPred_eq, coordSlotSubmodule_eq_span]
  exact heq ▸ isOpen_grassmannianTupleZariski_bilinearSpan_sup_eq_top
    (fun i ↦ coordSlotBilin K n i) Z₀

theorem exists_isOpen_nonempty_coordSlotSubmodule_sup_eq_top_iff_exists [Finite ι] (n a : ι → ℕ)
    (Z₀ : Submodule K ((∀ j, Fin (n j)) → K)) :
    (∃ 𝒢 : Set (∀ i, Grassmannian K (a i) (coordHatSpace K n i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K a (fun i ↦ coordHatSpace K n i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢, (⨆ i, coordSlotSubmodule n i (W i).submodule) ⊔ Z₀ = ⊤) ↔
    (∃ W : ∀ i, Grassmannian K (a i) (coordHatSpace K n i),
      (⨆ i, coordSlotSubmodule n i (W i).submodule) ⊔ Z₀ = ⊤) :=
  ⟨fun ⟨_, _, ⟨W, hW⟩, h⟩ ↦ ⟨W, h W hW⟩,
    fun ⟨W, hW⟩ ↦ ⟨_, isOpen_grassmannianTupleZariski_coordSlotSubmodule_sup_eq_top n a Z₀,
      ⟨W, hW⟩, fun _ h ↦ h⟩⟩

theorem isOpen_grassmannianTupleZariski_matSlotSubmodule_sup_eq_top (n a : Fin 3 → ℕ)
    (Z₀ : Submodule K ((∀ i : Fin 3, Fin (n i)) → K)) :
    @IsOpen _ (grassmannianTupleZariskiTopology K a (matHatSpace3 K n))
      {W : ∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i) |
        (matSlotSubmodule1 n (W 0).submodule ⊔ matSlotSubmodule2 n (W 1).submodule ⊔
          matSlotSubmodule3 n (W 2).submodule) ⊔ Z₀ = ⊤} := by
  let e : ∀ i : Fin 3, matHatSpace3 K n i ≃ₗ[K] coordHatSpace K n i :=
    Fin.cases (matEquivCoordHat1 K n)
      (Fin.cases (matEquivCoordHat2 K n) (Fin.cases (matEquivCoordHat3 K n) finZeroElim))
  have hpre : {W : ∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i) |
      (matSlotSubmodule1 n (W 0).submodule ⊔ matSlotSubmodule2 n (W 1).submodule ⊔
        matSlotSubmodule3 n (W 2).submodule) ⊔ Z₀ = ⊤} =
      (fun W i ↦ Grassmannian.mapEquiv (e i) (W i)) ⁻¹'
        {W' | (⨆ i : Fin 3, coordSlotSubmodule n i (W' i).submodule) ⊔ Z₀ = ⊤} := by
    ext W; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h3 : ∀ f : Fin 3 → Submodule K ((∀ i : Fin 3, Fin (n i)) → K),
        (⨆ i : Fin 3, f i) = f 0 ⊔ f 1 ⊔ f 2 := fun f ↦ le_antisymm
      (iSup_le fun i ↦ by
        fin_cases i <;> [exact le_sup_left.trans le_sup_left;
          exact le_sup_right.trans le_sup_left; exact le_sup_right])
      (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))
    have h0 : coordSlotSubmodule n 0 (Grassmannian.mapEquiv (e 0) (W 0)).submodule =
        matSlotSubmodule1 n (W 0).submodule :=
      (matSlotSubmodule1_eq_coordSlotSubmodule n (W 0).submodule).symm
    have h1 : coordSlotSubmodule n 1 (Grassmannian.mapEquiv (e 1) (W 1)).submodule =
        matSlotSubmodule2 n (W 1).submodule :=
      (matSlotSubmodule2_eq_coordSlotSubmodule n (W 1).submodule).symm
    have h2 : coordSlotSubmodule n 2 (Grassmannian.mapEquiv (e 2) (W 2)).submodule =
        matSlotSubmodule3 n (W 2).submodule :=
      (matSlotSubmodule3_eq_coordSlotSubmodule n (W 2).submodule).symm
    rw [h3, h0, h1, h2]
  rw [hpre, isOpen_grassmannianTupleZariski_mapEquiv_iff]
  exact isOpen_grassmannianTupleZariski_coordSlotSubmodule_sup_eq_top n a Z₀

theorem exists_isOpen_nonempty_matSlotSubmodule_sup_eq_top_iff_exists (n a : Fin 3 → ℕ)
    (Z₀ : Submodule K ((∀ i : Fin 3, Fin (n i)) → K)) :
    (∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K a (matHatSpace3 K n)) 𝒢 ∧ 𝒢.Nonempty ∧
      ∀ W ∈ 𝒢, (matSlotSubmodule1 n (W 0).submodule ⊔ matSlotSubmodule2 n (W 1).submodule ⊔
        matSlotSubmodule3 n (W 2).submodule) ⊔ Z₀ = ⊤) ↔
    (∃ W : ∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i),
      (matSlotSubmodule1 n (W 0).submodule ⊔ matSlotSubmodule2 n (W 1).submodule ⊔
        matSlotSubmodule3 n (W 2).submodule) ⊔ Z₀ = ⊤) :=
  ⟨fun ⟨_, _, ⟨W, hW⟩, h⟩ ↦ ⟨W, h W hW⟩,
    fun ⟨W, hW⟩ ↦ ⟨_, isOpen_grassmannianTupleZariski_matSlotSubmodule_sup_eq_top n a Z₀,
      ⟨W, hW⟩, fun _ h ↦ h⟩⟩

end GrassmannianAPI

/-! ### Decomposition dimension matrices and concatenation operations -/

/-- Two-row decomposition parameter matrix with top row `n` and bottom row `a`. -/
def decompMat {d : ℕ} (n a : Fin d → ℕ) : Matrix (Fin 2) (Fin d) ℕ := Matrix.of ![n, a]

theorem decompMat_def {d : ℕ} (n a : Fin d → ℕ) : decompMat n a = Matrix.of ![n, a] := by rfl

@[simp, grind =] theorem decompMat_zero {d : ℕ} (n a : Fin d → ℕ) : decompMat n a 0 = n := by rfl

@[simp, grind =] theorem decompMat_one {d : ℕ} (n a : Fin d → ℕ) : decompMat n a 1 = a := by rfl

@[simp] theorem decompMat_eta {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) :
    decompMat (M 0) (M 1) = M := by ext r c; fin_cases r <;> rfl

/-- Set of `2 × d` nonnegative integer matrices with positive top row satisfying
`∑ i, M 1 i * M 0 i = ∏ i, M 0 i`. -/
def decompDimSet (d : ℕ) : Set (Matrix (Fin 2) (Fin d) ℕ) :=
  {M | (∀ i : Fin d, 0 < M 0 i) ∧ ∑ i : Fin d, M 1 i * M 0 i = ∏ i : Fin d, M 0 i}

theorem decompDimSet_def (d : ℕ) : decompDimSet d =
    {M | (∀ i : Fin d, 0 < M 0 i) ∧ ∑ i : Fin d, M 1 i * M 0 i = ∏ i : Fin d, M 0 i} := by rfl

@[simp, grind =] theorem mem_decompDimSet_iff {d : ℕ} {M : Matrix (Fin 2) (Fin d) ℕ} :
    M ∈ decompDimSet d ↔
      (∀ i : Fin d, 0 < M 0 i) ∧ ∑ i : Fin d, M 1 i * M 0 i = ∏ i : Fin d, M 0 i := by rfl

theorem pos_length_of_mem_decompDimSet {d : ℕ} {M : Matrix (Fin 2) (Fin d) ℕ}
    (hM : M ∈ decompDimSet d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h := hM.2; simp at h
  · exact hd

theorem le_prod_compl_of_mem_decompDimSet {d : ℕ} {M : Matrix (Fin 2) (Fin d) ℕ}
    (hM : M ∈ decompDimSet d) (i : Fin d) :
    M 1 i ≤ ∏ j ∈ ({i}ᶜ : Finset (Fin d)), M 0 j := by
  have hle : M 1 i * M 0 i ≤ ∏ k : Fin d, M 0 k := hM.2 ▸
    Finset.single_le_sum (f := fun k : Fin d ↦ M 1 k * M 0 k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hprod : (∏ k : Fin d, M 0 k) = (∏ j ∈ ({i}ᶜ : Finset (Fin d)), M 0 j) * M 0 i := by
    rw [mul_comm, ← Finset.mul_prod_erase Finset.univ (M 0) (Finset.mem_univ i)]
    exact congrArg (M 0 i * ·) (Finset.prod_congr (Finset.ext fun j ↦ by simp) fun _ _ ↦ rfl)
  exact Nat.le_of_mul_le_mul_right (hprod ▸ hle) (hM.1 i)

/-- Set of `2 × d` matrices in `decompDimSet d` admitting generic slot-subspace decompositions of
`⨂[K] j, V j` for all vector spaces `V j` of dimensions `M 0 j`. -/
def decompSet (K : Type u) [Field K] (d : ℕ) : Set (Matrix (Fin 2) (Fin d) ℕ) :=
  {M | M ∈ decompDimSet d ∧ ∀ (V : Fin d → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)], (∀ j, Module.finrank K (V j) = M 0 j) →
    ∃ 𝒢 : Set (∀ i : Fin d, Grassmannian K (M 1 i) (hatTensorSpace K V i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K (M 1) (fun i ↦ hatTensorSpace K V i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢, (⨆ i : Fin d, slotSubmodule i (W i).submodule) = ⊤}

theorem decompSet_def (K : Type u) [Field K] (d : ℕ) : decompSet K d =
    {M | M ∈ decompDimSet d ∧
      ∀ (V : Fin d → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
        [∀ j, FiniteDimensional K (V j)], (∀ j, Module.finrank K (V j) = M 0 j) →
      ∃ 𝒢 : Set (∀ i : Fin d, Grassmannian K (M 1 i) (hatTensorSpace K V i)),
        @IsOpen _ (grassmannianTupleZariskiTopology K (M 1) (fun i ↦ hatTensorSpace K V i)) 𝒢 ∧
        𝒢.Nonempty ∧ ∀ W ∈ 𝒢, (⨆ i : Fin d, slotSubmodule i (W i).submodule) = ⊤} := by rfl

@[simp, grind =] theorem mem_decompSet_iff {K : Type u} [Field K] {d : ℕ}
    {M : Matrix (Fin 2) (Fin d) ℕ} :
    M ∈ decompSet K d ↔ M ∈ decompDimSet d ∧
      ∀ (V : Fin d → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
        [∀ j, FiniteDimensional K (V j)], (∀ j, Module.finrank K (V j) = M 0 j) →
      ∃ 𝒢 : Set (∀ i : Fin d, Grassmannian K (M 1 i) (hatTensorSpace K V i)),
        @IsOpen _ (grassmannianTupleZariskiTopology K (M 1) (fun i ↦ hatTensorSpace K V i)) 𝒢 ∧
        𝒢.Nonempty ∧ ∀ W ∈ 𝒢, (⨆ i : Fin d, slotSubmodule i (W i).submodule) = ⊤ := by rfl

theorem mem_decompSet_iff_exists_coord {K : Type u} [Field K] {d : ℕ}
    {M : Matrix (Fin 2) (Fin d) ℕ} :
    M ∈ decompSet K d ↔ M ∈ decompDimSet d ∧
      ∃ W : ∀ i : Fin d, Submodule K (coordHatSpace K (M 0) i),
        (∀ i, Module.finrank K (W i) = M 1 i) ∧
        (⨆ i : Fin d, coordSlotSubmodule (M 0) i (W i)) = ⊤ := by
  rw [mem_decompSet_iff]; refine and_congr_right fun _ ↦ ?_
  let eHat₀ (i : Fin d) := piFunEquiv (R := K) (fun j : ({i}ᶜ : Set (Fin d)) ↦ Fin (M 0 j))
  let eFull₀ := piFunEquiv (R := K) (fun j : Fin d ↦ Fin (M 0 j))
  refine ⟨fun hV ↦ ?_, fun ⟨W, hdim, hW⟩ V _ _ _ hV ↦ ?_⟩
  · obtain ⟨_, _, ⟨W₀, hW₀⟩, hspan⟩ :=
      hV (fun j ↦ Fin (M 0 j) → K) (fun _ ↦ Module.finrank_fin_fun K)
    refine ⟨fun i ↦ (W₀ i).submodule.map (eHat₀ i).toLinearMap,
      fun i ↦ by rw [LinearEquiv.finrank_map_eq, (W₀ i).finrank_submodule], ?_⟩
    have htop := congrArg (Submodule.map eFull₀.toLinearMap) (hspan W₀ hW₀)
    rw [Submodule.map_iSup, Submodule.map_top, LinearEquiv.range] at htop
    exact Eq.trans (iSup_congr fun i ↦
      (slotSubmodule_map_piFunEquiv_eq_coordSlotSubmodule (M 0) i (W₀ i).submodule).symm) htop
  · have hiff := exists_isOpen_nonempty_slotSubmodule_sup_eq_top_iff_exists
      (a := M 1) (V := V) (⊥ : Submodule K (⨂[K] j, V j))
    simp only [sup_bot_eq] at hiff; rw [hiff]
    let eV (j : Fin d) : V j ≃ₗ[K] (Fin (M 0 j) → K) :=
      ((Module.finBasis K (V j)).reindex (finCongr (hV j))).equivFun
    let eHat (i : Fin d) : hatTensorSpace K V i ≃ₗ[K] coordHatSpace K (M 0) i :=
      (PiTensorProduct.congr (fun j : ({i}ᶜ : Set (Fin d)) ↦ eV j)).trans (eHat₀ i)
    let W_V (i : Fin d) : Grassmannian K (M 1 i) (hatTensorSpace K V i) :=
      ⟨(W i).map (eHat i).symm.toLinearMap, (Submodule.isGrassmannianSubspace_iff _ _).2
        ⟨inferInstance, by rw [LinearEquiv.finrank_map_eq, hdim i]⟩⟩
    refine ⟨W_V, ?_⟩
    apply Submodule.map_injective_of_injective (PiTensorProduct.congr eV).injective
    apply Submodule.map_injective_of_injective eFull₀.injective
    rw [Submodule.map_iSup, Submodule.map_iSup, Submodule.map_top, LinearEquiv.range,
      Submodule.map_top, LinearEquiv.range, ← hW]
    refine iSup_congr fun i ↦ ?_
    have hWi : (W_V i).submodule = (W i).map (eHat i).symm.toLinearMap := rfl
    rw [hWi, slotSubmodule_map_congr, slotSubmodule_map_piFunEquiv_eq_coordSlotSubmodule]
    congr 1; ext f; simp [eHat, eHat₀]

theorem mem_decompSet_iff_open_coordGrassmannian {K : Type u} [Field K] {d : ℕ}
    {M : Matrix (Fin 2) (Fin d) ℕ} :
    M ∈ decompSet K d ↔ M ∈ decompDimSet d ∧
      ∃ 𝒢 : Set (∀ i : Fin d, Grassmannian K (M 1 i) (coordHatSpace K (M 0) i)),
        @IsOpen _
          (grassmannianTupleZariskiTopology K (M 1) (fun i ↦ coordHatSpace K (M 0) i)) 𝒢 ∧
        𝒢.Nonempty ∧ ∀ W ∈ 𝒢, (⨆ i : Fin d, coordSlotSubmodule (M 0) i (W i).submodule) = ⊤ := by
  rw [mem_decompSet_iff_exists_coord]; refine and_congr_right fun _ ↦ ?_
  have hiff := exists_isOpen_nonempty_coordSlotSubmodule_sup_eq_top_iff_exists (K := K)
    (M 0) (M 1) ⊥
  simp only [sup_bot_eq] at hiff; rw [hiff]
  exact ⟨fun ⟨W, hdim, hW⟩ ↦ ⟨fun i ↦ ⟨W i, (Submodule.isGrassmannianSubspace_iff _ _).2
      ⟨inferInstance, hdim i⟩⟩, hW⟩,
    fun ⟨W, hW⟩ ↦ ⟨fun i ↦ (W i).submodule, fun i ↦ (W i).finrank_submodule, hW⟩⟩

/-- Column concatenation of `2 × d` and `2 × e` matrices into a `2 × (d + e)` matrix. -/
def decompConcat {d e : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) (N : Matrix (Fin 2) (Fin e) ℕ) :
    Matrix (Fin 2) (Fin (d + e)) ℕ := Matrix.of fun r c ↦ Fin.addCases (M r) (N r) c

theorem decompConcat_def {d e : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ)
    (N : Matrix (Fin 2) (Fin e) ℕ) :
    decompConcat M N = Matrix.of fun r c ↦ Fin.addCases (M r) (N r) c := by rfl

@[simp, grind =] theorem decompConcat_castAdd {d e : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ)
    (N : Matrix (Fin 2) (Fin e) ℕ) (r : Fin 2) (i : Fin d) :
    decompConcat M N r (Fin.castAdd e i) = M r i := by simp [decompConcat_def]

@[simp, grind =] theorem decompConcat_natAdd {d e : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ)
    (N : Matrix (Fin 2) (Fin e) ℕ) (r : Fin 2) (j : Fin e) :
    decompConcat M N r (Fin.natAdd d j) = N r j := by simp [decompConcat_def]

/-- `k`-fold column repetition `M^{\odot k}` of a `2 × d` matrix into a `2 × (k * d)` matrix. -/
def decompRepeat (k : ℕ) {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) :
    Matrix (Fin 2) (Fin (k * d)) ℕ :=
  Matrix.of fun r c ↦
    M r ⟨c.1 % d, Nat.mod_lt c.1 (Nat.pos_of_ne_zero fun hd ↦ by simp [hd] at c; exact c.elim0)⟩

theorem decompRepeat_def (k : ℕ) {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) :
    decompRepeat k M = Matrix.of fun r c ↦
      M r ⟨c.1 % d,
        Nat.mod_lt c.1 (Nat.pos_of_ne_zero fun hd ↦ by simp [hd] at c; exact c.elim0)⟩ := by rfl

@[simp, grind =] theorem decompRepeat_apply (k : ℕ) {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ)
    (r : Fin 2) (c : Fin (k * d)) :
    decompRepeat k M r c = M r ⟨c.1 % d,
      Nat.mod_lt c.1 (Nat.pos_of_ne_zero fun hd ↦ by simp [hd] at c; exact c.elim0)⟩ := by rfl

theorem decompRepeat_one_col_apply (k : ℕ) (M : Matrix (Fin 2) (Fin 1) ℕ)
    (r : Fin 2) (c : Fin (k * 1)) : decompRepeat k M r c = M r 0 := by
  rw [decompRepeat_apply]; congr 1; exact Subsingleton.elim _ _

theorem decompRepeat_one_reindex {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) :
    (decompRepeat 1 M).submatrix id (finCongr (Nat.one_mul d).symm) = M := by
  ext r c; simp [decompRepeat_apply, Nat.mod_eq_of_lt c.2]

theorem decompRepeat_succ_reindex (k : ℕ) {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) :
    (decompRepeat (k + 1) M).submatrix id (finCongr (Nat.succ_mul k d).symm) =
      decompConcat (decompRepeat k M) M := by
  ext r c
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := Fin.addCases (motive := fun x ↦ (∃ i, x = Fin.castAdd d i) ∨
    (∃ j, x = Fin.natAdd (k * d) j)) (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) c
  · simp [decompRepeat_apply]
  · simp only [Matrix.submatrix_apply, id_eq, decompConcat_natAdd, decompRepeat_apply,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    congr 1; ext; simp [Nat.mod_eq_of_lt j.2]

end Papers.arxiv_2205_15168
