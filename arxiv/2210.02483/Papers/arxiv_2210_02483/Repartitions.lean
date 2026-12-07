module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v2), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02483.BridgeStates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Tensor Repartitions, Cross-Bridge Swap Equations, and Algorithm 4.6

This module formalizes Appendix C (`Chapters/Repartitions.tex`, Lemmas C.1–C.4) and the bridge
repartition matrix and systematic search algorithm (`Chapters/sufficient_cond.tex`, Algorithm 4.6,
) of Mansuroglu and Sahlmann (`arXiv:2210.02483v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_02483.bipartitionOp_erase_adjoint_comp`,
  `Papers.arxiv_2210_02483.bipartitionOp_subset_adjoint_comp`,
  `Papers.arxiv_2210_02483.isPerfectTensor_iff_card_eq_of_even`,
  `Papers.arxiv_2210_02483.isPerfectTensor_iff_card_eq_of_odd`:
  Lemma C.1, unbalancing repartitions and reduction of perfectness to
  balanced (even valence) or almost-balanced (odd valence) bipartitions.
* `Papers.arxiv_2210_02483.bipartitionOp_permuteTensor_adjoint_comp_eq_of_stabilizes`,
  `Papers.arxiv_2210_02483.bipartitionOp_permuteTensor_swap_mem`,
  `Papers.arxiv_2210_02483.bipartitionOp_permuteTensor_swap_notMem`:
  Lemma C.2, invariance of partial-isometry conditions under same-side
  leg permutations.
* `Papers.arxiv_2210_02483.scale_eq_of_norm_eq`,
  `Papers.arxiv_2210_02483.scale_eq_of_permuteTensor`,
  `Papers.arxiv_2210_02483.scale_eq_of_isSelfAdjoint_involution`,
  `Papers.arxiv_2210_02483.scale_eq_of_bridge_involution`:
  Lemma C.3 (, eq. ), scaling-factor invariance
  under norm-preserving maps, leg permutations, self-adjoint involutions, and bridge-basis
  involutions.
* `Papers.arxiv_2210_02483.repartLoopSelf`, `Papers.arxiv_2210_02483.repartLoopRight`,
  `Papers.arxiv_2210_02483.repartLoopLeft`,
  `Papers.arxiv_2210_02483.bipartitionMatrix_swap_gram_eq`,
  `Papers.arxiv_2210_02483.isPartialIsometry_swap_iff_repartLoop`,
  `Papers.arxiv_2210_02483.intertwinerOfTensor_isPartialIsometry_swap_iff_repartLoop`:
  Lemma C.4 (, eq. ), binor-contraction
  characterization of partial-isometry preservation under a cross-bridge leg swap.
* `Papers.arxiv_2210_02483.repartMatrix`,
  `Papers.arxiv_2210_02483.bipartitionOp_compl_adjoint_comp_iff`,
  `Papers.arxiv_2210_02483.algIPTPerm`, `Papers.arxiv_2210_02483.SatisfiesAlgIPT`,
  `Papers.arxiv_2210_02483.IsInvariantPerfectTensor.satisfiesAlgIPT`,
  `Papers.arxiv_2210_02483.eq_zero_of_no_nonzero_satisfiesAlgIPT`:
  bridge-basis repartition matrix, balanced mirroring equivalence, and Algorithm 4.6.

## Source correspondence

* `Chapters/Repartitions.tex`:
  - Lemma C.1: `bipartitionOp_erase_adjoint_comp`,
    `bipartitionOp_subset_adjoint_comp`, `isPerfectTensor_iff_card_eq_of_even`,
    `isPerfectTensor_iff_card_eq_of_odd`.
  - Lemma C.2:
    `bipartitionOp_permuteTensor_adjoint_comp_eq_of_stabilizes`,
    `bipartitionOp_permuteTensor_swap_mem`, `bipartitionOp_permuteTensor_swap_notMem`.
  - Lemma C.3 (, eq. ):
    `scale_eq_of_norm_eq`, `scale_eq_of_permuteTensor`, `scale_eq_of_isSelfAdjoint_involution`,
    `scale_eq_of_bridge_involution`.
  - Lemma C.4 (, eq. , and remark on
    `ε I ε†`): `repartLoopSelf`, `repartLoopRight`, `repartLoopLeft`,
    `bipartitionMatrix_swap_gram_eq`, `isPartialIsometry_swap_iff_repartLoop`,
    `intertwinerOfTensor_isPartialIsometry_swap_iff_repartLoop`.
* `Chapters/sufficient_cond.tex`:
  - Algorithm 4.6: `repartMatrix`, `stdBridgeCoeff_permuteTensor_eq`,
    `bipartitionOp_compl_adjoint_comp_iff`, `algIPTPerm`, `SatisfiesAlgIPT`,
    `IsInvariantPerfectTensor.satisfiesAlgIPT`, `eq_zero_of_no_nonzero_satisfiesAlgIPT`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Lemma C.1: Trivial unbalancing repartitions and balanced reduction -/

section TrivialRepartitionsI

private def extendComplErase {n : ℕ} {d : Fin n → ℕ}
    {A : Finset (Fin n)} {a₀ : Fin n} (ha₀ : a₀ ∈ A) :
    (Fin (d a₀ + 1) × (∀ i : {i : Fin n // i ∉ A}, Fin (d i.1 + 1))) ≃
      (∀ i : {i : Fin n // i ∉ A.erase a₀}, Fin (d i.1 + 1)) where
  toFun p i :=
    if h : i.1 = a₀ then Fin.cast (congrArg (fun k ↦ d k + 1) h.symm) p.1
    else p.2 ⟨i.1, fun hiA ↦ i.2 (Finset.mem_erase.mpr ⟨h, hiA⟩)⟩
  invFun b' :=
    (b' ⟨a₀, Finset.notMem_erase a₀ A⟩,
      fun i ↦ b' ⟨i.1, fun hi ↦ i.2 (Finset.erase_subset a₀ A hi)⟩)
  left_inv p := by
    ext
    · simp
    · rename_i i
      have hne : i.1 ≠ a₀ := fun heq ↦ i.2 (heq ▸ ha₀)
      simp [hne]
  right_inv b' := by
    ext i
    by_cases h : i.1 = a₀
    · rcases i with ⟨i, hi⟩
      dsimp only at h
      subst h
      simp
    · simp [h]

private def insertAtErase {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n)) (a₀ : Fin n) (x : Fin (d a₀ + 1))
    (a : ∀ i : A.erase a₀, Fin (d i.1 + 1)) :
    ∀ i : A, Fin (d i.1 + 1) :=
  fun i ↦
    if h : i.1 = a₀ then Fin.cast (congrArg (fun k ↦ d k + 1) h.symm) x
    else a ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩

private lemma insertAtErase_eq_iff {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n)) (a₀ : Fin n) (x : Fin (d a₀ + 1))
    (a₁ a₂ : ∀ i : A.erase a₀, Fin (d i.1 + 1)) :
    insertAtErase A a₀ x a₁ = insertAtErase A a₀ x a₂ ↔ a₁ = a₂ := by
  constructor
  · intro h
    funext i
    have hne : i.1 ≠ a₀ := (Finset.mem_erase.mp i.2).1
    have hi := congr_fun h ⟨i.1, Finset.erase_subset a₀ A i.2⟩
    simp only [insertAtErase, hne, ↓reduceDIte] at hi
    exact hi
  · rintro rfl; rfl

private lemma bipartitionMatrix_erase_extendComplErase {n : ℕ} {d : Fin n → ℕ}
    {A : Finset (Fin n)} {a₀ : Fin n} (ha₀ : a₀ ∈ A)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)))
    (x : Fin (d a₀ + 1)) (b : ∀ i : {i : Fin n // i ∉ A}, Fin (d i.1 + 1))
    (a : ∀ i : A.erase a₀, Fin (d i.1 + 1)) :
    bipartitionMatrix (A.erase a₀) I (extendComplErase ha₀ (x, b)) a =
      bipartitionMatrix A I b (insertAtErase A a₀ x a) := by
  rw [bipartitionMatrix_apply, bipartitionMatrix_apply]
  refine congrArg I.ofLp (funext fun i ↦ ?_)
  by_cases hi_a₀ : i = a₀
  · subst hi_a₀
    simp only [bipartitionEquiv_symm_notMem _ _ _ (Finset.notMem_erase i A),
      bipartitionEquiv_symm_mem _ _ _ ha₀, extendComplErase, insertAtErase,
      Equiv.coe_fn_mk, ↓reduceDIte, Fin.cast_refl, id_eq]
  · by_cases hiA : i ∈ A
    · have hiE : i ∈ A.erase a₀ := Finset.mem_erase.mpr ⟨hi_a₀, hiA⟩
      simp only [bipartitionEquiv_symm_mem _ _ _ hiE, bipartitionEquiv_symm_mem _ _ _ hiA,
        insertAtErase, hi_a₀, ↓reduceDIte]
    · have hiE : i ∉ A.erase a₀ := fun h ↦ hiA (Finset.erase_subset a₀ A h)
      simp only [bipartitionEquiv_symm_notMem _ _ _ hiE,
        bipartitionEquiv_symm_notMem _ _ _ hiA, extendComplErase, Equiv.coe_fn_mk,
        hi_a₀, ↓reduceDIte]

/-- Moving one domain index `a₀ ∈ A` to the image side `Aᶜ` preserves the partial-isometry
condition `(I_A)† I_A = l • 1` with scaled factor `(d a₀ + 1) * l`. -/
theorem bipartitionOp_erase_adjoint_comp {n : ℕ} {d : Fin n → ℕ}
    {A : Finset (Fin n)} {a₀ : Fin n} (ha₀ : a₀ ∈ A)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) {l : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id) :
    (bipartitionOp (A.erase a₀) I).adjoint ∘ₗ bipartitionOp (A.erase a₀) I =
      ((((d a₀ : ℝ) + 1) * l : ℝ) : ℂ) • LinearMap.id := by
  rw [bipartitionOp_adjoint_comp_eq_smul_iff] at hl ⊢
  ext a₁ a₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp (extendComplErase (d := d) ha₀), Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_apply, bipartitionMatrix_erase_extendComplErase ha₀]
  have hsum (x : Fin (d a₀ + 1)) :
      (∑ b : ∀ i : {i : Fin n // i ∉ A}, Fin (d i.1 + 1),
          star (bipartitionMatrix A I b (insertAtErase A a₀ x a₁)) *
            bipartitionMatrix A I b (insertAtErase A a₀ x a₂)) =
        if a₁ = a₂ then (l : ℂ) else 0 := by
    have he := congr_fun₂ hl (insertAtErase A a₀ x a₁) (insertAtErase A a₀ x a₂)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      insertAtErase_eq_iff] using he
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases ha : a₁ = a₂
  · subst ha; simp
  · simp [ha]

private lemma bipartitionOp_sdiff_aux {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)))
    (S B : Finset (Fin n)) (hdisj : Disjoint B S) {l : ℝ}
    (hl : (bipartitionOp (B ∪ S) I).adjoint ∘ₗ bipartitionOp (B ∪ S) I =
      (l : ℂ) • LinearMap.id) :
    (bipartitionOp B I).adjoint ∘ₗ bipartitionOp B I =
      (((∏ i ∈ S, ((d i : ℝ) + 1)) * l : ℝ) : ℂ) • LinearMap.id := by
  induction S using Finset.induction_on generalizing l with
  | empty =>
    rw [Finset.union_empty] at hl
    simpa using hl
  | @insert a S ha ih =>
    have haB : a ∉ B := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a S)
    have hBS : Disjoint B S := hdisj.mono_right (Finset.subset_insert a S)
    have ha_mem : a ∈ B ∪ insert a S :=
      Finset.mem_union_right B (Finset.mem_insert_self a S)
    have herase : (B ∪ insert a S).erase a = B ∪ S := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h⟩; rcases h with h | rfl | h
        · exact Or.inl h
        · exact absurd rfl hx
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨fun heq ↦ haB (heq ▸ h), Or.inl h⟩
        · exact ⟨fun heq ↦ ha (heq ▸ h), Or.inr (Or.inr h)⟩
    have hl' := bipartitionOp_erase_adjoint_comp ha_mem I hl
    rw [herase] at hl'
    have hres := ih hBS hl'
    have hprod : (∏ i ∈ insert a S, ((d i : ℝ) + 1)) * l =
        (∏ i ∈ S, ((d i : ℝ) + 1)) * (((d a : ℝ) + 1) * l) := by
      rw [Finset.prod_insert ha]; ring
    rw [hprod]
    exact hres

/-- Subset induction for unbalancing bipartitions: if `(I_A)† I_A = l • 1` and `B ⊆ A`, then
`(I_B)† I_B = (∏ i ∈ A \ B, (d i + 1)) * l • 1`. -/
theorem bipartitionOp_subset_adjoint_comp {n : ℕ} {d : Fin n → ℕ}
    {A B : Finset (Fin n)} (hBA : B ⊆ A)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) {l : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id) :
    (bipartitionOp B I).adjoint ∘ₗ bipartitionOp B I =
      (((∏ i ∈ A \ B, ((d i : ℝ) + 1)) * l : ℝ) : ℂ) • LinearMap.id := by
  have hU : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBA
  exact bipartitionOp_sdiff_aux I (A \ B) B disjoint_sdiff_self_right (by rwa [hU])

/-- Balanced reduction for even valence: a `2 * m`-valent tensor is perfect if and only if
every balanced bipartition `A.card = m` induces a scaled partial isometry. -/
theorem isPerfectTensor_iff_card_eq_of_even {m : ℕ} {d : Fin (2 * m) → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin (2 * m), Fin (d i + 1))) :
    IsPerfectTensor I ↔
      ∀ A : Finset (Fin (2 * m)), A.card = m →
        ∃ l : ℝ, (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id := by
  rw [isPerfectTensor_iff]
  constructor
  · intro hperf A hA
    exact hperf A (by omega)
  · intro hbal A hA
    have hcompl_card : (Finset.univ \ A).card = 2 * m - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : m - A.card ≤ (Finset.univ \ A).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint A T := disjoint_sdiff_self_right.mono_right hTsub
    have hAT_card : (A ∪ T).card = m := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    obtain ⟨l, hl⟩ := hbal (A ∪ T) hAT_card
    exact ⟨_, bipartitionOp_subset_adjoint_comp Finset.subset_union_left I hl⟩

/-- Almost-balanced reduction for odd valence: a `(2 * k + 1)`-valent tensor is perfect if and
only if every `(k, k + 1)` bipartition `A.card = k` induces a scaled partial isometry. -/
theorem isPerfectTensor_iff_card_eq_of_odd {k : ℕ} {d : Fin (2 * k + 1) → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin (2 * k + 1), Fin (d i + 1))) :
    IsPerfectTensor I ↔
      ∀ A : Finset (Fin (2 * k + 1)), A.card = k →
        ∃ l : ℝ, (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id := by
  rw [isPerfectTensor_iff]
  constructor
  · intro hperf A hA
    exact hperf A (by omega)
  · intro hbal A hA
    have hcompl_card : (Finset.univ \ A).card = 2 * k + 1 - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : k - A.card ≤ (Finset.univ \ A).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint A T := disjoint_sdiff_self_right.mono_right hTsub
    have hAT_card : (A ∪ T).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    obtain ⟨l, hl⟩ := hbal (A ∪ T) hAT_card
    exact ⟨_, bipartitionOp_subset_adjoint_comp Finset.subset_union_left I hl⟩

end TrivialRepartitionsI

/-! ### 2. Lemma C.2: Same-side permutation repartitions -/

section TrivialRepartitionsII

/-- Same-side stabilizer invariance: permuting indices by any `σ` stabilizing `A`
(`∀ i, σ i ∈ A ↔ i ∈ A`) preserves `(I_A)† I_A = l • 1` with the same scaling factor `l`. -/
theorem bipartitionOp_permuteTensor_adjoint_comp_eq_of_stabilizes {n d : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (hσ : ∀ i, σ i ∈ A ↔ i ∈ A)
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ d) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A I = (l : ℂ) • LinearMap.id) :
    (bipartitionOp (d := fun _ ↦ d) A (permuteTensor σ I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A (permuteTensor σ I) =
      (l : ℂ) • LinearMap.id := by
  have hmap : A.map σ.symm.toEmbedding = A := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hσ (σ.symm y)).mp (by simpa using hy)
    · intro hx
      exact ⟨σ x, (hσ x).mpr hx, by simp⟩
  rw [bipartitionOp_permuteTensor_adjoint_comp_iff, hmap]
  exact hl

/-- Swapping two domain indices `i, j ∈ A` preserves `(I_A)† I_A = l • 1`. -/
theorem bipartitionOp_permuteTensor_swap_mem {n d : ℕ}
    (A : Finset (Fin n)) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A)
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ d) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A I = (l : ℂ) • LinearMap.id) :
    (bipartitionOp (d := fun _ ↦ d) A (permuteTensor (Equiv.swap i j) I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A (permuteTensor (Equiv.swap i j) I) =
      (l : ℂ) • LinearMap.id := by
  refine bipartitionOp_permuteTensor_adjoint_comp_eq_of_stabilizes (Equiv.swap i j) A (fun k ↦ ?_)
    I hl
  by_cases hki : k = i
  · subst hki; simp [hi, hj]
  · by_cases hkj : k = j
    · subst hkj; simp [hi, hj]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Swapping two image indices `i, j ∉ A` preserves `(I_A)† I_A = l • 1`. -/
theorem bipartitionOp_permuteTensor_swap_notMem {n d : ℕ}
    (A : Finset (Fin n)) {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A)
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ d) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A I = (l : ℂ) • LinearMap.id) :
    (bipartitionOp (d := fun _ ↦ d) A (permuteTensor (Equiv.swap i j) I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A (permuteTensor (Equiv.swap i j) I) =
      (l : ℂ) • LinearMap.id := by
  refine bipartitionOp_permuteTensor_adjoint_comp_eq_of_stabilizes (Equiv.swap i j) A (fun k ↦ ?_)
    I hl
  by_cases hki : k = i
  · subst hki; simp [hi, hj]
  · by_cases hkj : k = j
    · subst hkj; simp [hi, hj]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

end TrivialRepartitionsII

/-! ### 3. Lemma C.3: Involution scaling invariance -/

section InvolutionScaling

/-- Norm comparison for scaling factors: any two tensors of equal norm that are partial
isometries on `A` share the same scaling factor. -/
theorem scale_eq_of_norm_eq {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n)) {I I' : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hnorm : ‖I'‖ = ‖I‖) {l l' : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id)
    (hl' : (bipartitionOp A I').adjoint ∘ₗ bipartitionOp A I' = (l' : ℂ) • LinearMap.id) :
    l' = l := by
  have h1 := norm_sq_eq_scale_mul_dim_of_bipartitionOp A hl
  have h2 := norm_sq_eq_scale_mul_dim_of_bipartitionOp A hl'
  rw [hnorm, h1] at h2
  have hdim : (0 : ℝ) < ∏ i ∈ A, ((d i : ℝ) + 1) := Finset.prod_pos fun i _ ↦ by positivity
  exact (mul_right_cancel₀ hdim.ne' h2).symm

/-- Permuting legs by `σ` preserves the partial-isometry scaling factor on `A`. -/
theorem scale_eq_of_permuteTensor {n d : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) {l l' : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ d) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A I = (l : ℂ) • LinearMap.id)
    (hl' : (bipartitionOp (d := fun _ ↦ d) A (permuteTensor σ I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A (permuteTensor σ I) = (l' : ℂ) • LinearMap.id) :
    l' = l :=
  scale_eq_of_norm_eq A ((permuteTensor σ).norm_map I) hl hl'

/-- A linear self-adjoint involution (`P ∘ₗ P = id`, `P.adjoint = P`) on a finite-dimensional
complex inner product space preserves norms via orthogonal `±1` eigenspace decomposition. -/
theorem norm_eq_of_isSelfAdjoint_involution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] V) (hP_inv : P ∘ₗ P = LinearMap.id) (hP_adj : P.adjoint = P) (I : V) :
    ‖P I‖ = ‖I‖ := by
  let I_pos : V := (2 : ℂ)⁻¹ • (I + P I)
  let I_neg : V := (2 : ℂ)⁻¹ • (I - P I)
  have hPP : P (P I) = I := LinearMap.congr_fun hP_inv I
  have hsum : I_pos + I_neg = I := by
    dsimp only [I_pos, I_neg]
    rw [← smul_add]
    have h2 : (I + P I) + (I - P I) = (2 : ℂ) • I := by
      rw [two_smul]; abel
    rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hdiff : I_pos - I_neg = P I := by
    dsimp only [I_pos, I_neg]
    rw [← smul_sub]
    have h2 : (I + P I) - (I - P I) = (2 : ℂ) • P I := by
      rw [two_smul]; abel
    rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hP_pos : P I_pos = I_pos := by
    dsimp only [I_pos]
    rw [map_smul, map_add, hPP, add_comm]
  have hP_neg : P I_neg = -I_neg := by
    dsimp only [I_neg]
    rw [map_smul, map_sub, hPP, ← smul_neg, neg_sub]
  have horth : ⟪I_pos, I_neg⟫_ℂ = 0 := by
    have hneg : ⟪I_pos, I_neg⟫_ℂ = -⟪I_pos, I_neg⟫_ℂ := by
      calc ⟪I_pos, I_neg⟫_ℂ
          = ⟪P I_pos, I_neg⟫_ℂ := by rw [hP_pos]
        _ = ⟪I_pos, P.adjoint I_neg⟫_ℂ := (LinearMap.adjoint_inner_right P I_pos I_neg).symm
        _ = ⟪I_pos, P I_neg⟫_ℂ := by rw [hP_adj]
        _ = ⟪I_pos, -I_neg⟫_ℂ := by rw [hP_neg]
        _ = -⟪I_pos, I_neg⟫_ℂ := inner_neg_right _ _
    linear_combination (1 / 2 : ℂ) * hneg
  have hnorm_I : ‖I‖ ^ 2 = ‖I_pos‖ ^ 2 + ‖I_neg‖ ^ 2 := by
    rw [← hsum]
    simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hnorm_PI : ‖P I‖ ^ 2 = ‖I_pos‖ ^ 2 + ‖I_neg‖ ^ 2 := by
    rw [← hdiff, sub_eq_add_neg]
    have horth' : ⟪I_pos, -I_neg⟫_ℂ = 0 := by rw [inner_neg_right, horth, neg_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero I_pos (-I_neg) horth'
    simpa only [← sq, norm_neg] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_PI.trans hnorm_I.symm)

/-- Any linear self-adjoint involution `P` preserves the partial-isometry scaling factor on `A`.
-/
theorem scale_eq_of_isSelfAdjoint_involution {n : ℕ} {d : Fin n → ℕ}
    (P : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)))
    (hP_inv : P ∘ₗ P = LinearMap.id) (hP_adj : P.adjoint = P)
    (A : Finset (Fin n)) (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) {l l' : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id)
    (hl' : (bipartitionOp A (P I)).adjoint ∘ₗ bipartitionOp A (P I) = (l' : ℂ) • LinearMap.id) :
    l' = l :=
  scale_eq_of_norm_eq A (norm_eq_of_isSelfAdjoint_involution P hP_inv hP_adj I) hl hl'

/-- Norm preservation for a matrix-level involution `P` (`P * P = 1`) acting on the orthogonal
bridge-state basis (`thetaConcat p * star (P p q) = thetaConcat q * P q p`). -/
theorem norm_eq_of_bridge_involution {m₁ m₂ : ℕ}
    (P : Matrix (BridgeIndex m₁ m₂) (BridgeIndex m₁ m₂) ℂ)
    (hP_sq : P * P = 1)
    (hP_adj : ∀ p q : BridgeIndex m₁ m₂,
      (thetaConcat p : ℂ) * star (P p q) = (thetaConcat q : ℂ) * P q p)
    (c : BridgeIndex m₁ m₂ → ℂ) :
    ‖∑ p : BridgeIndex m₁ m₂, (P *ᵥ c) p • bridgeKet p‖ =
      ‖∑ q : BridgeIndex m₁ m₂, c q • bridgeKet q‖ := by
  have hinner (x : BridgeIndex m₁ m₂ → ℂ) :
      ⟪∑ p : BridgeIndex m₁ m₂, x p • bridgeKet p,
          ∑ q : BridgeIndex m₁ m₂, x q • bridgeKet q⟫_ℂ =
        ∑ p : BridgeIndex m₁ m₂, (thetaConcat p : ℂ) * star (x p) * x p := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_bridgeKet,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.star_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hnorm_sq (x : BridgeIndex m₁ m₂ → ℂ) :
      ((‖∑ p : BridgeIndex m₁ m₂, x p • bridgeKet p‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : BridgeIndex m₁ m₂, (thetaConcat p : ℂ) * star (x p) * x p := by
    rw [← hinner x, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hstar_mv (p : BridgeIndex m₁ m₂) :
      star ((P *ᵥ c) p) = ∑ q : BridgeIndex m₁ m₂, star (P p q) * star (c q) := by
    simp [Matrix.mulVec, dotProduct]
  have hcalc : (∑ p : BridgeIndex m₁ m₂,
        (thetaConcat p : ℂ) * star ((P *ᵥ c) p) * (P *ᵥ c) p) =
      ∑ q : BridgeIndex m₁ m₂, (thetaConcat q : ℂ) * star (c q) * c q := by
    calc (∑ p, (thetaConcat p : ℂ) * star ((P *ᵥ c) p) * (P *ᵥ c) p)
        = ∑ p, ∑ q, (thetaConcat p : ℂ) * star (P p q) * star (c q) * (P *ᵥ c) p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hstar_mv p, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ q, star (c q) * (thetaConcat q : ℂ) * ∑ p, P q p * (P *ᵥ c) p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          calc (thetaConcat p : ℂ) * star (P p q) * star (c q) * (P *ᵥ c) p
              = ((thetaConcat p : ℂ) * star (P p q)) * (star (c q) * (P *ᵥ c) p) := by ring
            _ = ((thetaConcat q : ℂ) * P q p) * (star (c q) * (P *ᵥ c) p) := by
                rw [hP_adj p q]
            _ = star (c q) * (thetaConcat q : ℂ) * (P q p * (P *ᵥ c) p) := by ring
      _ = ∑ q, (thetaConcat q : ℂ) * star (c q) * c q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hPP : (∑ p, P q p * (P *ᵥ c) p) = c q := by
            change ((P *ᵥ (P *ᵥ c)) q) = c q
            rw [Matrix.mulVec_mulVec, hP_sq, Matrix.one_mulVec]
          rw [hPP]
          ring
  have hsq : ((‖∑ p, (P *ᵥ c) p • bridgeKet p‖ ^ 2 : ℝ) : ℂ) =
      ((‖∑ q, c q • bridgeKet q‖ ^ 2 : ℝ) : ℂ) :=
    (hnorm_sq (P *ᵥ c)).trans (hcalc.trans (hnorm_sq c).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hsq)

/-- A matrix-level involution `P` on bridge coefficients satisfying `P * P = 1` and
`thetaConcat p * star (P p q) = thetaConcat q * P q p` preserves the partial-isometry scaling
factor `l`. -/
theorem scale_eq_of_bridge_involution {m₁ m₂ : ℕ}
    (P : Matrix (BridgeIndex m₁ m₂) (BridgeIndex m₁ m₂) ℂ)
    (hP_sq : P * P = 1)
    (hP_adj : ∀ p q : BridgeIndex m₁ m₂,
      (thetaConcat p : ℂ) * star (P p q) = (thetaConcat q : ℂ) * P q p)
    (A : Finset (Fin ((m₁ + 1) + (m₂ + 1))))
    {I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) {l l' : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) A I = (l : ℂ) • LinearMap.id)
    (hl' : (bipartitionOp (d := fun _ ↦ 1) A
          (∑ p : BridgeIndex m₁ m₂, (P *ᵥ stdBridgeCoeff I) p • bridgeKet p)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) A
          (∑ p : BridgeIndex m₁ m₂, (P *ᵥ stdBridgeCoeff I) p • bridgeKet p) =
        (l' : ℂ) • LinearMap.id) :
    l' = l := by
  have hnorm : ‖∑ p : BridgeIndex m₁ m₂, (P *ᵥ stdBridgeCoeff I) p • bridgeKet p‖ = ‖I‖ := by
    calc ‖∑ p : BridgeIndex m₁ m₂, (P *ᵥ stdBridgeCoeff I) p • bridgeKet p‖
        = ‖∑ q : BridgeIndex m₁ m₂, stdBridgeCoeff I q • bridgeKet q‖ :=
          norm_eq_of_bridge_involution P hP_sq hP_adj (stdBridgeCoeff I)
      _ = ‖I‖ := congrArg norm (sum_stdBridgeCoeff_smul_bridgeKet hI).symm
  exact scale_eq_of_norm_eq A hnorm hl hl'

end InvolutionScaling

/-! ### 4. Lemma C.4: Cross-bridge swap equation -/

section NonTrivialRepartition

/-- Extension of a complement assignment `b' : {i // i ∉ A ∧ i ≠ b₀.1} → Fin 2` by placing
`z : Fin 2` at `b₀`. -/
def repartExtendB {n : ℕ} {A : Finset (Fin n)} (b₀ : {i : Fin n // i ∉ A})
    (z : Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) :
    {i : Fin n // i ∉ A} → Fin 2 :=
  fun i ↦ if h : i = b₀ then z else b' ⟨i.1, i.2, fun heq ↦ h (Subtype.ext heq)⟩

/-- Definitional expansion of `repartExtendB`. -/
theorem repartExtendB_def {n : ℕ} {A : Finset (Fin n)} (b₀ : {i : Fin n // i ∉ A})
    (z : Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) :
    repartExtendB b₀ z b' =
      fun i ↦ if h : i = b₀ then z else b' ⟨i.1, i.2, fun heq ↦ h (Subtype.ext heq)⟩ := by
  rfl

@[simp, grind =]
theorem repartExtendB_apply {n : ℕ} {A : Finset (Fin n)} (b₀ : {i : Fin n // i ∉ A})
    (z : Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2)
    (i : {i : Fin n // i ∉ A}) :
    repartExtendB b₀ z b' i =
      if h : i = b₀ then z else b' ⟨i.1, i.2, fun heq ↦ h (Subtype.ext heq)⟩ := by rfl

theorem repartExtendB_self {n : ℕ} {A : Finset (Fin n)} (b₀ : {i : Fin n // i ∉ A})
    (z : Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) :
    repartExtendB b₀ z b' b₀ = z := by
  simp [repartExtendB_apply]

theorem repartExtendB_ne {n : ℕ} {A : Finset (Fin n)} (b₀ : {i : Fin n // i ∉ A})
    (z : Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2)
    {i : {i : Fin n // i ∉ A}} (hi : i ≠ b₀) :
    repartExtendB b₀ z b' i = b' ⟨i.1, i.2, fun heq ↦ hi (Subtype.ext heq)⟩ := by
  simp [repartExtendB_apply, hi]

/-- Binor contraction of the legs `a₀ ∈ A` and `b₀ ∉ A` of `I` with `leviCivita`. -/
def repartLoopContract {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (a : A → Fin 2)
    (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) : ℂ :=
  ∑ y : Fin 2, ∑ z : Fin 2,
    leviCivita y z *
      bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z b') (Function.update a a₀ y)

/-- Definitional expansion of `repartLoopContract`. -/
theorem repartLoopContract_def {n : ℕ} (A : Finset (Fin n)) (a₀ : A)
    (b₀ : {i : Fin n // i ∉ A}) (I : EuclideanSpace ℂ (Fin n → Fin 2))
    (a : A → Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) :
    repartLoopContract A a₀ b₀ I a b' =
      ∑ y : Fin 2, ∑ z : Fin 2,
        leviCivita y z *
          bipartitionMatrix (d := fun _ ↦ 1) A I
            (repartExtendB b₀ z b') (Function.update a a₀ y) := by rfl

@[simp, grind =]
theorem repartLoopContract_apply {n : ℕ} (A : Finset (Fin n)) (a₀ : A)
    (b₀ : {i : Fin n // i ∉ A}) (I : EuclideanSpace ℂ (Fin n → Fin 2))
    (a : A → Fin 2) (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) :
    repartLoopContract A a₀ b₀ I a b' =
      ∑ y : Fin 2, ∑ z : Fin 2,
        leviCivita y z *
          bipartitionMatrix (d := fun _ ↦ 1) A I
            (repartExtendB b₀ z b') (Function.update a a₀ y) := by rfl

/-- First binor-contraction Gramian term for a cross-bridge swap: both `I†` and `I` have
`(a₀, b₀)` contracted by `leviCivita` while the external `a₀` wire passes through as `δ`. -/
def repartLoopSelf {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) : Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  Matrix.of fun a₁ a₂ ↦
    (if a₁ a₀ = a₂ a₀ then 1 else 0) *
      ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
        star (repartLoopContract A a₀ b₀ I a₁ b') * repartLoopContract A a₀ b₀ I a₂ b'

/-- Definitional expansion of `repartLoopSelf`. -/
theorem repartLoopSelf_def {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    repartLoopSelf A a₀ b₀ I =
      Matrix.of fun a₁ a₂ ↦
        (if a₁ a₀ = a₂ a₀ then 1 else 0) *
          ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
            star (repartLoopContract A a₀ b₀ I a₁ b') * repartLoopContract A a₀ b₀ I a₂ b' := by
  rfl

@[simp, grind =]
theorem repartLoopSelf_apply {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (a₁ a₂ : A → Fin 2) :
    repartLoopSelf A a₀ b₀ I a₁ a₂ =
      (if a₁ a₀ = a₂ a₀ then 1 else 0) *
        ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
          star (repartLoopContract A a₀ b₀ I a₁ b') * repartLoopContract A a₀ b₀ I a₂ b' := by
  rfl

/-- Second binor-contraction term for a cross-bridge swap: `I` has `(a₀, b₀)` contracted into a
loop by `leviCivita`, while `b₀` of `I†` contracts with the right external `a₀` index. -/
def repartLoopRight {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) : Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  Matrix.of fun a₁ a₂ ↦
    ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
      (∑ z₁ : Fin 2,
          leviCivita (a₂ a₀) z₁ *
            star (bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z₁ b') a₁)) *
        repartLoopContract A a₀ b₀ I a₂ b'

/-- Definitional expansion of `repartLoopRight`. -/
theorem repartLoopRight_def {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    repartLoopRight A a₀ b₀ I =
      Matrix.of fun a₁ a₂ ↦
        ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
          (∑ z₁ : Fin 2,
              leviCivita (a₂ a₀) z₁ *
                star (bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z₁ b') a₁)) *
            repartLoopContract A a₀ b₀ I a₂ b' := by rfl

@[simp, grind =]
theorem repartLoopRight_apply {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (a₁ a₂ : A → Fin 2) :
    repartLoopRight A a₀ b₀ I a₁ a₂ =
      ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
        (∑ z₁ : Fin 2,
            leviCivita (a₂ a₀) z₁ *
              star (bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z₁ b') a₁)) *
          repartLoopContract A a₀ b₀ I a₂ b' := by rfl

/-- Third binor-contraction term for a cross-bridge swap: `I†` has `(a₀, b₀)` contracted into a
loop by `leviCivita`, while `b₀` of `I` contracts with the left external `a₀` index. -/
def repartLoopLeft {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) : Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  Matrix.of fun a₁ a₂ ↦
    ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
      star (repartLoopContract A a₀ b₀ I a₁ b') *
        ∑ z₂ : Fin 2,
          leviCivita (a₁ a₀) z₂ *
            bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z₂ b') a₂

/-- Definitional expansion of `repartLoopLeft`. -/
theorem repartLoopLeft_def {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    repartLoopLeft A a₀ b₀ I =
      Matrix.of fun a₁ a₂ ↦
        ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
          star (repartLoopContract A a₀ b₀ I a₁ b') *
            ∑ z₂ : Fin 2,
              leviCivita (a₁ a₀) z₂ *
                bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z₂ b') a₂ := by rfl

@[simp, grind =]
theorem repartLoopLeft_apply {n : ℕ} (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (a₁ a₂ : A → Fin 2) :
    repartLoopLeft A a₀ b₀ I a₁ a₂ =
      ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2,
        star (repartLoopContract A a₀ b₀ I a₁ b') *
          ∑ z₂ : Fin 2,
            leviCivita (a₁ a₀) z₂ *
              bipartitionMatrix (d := fun _ ↦ 1) A I (repartExtendB b₀ z₂ b') a₂ := by rfl

private lemma star_leviCivita (y z : Fin 2) : star (leviCivita y z) = leviCivita y z := by
  fin_cases y <;> fin_cases z <;> simp

@[simp]
theorem repartLoopSelf_conjTranspose {n : ℕ} (A : Finset (Fin n)) (a₀ : A)
    (b₀ : {i : Fin n // i ∉ A}) (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    (repartLoopSelf A a₀ b₀ I)ᴴ = repartLoopSelf A a₀ b₀ I := by
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, repartLoopSelf_apply, star_mul', star_sum, star_star]
  by_cases ha : a₂ a₀ = a₁ a₀
  · simp only [ha, eq_comm, ↓reduceIte, star_one, one_mul]
    exact Finset.sum_congr rfl fun b' _ ↦ mul_comm _ _
  · simp [ha, Ne.symm ha]

@[simp]
theorem repartLoopRight_conjTranspose {n : ℕ} (A : Finset (Fin n)) (a₀ : A)
    (b₀ : {i : Fin n // i ∉ A}) (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    (repartLoopRight A a₀ b₀ I)ᴴ = repartLoopLeft A a₀ b₀ I := by
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, repartLoopRight_apply, repartLoopLeft_apply,
    star_sum, star_mul', star_star, star_leviCivita]
  exact Finset.sum_congr rfl fun b' _ ↦ mul_comm _ _

@[simp]
theorem repartLoopLeft_conjTranspose {n : ℕ} (A : Finset (Fin n)) (a₀ : A)
    (b₀ : {i : Fin n // i ∉ A}) (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    (repartLoopLeft A a₀ b₀ I)ᴴ = repartLoopRight A a₀ b₀ I := by
  rw [← repartLoopRight_conjTranspose, Matrix.conjTranspose_conjTranspose]

private def repartExtendBEquiv {n : ℕ} (A : Finset (Fin n)) (b₀ : {i : Fin n // i ∉ A}) :
    (Fin 2 × ({i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2)) ≃ ({i : Fin n // i ∉ A} → Fin 2) where
  toFun p := repartExtendB b₀ p.1 p.2
  invFun b := (b b₀, fun i ↦ b ⟨i.1, i.2.1⟩)
  left_inv p := by
    refine Prod.ext (by simp) (funext fun i ↦ ?_)
    have hne : (⟨i.1, i.2.1⟩ : {k : Fin n // k ∉ A}) ≠ b₀ :=
      fun h ↦ i.2.2 (congrArg Subtype.val h)
    exact repartExtendB_ne b₀ p.1 p.2 hne
  right_inv b := by
    funext i
    by_cases h : i = b₀
    · subst h; simp
    · exact repartExtendB_ne b₀ (b b₀) (fun i ↦ b ⟨i.1, i.2.1⟩) h

private lemma bipartitionMatrix_swap_repartExtendB {n : ℕ}
    (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (y : Fin 2)
    (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) (a : A → Fin 2) :
    bipartitionMatrix (d := fun _ ↦ 1) A
        (permuteTensor (Equiv.swap a₀.1 b₀.1) I) (repartExtendB b₀ y b') a =
      bipartitionMatrix (d := fun _ ↦ 1) A I
        (repartExtendB b₀ (a a₀) b') (Function.update a a₀ y) := by
  rw [bipartitionMatrix_apply, permuteTensor_apply, bipartitionMatrix_apply]
  refine congrArg I.ofLp (funext fun k ↦ ?_)
  by_cases hka : k = a₀.1
  · subst hka
    have hsw : Equiv.swap a₀.1 b₀.1 a₀.1 = b₀.1 := Equiv.swap_apply_left a₀.1 b₀.1
    simp only [Function.comp_apply, hsw, bipartitionEquiv_symm_notMem _ _ _ b₀.2,
      bipartitionEquiv_symm_mem _ _ _ a₀.2, repartExtendB_self, Subtype.coe_eta,
      Function.update_self]
  · by_cases hkb : k = b₀.1
    · subst hkb
      have hsw : Equiv.swap a₀.1 b₀.1 b₀.1 = a₀.1 := Equiv.swap_apply_right a₀.1 b₀.1
      simp only [Function.comp_apply, hsw, bipartitionEquiv_symm_mem _ _ _ a₀.2,
        bipartitionEquiv_symm_notMem _ _ _ b₀.2, Subtype.coe_eta, repartExtendB_self]
    · have hsw : Equiv.swap a₀.1 b₀.1 k = k := Equiv.swap_apply_of_ne_of_ne hka hkb
      simp only [Function.comp_apply, hsw]
      by_cases hkA : k ∈ A
      · have hsub : (⟨k, hkA⟩ : A) ≠ a₀ := fun h ↦ hka (congrArg Subtype.val h)
        simp only [bipartitionEquiv_symm_mem _ _ _ hkA, Function.update_of_ne hsub]
      · have hsub : (⟨k, hkA⟩ : {i : Fin n // i ∉ A}) ≠ b₀ :=
          fun h ↦ hkb (congrArg Subtype.val h)
        simp only [bipartitionEquiv_symm_notMem _ _ _ hkA, repartExtendB_ne _ _ _ hsub]

private lemma binor_delta_identity (y u y₁ z₁ : Fin 2) :
    (if y₁ = y ∧ z₁ = u then (1 : ℂ) else 0) =
      (if y = z₁ ∧ u = y₁ then 1 else 0) - leviCivita y u * leviCivita z₁ y₁ := by
  fin_cases y <;> fin_cases u <;> fin_cases y₁ <;> fin_cases z₁ <;> simp

private lemma binor_cross_sum_identity (u₁ u₂ y₁ z₁ y₂ z₂ : Fin 2) :
    (∑ y : Fin 2,
        (if y₁ = y ∧ z₁ = u₁ then (1 : ℂ) else 0) *
          (if y₂ = y ∧ z₂ = u₂ then 1 else 0)) =
      (if z₁ = z₂ ∧ u₁ = y₁ ∧ u₂ = y₂ then 1 else 0) +
        (if u₁ = u₂ then 1 else 0) * leviCivita y₁ z₁ * leviCivita y₂ z₂ -
        (if u₁ = y₁ then 1 else 0) * leviCivita u₂ z₁ * leviCivita y₂ z₂ -
        (if u₂ = y₂ then 1 else 0) * leviCivita y₁ z₁ * leviCivita u₁ z₂ := by
  have hexp (y : Fin 2) :
      (if y₁ = y ∧ z₁ = u₁ then (1 : ℂ) else 0) *
          (if y₂ = y ∧ z₂ = u₂ then (1 : ℂ) else 0) =
        (if y = z₁ ∧ u₁ = y₁ then (1 : ℂ) else 0) *
            (if y = z₂ ∧ u₂ = y₂ then (1 : ℂ) else 0) +
          (leviCivita y u₁ * leviCivita z₁ y₁) * (leviCivita y u₂ * leviCivita z₂ y₂) -
          (if y = z₁ ∧ u₁ = y₁ then (1 : ℂ) else 0) * (leviCivita y u₂ * leviCivita z₂ y₂) -
          (leviCivita y u₁ * leviCivita z₁ y₁) * (if y = z₂ ∧ u₂ = y₂ then (1 : ℂ) else 0) := by
    rw [binor_delta_identity y u₁ y₁ z₁, binor_delta_identity y u₂ y₂ z₂]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ y : Fin 2,
        (if y = z₁ ∧ u₁ = y₁ then (1 : ℂ) else 0) *
          (if y = z₂ ∧ u₂ = y₂ then 1 else 0)) =
      if z₁ = z₂ ∧ u₁ = y₁ ∧ u₂ = y₂ then 1 else 0 := by
    fin_cases u₁ <;> fin_cases u₂ <;> fin_cases y₁ <;> fin_cases z₁ <;> fin_cases y₂ <;>
      fin_cases z₂ <;> simp
  have hs2 : (∑ y : Fin 2,
        (leviCivita y u₁ * leviCivita z₁ y₁) * (leviCivita y u₂ * leviCivita z₂ y₂)) =
      (if u₁ = u₂ then 1 else 0) * leviCivita y₁ z₁ * leviCivita y₂ z₂ := by
    have hdot : (∑ y : Fin 2, leviCivita y u₁ * leviCivita y u₂) =
        if u₁ = u₂ then (1 : ℂ) else 0 := by
      fin_cases u₁ <;> fin_cases u₂ <;> simp [Fin.sum_univ_two]
    have hanti1 : leviCivita z₁ y₁ = -leviCivita y₁ z₁ := by
      fin_cases z₁ <;> fin_cases y₁ <;> simp
    have hanti2 : leviCivita z₂ y₂ = -leviCivita y₂ z₂ := by
      fin_cases z₂ <;> fin_cases y₂ <;> simp
    calc (∑ y : Fin 2,
          (leviCivita y u₁ * leviCivita z₁ y₁) * (leviCivita y u₂ * leviCivita z₂ y₂))
        = (∑ y : Fin 2, leviCivita y u₁ * leviCivita y u₂) *
            (leviCivita z₁ y₁ * leviCivita z₂ y₂) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (if u₁ = u₂ then 1 else 0) * leviCivita y₁ z₁ * leviCivita y₂ z₂ := by
          rw [hdot, hanti1, hanti2]; ring
  have hs3 : (∑ y : Fin 2,
        (if y = z₁ ∧ u₁ = y₁ then (1 : ℂ) else 0) *
          (leviCivita y u₂ * leviCivita z₂ y₂)) =
      (if u₁ = y₁ then 1 else 0) * leviCivita u₂ z₁ * leviCivita y₂ z₂ := by
    have hanti1 : leviCivita z₁ u₂ = -leviCivita u₂ z₁ := by
      fin_cases z₁ <;> fin_cases u₂ <;> simp
    have hanti2 : leviCivita z₂ y₂ = -leviCivita y₂ z₂ := by
      fin_cases z₂ <;> fin_cases y₂ <;> simp
    fin_cases u₁ <;> fin_cases y₁ <;> simp [hanti1, hanti2]
  have hs4 : (∑ y : Fin 2,
        (leviCivita y u₁ * leviCivita z₁ y₁) *
          (if y = z₂ ∧ u₂ = y₂ then 1 else 0)) =
      (if u₂ = y₂ then 1 else 0) * leviCivita y₁ z₁ * leviCivita u₁ z₂ := by
    have hanti1 : leviCivita z₁ y₁ = -leviCivita y₁ z₁ := by
      fin_cases z₁ <;> fin_cases y₁ <;> simp
    have hanti2 : leviCivita z₂ u₁ = -leviCivita u₁ z₂ := by
      fin_cases z₂ <;> fin_cases u₁ <;> simp
    fin_cases u₂ <;> fin_cases y₂ <;> simp [hanti1, hanti2] <;> ring
  rw [hs1, hs2, hs3, hs4]

/-- Cross-bridge Gramian formula: swapping a domain index `a₀ ∈ A` with an image index `b₀ ∉ A`
shifts `(I_A)† I_A` by `repartLoopSelf - repartLoopRight - repartLoopLeft`. -/
theorem bipartitionMatrix_swap_gram_eq {n : ℕ}
    (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) :
    (bipartitionMatrix (d := fun _ ↦ 1) A (permuteTensor (Equiv.swap a₀.1 b₀.1) I))ᴴ *
        bipartitionMatrix (d := fun _ ↦ 1) A (permuteTensor (Equiv.swap a₀.1 b₀.1) I) =
      (bipartitionMatrix (d := fun _ ↦ 1) A I)ᴴ * bipartitionMatrix (d := fun _ ↦ 1) A I +
        repartLoopSelf A a₀ b₀ I - repartLoopRight A a₀ b₀ I - repartLoopLeft A a₀ b₀ I := by
  ext a₁ a₂
  let J := bipartitionMatrix (d := fun _ ↦ 1) A I
  have hLHS : ((bipartitionMatrix (d := fun _ ↦ 1) A
        (permuteTensor (Equiv.swap a₀.1 b₀.1) I))ᴴ *
      bipartitionMatrix (d := fun _ ↦ 1) A (permuteTensor (Equiv.swap a₀.1 b₀.1) I)) a₁ a₂ =
      ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2, ∑ y : Fin 2,
        star (J (repartExtendB b₀ (a₁ a₀) b') (Function.update a₁ a₀ y)) *
          J (repartExtendB b₀ (a₂ a₀) b') (Function.update a₂ a₀ y) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (repartExtendBEquiv A b₀), Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    exact congrArg₂ (· * ·)
      (congrArg star (bipartitionMatrix_swap_repartExtendB A a₀ b₀ I y b' a₁))
      (bipartitionMatrix_swap_repartExtendB A a₀ b₀ I y b' a₂)
  have hG : ((Jᴴ * J) a₁ a₂) =
      ∑ b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2, ∑ z : Fin 2,
        star (J (repartExtendB b₀ z b') a₁) * J (repartExtendB b₀ z b') a₂ := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (repartExtendBEquiv A b₀), Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  have hterm (b' : {i : Fin n // i ∉ A ∧ i ≠ b₀.1} → Fin 2) :
      (∑ y : Fin 2,
          star (J (repartExtendB b₀ (a₁ a₀) b') (Function.update a₁ a₀ y)) *
            J (repartExtendB b₀ (a₂ a₀) b') (Function.update a₂ a₀ y)) =
        (∑ z : Fin 2, star (J (repartExtendB b₀ z b') a₁) * J (repartExtendB b₀ z b') a₂) +
          (if a₁ a₀ = a₂ a₀ then 1 else 0) *
            (star (repartLoopContract A a₀ b₀ I a₁ b') * repartLoopContract A a₀ b₀ I a₂ b') -
          (∑ z₁ : Fin 2,
              leviCivita (a₂ a₀) z₁ * star (J (repartExtendB b₀ z₁ b') a₁)) *
            repartLoopContract A a₀ b₀ I a₂ b' -
          star (repartLoopContract A a₀ b₀ I a₁ b') *
            ∑ z₂ : Fin 2, leviCivita (a₁ a₀) z₂ * J (repartExtendB b₀ z₂ b') a₂ := by
    let P₁ : Fin 2 → Fin 2 → ℂ := fun y₁ z₁ ↦
      star (J (repartExtendB b₀ z₁ b') (Function.update a₁ a₀ y₁))
    let P₂ : Fin 2 → Fin 2 → ℂ := fun y₂ z₂ ↦
      J (repartExtendB b₀ z₂ b') (Function.update a₂ a₀ y₂)
    let F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun y₁ z₁ y₂ z₂ ↦ P₁ y₁ z₁ * P₂ y₂ z₂
    have hupd₁ : Function.update a₁ a₀ (a₁ a₀) = a₁ := by
      funext i; by_cases hi : i = a₀ <;> simp [hi]
    have hupd₂ : Function.update a₂ a₀ (a₂ a₀) = a₂ := by
      funext i; by_cases hi : i = a₀ <;> simp [hi]
    have hsplit (f g : Fin 2 → Fin 2 → ℂ) :
        (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2, f y₁ z₁ * g y₂ z₂) =
          (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, f y₁ z₁) * (∑ y₂ : Fin 2, ∑ z₂ : Fin 2, g y₂ z₂) := by
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [Finset.mul_sum]
    have hF_eval : (∑ y : Fin 2, F y (a₁ a₀) y (a₂ a₀)) =
        ∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
          (∑ y : Fin 2,
            (if y₁ = y ∧ z₁ = a₁ a₀ then (1 : ℂ) else 0) *
              (if y₂ = y ∧ z₂ = a₂ a₀ then 1 else 0)) * F y₁ z₁ y₂ z₂ := by
      have hrhs_gen (y u₁ u₂ : Fin 2) :
          F y u₁ y u₂ =
            ∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
              (if y₁ = y ∧ z₁ = u₁ then (1 : ℂ) else 0) *
                (if y₂ = y ∧ z₂ = u₂ then 1 else 0) * F y₁ z₁ y₂ z₂ := by
        fin_cases y <;> fin_cases u₁ <;> fin_cases u₂ <;> simp [Fin.sum_univ_two]
      calc (∑ y : Fin 2, F y (a₁ a₀) y (a₂ a₀))
          = ∑ y : Fin 2, ∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
              (if y₁ = y ∧ z₁ = a₁ a₀ then (1 : ℂ) else 0) *
                (if y₂ = y ∧ z₂ = a₂ a₀ then 1 else 0) * F y₁ z₁ y₂ z₂ :=
            Finset.sum_congr rfl fun y _ ↦ hrhs_gen y (a₁ a₀) (a₂ a₀)
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
            rw [← Finset.sum_mul]
    simp_rw [binor_cross_sum_identity (a₁ a₀) (a₂ a₀), sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hF_eval
    have ht1_gen (u₁ u₂ : Fin 2) :
        (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
          (if z₁ = z₂ ∧ u₁ = y₁ ∧ u₂ = y₂ then (1 : ℂ) else 0) * F y₁ z₁ y₂ z₂) =
        ∑ z : Fin 2, F u₁ z u₂ z := by
      fin_cases u₁ <;> fin_cases u₂ <;> simp [Fin.sum_univ_two, eq_comm]
    have ht1 : (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
          (if z₁ = z₂ ∧ a₁ a₀ = y₁ ∧ a₂ a₀ = y₂ then (1 : ℂ) else 0) * F y₁ z₁ y₂ z₂) =
        ∑ z : Fin 2, star (J (repartExtendB b₀ z b') a₁) * J (repartExtendB b₀ z b') a₂ := by
      simpa only [F, P₁, P₂, hupd₁, hupd₂] using ht1_gen (a₁ a₀) (a₂ a₀)
    have ht2 : (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
          (if a₁ a₀ = a₂ a₀ then (1 : ℂ) else 0) *
            leviCivita y₁ z₁ * leviCivita y₂ z₂ * F y₁ z₁ y₂ z₂) =
        (if a₁ a₀ = a₂ a₀ then 1 else 0) *
          (star (repartLoopContract A a₀ b₀ I a₁ b') * repartLoopContract A a₀ b₀ I a₂ b') := by
      have hrewrite :
          (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
            (if a₁ a₀ = a₂ a₀ then (1 : ℂ) else 0) *
              leviCivita y₁ z₁ * leviCivita y₂ z₂ * F y₁ z₁ y₂ z₂) =
          (if a₁ a₀ = a₂ a₀ then (1 : ℂ) else 0) *
            ∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
              (leviCivita y₁ z₁ * P₁ y₁ z₁) * (leviCivita y₂ z₂ * P₂ y₂ z₂) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
          Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ by
            dsimp only [F]; ring
      rw [hrewrite, hsplit]
      simp only [repartLoopContract_apply, J, P₁, P₂, star_sum, star_mul', star_leviCivita]
    have ht3 : (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
          (if a₁ a₀ = y₁ then (1 : ℂ) else 0) *
            leviCivita (a₂ a₀) z₁ * leviCivita y₂ z₂ * F y₁ z₁ y₂ z₂) =
        (∑ z₁ : Fin 2,
            leviCivita (a₂ a₀) z₁ * star (J (repartExtendB b₀ z₁ b') a₁)) *
          repartLoopContract A a₀ b₀ I a₂ b' := by
      have hrewrite :
          (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
            (if a₁ a₀ = y₁ then (1 : ℂ) else 0) *
              leviCivita (a₂ a₀) z₁ * leviCivita y₂ z₂ * F y₁ z₁ y₂ z₂) =
          ∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
            ((if a₁ a₀ = y₁ then (1 : ℂ) else 0) * leviCivita (a₂ a₀) z₁ * P₁ y₁ z₁) *
              (leviCivita y₂ z₂ * P₂ y₂ z₂) :=
        Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
          Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ by
            dsimp only [F]; ring
      rw [hrewrite, hsplit]
      have hleft : (∑ y₁ : Fin 2, ∑ z₁ : Fin 2,
            (if a₁ a₀ = y₁ then (1 : ℂ) else 0) * leviCivita (a₂ a₀) z₁ * P₁ y₁ z₁) =
          ∑ z₁ : Fin 2, leviCivita (a₂ a₀) z₁ * star (J (repartExtendB b₀ z₁ b') a₁) := by
        rw [Finset.sum_eq_single (a₁ a₀)]
        · simp [P₁]
        · intro y₁ _ hy₁; simp [hy₁.symm]
        · simp
      rw [hleft]
      simp only [repartLoopContract_apply, J, P₂]
    have ht4 : (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
          (if a₂ a₀ = y₂ then (1 : ℂ) else 0) *
            leviCivita y₁ z₁ * leviCivita (a₁ a₀) z₂ * F y₁ z₁ y₂ z₂) =
        star (repartLoopContract A a₀ b₀ I a₁ b') *
          ∑ z₂ : Fin 2, leviCivita (a₁ a₀) z₂ * J (repartExtendB b₀ z₂ b') a₂ := by
      have hrewrite :
          (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
            (if a₂ a₀ = y₂ then (1 : ℂ) else 0) *
              leviCivita y₁ z₁ * leviCivita (a₁ a₀) z₂ * F y₁ z₁ y₂ z₂) =
          ∑ y₁ : Fin 2, ∑ z₁ : Fin 2, ∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
            (leviCivita y₁ z₁ * P₁ y₁ z₁) *
              ((if a₂ a₀ = y₂ then (1 : ℂ) else 0) * leviCivita (a₁ a₀) z₂ * P₂ y₂ z₂) :=
        Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
          Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ by
            dsimp only [F]; ring
      rw [hrewrite, hsplit]
      have hright : (∑ y₂ : Fin 2, ∑ z₂ : Fin 2,
            (if a₂ a₀ = y₂ then (1 : ℂ) else 0) * leviCivita (a₁ a₀) z₂ * P₂ y₂ z₂) =
          ∑ z₂ : Fin 2, leviCivita (a₁ a₀) z₂ * J (repartExtendB b₀ z₂ b') a₂ := by
        rw [Finset.sum_eq_single (a₂ a₀)]
        · simp [P₂]
        · intro y₂ _ hy₂; simp [hy₂.symm]
        · simp
      rw [hright]
      simp only [repartLoopContract_apply, J, P₁, star_sum, star_mul', star_leviCivita]
    exact hF_eval.trans (by rw [ht1, ht2, ht3, ht4])
  rw [hLHS]
  simp only [Matrix.sub_apply, Matrix.add_apply, repartLoopSelf_apply, repartLoopRight_apply,
    repartLoopLeft_apply]
  rw [hG, Finset.sum_congr rfl fun b' _ ↦ hterm b']
  simp only [J, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Cross-bridge swap criterion: if `(I_A)† I_A = l • 1`, then the swapped tensor
`permuteTensor (Equiv.swap a₀.1 b₀.1) I` is a partial isometry on `A` if and only if
`repartLoopSelf - repartLoopRight - repartLoopLeft = 0`. -/
theorem isPartialIsometry_swap_iff_repartLoop {n : ℕ}
    (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) A I = (l : ℂ) • LinearMap.id) :
    (∃ l' : ℝ,
        (bipartitionOp (d := fun _ ↦ 1) A
            (permuteTensor (Equiv.swap a₀.1 b₀.1) I)).adjoint ∘ₗ
          bipartitionOp (d := fun _ ↦ 1) A
            (permuteTensor (Equiv.swap a₀.1 b₀.1) I) = (l' : ℂ) • LinearMap.id) ↔
      repartLoopSelf A a₀ b₀ I - repartLoopRight A a₀ b₀ I -
        repartLoopLeft A a₀ b₀ I = 0 := by
  let I' := permuteTensor (Equiv.swap a₀.1 b₀.1) I
  have hgram := bipartitionMatrix_swap_gram_eq A a₀ b₀ I
  have hG : (bipartitionMatrix (d := fun _ ↦ 1) A I)ᴴ * bipartitionMatrix (d := fun _ ↦ 1) A I =
      (l : ℂ) • 1 := (bipartitionOp_adjoint_comp_eq_smul_iff A I (l : ℂ)).mp hl
  constructor
  · rintro ⟨l', hl'⟩
    have hl_eq : l' = l := scale_eq_of_permuteTensor (Equiv.swap a₀.1 b₀.1) A I hl hl'
    rw [hl_eq] at hl'
    have hG' : (bipartitionMatrix (d := fun _ ↦ 1) A I')ᴴ *
          bipartitionMatrix (d := fun _ ↦ 1) A I' = (l : ℂ) • 1 :=
      (bipartitionOp_adjoint_comp_eq_smul_iff A I' (l : ℂ)).mp hl'
    have hdiff : (bipartitionMatrix (d := fun _ ↦ 1) A I')ᴴ *
          bipartitionMatrix (d := fun _ ↦ 1) A I' =
        (bipartitionMatrix (d := fun _ ↦ 1) A I)ᴴ *
          bipartitionMatrix (d := fun _ ↦ 1) A I +
        (repartLoopSelf A a₀ b₀ I - repartLoopRight A a₀ b₀ I - repartLoopLeft A a₀ b₀ I) := by
      simpa only [sub_add_eq_add_sub, add_sub_assoc] using hgram
    rw [hG', hG] at hdiff
    exact (add_eq_left.mp hdiff.symm)
  · intro h0
    refine ⟨l, (bipartitionOp_adjoint_comp_eq_smul_iff A I' (l : ℂ)).mpr ?_⟩
    have hdiff : (bipartitionMatrix (d := fun _ ↦ 1) A I')ᴴ *
          bipartitionMatrix (d := fun _ ↦ 1) A I' =
        (bipartitionMatrix (d := fun _ ↦ 1) A I)ᴴ *
          bipartitionMatrix (d := fun _ ↦ 1) A I +
        (repartLoopSelf A a₀ b₀ I - repartLoopRight A a₀ b₀ I - repartLoopLeft A a₀ b₀ I) := by
      simpa only [sub_add_eq_add_sub, add_sub_assoc] using hgram
    rw [h0, add_zero] at hdiff
    exact hdiff.trans hG

/-- Intertwiner formulation of the cross-bridge swap criterion: pulling domain indices by unitary
site forms `U` (such as `leviCivita`) preserves the binor-contraction condition. -/
theorem intertwinerOfTensor_isPartialIsometry_swap_iff_repartLoop {n : ℕ}
    (A : Finset (Fin n)) (a₀ : A) (b₀ : {i : Fin n // i ∉ A})
    {U : ∀ _ : A, Matrix (Fin 2) (Fin 2) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) {l : ℝ}
    (hl : (intertwinerOfTensor (d := fun _ ↦ 1) A U I).adjoint ∘ₗ
        intertwinerOfTensor (d := fun _ ↦ 1) A U I = (l : ℂ) • LinearMap.id) :
    (∃ l' : ℝ,
        (intertwinerOfTensor (d := fun _ ↦ 1) A U
            (permuteTensor (Equiv.swap a₀.1 b₀.1) I)).adjoint ∘ₗ
          intertwinerOfTensor (d := fun _ ↦ 1) A U
            (permuteTensor (Equiv.swap a₀.1 b₀.1) I) = (l' : ℂ) • LinearMap.id) ↔
      repartLoopSelf A a₀ b₀ I - repartLoopRight A a₀ b₀ I -
        repartLoopLeft A a₀ b₀ I = 0 := by
  have hl' := (intertwinerOfTensor_adjoint_comp_eq_iff A hU_unit hU_unit' I (l : ℂ)).mp hl
  refine Iff.trans (exists_congr fun l' ↦
    intertwinerOfTensor_adjoint_comp_eq_iff A hU_unit hU_unit'
      (permuteTensor (Equiv.swap a₀.1 b₀.1) I) (l' : ℂ)) ?_
  exact isPartialIsometry_swap_iff_repartLoop A a₀ b₀ I hl'

end NonTrivialRepartition

/-! ### 5. Bridge repartition matrices, balanced mirroring, and Algorithm 4.6 -/

section BridgeRepartitionAndAlgIPT

theorem bridgeCoeff_smul {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (c : ℂ) (I : EuclideanSpace ℂ (Fin n → Fin 2)) (p : BridgeIndex m₁ m₂) :
    bridgeCoeff A eA eB (c • I) p = c * bridgeCoeff A eA eB I p := by
  simp [bridgeCoeff_apply, inner_smul_right, mul_div_assoc]

theorem bridgeCoeff_sum {n m₁ m₂ : ℕ} {ι : Type*} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (s : Finset ι) (f : ι → EuclideanSpace ℂ (Fin n → Fin 2)) (p : BridgeIndex m₁ m₂) :
    bridgeCoeff A eA eB (∑ i ∈ s, f i) p = ∑ i ∈ s, bridgeCoeff A eA eB (f i) p := by
  simp [bridgeCoeff_apply, inner_sum, Finset.sum_div]

theorem stdBridgeCoeff_smul {m₁ m₂ : ℕ} (c : ℂ)
    (I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)) (p : BridgeIndex m₁ m₂) :
    stdBridgeCoeff (c • I) p = c * stdBridgeCoeff I p := by
  rw [stdBridgeCoeff_def, stdBridgeCoeff_def, bridgeCoeff_smul]

theorem stdBridgeCoeff_sum {m₁ m₂ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)) (p : BridgeIndex m₁ m₂) :
    stdBridgeCoeff (∑ i ∈ s, f i) p = ∑ i ∈ s, stdBridgeCoeff (f i) p := by
  simp_rw [stdBridgeCoeff_def]
  exact bridgeCoeff_sum _ _ _ s f p

@[simp]
theorem stdBridgeCoeff_bridgeKet {m₁ m₂ : ℕ} (q p : BridgeIndex m₁ m₂) :
    stdBridgeCoeff (bridgeKet q) p = if p = q then 1 else 0 := by
  rw [stdBridgeCoeff_def, bridgeCoeff_apply, bridgeKet_def, inner_bridgeKetOfEquiv]
  by_cases hpq : p = q
  · subst hpq; simp [div_self (thetaConcat_ne_zero p)]
  · simp [Ne.symm hpq, hpq]

/-- Matrix representation `repartMatrix m₁ m₂ σ` of leg permutation `σ` in the standard
bridge-state basis. -/
def repartMatrix (m₁ m₂ : ℕ) (σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) :
    Matrix (BridgeIndex m₁ m₂) (BridgeIndex m₁ m₂) ℂ :=
  Matrix.of fun p q ↦ stdBridgeCoeff (permuteTensor σ (bridgeKet q)) p

/-- Definitional expansion of `repartMatrix`. -/
theorem repartMatrix_def (m₁ m₂ : ℕ) (σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) :
    repartMatrix m₁ m₂ σ =
      Matrix.of fun p q ↦ stdBridgeCoeff (permuteTensor σ (bridgeKet q)) p := by rfl

@[simp, grind =]
theorem repartMatrix_apply (m₁ m₂ : ℕ) (σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1))))
    (p q : BridgeIndex m₁ m₂) :
    repartMatrix m₁ m₂ σ p q = stdBridgeCoeff (permuteTensor σ (bridgeKet q)) p := by rfl

/-- Bridge expansion of `permuteTensor σ (bridgeKet q)` via columns of `repartMatrix`. -/
theorem permuteTensor_bridgeKet_eq {m₁ m₂ : ℕ}
    (σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) (q : BridgeIndex m₁ m₂) :
    permuteTensor σ (bridgeKet q) =
      ∑ p : BridgeIndex m₁ m₂, repartMatrix m₁ m₂ σ p q • bridgeKet p := by
  have hinv := isInvariantTensor_permuteTensor stdSpinHalf σ (isInvariantTensor_bridgeKet q)
  exact sum_stdBridgeCoeff_smul_bridgeKet hinv

/-- Linear transformation law for standard bridge coefficients under leg permutations `σ`. -/
theorem stdBridgeCoeff_permuteTensor_eq {m₁ m₂ : ℕ}
    (σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1))))
    {I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) :
    stdBridgeCoeff (permuteTensor σ I) = repartMatrix m₁ m₂ σ *ᵥ stdBridgeCoeff I := by
  ext p
  have hdecomp : I = ∑ q : BridgeIndex m₁ m₂, stdBridgeCoeff I q • bridgeKet q :=
    sum_stdBridgeCoeff_smul_bridgeKet hI
  have hperm : permuteTensor σ I =
      ∑ q : BridgeIndex m₁ m₂, stdBridgeCoeff I q • permuteTensor σ (bridgeKet q) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  rw [hperm, stdBridgeCoeff_sum]
  simp only [stdBridgeCoeff_smul, Matrix.mulVec, dotProduct, repartMatrix_apply]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

@[simp]
theorem repartMatrix_one (m₁ m₂ : ℕ) :
    repartMatrix m₁ m₂ 1 = 1 := by
  ext p q
  rw [repartMatrix_apply,
    show (1 : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) = Equiv.refl _ from rfl,
    permuteTensor_refl, stdBridgeCoeff_bridgeKet, Matrix.one_apply]

theorem repartMatrix_trans (m₁ m₂ : ℕ)
    (σ₁ σ₂ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) :
    repartMatrix m₁ m₂ (σ₁.trans σ₂) = repartMatrix m₁ m₂ σ₂ * repartMatrix m₁ m₂ σ₁ := by
  ext p q
  rw [repartMatrix_apply, ← permuteTensor_trans σ₁ σ₂ (bridgeKet q)]
  have hinv := isInvariantTensor_permuteTensor stdSpinHalf σ₁ (isInvariantTensor_bridgeKet q)
  rw [stdBridgeCoeff_permuteTensor_eq σ₂ hinv, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rfl

theorem repartMatrix_mul (m₁ m₂ : ℕ)
    (σ₁ σ₂ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) :
    repartMatrix m₁ m₂ (σ₁ * σ₂) = repartMatrix m₁ m₂ σ₁ * repartMatrix m₁ m₂ σ₂ :=
  repartMatrix_trans m₁ m₂ σ₂ σ₁

theorem repartMatrix_sq_eq_one_of_sq_eq_one {m₁ m₂ : ℕ}
    {σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))} (hσ : σ * σ = 1) :
    repartMatrix m₁ m₂ σ * repartMatrix m₁ m₂ σ = 1 := by
  rw [← repartMatrix_mul, hσ, repartMatrix_one]

/-- Self-adjointness of `repartMatrix m₁ m₂ σ` with respect to the `thetaConcat`-weighted inner
product whenever `σ * σ = 1`. -/
theorem thetaConcat_mul_star_repartMatrix_of_sq_eq_one {m₁ m₂ : ℕ}
    {σ : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))} (hσ : σ * σ = 1)
    (p q : BridgeIndex m₁ m₂) :
    (thetaConcat p : ℂ) * star (repartMatrix m₁ m₂ σ p q) =
      (thetaConcat q : ℂ) * repartMatrix m₁ m₂ σ q p := by
  have hL : (thetaConcat p : ℂ) * repartMatrix m₁ m₂ σ p q =
      ⟪bridgeKet p, permuteTensor σ (bridgeKet q)⟫_ℂ := by
    rw [repartMatrix_apply, stdBridgeCoeff_def, bridgeCoeff_apply, ← bridgeKet_def,
      mul_div_cancel₀ _ (thetaConcat_ne_zero p)]
  have hR : (thetaConcat q : ℂ) * repartMatrix m₁ m₂ σ q p =
      ⟪bridgeKet q, permuteTensor σ (bridgeKet p)⟫_ℂ := by
    rw [repartMatrix_apply, stdBridgeCoeff_def, bridgeCoeff_apply, ← bridgeKet_def,
      mul_div_cancel₀ _ (thetaConcat_ne_zero q)]
  have hstar : star ((thetaConcat p : ℂ) * repartMatrix m₁ m₂ σ p q) =
      (thetaConcat p : ℂ) * star (repartMatrix m₁ m₂ σ p q) := by
    simp [star_mul']
  have hiso : ⟪permuteTensor σ (bridgeKet q), bridgeKet p⟫_ℂ =
      ⟪bridgeKet q, permuteTensor σ (bridgeKet p)⟫_ℂ := by
    calc ⟪permuteTensor σ (bridgeKet q), bridgeKet p⟫_ℂ
        = ⟪permuteTensor σ (permuteTensor σ (bridgeKet q)),
            permuteTensor σ (bridgeKet p)⟫_ℂ :=
          ((permuteTensor σ).inner_map_map _ _).symm
      _ = ⟪bridgeKet q, permuteTensor σ (bridgeKet p)⟫_ℂ := by
          rw [permuteTensor_trans, show σ.trans σ = 1 from hσ,
            show (1 : Equiv.Perm (Fin ((m₁ + 1) + (m₂ + 1)))) = Equiv.refl _ from rfl,
            permuteTensor_refl]
  calc (thetaConcat p : ℂ) * star (repartMatrix m₁ m₂ σ p q)
      = star ((thetaConcat p : ℂ) * repartMatrix m₁ m₂ σ p q) := hstar.symm
    _ = star ⟪bridgeKet p, permuteTensor σ (bridgeKet q)⟫_ℂ := by rw [hL]
    _ = ⟪permuteTensor σ (bridgeKet q), bridgeKet p⟫_ℂ := inner_conj_symm _ _
    _ = ⟪bridgeKet q, permuteTensor σ (bridgeKet p)⟫_ℂ := hiso
    _ = (thetaConcat q : ℂ) * repartMatrix m₁ m₂ σ q p := hR.symm

private lemma matrix_conjTranspose_mul_eq_smul_iff_mul_conjTranspose {α : Type*}
    [Fintype α] [DecidableEq α] (N : Matrix α α ℂ) (c : ℂ) :
    Nᴴ * N = c • 1 ↔ N * Nᴴ = c • 1 := by
  have hfwd : ∀ (M : Matrix α α ℂ), Mᴴ * M = c • 1 → M * Mᴴ = c • 1 := by
    intro M hM
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul] at hM ⊢
      have htr : (Mᴴ * M).trace = 0 := by rw [hM, Matrix.trace_zero]
      have hre : RCLike.re (Mᴴ * M).trace = 0 := by rw [htr, map_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_sum] at hre
      have hsq : ∑ i : α, ∑ j : α, ‖M j i‖ ^ 2 = 0 := by
        refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
        rw [RCLike.star_def, RCLike.conj_mul]
        norm_cast
      have hM0 : M = 0 := by
        ext j i
        have hi0 : ∑ k : α, ‖M k i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            |>.mp hsq i (Finset.mem_univ i)
        have hij0 : ‖M j i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _) |>.mp hi0 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij0)
      rw [hM0, Matrix.zero_mul]
    · have h1 : (c⁻¹ • Mᴴ) * M = 1 := by
        rw [Matrix.smul_mul, hM, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have h2 : M * (c⁻¹ • Mᴴ) = 1 := mul_eq_one_comm.mp h1
      have h3 := congrArg (c • ·) h2
      simpa only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul] using h3
  refine ⟨hfwd N, fun h ↦ ?_⟩
  have h' : Nᴴᴴ * Nᴴ = c • 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using h
  simpa only [Matrix.conjTranspose_conjTranspose] using hfwd Nᴴ h'

/-- Balanced mirroring equivalence: for any balanced bipartition
`A.card = (Finset.univ \ A).card` of a uniform-spin tensor, `(I_A)† I_A = l • 1` is equivalent
to `(I_{Aᶜ})† I_{Aᶜ} = l • 1`. -/
theorem bipartitionOp_compl_adjoint_comp_iff_of_card_eq {n d : ℕ}
    (A : Finset (Fin n)) (hcard : A.card = (Finset.univ \ A).card)
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) (l : ℂ) :
    (bipartitionOp (d := fun _ ↦ d) A I).adjoint ∘ₗ bipartitionOp (d := fun _ ↦ d) A I =
        l • LinearMap.id ↔
      (bipartitionOp (d := fun _ ↦ d) Aᶜ I).adjoint ∘ₗ bipartitionOp (d := fun _ ↦ d) Aᶜ I =
        l • LinearMap.id := by
  rw [bipartitionOp_adjoint_comp_eq_smul_iff (d := fun _ ↦ d),
    bipartitionOp_adjoint_comp_eq_smul_iff (d := fun _ ↦ d)]
  have hcard' : Fintype.card (A : Type) = Fintype.card {i : Fin n // i ∉ A} := by
    rw [Fintype.card_coe, hcard, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
  let eIdx : A ≃ {i : Fin n // i ∉ A} := Fintype.equivOfCardEq hcard'
  let eA : (A → Fin (d + 1)) ≃ ({i : Fin n // i ∉ A} → Fin (d + 1)) :=
    Equiv.arrowCongr eIdx (Equiv.refl (Fin (d + 1)))
  let eAcL : {i : Fin n // i ∈ Aᶜ} ≃ {i : Fin n // i ∉ A} :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  let eAcR : {i : Fin n // i ∉ Aᶜ} ≃ A :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  let rL : ({i : Fin n // i ∈ Aᶜ} → Fin (d + 1)) ≃ ({i : Fin n // i ∉ A} → Fin (d + 1)) :=
    Equiv.arrowCongr eAcL (Equiv.refl (Fin (d + 1)))
  let rR : ({i : Fin n // i ∉ Aᶜ} → Fin (d + 1)) ≃ (A → Fin (d + 1)) :=
    Equiv.arrowCongr eAcR (Equiv.refl (Fin (d + 1)))
  let M := bipartitionMatrix (d := fun _ ↦ d) A I
  let N : Matrix (A → Fin (d + 1)) (A → Fin (d + 1)) ℂ := M.submatrix eA id
  have hN_gram : Nᴴ * N = Mᴴ * M := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, N]
    exact Equiv.sum_comp eA fun b ↦ star (M b a₁) * M b a₂
  have hM_compl : bipartitionMatrix (d := fun _ ↦ d) Aᶜ I = Mᵀ.submatrix rR rL := by
    ext a' b'
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, M, bipartitionMatrix_apply]
    refine congrArg I.ofLp (funext fun k ↦ ?_)
    by_cases hk : k ∈ A
    · have hkc : k ∉ Aᶜ := by simp [hk]
      simp only [bipartitionEquiv_symm_notMem _ _ _ hkc, bipartitionEquiv_symm_mem _ _ _ hk,
        rR, eAcR, Equiv.arrowCongr_apply, Equiv.coe_refl]
      rfl
    · have hkc : k ∈ Aᶜ := by simp [hk]
      simp only [bipartitionEquiv_symm_mem _ _ _ hkc, bipartitionEquiv_symm_notMem _ _ _ hk,
        rL, eAcL, Equiv.arrowCongr_apply, Equiv.coe_refl]
      rfl
  have hMc_gram : (bipartitionMatrix (d := fun _ ↦ d) Aᶜ I)ᴴ *
        bipartitionMatrix (d := fun _ ↦ d) Aᶜ I =
      ((M * Mᴴ)ᵀ).submatrix rL rL := by
    rw [hM_compl]
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply]
    rw [Equiv.sum_comp rR fun a ↦ star (M (rL b₁) a) * M (rL b₂) a]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hNN_MM : N * Nᴴ = (M * Mᴴ).submatrix eA eA := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, N]
  have hc_sub1 : ((M * Mᴴ)ᵀ).submatrix rL rL = l • 1 ↔ M * Mᴴ = l • 1 := by
    constructor
    · intro h
      ext b₁ b₂
      have he := congr_fun₂ h (rL.symm b₂) (rL.symm b₁)
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Equiv.apply_symm_apply, smul_eq_mul,
        rL.symm.injective.eq_iff] at he ⊢
      by_cases hb : b₁ = b₂
      · subst hb; exact he
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hb), mul_zero] at he
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
        exact he
    · intro h
      ext b₁ b₂
      have he := congr_fun₂ h (rL b₂) (rL b₁)
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, rL.injective.eq_iff] at he ⊢
      by_cases hb : b₁ = b₂
      · subst hb; exact he
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hb), mul_zero] at he
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
        exact he
  have hc_sub2 : (M * Mᴴ).submatrix eA eA = l • 1 ↔ M * Mᴴ = l • 1 := by
    constructor
    · intro h
      ext b₁ b₂
      have he := congr_fun₂ h (eA.symm b₁) (eA.symm b₂)
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Equiv.apply_symm_apply, eA.symm.injective.eq_iff] at he ⊢
      exact he
    · intro h
      ext a₁ a₂
      have he := congr_fun₂ h (eA a₁) (eA a₂)
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        eA.injective.eq_iff] at he ⊢
      exact he
  rw [← hN_gram, matrix_conjTranspose_mul_eq_smul_iff_mul_conjTranspose, hNN_MM, hc_sub2,
    hMc_gram, hc_sub1]

/-- Balanced mirroring equivalence on `Fin (2 * (m + 1))`: for `A.card = m + 1`,
`(I_A)† I_A = l • 1 ↔ (I_{Aᶜ})† I_{Aᶜ} = l • 1`. -/
theorem bipartitionOp_compl_adjoint_comp_iff {m d : ℕ}
    (A : Finset (Fin (2 * (m + 1)))) (hA : A.card = m + 1)
    (I : EuclideanSpace ℂ (Fin (2 * (m + 1)) → Fin (d + 1))) (l : ℂ) :
    (bipartitionOp (d := fun _ ↦ d) A I).adjoint ∘ₗ bipartitionOp (d := fun _ ↦ d) A I =
        l • LinearMap.id ↔
      (bipartitionOp (d := fun _ ↦ d) Aᶜ I).adjoint ∘ₗ bipartitionOp (d := fun _ ↦ d) Aᶜ I =
        l • LinearMap.id := by
  have hcard : A.card = (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  exact bipartitionOp_compl_adjoint_comp_iff_of_card_eq A hcard I l

/-- The `m + 2` leg permutations tested on `2 * (m + 1)` qubits in the iterative repartition
procedure: `0 ↦ 1`, and `k.succ ↦ Equiv.swap m (2 * m + 1 - k)`. -/
def algIPTPerm (m : ℕ) : Fin (m + 2) → Equiv.Perm (Fin ((m + 1) + (m + 1))) :=
  Fin.cases 1 fun k : Fin (m + 1) ↦
    Equiv.swap ⟨m, by omega⟩ ⟨2 * m + 1 - k.val, by omega⟩

/-- Definitional expansion of `algIPTPerm`. -/
theorem algIPTPerm_def (m : ℕ) :
    algIPTPerm m =
      Fin.cases 1 fun k : Fin (m + 1) ↦
        Equiv.swap ⟨m, by omega⟩ ⟨2 * m + 1 - k.val, by omega⟩ := by rfl

@[simp]
theorem algIPTPerm_zero (m : ℕ) :
    algIPTPerm m 0 = 1 := by rfl

@[simp, grind =]
theorem algIPTPerm_succ (m : ℕ) (k : Fin (m + 1)) :
    algIPTPerm m k.succ = Equiv.swap ⟨m, by omega⟩ ⟨2 * m + 1 - k.val, by omega⟩ := by rfl

theorem algIPTPerm_sq_eq_one (m : ℕ) (r : Fin (m + 2)) :
    algIPTPerm m r * algIPTPerm m r = 1 := by
  induction r using Fin.cases with
  | zero => simp
  | succ k => simp [algIPTPerm_succ, Equiv.swap_mul_self]

/-- Iterative repartition constraint predicate: a vector `c : BridgeIndex m m → ℂ` satisfies
the algorithm conditions if there exists a common scale `l : ℝ` such that for every
`r : Fin (m + 2)`, `repartMatrix m m (algIPTPerm m r) *ᵥ c` solves the balanced master
equations with scale `l`. -/
def SatisfiesAlgIPT (m : ℕ) (c : BridgeIndex m m → ℂ) : Prop :=
  ∃ l : ℝ, ∀ (r : Fin (m + 2)) (d : ℕ) (j j' : SpinPath m d),
    ∑ k : SpinPath m d,
      (repartMatrix m m (algIPTPerm m r) *ᵥ c) ⟨d, j, k⟩ *
        star ((repartMatrix m m (algIPTPerm m r) *ᵥ c) ⟨d, j', k⟩) *
        (thetaVal k : ℂ) =
      if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0

/-- Definitional expansion of `SatisfiesAlgIPT`. -/
theorem satisfiesAlgIPT_def (m : ℕ) (c : BridgeIndex m m → ℂ) :
    SatisfiesAlgIPT m c =
      (∃ l : ℝ, ∀ (r : Fin (m + 2)) (d : ℕ) (j j' : SpinPath m d),
        ∑ k : SpinPath m d,
          (repartMatrix m m (algIPTPerm m r) *ᵥ c) ⟨d, j, k⟩ *
            star ((repartMatrix m m (algIPTPerm m r) *ᵥ c) ⟨d, j', k⟩) *
            (thetaVal k : ℂ) =
          if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0) := by rfl

@[simp, grind =]
theorem satisfiesAlgIPT_iff (m : ℕ) (c : BridgeIndex m m → ℂ) :
    SatisfiesAlgIPT m c ↔
      ∃ l : ℝ, ∀ (r : Fin (m + 2)) (d : ℕ) (j j' : SpinPath m d),
        ∑ k : SpinPath m d,
          (repartMatrix m m (algIPTPerm m r) *ᵥ c) ⟨d, j, k⟩ *
            star ((repartMatrix m m (algIPTPerm m r) *ᵥ c) ⟨d, j', k⟩) *
            (thetaVal k : ℂ) =
          if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0 := Iff.rfl

/-- Necessity of the iterative repartition conditions: the standard bridge coefficients of any
`SU(2)`-invariant perfect `2 * (m + 1)`-qubit tensor satisfy `SatisfiesAlgIPT`. -/
theorem IsInvariantPerfectTensor.satisfiesAlgIPT {m : ℕ}
    {I : EuclideanSpace ℂ (Fin ((m + 1) + (m + 1)) → Fin 2)}
    (hI : IsInvariantPerfectTensor (fun _ ↦ stdSpinHalf) I) :
    SatisfiesAlgIPT m (stdBridgeCoeff I) := by
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff _ I).mp hI
  have hbal_card : 2 * (stdLeftSet m m).card ≤ (m + 1) + (m + 1) := by
    rw [card_stdLeftSet]; omega
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf (stdLeftSet m m) hbal_card
  refine ⟨l, fun r d j j' ↦ ?_⟩
  let σ := algIPTPerm m r
  have hperm_perf : IsPerfectTensor (permuteTensor σ I) :=
    (isPerfectTensor_permuteTensor_iff σ I).mpr hI_perf
  have hperm_inv : IsInvariantTensor (fun _ ↦ stdSpinHalf) (permuteTensor σ I) :=
    isInvariantTensor_permuteTensor stdSpinHalf σ hI_inv
  obtain ⟨lr, hlr⟩ := (isPerfectTensor_iff _).mp hperm_perf (stdLeftSet m m) hbal_card
  have hl_eq : lr = l := scale_eq_of_permuteTensor σ (stdLeftSet m m) I hl hlr
  rw [hl_eq] at hlr
  have hmaster := (stdBipartitionOp_adjoint_comp_eq_smul_iff_master hperm_inv l).mp hlr d j j'
  rwa [stdBridgeCoeff_permuteTensor_eq σ hI_inv] at hmaster

/-- Termination soundness of the iterative repartition procedure: if no nonzero coefficient
vector satisfies `SatisfiesAlgIPT m`, then every `SU(2)`-invariant perfect `2 * (m + 1)`-qubit
tensor vanishes identically. -/
theorem eq_zero_of_no_nonzero_satisfiesAlgIPT (m : ℕ)
    (hno : ∀ c : BridgeIndex m m → ℂ, SatisfiesAlgIPT m c → c = 0)
    {I : EuclideanSpace ℂ (Fin ((m + 1) + (m + 1)) → Fin 2)}
    (hI : IsInvariantPerfectTensor (fun _ ↦ stdSpinHalf) I) :
    I = 0 := by
  have hc : stdBridgeCoeff I = 0 := hno (stdBridgeCoeff I) hI.satisfiesAlgIPT
  have hinv := ((isInvariantPerfectTensor_iff _ I).mp hI).1
  rw [sum_stdBridgeCoeff_smul_bridgeKet hinv, hc]
  simp

end BridgeRepartitionAndAlgIPT

end Papers.arxiv_2210_02483
