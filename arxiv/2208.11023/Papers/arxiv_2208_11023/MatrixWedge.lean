module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, Kaijie Xu, Jun Wang, Jingxuan
   Bai, "Grassmann Tensors and their applications in geometry", arXiv:2208.11023v1,
   https://arxiv.org/abs/2208.11023v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11023.WedgeAlgebra
public import Papers.arxiv_2208_11023.GrassmannProperties

/-!
# Grassmann Tensors: Matrix Wedges, Associativity, and Subwedge Independence

This module formalizes the remaining algebraic results of Section 2 and the key linear independence
lemma of Section 3 (`main.tex`, lines 488–546 and 681–711) of Changqing Xu, Kaijie Xu, Jun Wang,
and Jingxuan Bai, *Grassmann Tensors and their Applications in Multiview Geometry*
(`arXiv:2208.11023`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.11023».tensorWedge_assoc`: general associativity of the tensor wedge product
  `(𝒜 ∧ ℬ) ∧ 𝒞 = 𝒜 ∧ (ℬ ∧ 𝒞)`.
* `Papers.«arxiv-2208.11023».tensorWedge_two_two`,
  `Papers.«arxiv-2208.11023».tensorWedge_two_self`: six-term expansion of `A ∧ B` (`\label{eq2-9}`)
  and three-term self-wedge `A ∧ A` (`\label{eq2-10}`).
* `Papers.«arxiv-2208.11023».tensorWedge_outerProd_two_self`,
  `Papers.«arxiv-2208.11023».tensorWedge_matrix_self_iff_minors_zero`,
  `Papers.«arxiv-2208.11023».tensorWedge_matrix_self_of_rank_le_one`,
  `Papers.«arxiv-2208.11023».not_tensorWedge_idMatTensor_self_eq`: rank-`≤ 1` and vanishing
  `2 × 2` minor form of Corollary 2.7 (`\label{co2-7}`) together with the `I₂` counterexample for
  general symmetric matrices.
* `Papers.«arxiv-2208.11023».blockContract_tensorWedge_idMatTensor`,
  `Papers.«arxiv-2208.11023».blockContract_tensorWedge_idMatTensor_of_isSymm`,
  `Papers.«arxiv-2208.11023».not_blockContract_tensorWedge_idMatTensor_eq`: exact contractive
  identity `(Iₙ ∧ Iₙ) X = 2 • (tr(X) Iₙ - X + Xᵀ)`, its symmetric-matrix specialization
  (`\label{co2-8}`, `\label{eq2-11}`), and the non-symmetric counterexample.
* `Papers.«arxiv-2208.11023».commutationTensor`, `Papers.«arxiv-2208.11023».leftBlockContract`,
  `Papers.«arxiv-2208.11023».blockContract_commutationTensor`,
  `Papers.«arxiv-2208.11023».leftBlockContract_commutationTensor`: the commutation tensor `𝒦ₙ`
  acting as two-sided contractive identity (`𝒦ₙ X = X = X 𝒦ₙ`).
* `Papers.«arxiv-2208.11023».grassmannTensor_comp_perm`,
  `Papers.«arxiv-2208.11023».grassmannTensor_eq_zero_of_eq`,
  `Papers.«arxiv-2208.11023».subwedgeFamily`,
  `Papers.«arxiv-2208.11023».subwedgeFamily_linearIndependent`,
  `Papers.«arxiv-2208.11023».gammaSubwedge_linearIndependent`,
  `Papers.«arxiv-2208.11023».grassmannTensor_two_cyclic_linearIndependent`,
  `Papers.«arxiv-2208.11023».lastModeVecContract_grassmannTensor`,
  `Papers.«arxiv-2208.11023».lastModeVecContract_grassmannTensor_three`: subwedge linear
  independence (Lemma `\label{le3-8}` / `\label{eq3-10}` and Lemma `\label{le2-10}`) and
  last-mode contractive expansion of Grassmann tensors (`\label{eqt3-4}`).

## Source correspondence

* Section 2 (`main.tex`, lines 488–546):
  - Equations `\label{eq2-9}` and `\label{eq2-10}`: `tensorWedge_two_two`, `tensorWedge_two_self`.
  - Corollary `\label{co2-7}`: `tensorWedge_outerProd_two_self`,
    `tensorWedge_matrix_self_iff_minors_zero`, `tensorWedge_matrix_self_of_rank_le_one`,
    `not_tensorWedge_idMatTensor_self_eq`.
  - Corollary `\label{co2-8}` and Equation `\label{eq2-11}`:
    `blockContract_tensorWedge_idMatTensor`, `blockContract_tensorWedge_idMatTensor_of_isSymm`,
    `not_blockContract_tensorWedge_idMatTensor_eq`.
  - Commutation tensor remark (lines 531–534): `commutationTensor`, `leftBlockContract`,
    `blockContract_commutationTensor`, `leftBlockContract_commutationTensor`.
  - Lemma `\label{le2-10}`: `grassmannTensor_two_cyclic_linearIndependent`.
* Section 3 (`main.tex`, lines 581–590, 681–711):
  - Equation `\label{eqt3-4}` and contraction expansion: `lastModeVecContract_grassmannTensor`,
    `lastModeVecContract_grassmannTensor_three`.
  - Lemma `\label{le3-8}` and Equations `\label{eq3-10}`–`\label{eq3-15}`: `subwedgeFamily`,
    `tensorWedge_subwedgeFamily_self`, `tensorWedge_subwedgeFamily_of_ne`,
    `subwedgeFamily_linearIndependent`, `gammaSubwedge_linearIndependent`.

## Formalization notes

1. Corollary 2.7 (`main.tex`, line 497): `A ∧ A = 2 • (A × A)` holds for every matrix `A` of rank
   `≤ 1` (and iff all `2 × 2` minors vanish over an integral domain with `2 ≠ 0`), but fails for
   general symmetric matrices of rank `≥ 2` (`not_tensorWedge_idMatTensor_self_eq` on `I₂`).
2. Corollary 2.8 (`main.tex`, lines 519–522): for general `X ∈ R^{n × n}`,
   `(Iₙ ∧ Iₙ) X = 2 • (tr(X) Iₙ - X + Xᵀ)`, which reduces to `2 • tr(X) Iₙ` when `X` is symmetric
   (`blockContract_tensorWedge_idMatTensor_of_isSymm`) and fails for non-symmetric `X`
   (`not_blockContract_tensorWedge_idMatTensor_eq`).
-/

public section

namespace Papers.arxiv_2208_11023

open Matrix

/-! ### 1. General associativity of `tensorWedge` -/

private def IsBlockShuffle (p q r : ℕ) (π : Equiv.Perm (Fin (p + (q + r)))) : Prop :=
  StrictMono (fun i : Fin p ↦ π (Fin.castAdd (q + r) i)) ∧
  StrictMono (fun j : Fin q ↦ π (Fin.natAdd p (Fin.castAdd r j))) ∧
  StrictMono (fun k : Fin r ↦ π (Fin.natAdd p (Fin.natAdd q k)))

private lemma tensorWedge_assoc_term {R : Type*} [CommRing R] {p q r n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) (C : UniformTensor R r n)
    (σ : Fin (p + (q + r)) → Fin n) :
    tensorWedge (tensorWedge A B) C (σ ∘ Fin.cast (add_assoc p q r)) =
      tensorWedge A (tensorWedge B C) σ := by
  let S (k m : ℕ) := {θ : Finset (Fin m) // θ ∈ (Finset.univ : Finset (Fin m)).powersetCard k}
  let cE : Fin ((p + q) + r) ≃ Fin (p + (q + r)) := (Fin.castOrderIso (add_assoc p q r)).toEquiv
  have hcE_strict : StrictMono cE := (Fin.castOrderIso (add_assoc p q r)).strictMono
  let pL (x : S (p + q) ((p + q) + r) × S p (p + q)) : Equiv.Perm (Fin (p + (q + r))) :=
    Equiv.permCongr cE
      (shufflePerm x.1.1 (Finset.mem_powersetCard.mp x.1.2).2 *
        blockPerm (shufflePerm x.2.1 (Finset.mem_powersetCard.mp x.2.2).2) 1)
  let pR (y : S p (p + (q + r)) × S q (q + r)) : Equiv.Perm (Fin (p + (q + r))) :=
    shufflePerm y.1.1 (Finset.mem_powersetCard.mp y.1.2).2 *
      blockPerm 1 (shufflePerm y.2.1 (Finset.mem_powersetCard.mp y.2.2).2)
  have hcast1 : ∀ i : Fin p,
      cE.symm (Fin.castAdd (q + r) i) = Fin.castAdd r (Fin.castAdd q i) :=
    fun i ↦ Fin.ext (by simp [cE])
  have hcast2 : ∀ j : Fin q,
      cE.symm (Fin.natAdd p (Fin.castAdd r j)) = Fin.castAdd r (Fin.natAdd p j) :=
    fun j ↦ Fin.ext (by simp [cE])
  have hcast3 : ∀ k : Fin r,
      cE.symm (Fin.natAdd p (Fin.natAdd q k)) = Fin.natAdd (p + q) k :=
    fun k ↦ Fin.ext (by simp [cE, add_assoc])
  have hpL1 : ∀ x (i : Fin p), pL x (Fin.castAdd (q + r) i) =
      cE ((x.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.1.2).2)
        ((x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2) i)) := fun x i ↦ by
    simp only [pL, Equiv.permCongr_apply, Equiv.Perm.mul_apply, hcast1, blockPerm_castAdd,
      shufflePerm_castAdd]
  have hpL2 : ∀ x (j : Fin q), pL x (Fin.natAdd p (Fin.castAdd r j)) =
      cE ((x.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.1.2).2)
        ((x.2.1ᶜ.orderEmbOfFin (card_compl_of_card_eq
          (Finset.mem_powersetCard.mp x.2.2).2)) j)) := fun x j ↦ by
    simp only [pL, Equiv.permCongr_apply, Equiv.Perm.mul_apply, hcast2, blockPerm_castAdd,
      shufflePerm_natAdd, shufflePerm_castAdd]
  have hpL3 : ∀ x (k : Fin r), pL x (Fin.natAdd p (Fin.natAdd q k)) =
      cE ((x.1.1ᶜ.orderEmbOfFin (card_compl_of_card_eq
        (Finset.mem_powersetCard.mp x.1.2).2)) k) := fun x k ↦ by
    simp only [pL, Equiv.permCongr_apply, Equiv.Perm.mul_apply, hcast3, blockPerm_natAdd,
      Equiv.Perm.coe_one, id_eq, shufflePerm_natAdd]
  have hpR1 : ∀ y (i : Fin p), pR y (Fin.castAdd (q + r) i) =
      (y.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp y.1.2).2) i := fun y i ↦ by
    simp only [pR, Equiv.Perm.mul_apply, blockPerm_castAdd, Equiv.Perm.coe_one, id_eq,
      shufflePerm_castAdd]
  have hpR2 : ∀ y (j : Fin q), pR y (Fin.natAdd p (Fin.castAdd r j)) =
      (y.1.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp y.1.2).2))
        ((y.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp y.2.2).2) j) := fun y j ↦ by
    simp only [pR, Equiv.Perm.mul_apply, blockPerm_natAdd, shufflePerm_castAdd, shufflePerm_natAdd]
  have hpR3 : ∀ y (k : Fin r), pR y (Fin.natAdd p (Fin.natAdd q k)) =
      (y.1.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp y.1.2).2))
        ((y.2.1ᶜ.orderEmbOfFin (card_compl_of_card_eq
          (Finset.mem_powersetCard.mp y.2.2).2)) k) := fun y k ↦ by
    simp only [pR, Equiv.Perm.mul_apply, blockPerm_natAdd, shufflePerm_natAdd]
  have hL_shuf : ∀ x, IsBlockShuffle p q r (pL x) := fun x ↦
    ⟨fun _ _ h ↦ by
      dsimp only; rw [hpL1, hpL1]
      exact hcE_strict ((x.1.1.orderEmbOfFin _).strictMono ((x.2.1.orderEmbOfFin _).strictMono h)),
     fun _ _ h ↦ by
      dsimp only; rw [hpL2, hpL2]
      exact hcE_strict ((x.1.1.orderEmbOfFin _).strictMono ((x.2.1ᶜ.orderEmbOfFin _).strictMono h)),
     fun _ _ h ↦ by
      dsimp only; rw [hpL3, hpL3]
      exact hcE_strict ((x.1.1ᶜ.orderEmbOfFin _).strictMono h)⟩
  have hpL_inj : Function.Injective pL := by
    intro x₁ x₂ hpeq
    have hx1 : x₁.1 = x₂.1 := by
      apply Subtype.ext; ext z
      have hmem : ∀ x : S (p + q) ((p + q) + r) × S p (p + q),
          z ∈ x.1.1 ↔ ∃ u : Fin (p + q),
            pL x (cE (Fin.castAdd r u)) = cE z := fun x ↦ by
        constructor
        · intro hz
          have hr : z ∈ Set.range (x.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.1.2).2) := by
            rw [Finset.range_orderEmbOfFin]; exact hz
          rcases hr with ⟨v, rfl⟩
          refine ⟨(shufflePerm x.2.1 (Finset.mem_powersetCard.mp x.2.2).2).symm v, ?_⟩
          simp only [pL, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
            blockPerm_castAdd, Equiv.apply_symm_apply, shufflePerm_castAdd]
        · rintro ⟨u, hu⟩
          have hu' : shufflePerm x.1.1 (Finset.mem_powersetCard.mp x.1.2).2
              (Fin.castAdd r (shufflePerm x.2.1 (Finset.mem_powersetCard.mp x.2.2).2 u)) = z := by
            apply cE.injective
            simpa only [pL, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
              blockPerm_castAdd] using hu
          rw [← hu', shufflePerm_castAdd]
          exact Finset.orderEmbOfFin_mem _ _ _
      rw [hmem x₁, hmem x₂, hpeq]
    have hx2 : x₁.2 = x₂.2 := by
      apply Subtype.ext; ext u
      have hmem : ∀ x : S (p + q) ((p + q) + r) × S p (p + q),
          u ∈ x.2.1 ↔ ∃ i : Fin p, pL x (Fin.castAdd (q + r) i) =
            cE (x.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.1.2).2 u) := fun x ↦ by
        constructor
        · intro hu
          have hr : u ∈ Set.range (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2) := by
            rw [Finset.range_orderEmbOfFin]; exact hu
          rcases hr with ⟨i, rfl⟩
          exact ⟨i, hpL1 x i⟩
        · rintro ⟨i, hi⟩
          rw [hpL1] at hi
          have hi' := (x.1.1.orderEmbOfFin _).injective (cE.injective hi)
          rw [← hi']
          exact Finset.orderEmbOfFin_mem _ _ _
      rw [hmem x₁, hmem x₂, hpeq, hx1]
    exact Prod.ext hx1 hx2
  have hexR : ∀ π : Equiv.Perm (Fin (p + (q + r))), IsBlockShuffle p q r π →
      ∃ y : S p (p + (q + r)) × S q (q + r), pR y = π := by
    intro π ⟨h1m, h2m, h3m⟩
    let θ₁ : Finset (Fin (p + (q + r))) :=
      Finset.univ.image fun i : Fin p ↦ π (Fin.castAdd (q + r) i)
    have hθ₁ : θ₁.card = p := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.castAdd_injective _ _ (π.injective h)),
        Finset.card_univ, Fintype.card_fin]
    let eC := θ₁ᶜ.orderEmbOfFin (card_compl_of_card_eq hθ₁)
    let S2 : Finset (Fin (p + (q + r))) :=
      Finset.univ.image fun j : Fin q ↦ π (Fin.natAdd p (Fin.castAdd r j))
    have hS2 : S2 ⊆ θ₁ᶜ := by
      intro z hz
      rw [Finset.mem_compl]
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      intro hz1
      rcases Finset.mem_image.mp hz1 with ⟨i, _, hi⟩
      have hv := congr_arg Fin.val (π.injective hi)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    let θ₂ : Finset (Fin (q + r)) := Finset.univ.filter fun u ↦ eC u ∈ S2
    have hθ₂ : θ₂.card = q := by
      have himg : θ₂.image eC = S2 := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, θ₂]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hz
          have hrc : z ∈ Set.range eC := by rw [Finset.range_orderEmbOfFin]; exact hS2 hz
          rcases hrc with ⟨u, rfl⟩
          exact ⟨u, hz, rfl⟩
      rw [← Finset.card_image_of_injective _ eC.injective, himg,
        Finset.card_image_of_injective _
          (fun a b h ↦ Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ (π.injective h))),
        Finset.card_univ, Fintype.card_fin]
    let y : S p (p + (q + r)) × S q (q + r) :=
      (⟨θ₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hθ₁⟩⟩,
        ⟨θ₂, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hθ₂⟩⟩)
    refine ⟨y, ?_⟩
    have h1 : ∀ i : Fin p, pR y (Fin.castAdd (q + r) i) = π (Fin.castAdd (q + r) i) := fun i ↦ by
      rw [hpR1]
      exact congr_fun (Finset.orderEmbOfFin_unique hθ₁
        (fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a)) h1m).symm i
    have h2 : ∀ j : Fin q,
        pR y (Fin.natAdd p (Fin.castAdd r j)) = π (Fin.natAdd p (Fin.castAdd r j)) := fun j ↦ by
      rw [hpR2]
      have hord : (fun a : Fin q ↦ eC (θ₂.orderEmbOfFin hθ₂ a)) =
          fun j : Fin q ↦ π (Fin.natAdd p (Fin.castAdd r j)) := by
        apply (StrictMono.range_inj_of_wellFoundedLT
          (eC.strictMono.comp (θ₂.orderEmbOfFin hθ₂).strictMono) h2m).mp
        ext z; simp only [Set.mem_range, Function.comp_apply]
        constructor
        · rintro ⟨a, ha_eq⟩
          have ha : eC (θ₂.orderEmbOfFin hθ₂ a) ∈ S2 :=
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem θ₂ hθ₂ a)).2
          rw [ha_eq] at ha
          rcases Finset.mem_image.mp ha with ⟨b, _, hb⟩
          exact ⟨b, hb⟩
        · rintro ⟨b, hb⟩
          have hz : π (Fin.natAdd p (Fin.castAdd r b)) ∈ S2 :=
            Finset.mem_image_of_mem _ (Finset.mem_univ b)
          have hrc : π (Fin.natAdd p (Fin.castAdd r b)) ∈ Set.range eC := by
            rw [Finset.range_orderEmbOfFin]; exact hS2 hz
          rcases hrc with ⟨u, hu⟩
          have hu2 : u ∈ θ₂ := by
            simp only [θ₂, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [hu]
          have hru : u ∈ Set.range (θ₂.orderEmbOfFin hθ₂) := by
            rw [Finset.range_orderEmbOfFin]; exact hu2
          rcases hru with ⟨a, ha⟩
          exact ⟨a, by rw [ha, hu, hb]⟩
      exact congr_fun hord j
    have h3 : ∀ k : Fin r,
        pR y (Fin.natAdd p (Fin.natAdd q k)) = π (Fin.natAdd p (Fin.natAdd q k)) := fun k ↦ by
      rw [hpR3]
      have hord : (fun a : Fin r ↦ eC (θ₂ᶜ.orderEmbOfFin (card_compl_of_card_eq hθ₂) a)) =
          fun k : Fin r ↦ π (Fin.natAdd p (Fin.natAdd q k)) := by
        apply (StrictMono.range_inj_of_wellFoundedLT
          (eC.strictMono.comp (θ₂ᶜ.orderEmbOfFin (card_compl_of_card_eq hθ₂)).strictMono) h3m).mp
        ext z; simp only [Set.mem_range, Function.comp_apply]
        constructor
        · rintro ⟨a, ha_eq⟩
          have ha : eC (θ₂ᶜ.orderEmbOfFin (card_compl_of_card_eq hθ₂) a) ∉ S2 := by
            have hmemc := Finset.mem_compl.mp
              (Finset.orderEmbOfFin_mem θ₂ᶜ (card_compl_of_card_eq hθ₂) a)
            exact fun hmem ↦ hmemc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          have hz1 : eC (θ₂ᶜ.orderEmbOfFin (card_compl_of_card_eq hθ₂) a) ∉ θ₁ := by
            rw [← Finset.mem_compl]; exact Finset.orderEmbOfFin_mem _ _ _
          rw [ha_eq] at ha hz1
          have hπw : π (π.symm z) = z := Equiv.apply_symm_apply π z
          revert hπw
          refine Fin.addCases (fun i hi ↦ ?_) (fun u ↦ ?_) (π.symm z)
          · exfalso; exact hz1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          · refine Fin.addCases (fun j hj ↦ ?_) (fun k hk ↦ ⟨k, hk⟩) u
            exfalso; exact ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        · rintro ⟨k, hk⟩
          have hmemc : π (Fin.natAdd p (Fin.natAdd q k)) ∈ θ₁ᶜ := by
            rw [Finset.mem_compl]
            intro hz1
            rcases Finset.mem_image.mp hz1 with ⟨i, _, hi⟩
            have hv := congr_arg Fin.val (π.injective hi)
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
          have hrc : π (Fin.natAdd p (Fin.natAdd q k)) ∈ Set.range eC := by
            rw [Finset.range_orderEmbOfFin]; exact hmemc
          rcases hrc with ⟨u, hu⟩
          have hu2 : u ∈ θ₂ᶜ := by
            rw [Finset.mem_compl]
            simp only [θ₂, Finset.mem_filter, Finset.mem_univ, true_and, S2, Finset.mem_image]
            rintro ⟨j, hj⟩
            have hv := congr_arg Fin.val (π.injective (hj.trans hu))
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
          have hru : u ∈ Set.range (θ₂ᶜ.orderEmbOfFin (card_compl_of_card_eq hθ₂)) := by
            rw [Finset.range_orderEmbOfFin]; exact hu2
          rcases hru with ⟨a, ha⟩
          exact ⟨a, by rw [ha, hu, hk]⟩
      exact congr_fun hord k
    ext z
    exact congr_arg Fin.val (Fin.addCases h1 (fun u ↦ Fin.addCases h2 h3 u) z)
  have hcard : Fintype.card (S (p + q) ((p + q) + r) × S p (p + q)) =
      Fintype.card (S p (p + (q + r)) × S q (q + r)) := by
    simp only [S, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    have ha := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (p + q) r)
    have hb := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p (q + r))
    have hd := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q r)
    rw [Nat.add_sub_cancel_left] at ha hb hc hd
    have hmul : ((p + q) + r).choose (p + q) * (p + q).choose p *
          (p.factorial * q.factorial * r.factorial) =
        (p + (q + r)).choose p * (q + r).choose q *
          (p.factorial * q.factorial * r.factorial) := by
      calc ((p + q) + r).choose (p + q) * (p + q).choose p *
              (p.factorial * q.factorial * r.factorial)
          = ((p + q) + r).choose (p + q) * ((p + q).choose p * p.factorial * q.factorial) *
              r.factorial := by ring
        _ = ((p + q) + r).choose (p + q) * (p + q).factorial * r.factorial := by rw [hb]
        _ = ((p + q) + r).factorial := ha
        _ = (p + (q + r)).factorial := by rw [add_assoc]
        _ = (p + (q + r)).choose p * p.factorial * (q + r).factorial := hc.symm
        _ = (p + (q + r)).choose p * p.factorial *
              ((q + r).choose q * q.factorial * r.factorial) := by rw [hd]
        _ = (p + (q + r)).choose p * (q + r).choose q *
              (p.factorial * q.factorial * r.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (mul_pos (mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)) (Nat.factorial_pos r)) hmul
  choose toR hperm_eq using fun x ↦ hexR (pL x) (hL_shuf x)
  have htoR_bij : Function.Bijective toR :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x₁ x₂ h ↦ hpL_inj (by rw [← hperm_eq x₁, ← hperm_eq x₂, h]), hcard⟩
  have hsignL : ∀ x, Equiv.Perm.sign (pL x) =
      Equiv.Perm.sign (shufflePerm x.1.1 (Finset.mem_powersetCard.mp x.1.2).2) *
        Equiv.Perm.sign (shufflePerm x.2.1 (Finset.mem_powersetCard.mp x.2.2).2) := fun x ↦ by
    simp [pL, Equiv.Perm.sign_permCongr, sign_blockPerm]
  have hsignR : ∀ y, Equiv.Perm.sign (pR y) =
      Equiv.Perm.sign (shufflePerm y.1.1 (Finset.mem_powersetCard.mp y.1.2).2) *
        Equiv.Perm.sign (shufflePerm y.2.1 (Finset.mem_powersetCard.mp y.2.2).2) := fun y ↦ by
    simp [pR, sign_blockPerm]
  have hLsum : tensorWedge (tensorWedge A B) C (σ ∘ Fin.cast (add_assoc p q r)) =
      ∑ x : S (p + q) ((p + q) + r) × S p (p + q),
        (Equiv.Perm.sign (pL x) : ℤ) •
          (A (fun i ↦ σ (pL x (Fin.castAdd (q + r) i))) *
           B (fun j ↦ σ (pL x (Fin.natAdd p (Fin.castAdd r j)))) *
           C (fun k ↦ σ (pL x (Fin.natAdd p (Fin.natAdd q k))))) := by
    rw [tensorWedge_apply]
    simp_rw [subsetOuterProd_apply, Function.comp_apply, tensorWedge_apply, subsetOuterProd_apply,
      Finset.sum_mul, Finset.smul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.univ_eq_attach
      ((Finset.univ : Finset (Fin ((p + q) + r))).powersetCard (p + q))]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
    conv_rhs => rw [Finset.univ_eq_attach
      ((Finset.univ : Finset (Fin (p + q))).powersetCard p)]
    refine Finset.sum_congr rfl fun θ₂ _ ↦ ?_
    simp only [hpL1, hpL2, hpL3, hsignL, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    have hcast : ∀ z : Fin ((p + q) + r), Fin.cast (add_assoc p q r) z = cE z := fun _ ↦ rfl
    simp_rw [hcast]
    ring
  have hRsum : tensorWedge A (tensorWedge B C) σ =
      ∑ y : S p (p + (q + r)) × S q (q + r),
        (Equiv.Perm.sign (pR y) : ℤ) •
          (A (fun i ↦ σ (pR y (Fin.castAdd (q + r) i))) *
           B (fun j ↦ σ (pR y (Fin.natAdd p (Fin.castAdd r j)))) *
           C (fun k ↦ σ (pR y (Fin.natAdd p (Fin.natAdd q k))))) := by
    rw [tensorWedge_apply]
    simp_rw [subsetOuterProd_apply, tensorWedge_apply, subsetOuterProd_apply, Finset.mul_sum,
      Finset.smul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.univ_eq_attach
      ((Finset.univ : Finset (Fin (p + (q + r)))).powersetCard p)]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
    conv_rhs => rw [Finset.univ_eq_attach
      ((Finset.univ : Finset (Fin (q + r))).powersetCard q)]
    refine Finset.sum_congr rfl fun θ₂ _ ↦ ?_
    simp only [hpR1, hpR2, hpR3, hsignR, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  rw [hLsum, hRsum]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.ofBijective toR htoR_bij) _)
  simp only [Equiv.ofBijective_apply, hperm_eq x]

/-- General associativity of `tensorWedge`: `(𝒜 ∧ ℬ) ∧ 𝒞 = 𝒜 ∧ (ℬ ∧ 𝒞)` up to
`Fin.cast (add_assoc p q r)` for all tensors `A, B, C`. -/
theorem tensorWedge_assoc {R : Type*} [CommRing R] {p q r n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) (C : UniformTensor R r n)
    (σ : Fin (p + (q + r)) → Fin n) :
    tensorWedge (tensorWedge A B) C (σ ∘ Fin.cast (add_assoc p q r)) =
      tensorWedge A (tensorWedge B C) σ :=
  tensorWedge_assoc_term A B C σ

/-! ### 2. Matrix wedges (`eq2-9`, `eq2-10`), Corollaries 2.7–2.8, and commutation tensor -/

private lemma powersetCard_four_two_eq :
    (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide

private lemma orderEmbOfFin_4_pair (a b : Fin 4) (hab : a < b) :
    ⇑(({a, b} : Finset (Fin 4)).orderEmbOfFin (Finset.card_pair hab.ne)) = ![a, b] := by
  refine (Finset.orderEmbOfFin_unique (Finset.card_pair hab.ne) ?_ ?_).symm
  · intro i; fin_cases i <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma sign_shufflePerm_4_pair (a b : Fin 4) (hab : a < b) :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({a, b} : Finset (Fin 4))
      (Finset.card_pair hab.ne)) : ℤ) = (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ) + 1) := by
  rw [sign_shufflePerm, orderEmbOfFin_4_pair a b hab]
  simp [Fin.sum_univ_two, add_assoc]

private lemma sign_shufflePerm_4_01 :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({0, 1} : Finset (Fin 4)) (by decide)) : ℤ) =
      1 := by
  simpa using sign_shufflePerm_4_pair 0 1 (by decide)

private lemma sign_shufflePerm_4_02 :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide)) : ℤ) =
      -1 := by
  simpa using sign_shufflePerm_4_pair 0 2 (by decide)

private lemma sign_shufflePerm_4_03 :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({0, 3} : Finset (Fin 4)) (by decide)) : ℤ) =
      1 := by
  simpa using sign_shufflePerm_4_pair 0 3 (by decide)

private lemma sign_shufflePerm_4_12 :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({1, 2} : Finset (Fin 4)) (by decide)) : ℤ) =
      1 := by
  simpa using sign_shufflePerm_4_pair 1 2 (by decide)

private lemma sign_shufflePerm_4_13 :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({1, 3} : Finset (Fin 4)) (by decide)) : ℤ) =
      -1 := by
  simpa using sign_shufflePerm_4_pair 1 3 (by decide)

private lemma sign_shufflePerm_4_23 :
    (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) ({2, 3} : Finset (Fin 4)) (by decide)) : ℤ) =
      1 := by
  simpa using sign_shufflePerm_4_pair 2 3 (by decide)

/-- Equation `\label{eq2-9}`: explicit 6-term expansion of `A ∧ B` for `2`-order tensors
`A, B ∈ 𝒯_{2; n}`. -/
theorem tensorWedge_two_two {R : Type*} [CommRing R] {n : ℕ}
    (A B : UniformTensor R 2 n) :
    tensorWedge A B =
      subsetOuterProd (p := 2) (q := 2) ({0, 1} : Finset (Fin 4)) (by decide) A B -
        subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide) A B +
        subsetOuterProd (p := 2) (q := 2) ({0, 3} : Finset (Fin 4)) (by decide) A B +
        subsetOuterProd (p := 2) (q := 2) ({1, 2} : Finset (Fin 4)) (by decide) A B -
        subsetOuterProd (p := 2) (q := 2) ({1, 3} : Finset (Fin 4)) (by decide) A B +
        subsetOuterProd (p := 2) (q := 2) ({2, 3} : Finset (Fin 4)) (by decide) A B := by
  ext σ
  rw [tensorWedge_apply]
  let S6 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
  have hS6 : (Finset.univ : Finset (Fin (2 + 2))).powersetCard 2 = S6 := powersetCard_four_two_eq
  let g : Finset (Fin 4) → R := fun θ ↦
    if h : θ.card = 2 then
      (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) θ h) : ℤ) •
        subsetOuterProd (p := 2) (q := 2) θ h A B σ
    else 0
  have hsum1 :
      ∑ θ ∈ ((Finset.univ : Finset (Fin (2 + 2))).powersetCard 2).attach,
        (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) θ.1
          (Finset.mem_powersetCard.mp θ.2).2) : ℤ) •
          subsetOuterProd (p := 2) (q := 2) θ.1 (Finset.mem_powersetCard.mp θ.2).2 A B σ =
      ∑ θ ∈ (Finset.univ : Finset (Fin (2 + 2))).powersetCard 2, g θ := by
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin (2 + 2))).powersetCard 2) g]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    simp [g, (Finset.mem_powersetCard.mp θ.2).2]
  rw [hsum1, hS6]
  simp only [S6]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hg : ∀ (θ : Finset (Fin 4)) (hθ : θ.card = 2),
      g θ = (Equiv.Perm.sign (shufflePerm (p := 2) (q := 2) θ hθ) : ℤ) •
        subsetOuterProd (p := 2) (q := 2) θ hθ A B σ := fun θ hθ ↦ by
    simp [g, hθ]
  rw [hg {0, 1} (by decide), hg {0, 2} (by decide), hg {0, 3} (by decide),
    hg {1, 2} (by decide), hg {1, 3} (by decide), hg {2, 3} (by decide)]
  simp only [sign_shufflePerm_4_01, sign_shufflePerm_4_02, sign_shufflePerm_4_03,
    sign_shufflePerm_4_12, sign_shufflePerm_4_13, sign_shufflePerm_4_23, one_zsmul, neg_zsmul,
    Pi.add_apply, Pi.sub_apply]
  ring

private lemma subsetOuterProd_4_pair_apply {R : Type*} [CommSemiring R] {n : ℕ}
    {θ : Finset (Fin 4)} (hθ : θ.card = 2) (a b c d : Fin 4)
    (h1 : ⇑(θ.orderEmbOfFin hθ) = ![a, b])
    (h2 : ⇑(θᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) hθ)) = ![c, d])
    (A B : UniformTensor R 2 n) (σ : Fin 4 → Fin n) :
    subsetOuterProd (p := 2) (q := 2) θ hθ A B σ = A ![σ a, σ b] * B ![σ c, σ d] := by
  rw [subsetOuterProd_apply, h1, h2]
  congr 1 <;> (congr 1; ext k; fin_cases k <;> rfl)

private lemma subsetOuterProd_4_01_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (A B : UniformTensor R 2 n) (σ : Fin 4 → Fin n) :
    subsetOuterProd (p := 2) (q := 2) ({0, 1} : Finset (Fin 4)) (by decide) A B σ =
      A ![σ 0, σ 1] * B ![σ 2, σ 3] :=
  subsetOuterProd_4_pair_apply (by decide) 0 1 2 3
    (Finset.orderEmbOfFin_unique (by decide) (by decide) (by decide)).symm
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm A B σ

private lemma subsetOuterProd_4_02_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (A B : UniformTensor R 2 n) (σ : Fin 4 → Fin n) :
    subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide) A B σ =
      A ![σ 0, σ 2] * B ![σ 1, σ 3] :=
  subsetOuterProd_4_pair_apply (by decide) 0 2 1 3
    (Finset.orderEmbOfFin_unique (by decide) (by decide) (by decide)).symm
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm A B σ

private lemma subsetOuterProd_4_03_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (A B : UniformTensor R 2 n) (σ : Fin 4 → Fin n) :
    subsetOuterProd (p := 2) (q := 2) ({0, 3} : Finset (Fin 4)) (by decide) A B σ =
      A ![σ 0, σ 3] * B ![σ 1, σ 2] :=
  subsetOuterProd_4_pair_apply (by decide) 0 3 1 2
    (Finset.orderEmbOfFin_unique (by decide) (by decide) (by decide)).symm
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm A B σ

/-- Equation `\label{eq2-10}`: for `A ∈ 𝒯_{2; n}`,
`A ∧ A = 2 • (A × A - A ×_{(1,3)} A + A ×_{(1,4)} A)`. -/
theorem tensorWedge_two_self {R : Type*} [CommRing R] {n : ℕ} (A : UniformTensor R 2 n) :
    tensorWedge A A =
      (2 : ℕ) • (tensorOuterProd A A -
        subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide) A A +
        subsetOuterProd (p := 2) (q := 2) ({0, 3} : Finset (Fin 4)) (by decide) A A) := by
  rw [tensorWedge_two_two]
  have hA01 : subsetOuterProd (p := 2) (q := 2) ({0, 1} : Finset (Fin 4)) (by decide) A A =
      tensorOuterProd A A := by
    ext σ
    rw [subsetOuterProd_4_01_apply, tensorOuterProd_apply]
    congr 1 <;> (congr 1; ext k; fin_cases k <;> rfl)
  have hc01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have hc02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  have hc03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  have hA23 : subsetOuterProd (p := 2) (q := 2) ({2, 3} : Finset (Fin 4)) (by decide) A A =
      tensorOuterProd A A := by
    rw [← hA01, subsetOuterProd_self_compl ({0, 1} : Finset (Fin 4)) (by decide) A]
    ext σ; simp [subsetOuterProd_apply, hc01]
  have hA13 : subsetOuterProd (p := 2) (q := 2) ({1, 3} : Finset (Fin 4)) (by decide) A A =
      subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide) A A := by
    rw [subsetOuterProd_self_compl ({0, 2} : Finset (Fin 4)) (by decide) A]
    ext σ; simp [subsetOuterProd_apply, hc02]
  have hA12 : subsetOuterProd (p := 2) (q := 2) ({1, 2} : Finset (Fin 4)) (by decide) A A =
      subsetOuterProd (p := 2) (q := 2) ({0, 3} : Finset (Fin 4)) (by decide) A A := by
    rw [subsetOuterProd_self_compl ({0, 3} : Finset (Fin 4)) (by decide) A]
    ext σ; simp [subsetOuterProd_apply, hc03]
  rw [hA01, hA23, hA13, hA12, two_smul]
  abel

/-- Corollary 2.7 (`\label{co2-7}`, rank-one part): for any rank-one tensor
`A = α × β = Matrix.outerProd ![α, β]`, `A ∧ A = 2 • (A × A)`. -/
theorem tensorWedge_outerProd_two_self {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin n → R) :
    tensorWedge (Matrix.outerProd ![α, β]) (Matrix.outerProd ![α, β]) =
      (2 : ℕ) • tensorOuterProd (Matrix.outerProd ![α, β]) (Matrix.outerProd ![α, β]) := by
  rw [tensorWedge_two_self]
  congr 1
  ext σ
  simp only [Pi.add_apply, Pi.sub_apply, subsetOuterProd_4_02_apply, subsetOuterProd_4_03_apply,
    Matrix.outerProd_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Characterization of `A ∧ A = 2 • (A × A)` for `2`-order tensors from a matrix `M`:
over an integral domain with `2 ≠ 0`, it holds iff all `2 × 2` minors of `M` vanish. -/
theorem tensorWedge_matrix_self_iff_minors_zero {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    tensorWedge ((matrixTensorEquiv R n).symm M) ((matrixTensorEquiv R n).symm M) =
      (2 : ℕ) • tensorOuterProd ((matrixTensorEquiv R n).symm M)
        ((matrixTensorEquiv R n).symm M) ↔
      ∀ i₁ i₂ j₁ j₂ : Fin n, M i₁ j₁ * M i₂ j₂ = M i₁ j₂ * M i₂ j₁ := by
  rw [tensorWedge_two_self]
  constructor
  · intro h i₁ i₂ j₁ j₂
    have hσ := congr_fun h ![i₁, i₂, j₁, j₂]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, subsetOuterProd_4_02_apply,
      subsetOuterProd_4_03_apply, matrixTensorEquiv_symm_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hσ
    have hcancel : (2 : R) * (M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂) = 0 := by
      linear_combination hσ
    have hzero : M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂ = 0 :=
      (mul_eq_zero.mp hcancel).resolve_left h2
    exact (sub_eq_zero.mp hzero).symm
  · intro h
    congr 1
    ext σ
    simp only [Pi.add_apply, Pi.sub_apply, subsetOuterProd_4_02_apply, subsetOuterProd_4_03_apply,
      matrixTensorEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm := h (σ 0) (σ 1) (σ 2) (σ 3)
    linear_combination -hm

/-- Corollary 2.7 (`\label{co2-7}`, sharp field version): for any matrix `M` of rank `≤ 1` over a
field `K`, `M ∧ M = 2 • (M × M)`. -/
theorem tensorWedge_matrix_self_of_rank_le_one {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hrank : M.rank ≤ 1) :
    tensorWedge ((matrixTensorEquiv K n).symm M) ((matrixTensorEquiv K n).symm M) =
      (2 : ℕ) • tensorOuterProd ((matrixTensorEquiv K n).symm M)
        ((matrixTensorEquiv K n).symm M) := by
  have hmr : Module.rank K (LinearMap.range M.mulVecLin) ≤ 1 := by
    have hfin := Module.finrank_eq_rank K (LinearMap.range M.mulVecLin)
    rw [← hfin]
    exact_mod_cast hrank
  rcases rank_le_one_iff.mp hmr with ⟨⟨v₀, _⟩, hv₀⟩
  choose c hc using fun j : Fin n ↦ hv₀ ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  have hM : (matrixTensorEquiv K n).symm M = Matrix.outerProd ![v₀, c] := by
    ext σ
    simp only [matrixTensorEquiv_symm_apply, Matrix.outerProd_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcol : c (σ 1) • v₀ = M.mulVecLin (Pi.single (σ 1) 1) :=
      congr_arg Subtype.val (hc (σ 1))
    have hi := congr_fun hcol (σ 0)
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply] at hi
    rw [← hi, mul_comm]
  rw [hM]
  exact tensorWedge_outerProd_two_self v₀ c

/-- Erratum counterexample for Corollary 2.7 (`\label{co2-7}`, symmetric matrix case): `I₂` is
symmetric, yet `(I₂ ∧ I₂)_{0, 1, 0, 1} = -2 ≠ 0 = 2 (I₂ × I₂)_{0, 1, 0, 1}`. -/
theorem not_tensorWedge_idMatTensor_self_eq :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
      tensorWedge (idMatTensor ℝ 2) (idMatTensor ℝ 2) ≠
        (2 : ℕ) • tensorOuterProd (idMatTensor ℝ 2) (idMatTensor ℝ 2) := by
  refine ⟨Matrix.isSymm_one, ?_⟩
  intro h
  have hval := congr_fun h ![0, 1, 0, 1]
  rw [tensorWedge_two_self] at hval
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, tensorOuterProd_apply,
    subsetOuterProd_4_02_apply, subsetOuterProd_4_03_apply, idMatTensor_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Matrix.one_apply] at hval
  norm_num at hval

private def finTwoArrowEquivProd (n : ℕ) : (Fin 2 → Fin n) ≃ Fin n × Fin n where
  toFun k := (k 0, k 1)
  invFun p := ![p.1, p.2]
  left_inv k := by ext r; fin_cases r <;> rfl
  right_inv _ := rfl

private lemma sum_finTwoArrow_eq {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : (Fin 2 → Fin n) → R) :
    (∑ k : Fin 2 → Fin n, f k) = ∑ a : Fin n, ∑ b : Fin n, f ![a, b] := by
  rw [← (finTwoArrowEquivProd n).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Exact contractive identity for Corollary 2.8 (`\label{co2-8}`, `\label{eq2-11}`): for every
`X ∈ R^{n × n}`, `(Iₙ ∧ Iₙ) X = 2 • (tr(X) • Iₙ - X + Xᵀ)`. -/
theorem blockContract_tensorWedge_idMatTensor {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    matrixTensorEquiv R n
      (blockContract (tensorWedge (idMatTensor R n) (idMatTensor R n))
        ((matrixTensorEquiv R n).symm X)) =
      (2 : ℕ) • (X.trace • (1 : Matrix (Fin n) (Fin n) R) - X + Xᵀ) := by
  ext i j
  rw [matrixTensorEquiv_apply, blockContract_apply, tensorWedge_two_self, sum_finTwoArrow_eq]
  have hterm : ∀ a b : Fin n,
      ((2 : ℕ) • (tensorOuterProd (idMatTensor R n) (idMatTensor R n) -
          subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide)
            (idMatTensor R n) (idMatTensor R n) +
          subsetOuterProd (p := 2) (q := 2) ({0, 3} : Finset (Fin 4)) (by decide)
            (idMatTensor R n) (idMatTensor R n))) (Fin.append ![i, j] ![a, b]) *
        (matrixTensorEquiv R n).symm X ![a, b] =
      (2 : R) * ((if i = j then if a = b then X a b else 0 else 0) -
        (if i = a ∧ j = b then X a b else 0) + (if i = b ∧ j = a then X a b else 0)) := by
    intro a b
    have happ : (Fin.append ![i, j] ![a, b] : Fin (2 + 2) → Fin n) = ![i, j, a, b] := by
      ext r; fin_cases r <;> rfl
    rw [happ]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, tensorOuterProd_apply,
      subsetOuterProd_4_02_apply, subsetOuterProd_4_03_apply, idMatTensor_apply,
      matrixTensorEquiv_symm_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have h0 : (![i, j, a, b] : Fin 4 → Fin n) 0 = i := rfl
    have h1 : (![i, j, a, b] : Fin 4 → Fin n) 1 = j := rfl
    have h2 : (![i, j, a, b] : Fin 4 → Fin n) 2 = a := rfl
    have h3 : (![i, j, a, b] : Fin 4 → Fin n) 3 = b := rfl
    have hc0 : (![i, j, a, b] : Fin (2 + 2) → Fin n) (Fin.castAdd 2 (0 : Fin 2)) = i := rfl
    have hc1 : (![i, j, a, b] : Fin (2 + 2) → Fin n) (Fin.castAdd 2 (1 : Fin 2)) = j := rfl
    have hn0 : (![i, j, a, b] : Fin (2 + 2) → Fin n) (Fin.natAdd 2 (0 : Fin 2)) = a := rfl
    have hn1 : (![i, j, a, b] : Fin (2 + 2) → Fin n) (Fin.natAdd 2 (1 : Fin 2)) = b := rfl
    have ha0 : (![a, b] : Fin 2 → Fin n) 0 = a := rfl
    have ha1 : (![a, b] : Fin 2 → Fin n) 1 = b := rfl
    simp only [h0, h1, h2, h3, hc0, hc1, hn0, hn1, ha0, ha1, Matrix.one_apply]
    split_ifs <;> simp_all
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ a : Fin n, ∑ b : Fin n, if i = j then if a = b then X a b else 0 else 0) =
      if i = j then X.trace else 0 := by
    split_ifs <;> simp [Matrix.trace, Matrix.diag_apply]
  have hs2 : (∑ a : Fin n, ∑ b : Fin n, if i = a ∧ j = b then X a b else 0) = X i j := by
    simp [ite_and]
  have hs3 : (∑ a : Fin n, ∑ b : Fin n, if i = b ∧ j = a then X a b else 0) = X j i := by
    simp [ite_and]
  rw [hs1, hs2, hs3]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.one_apply, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs <;> ring

/-- Repaired Corollary 2.8 (`\label{co2-8}`, `\label{eq2-11}`): for every symmetric matrix
`X ∈ R^{n × n}`, `(Iₙ ∧ Iₙ) X = 2 • tr(X) • Iₙ`. -/
theorem blockContract_tensorWedge_idMatTensor_of_isSymm {R : Type*} [CommRing R] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsSymm) :
    matrixTensorEquiv R n
      (blockContract (tensorWedge (idMatTensor R n) (idMatTensor R n))
        ((matrixTensorEquiv R n).symm X)) =
      (2 : ℕ) • (X.trace • (1 : Matrix (Fin n) (Fin n) R)) := by
  rw [blockContract_tensorWedge_idMatTensor, hX.eq]
  simp

/-- Erratum counterexample for Corollary 2.8 (`\label{co2-8}`): for non-symmetric
`X = [[0, 1], [0, 0]] ∈ ℝ^{2 × 2}`, `(I₂ ∧ I₂) X ≠ 2 • tr(X) • I₂`. -/
theorem not_blockContract_tensorWedge_idMatTensor_eq :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      matrixTensorEquiv ℝ 2
        (blockContract (tensorWedge (idMatTensor ℝ 2) (idMatTensor ℝ 2))
          ((matrixTensorEquiv ℝ 2).symm X)) ≠
        (2 : ℕ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨Matrix.of ![![0, 1], ![0, 0]], ?_⟩
  rw [blockContract_tensorWedge_idMatTensor]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    nsmul_eq_mul, Nat.cast_ofNat, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

/-- The commutation tensor `𝒦ₙ = Iₙ ×_{(1,3)} Iₙ ∈ 𝒯_{4; n}` (Section 2, lines 531–534). -/
def commutationTensor (R : Type*) [CommSemiring R] (n : ℕ) : UniformTensor R 4 n :=
  subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide)
    (idMatTensor R n) (idMatTensor R n)

theorem commutationTensor_def (R : Type*) [CommSemiring R] (n : ℕ) :
    commutationTensor R n =
      subsetOuterProd (p := 2) (q := 2) ({0, 2} : Finset (Fin 4)) (by decide)
        (idMatTensor R n) (idMatTensor R n) := by rfl

@[simp, grind =] theorem commutationTensor_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (σ : Fin 4 → Fin n) :
    commutationTensor R n σ =
      (1 : Matrix (Fin n) (Fin n) R) (σ 0) (σ 2) *
        (1 : Matrix (Fin n) (Fin n) R) (σ 1) (σ 3) := by
  rw [commutationTensor_def, subsetOuterProd_4_02_apply, idMatTensor_apply, idMatTensor_apply]
  rfl

/-- Left block contractive product `(ℬ 𝒜)_{j₁…jₖ} = ∑_{i₁,…,iₖ} B_{i₁…iₖ} A_{i₁…iₖ; j₁…jₖ}`
(Section 2, line 533). -/
def leftBlockContract {R : Type*} [CommSemiring R] {k n : ℕ}
    (B : UniformTensor R k n) (A : UniformTensor R (k + k) n) : UniformTensor R k n :=
  fun j ↦ ∑ i : Fin k → Fin n, B i * A (Fin.append i j)

theorem leftBlockContract_def {R : Type*} [CommSemiring R] {k n : ℕ}
    (B : UniformTensor R k n) (A : UniformTensor R (k + k) n) :
    leftBlockContract B A = fun j ↦ ∑ i : Fin k → Fin n, B i * A (Fin.append i j) := by rfl

@[simp, grind =] theorem leftBlockContract_apply {R : Type*} [CommSemiring R] {k n : ℕ}
    (B : UniformTensor R k n) (A : UniformTensor R (k + k) n) (j : Fin k → Fin n) :
    leftBlockContract B A j = ∑ i : Fin k → Fin n, B i * A (Fin.append i j) := by rfl

/-- Right action of the commutation tensor `𝒦ₙ X = X` (Section 2, line 531). -/
theorem blockContract_commutationTensor {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    matrixTensorEquiv R n
      (blockContract (commutationTensor R n) ((matrixTensorEquiv R n).symm X)) = X := by
  ext i j
  rw [matrixTensorEquiv_apply, blockContract_apply, sum_finTwoArrow_eq]
  have hterm : ∀ a b : Fin n,
      commutationTensor R n (Fin.append ![i, j] ![a, b]) *
        (matrixTensorEquiv R n).symm X ![a, b] =
      if i = a ∧ j = b then X a b else 0 := by
    intro a b
    have happ : (Fin.append ![i, j] ![a, b] : Fin (2 + 2) → Fin n) = ![i, j, a, b] := by
      ext r; fin_cases r <;> rfl
    rw [happ, commutationTensor_apply, matrixTensorEquiv_symm_apply]
    change (1 : Matrix (Fin n) (Fin n) R) i a * (1 : Matrix (Fin n) (Fin n) R) j b * X a b = _
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all
  simp_rw [hterm]
  simp [ite_and]

/-- Left action of the commutation tensor `X 𝒦ₙ = X` (Section 2, line 531). -/
theorem leftBlockContract_commutationTensor {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    matrixTensorEquiv R n
      (leftBlockContract ((matrixTensorEquiv R n).symm X) (commutationTensor R n)) = X := by
  ext i j
  rw [matrixTensorEquiv_apply, leftBlockContract_apply, sum_finTwoArrow_eq]
  have hterm : ∀ a b : Fin n,
      (matrixTensorEquiv R n).symm X ![a, b] *
        commutationTensor R n (Fin.append ![a, b] ![i, j]) =
      if a = i ∧ b = j then X a b else 0 := by
    intro a b
    have happ : (Fin.append ![a, b] ![i, j] : Fin (2 + 2) → Fin n) = ![a, b, i, j] := by
      ext r; fin_cases r <;> rfl
    rw [happ, commutationTensor_apply, matrixTensorEquiv_symm_apply]
    change X a b * ((1 : Matrix (Fin n) (Fin n) R) a i * (1 : Matrix (Fin n) (Fin n) R) b j) = _
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all
  simp_rw [hterm]
  simp [ite_and]

/-! ### 3. Grassmann permutations, Lemma 3.8 (`le3-8`), Lemma 2.10 (`le2-10`), and contraction -/

/-- Permuting the vector family multiplies its Grassmann tensor by the permutation sign. -/
theorem grassmannTensor_comp_perm {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) (τ : Equiv.Perm (Fin m)) :
    grassmannTensor (v ∘ τ) = (Equiv.Perm.sign τ : ℤ) • grassmannTensor v := by
  ext η
  rw [Pi.smul_apply, grassmannTensor_eq_det, grassmannTensor_eq_det]
  have hmat : (Matrix.of fun i j ↦ (v ∘ τ) i (η j)) =
      (Matrix.of fun i j ↦ v i (η j)).submatrix τ id := rfl
  rw [hmat, Matrix.det_permute, zsmul_eq_mul]

/-- A Grassmann tensor vanishes whenever two input vectors coincide. -/
theorem grassmannTensor_eq_zero_of_eq {R : Type*} [CommRing R] {m n : ℕ}
    {v : Fin m → Fin n → R} {i j : Fin m} (hij : i ≠ j) (hv : v i = v j) :
    grassmannTensor v = 0 := by
  ext η
  rw [grassmannTensor_eq_det, Pi.zero_apply]
  exact Matrix.det_zero_of_row_eq hij (by ext k; exact congr_fun hv (η k))

/-- The subwedge family `α^{(k)} = ⋀_{j ≠ k} v_j` (`\label{eq3-11}`) of `r`-order Grassmann
tensors obtained by deleting one vector from `v : Fin (r + 1) → Fin n → R`. -/
def subwedgeFamily {R : Type*} [CommRing R] {r n : ℕ}
    (v : Fin (r + 1) → Fin n → R) (k : Fin (r + 1)) : UniformTensor R r n :=
  grassmannTensor (v ∘ k.succAbove)

theorem subwedgeFamily_def {R : Type*} [CommRing R] {r n : ℕ}
    (v : Fin (r + 1) → Fin n → R) (k : Fin (r + 1)) :
    subwedgeFamily v k = grassmannTensor (v ∘ k.succAbove) := by rfl

@[simp, grind =] theorem subwedgeFamily_apply {R : Type*} [CommRing R] {r n : ℕ}
    (v : Fin (r + 1) → Fin n → R) (k : Fin (r + 1)) (η : Fin r → Fin n) :
    subwedgeFamily v k η = grassmannTensor (v ∘ k.succAbove) η := by rfl

/-- Wedging `α^{(k)}` with the deleted vector `v_k` recovers `± v₁ ∧ ⋯ ∧ v_{r+1}`
(`\label{eq3-15}`, second identity). -/
theorem tensorWedge_subwedgeFamily_self {R : Type*} [CommRing R] {r n : ℕ}
    (v : Fin (r + 1) → Fin n → R) (k : Fin (r + 1)) :
    tensorWedge (subwedgeFamily v k) (vecToTensor1 (v k)) =
      (-1 : ℤ) ^ (r - (k : ℕ)) • grassmannTensor v := by
  rw [subwedgeFamily_def, ← grassmannTensor_one (v k), tensorWedge_grassmannTensor]
  let τ : Equiv.Perm (Fin (r + 1)) :=
    shufflePerm ({k}ᶜ : Finset (Fin (r + 1))) (card_compl_singleton k)
  have hcomp : Fin.append (v ∘ k.succAbove) ![v k] = v ∘ τ := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Fin.append_left, Function.comp_apply, τ, shufflePerm_castAdd,
        orderEmbOfFin_compl_singleton]
    · fin_cases b
      simp only [Fin.append_right, Function.comp_apply, τ, shufflePerm_natAdd]
      change (![v k] : Fin 1 → Fin n → R) 0 _ =
        v (({k}ᶜ : Finset (Fin (r + 1)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (card_compl_singleton k)) 0) _
      rw [orderEmbOfFin_compl_compl_singleton]
      rfl
  rw [hcomp, grassmannTensor_comp_perm, sign_shufflePerm_compl_singleton]

/-- Wedging `α^{(k)}` with any other vector `v_{k'}` (`k' ≠ k`) gives `0` (`\label{eq3-15}`). -/
theorem tensorWedge_subwedgeFamily_of_ne {R : Type*} [CommRing R] {r n : ℕ}
    (v : Fin (r + 1) → Fin n → R) {k k' : Fin (r + 1)} (hkk' : k ≠ k') :
    tensorWedge (subwedgeFamily v k) (vecToTensor1 (v k')) = 0 := by
  rw [subwedgeFamily_def, ← grassmannTensor_one (v k'), tensorWedge_grassmannTensor]
  rcases Fin.exists_succAbove_eq hkk'.symm with ⟨j, hj⟩
  refine grassmannTensor_eq_zero_of_eq
    (i := Fin.castAdd 1 j) (j := Fin.natAdd r 0) ?_ ?_
  · intro h
    have hval := congr_arg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at hval
    omega
  · simp [Fin.append_left, Fin.append_right, hj]

/-- Lemma 3.8 (`\label{le3-8}`, `\label{eq3-11}`–`\label{eq3-15}`): if `v₁, …, v_{r+1} ∈ Rⁿ` are
linearly independent over an integral domain `R`, then the subwedge family
`α^{(k)} = ⋀_{j ≠ k} v_j` is linearly independent over `R`. -/
theorem subwedgeFamily_linearIndependent {R : Type*} [CommRing R] [IsDomain R] {r n : ℕ}
    {v : Fin (r + 1) → Fin n → R} (hv : LinearIndependent R v) :
    LinearIndependent R (subwedgeFamily v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k₀
  have hw := congr_arg (fun T ↦ tensorWedge T (vecToTensor1 (v k₀))) hc
  rw [tensorWedge_zero_left, tensorWedge_sum_left] at hw
  simp_rw [tensorWedge_smul_left] at hw
  rw [Finset.sum_eq_single k₀] at hw
  · rw [tensorWedge_subwedgeFamily_self] at hw
    have hne : grassmannTensor v ≠ 0 := (grassmannTensor_ne_zero_iff_linearIndependent v).mpr hv
    rcases Function.ne_iff.mp hne with ⟨η, hη⟩
    have h0 := congr_fun hw η
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zsmul_eq_mul] at h0
    have hsign : (((-1 : ℤ) ^ (r - (k₀ : ℕ)) : ℤ) : R) ≠ 0 := by
      rcases neg_one_pow_eq_or ℤ (r - (k₀ : ℕ)) with h1 | h1 <;> rw [h1] <;> simp
    have hprod : c k₀ * (((-1 : ℤ) ^ (r - (k₀ : ℕ)) : ℤ) : R) = 0 := by
      have h0' : (c k₀ * (((-1 : ℤ) ^ (r - (k₀ : ℕ)) : ℤ) : R)) *
          grassmannTensor v η = 0 := by
        simpa [mul_assoc] using h0
      exact (mul_eq_zero.mp h0').resolve_right hη
    exact (mul_eq_zero.mp hprod).resolve_right hsign
  · intro k _ hk
    rw [tensorWedge_subwedgeFamily_of_ne v hk, smul_zero]
  · intro h; exact (h (Finset.mem_univ k₀)).elim

/-- Subset-indexed version of Lemma 3.8 matching `\label{eq3-10}`: the `r`-subwedges indexed by
`r`-element subsets `s ⊂ Fin (r + 1)` are linearly independent over `R`. -/
theorem gammaSubwedge_linearIndependent {R : Type*} [CommRing R] [IsDomain R] {r n : ℕ}
    {v : Fin (r + 1) → Fin n → R} (hv : LinearIndependent R v) :
    LinearIndependent R
      (fun s : {s : Finset (Fin (r + 1)) // s.card = r} ↦
        grassmannTensor (fun j : Fin r ↦ v (s.1.orderEmbOfFin s.2 j))) := by
  let e : Fin (r + 1) ≃ {s : Finset (Fin (r + 1)) // s.card = r} :=
    { toFun := fun k ↦ ⟨{k}ᶜ, card_compl_singleton k⟩
      invFun := fun s ↦ (Finset.card_eq_one.mp (card_compl_of_card_eq s.2)).choose
      left_inv := fun k ↦ by
        have hspec :=
          (Finset.card_eq_one.mp (card_compl_of_card_eq (card_compl_singleton k))).choose_spec
        have hspec' : ({k} : Finset (Fin (r + 1))) =
            {(Finset.card_eq_one.mp (card_compl_of_card_eq (card_compl_singleton k))).choose} := by
          simpa only [compl_compl] using hspec
        exact (Finset.singleton_injective hspec').symm
      right_inv := fun s ↦ by
        apply Subtype.ext
        have hspec := (Finset.card_eq_one.mp (card_compl_of_card_eq s.2)).choose_spec
        simpa using congr_arg Compl.compl hspec.symm }
  have hcomp :
      (fun s : {s : Finset (Fin (r + 1)) // s.card = r} ↦
        grassmannTensor (fun j : Fin r ↦ v (s.1.orderEmbOfFin s.2 j))) ∘ e =
      subwedgeFamily v := by
    ext k η
    simp only [Function.comp_apply, subwedgeFamily_apply]
    congr 1
    ext j
    change v (({k}ᶜ : Finset (Fin (r + 1))).orderEmbOfFin (card_compl_singleton k) j) _ =
      v (k.succAbove j) _
    rw [orderEmbOfFin_compl_singleton]
  exact (linearIndependent_equiv e).mp (hcomp.symm ▸ subwedgeFamily_linearIndependent hv)

/-- Lemma 2.10 (`\label{le2-10}`): if `α, β, γ : Fin n → R` are linearly independent over an
integral domain `R`, then `α ∧ β, β ∧ γ, γ ∧ α` are linearly independent. -/
theorem grassmannTensor_two_cyclic_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {α β γ : Fin n → R} (h : LinearIndependent R ![α, β, γ]) :
    LinearIndependent R
      ![grassmannTensor ![α, β], grassmannTensor ![β, γ], grassmannTensor ![γ, α]] := by
  have hsub := subwedgeFamily_linearIndependent h
  rw [Fintype.linearIndependent_iff] at hsub ⊢
  intro c hc
  have h0 : subwedgeFamily ![α, β, γ] 0 = grassmannTensor ![β, γ] := by
    rw [subwedgeFamily_def]; congr 1
  have h1 : subwedgeFamily ![α, β, γ] 1 = -grassmannTensor ![γ, α] := by
    rw [subwedgeFamily_def]
    have hperm : (![α, β, γ] ∘ (1 : Fin 3).succAbove) = ![γ, α] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext k i
      fin_cases k <;> rfl
    rw [hperm, grassmannTensor_comp_perm]
    simp
  have h2 : subwedgeFamily ![α, β, γ] 2 = grassmannTensor ![α, β] := by
    rw [subwedgeFamily_def]; congr 1; ext k; fin_cases k <;> rfl
  have hsum : ∑ k : Fin 3, (![c 1, -c 2, c 0] : Fin 3 → R) k •
      subwedgeFamily ![α, β, γ] k = 0 := by
    rw [Fin.sum_univ_three] at hc ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, smul_neg, neg_smul, neg_neg] at hc ⊢
    rw [← hc]
    abel
  have hzero := hsub ![c 1, -c 2, c 0] hsum
  intro k
  fin_cases k
  · exact hzero 2
  · exact hzero 0
  · exact neg_eq_zero.mp (hzero 1)

/-- Last-mode contractive expansion of a Grassmann tensor (Section 3, Theorems 3.2 and 3.9):
`(v₁ ∧ ⋯ ∧ v_{r+1}) x = ∑_{k=1}^{r+1} (-1)^{r+1-k} (v_k · x) α^{(k)}`. -/
theorem lastModeVecContract_grassmannTensor {R : Type*} [CommRing R] {r n : ℕ}
    (v : Fin (r + 1) → Fin n → R) (x : Fin n → R) :
    lastModeVecContract (grassmannTensor v) x =
      ∑ k : Fin (r + 1), (-1 : ℤ) ^ (r - (k : ℕ)) • ((v k ⬝ᵥ x) • subwedgeFamily v k) := by
  ext σ
  rw [lastModeVecContract_apply, Finset.sum_apply]
  have hdet : ∀ j : Fin n,
      grassmannTensor v (Fin.snoc σ j) =
        ∑ k : Fin (r + 1), (-1 : R) ^ ((k : ℕ) + r) * v k j * subwedgeFamily v k σ := by
    intro j
    rw [grassmannTensor_eq_det, Matrix.det_succ_column _ (Fin.last r)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.of_apply, Fin.val_last, Fin.snoc_last]
    congr 1
    rw [subwedgeFamily_apply, grassmannTensor_eq_det]
    congr 1
    ext a b
    simp [Matrix.submatrix_apply, Fin.succAbove_last]
  simp_rw [hdet, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, dotProduct]
  have hsign : (-1 : R) ^ ((k : ℕ) + r) = (((-1 : ℤ) ^ (r - (k : ℕ)) : ℤ) : R) := by
    have hk : (k : ℕ) + r = (r - (k : ℕ)) + 2 * (k : ℕ) := by omega
    rw [hk, pow_add, pow_mul]
    simp
  rw [hsign]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Specialization of `lastModeVecContract_grassmannTensor` to three vectors (`\label{eqt3-4}`):
`(α₁ ∧ α₂ ∧ α₃) x = (α₃ · x) (α₁ ∧ α₂) + (α₁ · x) (α₂ ∧ α₃) + (α₂ · x) (α₃ ∧ α₁)`. -/
theorem lastModeVecContract_grassmannTensor_three {R : Type*} [CommRing R] {n : ℕ}
    (α₁ α₂ α₃ x : Fin n → R) :
    lastModeVecContract (grassmannTensor ![α₁, α₂, α₃]) x =
      (α₃ ⬝ᵥ x) • grassmannTensor ![α₁, α₂] +
        (α₁ ⬝ᵥ x) • grassmannTensor ![α₂, α₃] +
        (α₂ ⬝ᵥ x) • grassmannTensor ![α₃, α₁] := by
  rw [lastModeVecContract_grassmannTensor, Fin.sum_univ_three]
  have h0 : subwedgeFamily ![α₁, α₂, α₃] 0 = grassmannTensor ![α₂, α₃] := by
    rw [subwedgeFamily_def]; congr 1
  have h1 : subwedgeFamily ![α₁, α₂, α₃] 1 = -grassmannTensor ![α₃, α₁] := by
    rw [subwedgeFamily_def]
    have hperm : (![α₁, α₂, α₃] ∘ (1 : Fin 3).succAbove) =
        ![α₃, α₁] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext k i
      fin_cases k <;> rfl
    rw [hperm, grassmannTensor_comp_perm]
    simp
  have h2 : subwedgeFamily ![α₁, α₂, α₃] 2 = grassmannTensor ![α₁, α₂] := by
    rw [subwedgeFamily_def]; congr 1; ext k; fin_cases k <;> rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, Nat.sub_zero,
    Nat.sub_self, pow_zero, one_smul, neg_one_sq, smul_neg]
  norm_num
  abel

end Papers.arxiv_2208_11023
