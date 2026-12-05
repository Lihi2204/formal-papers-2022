module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.GeneralizedCharPoly

import Mathlib.GroupTheory.Perm.Fin

/-!
# Deterministic Signed-Permutation Averaging for Stacked Minors

This module proves the deterministic $\mathcal{SPM}$-averaging identity `avg_spm_minorSumCoeff`
for stacked minor sums `minorSumCoeff (A + Q₁ C R) (B + Q₂ D R) r s` averaged uniformly over
$(Q_1, Q_2, R) \in \mathcal{SPM}_{n_1} \times \mathcal{SPM}_{n_2} \times \mathcal{SPM}_k$,
supporting Section 4.1 of Adam W. Marcus, *Finite Free Point Processes*
(`arXiv:2205.00495v1`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2205_00495.avg_spm_minorSumCoeff`

## Source correspondence
Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
`\label{thm:lg}`: `avg_spm_minorSumCoeff`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open scoped Matrix Nat

private def signedPermLeftEquiv (n : ℕ) :
    SignedPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun g := (g.perm.symm, fun i ↦ g.sign (g.perm.symm i))
  invFun p := ⟨p.1.symm, fun k ↦ p.2 (p.1.symm k)⟩
  left_inv g := SignedPerm.ext (by simp) (funext fun k ↦ by simp)
  right_inv p := Prod.ext (by simp) (funext fun r ↦ by simp)

private def signedPermRightEquiv (k : ℕ) :
    SignedPerm k ≃ Equiv.Perm (Fin k) × (Fin k → Bool) where
  toFun h := (h.perm, h.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem signedPermMatrix_mul_left_right {n k : ℕ}
    (g : SignedPerm n) (h : SignedPerm k) (M : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (j : Fin k) :
    (signedPermMatrix g * M * signedPermMatrix h) i j =
      rademacherSign (g.sign (g.perm.symm i)) * rademacherSign (h.sign j) *
        M (g.perm.symm i) (h.perm j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (h.perm j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (g.perm.symm i)]
    · simp only [signedPermMatrix_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one,
        rademacherSign_apply]; ring
    · intro a _ ha
      have hga : g.perm a ≠ i := fun h0 ↦ ha (by rw [← h0, Equiv.symm_apply_apply])
      simp [signedPermMatrix_apply, hga]
    · intro abs; exact absurd (Finset.mem_univ _) abs
  · intro b _ hb; simp [signedPermMatrix_apply, hb.symm]
  · intro abs; exact absurd (Finset.mem_univ _) abs

private theorem sum_rademacherSign_prod_mul_prod {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (emb : ι ↪ α) (S S' : Finset ι) :
    (∑ s : α → Bool,
      (∏ i ∈ S, rademacherSign (s (emb i))) * (∏ i ∈ S', rademacherSign (s (emb i)))) =
      if S = S' then (2 : ℝ) ^ Fintype.card α else 0 := by
  classical
  split_ifs with hSS'
  · subst hSS'
    have h1 : ∀ s : α → Bool,
        (∏ i ∈ S, rademacherSign (s (emb i))) * (∏ i ∈ S, rademacherSign (s (emb i))) = 1 :=
      fun s ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ ↦ by cases s (emb i) <;> simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · have hex : ∃ i₀ : ι, (i₀ ∈ S ∧ i₀ ∉ S') ∨ (i₀ ∈ S' ∧ i₀ ∉ S) := by
      by_contra hnot; apply hSS'; ext i
      exact ⟨fun hi ↦ by by_contra hi'; exact hnot ⟨i, .inl ⟨hi, hi'⟩⟩,
        fun hi' ↦ by by_contra hi; exact hnot ⟨i, .inr ⟨hi', hi⟩⟩⟩
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_involution (fun s _ ↦ Function.update s (emb i₀) (!(s (emb i₀)))) ?_ ?_ ?_ ?_
    · intro s _
      have hflip : ∀ T : Finset ι,
          (∏ i ∈ T, rademacherSign (Function.update s (emb i₀) (!(s (emb i₀))) (emb i))) =
            if i₀ ∈ T then -∏ i ∈ T, rademacherSign (s (emb i))
            else ∏ i ∈ T, rademacherSign (s (emb i)) := fun T ↦ by
        split_ifs with hiT
        · rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT]
          have hhead : rademacherSign (Function.update s (emb i₀) (!(s (emb i₀))) (emb i₀)) =
              -rademacherSign (s (emb i₀)) := by
            rw [Function.update_self]; cases s (emb i₀) <;> simp
          have htail : (∏ i ∈ T.erase i₀,
              rademacherSign (Function.update s (emb i₀) (!(s (emb i₀))) (emb i))) =
              ∏ i ∈ T.erase i₀, rademacherSign (s (emb i)) := Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne fun heq ↦ (Finset.mem_erase.mp hi).1 (emb.injective heq)]
          rw [hhead, htail, neg_mul]
        · exact Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne fun heq ↦ hiT (by rw [← emb.injective heq]; exact hi)]
      rw [hflip S, hflip S']
      rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · intro s _ _ h
      have hk := congr_fun h (emb i₀); rw [Function.update_self] at hk
      cases hs : s (emb i₀) <;> simp [hs] at hk
    · intro s _; exact Finset.mem_univ _
    · intro s _; ext a; by_cases ha : a = emb i₀ <;> simp [ha, Function.update_of_ne]

private theorem exists_perm_image_eq_of_card_eq {n : ℕ} {s t : Finset (Fin n)}
    (hst : s.card = t.card) : ∃ τ : Equiv.Perm (Fin n), s.image τ = t := by
  classical
  let e₁ : s ≃ t := Finset.equivOfCardEq hst
  have hc : sᶜ.card = tᶜ.card := by simp [Finset.card_compl, hst]
  let e₂ : {x : Fin n // x ∉ s} ≃ {x : Fin n // x ∉ t} :=
    (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)).trans
      ((Finset.equivOfCardEq hc).trans (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl)))
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ t)))
  have hτ_mem : ∀ x (hx : x ∈ s), τ x = (e₁ ⟨x, hx⟩).1 := fun x hx ↦ by
    have hsymm : (Equiv.sumCompl (· ∈ s)).symm x = Sum.inl ⟨x, hx⟩ := by
      rw [Equiv.symm_apply_eq, Equiv.sumCompl_apply_inl]
    dsimp [τ]; rw [hsymm]; simp
  refine ⟨τ, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; rw [hτ_mem x hx]; exact (e₁ ⟨x, hx⟩).2
  · refine Finset.mem_image.mpr ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    rw [hτ_mem _ (e₁.symm ⟨y, hy⟩).2]; simp

private theorem sum_perm_image_eq {n c : ℕ} (u : Finset (Fin n)) (hu : u.card = c)
    (f : Finset (Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), f (u.image σ)) =
      ((n ! : ℝ) / (n.choose c : ℝ)) * ∑ v ∈ Finset.univ.powersetCard c, f v := by
  classical
  have hc : c ≤ n := hu ▸ (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ u.image σ = u
  have hτ : ∀ v ∈ Finset.univ.powersetCard c, ∃ τ : Equiv.Perm (Fin n), u.image τ = v :=
    fun v hv ↦ exists_perm_image_eq_of_card_eq (hu.trans (Finset.mem_powersetCard.mp hv).2.symm)
  let τfn : Finset (Fin n) → Equiv.Perm (Fin n) := fun v ↦
    if hv : v ∈ Finset.univ.powersetCard c then (hτ v hv).choose else 1
  have hτfn : ∀ v ∈ Finset.univ.powersetCard c, u.image (τfn v) = v := fun v hv ↦ by
    dsimp only [τfn]; rw [dite_eq_left hv]; exact (hτ v hv).choose_spec
  have hfiber : ∀ g : Finset (Fin n) → ℝ, (∑ σ : Equiv.Perm (Fin n), g (u.image σ)) =
      (S.card : ℝ) * ∑ v ∈ Finset.univ.powersetCard c, g v := fun g ↦ by
    have hbij : (∑ σ : Equiv.Perm (Fin n), g (u.image σ)) =
        ∑ p ∈ Finset.univ.powersetCard c ×ˢ S, g p.1 := by
      refine (Finset.sum_bij (fun p _ ↦ τfn p.1 * p.2) (fun _ _ ↦ Finset.mem_univ _)
        ?_ ?_ ?_).symm
      · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_product] at hp₁ hp₂
        have himg : ∀ p ∈ Finset.univ.powersetCard c ×ˢ S, u.image (τfn p.1 * p.2) = p.1 :=
          fun p hp ↦ by
            rw [Finset.mem_product] at hp
            rw [Equiv.Perm.coe_mul, ← Finset.image_image, (Finset.mem_filter.mp hp.2).2,
              hτfn p.1 hp.1]
        have hp1 : p₁.1 = p₂.1 := by
          rw [← himg p₁ (Finset.mem_product.mpr hp₁), ← himg p₂ (Finset.mem_product.mpr hp₂), heq]
        exact Prod.ext hp1 (by rw [hp1] at heq; exact mul_left_cancel heq)
      · intro σ _
        have hv : u.image σ ∈ Finset.univ.powersetCard c := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ σ.injective).trans hu⟩
        let τ₀ := τfn (u.image σ)
        refine ⟨(u.image σ, τ₀⁻¹ * σ), Finset.mem_product.mpr
          ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, mul_inv_cancel_left _ _⟩
        rw [Equiv.Perm.coe_mul, ← Finset.image_image, ← hτfn (u.image σ) hv, Finset.image_image]
        ext x; simp [τ₀]
      · intro p hp; rw [Finset.mem_product] at hp
        rw [Equiv.Perm.coe_mul, ← Finset.image_image, (Finset.mem_filter.mp hp.2).2,
          hτfn p.1 hp.1]
    rw [hbij, Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_card : (n ! : ℝ) = (S.card : ℝ) * (n.choose c : ℝ) := by
    simpa [Finset.card_powersetCard, Fintype.card_perm, Fintype.card_fin] using
      hfiber (fun _ ↦ (1 : ℝ))
  rw [hfiber f, hS_card]
  field_simp [(Nat.cast_pos.mpr (Nat.choose_pos hc)).ne']

private theorem sum_perm_filter_mem_compl {n : ℕ} {R : Type*} [CommRing R] (u : Finset (Fin n))
    (F G : Fin n → Fin n → R) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ u, π i ∈ u),
        (Equiv.Perm.sign π : R) * (∏ i ∈ uᶜ, F i (π i)) * (∏ i ∈ u, G i (π i))) =
      ((Matrix.of F).submatrix (Subtype.val : ↥uᶜ → Fin n) (Subtype.val : ↥uᶜ → Fin n)).det *
        ((Matrix.of G).submatrix (Subtype.val : ↥u → Fin n) (Subtype.val : ↥u → Fin n)).det := by
  classical
  let e : ↥uᶜ ⊕ ↥u ≃ Fin n :=
    (Equiv.sumComm ↥uᶜ ↥u).trans
      (Equiv.sumCongr (Equiv.refl ↥u) (Equiv.subtypeEquivRight (by simp)) |>.trans
        (Equiv.sumCompl (· ∈ u)))
  have he_inl : ∀ i : ↥uᶜ, e (Sum.inl i) = i.1 := fun i ↦ by
    simp [e, Equiv.sumCompl_apply_inr]
  have he_inr : ∀ i : ↥u, e (Sum.inr i) = i.1 := fun i ↦ by
    simp [e, Equiv.sumCompl_apply_inl]
  have he_symm_inl : ∀ {x} (hx : x ∈ uᶜ), e.symm x = Sum.inl ⟨x, hx⟩ :=
    fun hx ↦ by rw [Equiv.symm_apply_eq, he_inl]
  have he_symm_inr : ∀ {x} (hx : x ∈ u), e.symm x = Sum.inr ⟨x, hx⟩ :=
    fun hx ↦ by rw [Equiv.symm_apply_eq, he_inr]
  have hbij :
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ u, π i ∈ u),
        (Equiv.Perm.sign π : R) * (∏ i ∈ uᶜ, F i (π i)) * (∏ i ∈ u, G i (π i))) =
        ∑ p : Equiv.Perm ↥uᶜ × Equiv.Perm ↥u,
          ((Equiv.Perm.sign p.1 : R) * ∏ i : ↥uᶜ, F i.1 (p.1 i).1) *
            ((Equiv.Perm.sign p.2 : R) * ∏ i : ↥u, G i.1 (p.2 i).1) := by
    refine (Finset.sum_bij (fun p _ ↦ e.permCongr (Equiv.Perm.sumCongr p.1 p.2))
      ?_ ?_ ?_ ?_).symm
    · intro p _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      rw [Equiv.permCongr_apply, he_symm_inr hi, Equiv.Perm.sumCongr_apply, Sum.map_inr, he_inr]
      exact (p.2 ⟨i, hi⟩).2
    · intro p₁ _ p₂ _ heq
      have h1 := Equiv.Perm.ext_iff.mp heq
      refine Prod.ext (Equiv.Perm.ext fun i ↦ Subtype.ext ?_)
        (Equiv.Perm.ext fun i ↦ Subtype.ext ?_)
      · simpa [Equiv.permCongr_apply, he_symm_inl i.2, Equiv.Perm.sumCongr_apply, he_inl] using
          h1 i.1
      · simpa [Equiv.permCongr_apply, he_symm_inr i.2, Equiv.Perm.sumCongr_apply, he_inr] using
          h1 i.1
    · intro π hπ
      have hmem : ∀ i ∈ u, π i ∈ u := (Finset.mem_filter.mp hπ).2
      have himg : u.image π = u := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hmem) (by rw [Finset.card_image_of_injective _ π.injective])
      have hiff_u : ∀ x, π x ∈ u ↔ x ∈ u := fun x ↦ ⟨fun hx ↦ by
        rw [← himg, Finset.mem_image] at hx; obtain ⟨j, hj, hji⟩ := hx
        exact (π.injective hji) ▸ hj, hmem x⟩
      have hiff_c : ∀ x, π x ∈ uᶜ ↔ x ∈ uᶜ := fun x ↦ by
        simp only [Finset.mem_compl]; exact (hiff_u x).not
      refine ⟨(π.subtypePerm hiff_c, π.subtypePerm hiff_u), Finset.mem_univ _, Equiv.Perm.ext
        fun x ↦ ?_⟩
      by_cases hx : x ∈ u
      · rw [Equiv.permCongr_apply, he_symm_inr hx, Equiv.Perm.sumCongr_apply, Sum.map_inr,
          he_inr]; rfl
      · rw [Equiv.permCongr_apply, he_symm_inl (Finset.mem_compl.mpr hx),
          Equiv.Perm.sumCongr_apply, Sum.map_inl, he_inl]; rfl
    · intro p _
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
      have hu1 : (∏ i ∈ uᶜ, F i (e.permCongr (Equiv.Perm.sumCongr p.1 p.2) i)) =
          ∏ i : ↥uᶜ, F i.1 (p.1 i).1 := by
        rw [← Finset.prod_coe_sort uᶜ]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Equiv.permCongr_apply, he_symm_inl i.2, Equiv.Perm.sumCongr_apply, Sum.map_inl,
            he_inl]
      have hu2 : (∏ i ∈ u, G i (e.permCongr (Equiv.Perm.sumCongr p.1 p.2) i)) =
          ∏ i : ↥u, G i.1 (p.2 i).1 := by
        rw [← Finset.prod_coe_sort u]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Equiv.permCongr_apply, he_symm_inr i.2, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            he_inr]
      rw [hu1, hu2]; ring
  rw [hbij, Fintype.sum_prod_type]; dsimp only
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; congr 1
  · rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
  · rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

private noncomputable def splitLeftPart {r s : ℕ} (S : Finset (Fin (r + s))) : Finset (Fin r) :=
  Finset.univ.filter fun a ↦ finSumFinEquiv (Sum.inl a) ∈ S

private noncomputable def splitRightPart {r s : ℕ} (S : Finset (Fin (r + s))) : Finset (Fin s) :=
  Finset.univ.filter fun b ↦ finSumFinEquiv (Sum.inr b) ∈ S

private theorem mem_splitLeftPart {r s : ℕ} {S : Finset (Fin (r + s))} {a : Fin r} :
    a ∈ splitLeftPart S ↔ finSumFinEquiv (Sum.inl a) ∈ S := by
  simp only [splitLeftPart, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_splitRightPart {r s : ℕ} {S : Finset (Fin (r + s))} {b : Fin s} :
    b ∈ splitRightPart S ↔ finSumFinEquiv (Sum.inr b) ∈ S := by
  simp only [splitRightPart, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def splitPartEquiv {r s : ℕ} :
    Finset (Fin (r + s)) ≃ Finset (Fin r) × Finset (Fin s) where
  toFun S := (splitLeftPart S, splitRightPart S)
  invFun p :=
    p.1.map ⟨fun a ↦ finSumFinEquiv (Sum.inl a), finSumFinEquiv.injective.comp Sum.inl_injective⟩ ∪
      p.2.map ⟨fun b ↦ finSumFinEquiv (Sum.inr b), finSumFinEquiv.injective.comp Sum.inr_injective⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, splitLeftPart,
      splitRightPart, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    · intro hx
      cases h : finSumFinEquiv.symm x with
      | inl a =>
          have hx' : finSumFinEquiv (Sum.inl a) = x := by rw [← h, Equiv.apply_symm_apply]
          exact .inl ⟨a, hx' ▸ hx, hx'⟩
      | inr b =>
          have hx' : finSumFinEquiv (Sum.inr b) = x := by rw [← h, Equiv.apply_symm_apply]
          exact .inr ⟨b, hx' ▸ hx, hx'⟩
  right_inv p := by
    ext x
    · simp only [splitLeftPart, Finset.mem_filter, Finset.mem_univ, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · have h' := Sum.inl.inj (finSumFinEquiv.injective h); rw [← h']; exact ha
        · have h' := finSumFinEquiv.injective h; cases h'
      · intro hx; exact .inl ⟨x, hx, rfl⟩
    · simp only [splitRightPart, Finset.mem_filter, Finset.mem_univ, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · have h' := finSumFinEquiv.injective h; cases h'
        · have h' := Sum.inr.inj (finSumFinEquiv.injective h); rw [← h']; exact hb
      · intro hx; exact .inr ⟨x, hx, rfl⟩

private theorem splitLeftPart_symm {r s : ℕ} (U₁ : Finset (Fin r)) (U₂ : Finset (Fin s)) :
    splitLeftPart (splitPartEquiv.symm (U₁, U₂)) = U₁ :=
  congrArg Prod.fst (splitPartEquiv.right_inv (U₁, U₂))

private theorem splitRightPart_symm {r s : ℕ} (U₁ : Finset (Fin r)) (U₂ : Finset (Fin s)) :
    splitRightPart (splitPartEquiv.symm (U₁, U₂)) = U₂ :=
  congrArg Prod.snd (splitPartEquiv.right_inv (U₁, U₂))

private theorem splitLeftPart_compl {r s : ℕ} (S : Finset (Fin (r + s))) :
    splitLeftPart Sᶜ = (splitLeftPart S)ᶜ := by
  ext a; simp only [splitLeftPart, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and]

private theorem splitRightPart_compl {r s : ℕ} (S : Finset (Fin (r + s))) :
    splitRightPart Sᶜ = (splitRightPart S)ᶜ := by
  ext b; simp only [splitRightPart, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and]

private theorem stackedMinor_eq_det_of_card {n₁ n₂ k r s : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ)
    {I₁ : Finset (Fin n₁)} {I₂ : Finset (Fin n₂)} {K : Finset (Fin k)}
    (hI₁ : I₁.card = r) (hI₂ : I₂.card = s) (hK : K.card = r + s) :
    stackedMinor M₁ M₂ I₁ I₂ K = (stackedMatrix M₁ M₂ I₁ I₂ K hI₁ hI₂ hK).det := by
  subst hI₁ hI₂; rw [stackedMinor_def, dite_eq_left hK.symm]

private noncomputable def splitSumEquiv {r s : ℕ} (S : Finset (Fin (r + s))) :
    ↥(splitLeftPart S) ⊕ ↥(splitRightPart S) ≃ ↥S :=
  Equiv.ofBijective
    (Sum.elim (fun a ↦ ⟨finSumFinEquiv (Sum.inl a.1), mem_splitLeftPart.mp a.2⟩)
      (fun b ↦ ⟨finSumFinEquiv (Sum.inr b.1), mem_splitRightPart.mp b.2⟩))
    ⟨fun u₁ u₂ h ↦ by
      have hv := congrArg Subtype.val h
      cases u₁ with
      | inl a₁ => cases u₂ with
        | inl a₂ =>
            have ha := Sum.inl.inj (finSumFinEquiv.injective hv)
            exact congrArg Sum.inl (Subtype.ext ha)
        | inr b₂ => exact absurd (finSumFinEquiv.injective hv) (by simp)
      | inr b₁ => cases u₂ with
        | inl a₂ => exact absurd (finSumFinEquiv.injective hv) (by simp)
        | inr b₂ =>
            have hb := Sum.inr.inj (finSumFinEquiv.injective hv)
            exact congrArg Sum.inr (Subtype.ext hb),
     fun ⟨x, hx⟩ ↦ by
      cases h : finSumFinEquiv.symm x with
      | inl a =>
          have hx' : finSumFinEquiv (Sum.inl a) = x := by rw [← h, Equiv.apply_symm_apply]
          exact ⟨Sum.inl ⟨a, mem_splitLeftPart.mpr (hx'.symm ▸ hx)⟩, Subtype.ext hx'⟩
      | inr b =>
          have hx' : finSumFinEquiv (Sum.inr b) = x := by rw [← h, Equiv.apply_symm_apply]
          exact ⟨Sum.inr ⟨b, mem_splitRightPart.mpr (hx'.symm ▸ hx)⟩, Subtype.ext hx'⟩⟩

private theorem card_splitLeft_add_splitRight {r s : ℕ} (S : Finset (Fin (r + s))) :
    (splitLeftPart S).card + (splitRightPart S).card = S.card := by
  have hc := Fintype.card_congr (splitSumEquiv S)
  simpa [Fintype.card_sum, Fintype.card_coe] using hc

private noncomputable def orderEmbImageEquiv {N c : ℕ} {I : Finset (Fin N)} (hI : I.card = c)
    (U : Finset (Fin c)) : Fin (U.image (I.orderEmbOfFin hI)).card ≃ ↥U :=
  let I' := U.image (I.orderEmbOfFin hI)
  let eSub : ↥U ≃ ↥I' :=
    { toFun := fun a ↦ ⟨I.orderEmbOfFin hI a.1, Finset.mem_image_of_mem _ a.2⟩
      invFun := fun x ↦ ⟨(I.orderIsoOfFin hI).toEquiv.symm ⟨x.1, by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2
        rw [← ha]; exact Finset.orderEmbOfFin_mem _ _ _⟩, by
        obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp x.2
        have hxI : x.1 ∈ I := hax ▸ Finset.orderEmbOfFin_mem _ _ _
        let zx : ↥I := ⟨x.1, hxI⟩
        have heq : (I.orderIsoOfFin hI).toEquiv ((I.orderIsoOfFin hI).toEquiv.symm zx) = zx :=
          Equiv.apply_symm_apply (I.orderIsoOfFin hI).toEquiv zx
        have hsub : (I.orderIsoOfFin hI).toEquiv.symm zx = a := by
          apply (I.orderIsoOfFin hI).toEquiv.injective; apply Subtype.ext
          exact (congrArg Subtype.val heq).trans hax.symm
        rwa [hsub]⟩
      left_inv := fun a ↦ Subtype.ext (by
        have haI : I.orderEmbOfFin hI a.1 ∈ I := Finset.orderEmbOfFin_mem _ _ _
        let za : ↥I := ⟨I.orderEmbOfFin hI a.1, haI⟩
        have heq : (I.orderIsoOfFin hI).toEquiv ((I.orderIsoOfFin hI).toEquiv.symm za) = za :=
          Equiv.apply_symm_apply (I.orderIsoOfFin hI).toEquiv za
        exact (I.orderEmbOfFin hI).injective (congrArg Subtype.val heq))
      right_inv := fun x ↦ Subtype.ext (by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2
        let zx : ↥I := ⟨x.1, ha ▸ Finset.orderEmbOfFin_mem _ _ _⟩
        exact congrArg (Subtype.val : ↥I → Fin N)
          (Equiv.apply_symm_apply (I.orderIsoOfFin hI).toEquiv zx)) }
  (I'.orderIsoOfFin rfl).toEquiv.trans eSub.symm

private theorem orderEmbImageEquiv_apply {N c : ℕ} {I : Finset (Fin N)} (hI : I.card = c)
    (U : Finset (Fin c)) (x : Fin (U.image (I.orderEmbOfFin hI)).card) :
    I.orderEmbOfFin hI (orderEmbImageEquiv hI U x).1 =
      (U.image (I.orderEmbOfFin hI)).orderEmbOfFin rfl x := by
  let I' := U.image (I.orderEmbOfFin hI)
  have hxI' : (I'.orderEmbOfFin rfl x) ∈ I' := Finset.orderEmbOfFin_mem I' rfl x
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxI'
  let zx : ↥I := ⟨I'.orderEmbOfFin rfl x, ha ▸ Finset.orderEmbOfFin_mem _ _ _⟩
  exact congrArg (Subtype.val : ↥I → Fin N)
    (Equiv.apply_symm_apply (I.orderIsoOfFin hI).toEquiv zx)

private theorem det_submatrix_stackedMinor_sq {n₁ n₂ k r s : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ)
    {I₁ : Finset (Fin n₁)} {I₂ : Finset (Fin n₂)} {K : Finset (Fin k)}
    (hI₁ : I₁.card = r) (hI₂ : I₂.card = s) (hK : K.card = r + s)
    (S T : Finset (Fin (r + s))) (hST : S.card = T.card) (eCol : ↥S ≃ ↥T) :
    ((Matrix.of fun (a b : ↥S) ↦
        stackedMatrix M₁ M₂ I₁ I₂ K hI₁ hI₂ hK a.1 (eCol b).1).det) ^ 2 =
      (stackedMinor M₁ M₂ ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
        ((splitRightPart S).image (I₂.orderEmbOfFin hI₂)) (T.image (K.orderEmbOfFin hK))) ^ 2 := by
  classical
  let I₁' := (splitLeftPart S).image (I₁.orderEmbOfFin hI₁)
  let I₂' := (splitRightPart S).image (I₂.orderEmbOfFin hI₂)
  let K' := T.image (K.orderEmbOfFin hK)
  have hsum_card : I₁'.card + I₂'.card = K'.card := by
    rw [Finset.card_image_of_injective _ (I₁.orderEmbOfFin hI₁).injective,
      Finset.card_image_of_injective _ (I₂.orderEmbOfFin hI₂).injective,
      Finset.card_image_of_injective _ (K.orderEmbOfFin hK).injective,
      card_splitLeft_add_splitRight, hST]
  let e₁ := orderEmbImageEquiv hI₁ (splitLeftPart S)
  let e₂ := orderEmbImageEquiv hI₂ (splitRightPart S)
  let eRow : Fin (I₁'.card + I₂'.card) ≃ ↥S :=
    finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans (splitSumEquiv S))
  let eK : Fin (I₁'.card + I₂'.card) ≃ ↥T :=
    (finCongr hsum_card).trans (orderEmbImageEquiv hK T)
  let eCol' : Fin (I₁'.card + I₂'.card) ≃ ↥S := eK.trans eCol.symm
  have hmat : stackedMatrix M₁ M₂ I₁' I₂' K' rfl rfl hsum_card.symm =
      (Matrix.of fun (a b : ↥S) ↦
        stackedMatrix M₁ M₂ I₁ I₂ K hI₁ hI₂ hK a.1 (eCol b).1).submatrix eRow eCol' := by
    ext p q
    simp only [stackedMatrix_apply, Matrix.submatrix_apply, Matrix.of_apply]
    have hcol : (eCol (eCol' q)).1 = (eK q).1 := by simp [eCol']
    have heK_val : K.orderEmbOfFin hK (eK q).1 = K'.orderEmbOfFin hsum_card.symm q := by
      dsimp [eK]; rw [orderEmbImageEquiv_apply hK T]; rfl
    rw [hcol, heK_val]
    cases p using Fin.addCases with
    | left x =>
        have hrow : (eRow (Fin.castAdd I₂'.card x)).1 = Fin.castAdd s (e₁ x).1 := by
          have hs : (@finSumFinEquiv I₁'.card I₂'.card).symm (Fin.castAdd I₂'.card x) = Sum.inl x :=
            (@finSumFinEquiv I₁'.card I₂'.card).symm_apply_eq.mpr rfl
          change ((splitSumEquiv S) ((e₁.sumCongr e₂)
            ((@finSumFinEquiv I₁'.card I₂'.card).symm (Fin.castAdd I₂'.card x)))).1 = _
          rw [hs]; rfl
        have hL : I₁'.orderEmbOfFin rfl x = I₁.orderEmbOfFin hI₁ (e₁ x).1 :=
          (orderEmbImageEquiv_apply hI₁ (splitLeftPart S) x).symm
        rw [Fin.append_left, hrow, Fin.append_left, hL]
    | right y =>
        have hrow : (eRow (Fin.natAdd I₁'.card y)).1 = Fin.natAdd r (e₂ y).1 := by
          have hs : (@finSumFinEquiv I₁'.card I₂'.card).symm (Fin.natAdd I₁'.card y) = Sum.inr y :=
            (@finSumFinEquiv I₁'.card I₂'.card).symm_apply_eq.mpr rfl
          change ((splitSumEquiv S) ((e₁.sumCongr e₂)
            ((@finSumFinEquiv I₁'.card I₂'.card).symm (Fin.natAdd I₁'.card y)))).1 = _
          rw [hs]; rfl
        have hR : I₂'.orderEmbOfFin rfl y = I₂.orderEmbOfFin hI₂ (e₂ y).1 :=
          (orderEmbImageEquiv_apply hI₂ (splitRightPart S) y).symm
        rw [Fin.append_right, hrow, Fin.append_right, hR]
  let B := Matrix.of fun (a b : ↥S) ↦ stackedMatrix M₁ M₂ I₁ I₂ K hI₁ hI₂ hK a.1 (eCol b).1
  have habs : |(B.submatrix eRow eCol').det| = |B.det| :=
    Matrix.abs_det_submatrix_equiv_equiv eRow eCol' B
  have hsq : (B.submatrix eRow eCol').det ^ 2 = B.det ^ 2 := by
    rw [← sq_abs, habs, sq_abs]
  rw [stackedMinor_def, dite_eq_left hsum_card, hmat]; exact hsq.symm

private theorem stackedMinor_submatrix_perm_sq {n₁ n₂ k r s : ℕ}
    (C : Matrix (Fin n₁) (Fin k) ℝ) (D : Matrix (Fin n₂) (Fin k) ℝ)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (τ : Equiv.Perm (Fin k))
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) (L : Finset (Fin k))
    (hJ₁ : J₁.card = r) (hJ₂ : J₂.card = s) (hL : L.card = r + s) :
    (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) J₁ J₂ L) ^ 2 =
      (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) (L.image τ)) ^ 2 := by
  classical
  have hJ1' : (J₁.image σ₁).card = r := (Finset.card_image_of_injective _ σ₁.injective).trans hJ₁
  have hJ2' : (J₂.image σ₂).card = s := (Finset.card_image_of_injective _ σ₂.injective).trans hJ₂
  have hL' : (L.image τ).card = r + s := (Finset.card_image_of_injective _ τ.injective).trans hL
  let mapSet : ∀ {N c : ℕ} (σ : Equiv.Perm (Fin N)) (J : Finset (Fin N))
      (hJ : J.card = c) (hJ' : (J.image σ).card = c), Fin c ≃ Fin c :=
    fun σ J hJ hJ' ↦
      let e : ↥J ≃ ↥(J.image σ) :=
        { toFun := fun x ↦ ⟨σ x.1, Finset.mem_image_of_mem _ x.2⟩
          invFun := fun y ↦ ⟨σ.symm y.1, by
            obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
            rw [← hxy, Equiv.symm_apply_apply]; exact hx⟩
          left_inv := fun x ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
          right_inv := fun y ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
      ((J.orderIsoOfFin hJ).toEquiv.trans e).trans ((J.image σ).orderIsoOfFin hJ').symm
  let p₁ := mapSet σ₁ J₁ hJ₁ hJ1'
  let p₂ := mapSet σ₂ J₂ hJ₂ hJ2'
  let q := mapSet τ L hL hL'
  have hp1 : ∀ a : Fin r, (J₁.image σ₁).orderEmbOfFin hJ1' (p₁ a) = σ₁ (J₁.orderEmbOfFin hJ₁ a) :=
    fun a ↦ by
      dsimp only [p₁, mapSet]
      let z : ↥(J₁.image σ₁) := ⟨σ₁ (J₁.orderEmbOfFin hJ₁ a),
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)⟩
      exact congrArg Subtype.val
        (Equiv.apply_symm_apply ((J₁.image σ₁).orderIsoOfFin hJ1').toEquiv z)
  have hp2 : ∀ b : Fin s, (J₂.image σ₂).orderEmbOfFin hJ2' (p₂ b) = σ₂ (J₂.orderEmbOfFin hJ₂ b) :=
    fun b ↦ by
      dsimp only [p₂, mapSet]
      let z : ↥(J₂.image σ₂) := ⟨σ₂ (J₂.orderEmbOfFin hJ₂ b),
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)⟩
      exact congrArg Subtype.val
        (Equiv.apply_symm_apply ((J₂.image σ₂).orderIsoOfFin hJ2').toEquiv z)
  have hq : ∀ c : Fin (r + s), (L.image τ).orderEmbOfFin hL' (q c) = τ (L.orderEmbOfFin hL c) :=
    fun c ↦ by
      dsimp only [q, mapSet]
      let z : ↥(L.image τ) := ⟨τ (L.orderEmbOfFin hL c),
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)⟩
      exact congrArg Subtype.val
        (Equiv.apply_symm_apply ((L.image τ).orderIsoOfFin hL').toEquiv z)
  let pRow : Fin (r + s) ≃ Fin (r + s) :=
    finSumFinEquiv.symm.trans ((p₁.sumCongr p₂).trans finSumFinEquiv)
  have hmat : stackedMatrix (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) J₁ J₂ L hJ₁ hJ₂ hL =
      (stackedMatrix C D (J₁.image σ₁) (J₂.image σ₂) (L.image τ) hJ1' hJ2' hL').submatrix
        pRow q := by
    ext i j
    simp only [stackedMatrix_apply, Matrix.submatrix_apply, hq]
    cases i using Fin.addCases with
    | left a =>
        have hpR : pRow (Fin.castAdd s a) = Fin.castAdd s (p₁ a) := by simp [pRow]
        rw [Fin.append_left, hpR, Fin.append_left, hp1]; rfl
    | right b =>
        have hpR : pRow (Fin.natAdd r b) = Fin.natAdd r (p₂ b) := by simp [pRow]
        rw [Fin.append_right, hpR, Fin.append_right, hp2]; rfl
  let M := stackedMatrix C D (J₁.image σ₁) (J₂.image σ₂) (L.image τ) hJ1' hJ2' hL'
  have habs : |(M.submatrix pRow q).det| = |M.det| := Matrix.abs_det_submatrix_equiv_equiv pRow q M
  have hsq : (M.submatrix pRow q).det ^ 2 = M.det ^ 2 := by rw [← sq_abs, habs, sq_abs]
  rw [stackedMinor_eq_det_of_card (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) hJ₁ hJ₂ hL,
    stackedMinor_eq_det_of_card C D hJ1' hJ2' hL', hmat]; exact hsq

private theorem sum_powersetCard_compl_image {N c a₂ : ℕ} (ha₂ : a₂ ≤ c)
    (g : Finset (Fin N) → ℝ) :
    (∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard c,
      ∑ U ∈ (Finset.univ : Finset (Fin c)).powersetCard a₂,
        if hI : I.card = c then g (Uᶜ.image (I.orderEmbOfFin hI)) else 0) =
      ((N - (c - a₂)).choose a₂ : ℝ) *
        ∑ I' ∈ (Finset.univ : Finset (Fin N)).powersetCard (c - a₂), g I' := by
  classical
  rw [← Finset.sum_product']
  let A := (Finset.univ : Finset (Fin N)).powersetCard c ×ˢ
    (Finset.univ : Finset (Fin c)).powersetCard a₂
  let B := ((Finset.univ : Finset (Fin N)).powersetCard (c - a₂)).sigma
    fun I' ↦ (I'ᶜ : Finset (Fin N)).powersetCard a₂
  let fwd : ∀ p ∈ A, Σ I' : Finset (Fin N), Finset (Fin N) := fun p hp ↦
    let hI : p.1.card = c := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    ⟨p.2ᶜ.image (p.1.orderEmbOfFin hI), p.2.image (p.1.orderEmbOfFin hI)⟩
  have hbij : (∑ p ∈ A, if hI : p.1.card = c then
      g (p.2ᶜ.image (p.1.orderEmbOfFin hI)) else 0) = ∑ q ∈ B, g q.1 := by
    refine Finset.sum_bij fwd ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hI : p.1.card = c := (Finset.mem_powersetCard.mp hp1).2
      have hU : p.2.card = a₂ := (Finset.mem_powersetCard.mp hp2).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_compl.mpr ?_, ?_⟩⟩
      · rw [Finset.card_image_of_injective _ (p.1.orderEmbOfFin hI).injective, Finset.card_compl,
          Fintype.card_fin, hU]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        intro hmem; obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hmem
        have := (p.1.orderEmbOfFin hI).injective hij
        subst this; exact (Finset.mem_compl.mp hj) hi
      · rw [Finset.card_image_of_injective _ (p.1.orderEmbOfFin hI).injective, hU]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hI₁ : p₁.1.card = c := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
      have hI₂ : p₂.1.card = c := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
      have h1 : (fwd p₁ hp₁).1 = (fwd p₂ hp₂).1 := congrArg Sigma.fst heq
      have h2 : (fwd p₁ hp₁).2 = (fwd p₂ hp₂).2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      dsimp only [fwd] at h1 h2
      have hIeq : p₁.1 = p₂.1 := by
        have hunion : ∀ (I : Finset (Fin N)) (hI : I.card = c) (U : Finset (Fin c)),
            Uᶜ.image (I.orderEmbOfFin hI) ∪ U.image (I.orderEmbOfFin hI) = I := fun I hI U ↦ by
          rw [← Finset.image_union, show Uᶜ ∪ U = Finset.univ from by ext; simp]
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem _ _ _, fun hx ↦
            ⟨(I.orderIsoOfFin hI).toEquiv.symm ⟨x, hx⟩,
              congrArg Subtype.val
                (Equiv.apply_symm_apply (I.orderIsoOfFin hI).toEquiv (⟨x, hx⟩ : ↥I))⟩⟩
        rw [← hunion p₁.1 hI₁ p₁.2, ← hunion p₂.1 hI₂ p₂.2, h1, h2]
      have hUeq : p₁.2 = p₂.2 := by
        ext i
        have hmem : (p₁.1.orderEmbOfFin hI₁ i ∈ p₁.2.image (p₁.1.orderEmbOfFin hI₁)) ↔
            (p₁.1.orderEmbOfFin hI₁ i ∈ p₂.2.image (p₂.1.orderEmbOfFin hI₂)) := by rw [h2]
        have hmemL := (p₁.1.orderEmbOfFin hI₁).injective.mem_finset_image (a := i) (s := p₁.2)
        have hmemR : p₁.1.orderEmbOfFin hI₁ i ∈ p₂.2.image (p₂.1.orderEmbOfFin hI₂) ↔ i ∈ p₂.2 := by
          have hemb : ∀ {A B : Finset (Fin N)} (h : A = B) (hA : A.card = c) (hB : B.card = c),
              A.orderEmbOfFin hA = B.orderEmbOfFin hB := fun h hA hB ↦ by subst h; rfl
          rw [hemb hIeq hI₁ hI₂]
          exact (p₂.1.orderEmbOfFin hI₂).injective.mem_finset_image
        exact hmemL.symm.trans (hmem.trans hmemR)
      exact Prod.ext hIeq hUeq
    · intro ⟨I', I''⟩ hq
      obtain ⟨hI'm, hI''m⟩ := Finset.mem_sigma.mp hq
      have hI'c := (Finset.mem_powersetCard.mp hI'm).2
      obtain ⟨hI''sub, hI''c⟩ := Finset.mem_powersetCard.mp hI''m
      have hdisj : Disjoint I' I'' := Finset.disjoint_right.mpr fun x hx ↦
        Finset.mem_compl.mp (hI''sub hx)
      let I := I' ∪ I''
      have hIc : I.card = c := by rw [Finset.card_union_of_disjoint hdisj, hI'c, hI''c]; omega
      let U := Finset.univ.filter fun i : Fin c ↦ I.orderEmbOfFin hIc i ∈ I''
      have hU_img : U.image (I.orderEmbOfFin hIc) = I'' := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U]
        refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
        have hxI : x ∈ I := Finset.mem_union_right _ hx
        have heq : I.orderEmbOfFin hIc ((I.orderIsoOfFin hIc).toEquiv.symm ⟨x, hxI⟩) = x :=
          congrArg Subtype.val
            (Equiv.apply_symm_apply (I.orderIsoOfFin hIc).toEquiv ⟨x, hxI⟩)
        exact ⟨(I.orderIsoOfFin hIc).toEquiv.symm ⟨x, hxI⟩, by rw [heq]; exact hx, heq⟩
      have hUc_img : Uᶜ.image (I.orderEmbOfFin hIc) = I' := by
        ext x; simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, U]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_union.mp (Finset.orderEmbOfFin_mem _ _ _)).resolve_right hi
        · intro hx
          have hxI : x ∈ I := Finset.mem_union_left _ hx
          have heq : I.orderEmbOfFin hIc ((I.orderIsoOfFin hIc).toEquiv.symm ⟨x, hxI⟩) = x :=
            congrArg Subtype.val
              (Equiv.apply_symm_apply (I.orderIsoOfFin hIc).toEquiv ⟨x, hxI⟩)
          exact ⟨(I.orderIsoOfFin hIc).toEquiv.symm ⟨x, hxI⟩,
            by rw [heq]; exact Finset.disjoint_left.mp hdisj hx, heq⟩
      have hUc : U.card = a₂ := by
        rw [← Finset.card_image_of_injective U (I.orderEmbOfFin hIc).injective, hU_img, hI''c]
      exact ⟨(I, U), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIc⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUc⟩⟩, by dsimp [fwd]; congr 1⟩
    · intro p hp
      rw [dite_eq_left (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2]
  rw [hbij, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' hI' ↦ ?_
  have hI'c := (Finset.mem_powersetCard.mp hI').2
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
    hI'c, nsmul_eq_mul]

/-- Deterministic $\mathcal{SPM}$-averaging formula for stacked minor sums `minorSumCoeff`. -/
theorem avg_spm_minorSumCoeff {n₁ n₂ k r s : ℕ}
    (A C : Matrix (Fin n₁) (Fin k) ℝ) (B D : Matrix (Fin n₂) (Fin k) ℝ)
    (_hr : r ≤ n₁) (_hs : s ≤ n₂) (_hrs : r + s ≤ k) :
    ((Fintype.card (SignedPerm n₁) : ℝ)⁻¹ * (Fintype.card (SignedPerm n₂) : ℝ)⁻¹ *
        (Fintype.card (SignedPerm k) : ℝ)⁻¹) *
      (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        minorSumCoeff (A + signedPermMatrix g₁ * C * signedPermMatrix h)
          (B + signedPermMatrix g₂ * D * signedPermMatrix h) r s) =
      ∑ a₂ ∈ Finset.range (r + 1), ∑ b₂ ∈ Finset.range (s + 1),
        (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
          (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
          (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
          minorSumCoeff A B (r - a₂) (s - b₂) * minorSumCoeff C D a₂ b₂ := by
  classical
  let m := r + s
  have hsum_minor :
      (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        minorSumCoeff (A + signedPermMatrix g₁ * C * signedPermMatrix h)
          (B + signedPermMatrix g₂ * D * signedPermMatrix h) r s) =
        ∑ I₁ ∈ Finset.univ.powersetCard r, ∑ I₂ ∈ Finset.univ.powersetCard s,
          ∑ K ∈ Finset.univ.powersetCard m,
            ∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
              (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
                (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2 := by
    simp only [minorSumCoeff_def]
    have hsw1 : ∀ (g₁ : SignedPerm n₁) (g₂ : SignedPerm n₂), (∑ h : SignedPerm k,
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + s),
              (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
                (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2) =
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + s), ∑ h : SignedPerm k,
              (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
                (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2 :=
      fun g₁ g₂ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun I₂ _ ↦ Finset.sum_comm
    have hsw2 : ∀ g₁ : SignedPerm n₁, (∑ g₂ : SignedPerm n₂,
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + s), ∑ h : SignedPerm k,
              (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
                (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2) =
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + s),
              ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
                (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
                  (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2 :=
      fun g₁ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun I₂ _ ↦ Finset.sum_comm
    simp_rw [hsw1, hsw2]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
    exact Finset.sum_comm
  rw [hsum_minor]
  have hterm : ∀ {I₁ : Finset (Fin n₁)} {I₂ : Finset (Fin n₂)} {K : Finset (Fin k)}
      (hI₁ : I₁.card = r) (hI₂ : I₂.card = s) (hK : K.card = m),
      (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
          (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2) =
      (2 : ℝ) ^ (n₁ + n₂ + k) * (n₁ ! : ℝ) * (n₂ ! : ℝ) * (k ! : ℝ) *
        ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
          (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
            (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
          (((n₁.choose (splitLeftPart S).card : ℝ)⁻¹ *
            (n₂.choose (splitRightPart S).card : ℝ)⁻¹ *
            (k.choose S.card : ℝ)⁻¹) *
            minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card) := by
    intro I₁ I₂ K hI₁ hI₂ hK
    let rowEmb : Fin m ↪ Fin n₁ ⊕ Fin n₂ :=
      { toFun := fun i ↦ (finSumFinEquiv.symm i).elim
          (fun a ↦ Sum.inl (I₁.orderEmbOfFin hI₁ a))
          (fun b ↦ Sum.inr (I₂.orderEmbOfFin hI₂ b))
        inj' := fun i₁ i₂ heq ↦ by
          apply finSumFinEquiv.symm.injective
          cases h1 : finSumFinEquiv.symm i₁ <;> cases h2 : finSumFinEquiv.symm i₂ <;> simp_all }
    let colEmb : Fin m ↪ Fin k := (K.orderEmbOfFin hK).toEmbedding
    let E := stackedMatrix A B I₁ I₂ K hI₁ hI₂ hK
    let F0 := fun (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂))
      (τ : Equiv.Perm (Fin k)) ↦
      stackedMatrix (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) I₁ I₂ K hI₁ hI₂ hK
    have hreidx : (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
          (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2) =
        ∑ σ₁ : Equiv.Perm (Fin n₁), ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k),
          ∑ t : Fin k → Bool, ∑ s12 : Fin n₁ ⊕ Fin n₂ → Bool,
            ((E + Matrix.of fun i j ↦ rademacherSign (s12 (rowEmb i)) *
              rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2 := by
      rw [← (signedPermLeftEquiv n₁).symm.sum_comp]
      simp_rw [← (signedPermLeftEquiv n₂).symm.sum_comp]
      simp_rw [← (signedPermRightEquiv k).symm.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      have hsw_t : ∀ (σ₁ : Equiv.Perm (Fin n₁)) (s₁ : Fin n₁ → Bool)
          (σ₂ : Equiv.Perm (Fin n₂)) (s₂ : Fin n₂ → Bool),
          (∑ τ : Equiv.Perm (Fin k), ∑ t : Fin k → Bool,
            (stackedMinor (A + signedPermMatrix ((signedPermLeftEquiv n₁).symm (σ₁, s₁)) * C *
              signedPermMatrix ((signedPermRightEquiv k).symm (τ, t)))
              (B + signedPermMatrix ((signedPermLeftEquiv n₂).symm (σ₂, s₂)) * D *
                signedPermMatrix ((signedPermRightEquiv k).symm (τ, t))) I₁ I₂ K) ^ 2) =
          ∑ τ : Equiv.Perm (Fin k), ∑ t : Fin k → Bool,
            ((E + Matrix.of fun i j ↦ rademacherSign (Sum.elim s₁ s₂ (rowEmb i)) *
              rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2 :=
        fun σ₁ s₁ σ₂ s₂ ↦ Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun t _ ↦ by
          rw [stackedMinor_eq_det_of_card _ _ hI₁ hI₂ hK]
          refine congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.det ^ 2) ?_
          ext i j
          simp only [Matrix.add_apply, stackedMatrix_apply, Matrix.of_apply, F0, E]
          cases i using Fin.addCases with
          | left a =>
              have hrow : rowEmb (Fin.castAdd s a) = Sum.inl (I₁.orderEmbOfFin hI₁ a) := by
                have hs : (@finSumFinEquiv r s).symm (Fin.castAdd s a) = Sum.inl a :=
                  (@finSumFinEquiv r s).symm_apply_eq.mpr rfl
                change ((@finSumFinEquiv r s).symm (Fin.castAdd s a)).elim _ _ = _
                rw [hs]; rfl
              rw [Fin.append_left, Fin.append_left, Fin.append_left, hrow, Sum.elim_inl]
              change A _ _ + (signedPermMatrix ((signedPermLeftEquiv n₁).symm (σ₁, s₁)) * C *
                  signedPermMatrix ((signedPermRightEquiv k).symm (τ, t))) _ _ = _
              rw [signedPermMatrix_mul_left_right]
              simp only [signedPermLeftEquiv, signedPermRightEquiv, Equiv.coe_fn_symm_mk,
                Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
          | right b =>
              have hrow : rowEmb (Fin.natAdd r b) = Sum.inr (I₂.orderEmbOfFin hI₂ b) := by
                have hs : (@finSumFinEquiv r s).symm (Fin.natAdd r b) = Sum.inr b :=
                  (@finSumFinEquiv r s).symm_apply_eq.mpr rfl
                change ((@finSumFinEquiv r s).symm (Fin.natAdd r b)).elim _ _ = _
                rw [hs]; rfl
              rw [Fin.append_right, Fin.append_right, Fin.append_right, hrow, Sum.elim_inr]
              change B _ _ + (signedPermMatrix ((signedPermLeftEquiv n₂).symm (σ₂, s₂)) * D *
                  signedPermMatrix ((signedPermRightEquiv k).symm (τ, t))) _ _ = _
              rw [signedPermMatrix_mul_left_right]
              simp only [signedPermLeftEquiv, signedPermRightEquiv, Equiv.coe_fn_symm_mk,
                Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
      simp_rw [hsw_t]
      have hpull_t : ∀ (σ₁ : Equiv.Perm (Fin n₁)) (s₁ : Fin n₁ → Bool)
          (σ₂ : Equiv.Perm (Fin n₂)),
          (∑ s₂ : Fin n₂ → Bool, ∑ τ : Equiv.Perm (Fin k), ∑ t : Fin k → Bool,
            ((E + Matrix.of fun i j ↦ rademacherSign (Sum.elim s₁ s₂ (rowEmb i)) *
              rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2) =
          ∑ τ : Equiv.Perm (Fin k), ∑ t : Fin k → Bool, ∑ s₂ : Fin n₂ → Bool,
            ((E + Matrix.of fun i j ↦ rademacherSign (Sum.elim s₁ s₂ (rowEmb i)) *
              rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2 :=
        fun σ₁ s₁ σ₂ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm
      simp_rw [hpull_t]
      have hpull_s1 : ∀ σ₁ : Equiv.Perm (Fin n₁),
          (∑ s₁ : Fin n₁ → Bool, ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k),
            ∑ t : Fin k → Bool, ∑ s₂ : Fin n₂ → Bool,
              ((E + Matrix.of fun i j ↦ rademacherSign (Sum.elim s₁ s₂ (rowEmb i)) *
                rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2) =
          ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k), ∑ t : Fin k → Bool,
            ∑ s₁ : Fin n₁ → Bool, ∑ s₂ : Fin n₂ → Bool,
              ((E + Matrix.of fun i j ↦ rademacherSign (Sum.elim s₁ s₂ (rowEmb i)) *
                rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2 := fun σ₁ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
        exact Finset.sum_comm
      simp_rw [hpull_s1]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦
        Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Fintype.sum_prod_type',
        ← (Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) Bool).symm.sum_comp]
      rfl
    rw [hreidx]
    have hinner_s_t : ∀ σ₁ σ₂ τ,
        (∑ t : Fin k → Bool, ∑ s12 : Fin n₁ ⊕ Fin n₂ → Bool,
          ((E + Matrix.of fun i j ↦ rademacherSign (s12 (rowEmb i)) *
            rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2) =
        (2 : ℝ) ^ (n₁ + n₂ + k) *
          ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
              ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
              (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
            (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
              ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
              ((splitRightPart S).image (I₂.orderEmbOfFin hI₂))
              (T.image (K.orderEmbOfFin hK))) ^ 2 := fun σ₁ σ₂ τ ↦ by
      let pTerm : Finset (Fin m) → Equiv.Perm (Fin m) → ℝ := fun S π ↦
        (Equiv.Perm.sign π : ℝ) * (∏ i ∈ S, F0 σ₁ σ₂ τ i (π i)) * (∏ i ∈ Sᶜ, E i (π i))
      let gS : Finset (Fin m) → (Fin k → Bool) → ℝ := fun S t ↦
        ∑ π : Equiv.Perm (Fin m), (∏ j ∈ S.image π, rademacherSign (t (colEmb j))) * pTerm S π
      have hdet_leib : ∀ (t : Fin k → Bool) (s12 : Fin n₁ ⊕ Fin n₂ → Bool),
          (E + Matrix.of fun i j ↦ rademacherSign (s12 (rowEmb i)) *
            rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det =
          ∑ S : Finset (Fin m), (∏ i ∈ S, rademacherSign (s12 (rowEmb i))) * gS S t := by
        intro t s12
        rw [← Matrix.det_transpose, Matrix.det_apply']
        have hperm : ∀ π : Equiv.Perm (Fin m),
            (Equiv.Perm.sign π : ℝ) * ∏ i : Fin m,
              (E i (π i) + rademacherSign (s12 (rowEmb i)) *
                rademacherSign (t (colEmb (π i))) * F0 σ₁ σ₂ τ i (π i)) =
            ∑ S : Finset (Fin m), (∏ i ∈ S, rademacherSign (s12 (rowEmb i))) *
              ((∏ j ∈ S.image π, rademacherSign (t (colEmb j))) * pTerm S π) := fun π ↦ by
          have hprod : (∏ i : Fin m, (rademacherSign (s12 (rowEmb i)) *
                rademacherSign (t (colEmb (π i))) * F0 σ₁ σ₂ τ i (π i) + E i (π i))) =
              ∑ S : Finset (Fin m), (∏ i ∈ S, rademacherSign (s12 (rowEmb i)) *
                rademacherSign (t (colEmb (π i))) * F0 σ₁ σ₂ τ i (π i)) *
                (∏ i ∈ Sᶜ, E i (π i)) := by
            rw [Finset.prod_add]; refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.compl_eq_univ_sdiff]
          simp_rw [add_comm (E _ _), hprod, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            ← Finset.prod_image (f := fun j ↦ rademacherSign (t (colEmb j)))
              (fun _ _ _ _ h ↦ π.injective h)]
          dsimp only [pTerm]; ring
        have hsum_term :
            (∑ π : Equiv.Perm (Fin m),
              Equiv.Perm.sign π • ∏ i : Fin m,
                ((E + Matrix.of fun i j ↦ rademacherSign (s12 (rowEmb i)) *
                  rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j)ᵀ (π i) i)) =
            ∑ π : Equiv.Perm (Fin m), ∑ S : Finset (Fin m),
              (∏ i ∈ S, rademacherSign (s12 (rowEmb i))) *
                ((∏ j ∈ S.image π, rademacherSign (t (colEmb j))) * pTerm S π) :=
          Finset.sum_congr rfl fun π _ ↦ by
            simpa only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.add_apply,
              Matrix.of_apply] using hperm π
        simp only [Units.smul_def, zsmul_eq_mul] at hsum_term ⊢
        rw [hsum_term, Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ ↦ by simp_rw [← Finset.mul_sum]; rfl
      have hsum_s12 : ∀ t : Fin k → Bool,
          (∑ s12 : Fin n₁ ⊕ Fin n₂ → Bool,
            ((E + Matrix.of fun i j ↦ rademacherSign (s12 (rowEmb i)) *
              rademacherSign (t (colEmb j)) * F0 σ₁ σ₂ τ i j).det) ^ 2) =
          (2 : ℝ) ^ (n₁ + n₂) * ∑ S : Finset (Fin m), (gS S t) ^ 2 := fun t ↦ by
        simp_rw [hdet_leib t]
        calc (∑ s12 : Fin n₁ ⊕ Fin n₂ → Bool,
              (∑ S : Finset (Fin m), (∏ i ∈ S, rademacherSign (s12 (rowEmb i))) * gS S t) ^ 2)
            = ∑ S : Finset (Fin m), ∑ S' : Finset (Fin m), (gS S t * gS S' t) *
                ∑ s12 : Fin n₁ ⊕ Fin n₂ → Bool,
                  (∏ i ∈ S, rademacherSign (s12 (rowEmb i))) *
                    (∏ i ∈ S', rademacherSign (s12 (rowEmb i))) := by
              simp_rw [sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S' _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (2 : ℝ) ^ (n₁ + n₂) * ∑ S : Finset (Fin m), (gS S t) ^ 2 := by
              have hrad : ∀ S S' : Finset (Fin m),
                  (∑ s12 : Fin n₁ ⊕ Fin n₂ → Bool,
                    (∏ i ∈ S, rademacherSign (s12 (rowEmb i))) *
                      (∏ i ∈ S', rademacherSign (s12 (rowEmb i)))) =
                    if S = S' then (2 : ℝ) ^ (n₁ + n₂) else 0 := fun S S' ↦ by
                simpa [Fintype.card_sum, Fintype.card_fin] using
                  sum_rademacherSign_prod_mul_prod rowEmb S S'
              simp_rw [hrad]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
              simp [sq, mul_comm]
      have hsum_t : ∀ S : Finset (Fin m),
          (∑ t : Fin k → Bool, (gS S t) ^ 2) =
          (2 : ℝ) ^ k * ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            (∑ π : Equiv.Perm (Fin m), if S.image π = T then pTerm S π else 0) ^ 2 := fun S ↦ by
        calc (∑ t : Fin k → Bool, (gS S t) ^ 2)
            = ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m), (pTerm S π * pTerm S π') *
                ∑ t : Fin k → Bool,
                  (∏ j ∈ S.image π, rademacherSign (t (colEmb j))) *
                    (∏ j ∈ S.image π', rademacherSign (t (colEmb j))) := by
              simp_rw [gS, sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun π _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π' _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (2 : ℝ) ^ k * ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
                (∑ π : Equiv.Perm (Fin m), if S.image π = T then pTerm S π else 0) ^ 2 := by
              have hind : ∀ π π' : Equiv.Perm (Fin m),
                  (∑ t : Fin k → Bool,
                    (∏ j ∈ S.image π, rademacherSign (t (colEmb j))) *
                      (∏ j ∈ S.image π', rademacherSign (t (colEmb j)))) =
                  (2 : ℝ) ^ k * ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
                    (if S.image π = T then (1 : ℝ) else 0) *
                      (if S.image π' = T then 1 else 0) := fun π π' ↦ by
                rw [sum_rademacherSign_prod_mul_prod colEmb, Fintype.card_fin]
                have hmem : S.image π ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card :=
                  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                    Finset.card_image_of_injective _ π.injective⟩
                rw [Finset.sum_eq_single (S.image π)]
                · simp [eq_comm]
                · intro T _ hT; simp [hT.symm]
                · intro abs; exact absurd hmem abs
              simp_rw [hind, mul_left_comm (pTerm S _ * pTerm S _) ((2 : ℝ) ^ k), Finset.mul_sum,
                ← Finset.mul_sum]
              congr 1
              simp_rw [Finset.mul_sum]
              have hswap1 : ∀ π : Equiv.Perm (Fin m),
                  (∑ π' : Equiv.Perm (Fin m),
                    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
                      pTerm S π * pTerm S π' *
                        ((if S.image π = T then (1 : ℝ) else 0) *
                          (if S.image π' = T then 1 else 0))) =
                  ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
                    ∑ π' : Equiv.Perm (Fin m),
                      pTerm S π * pTerm S π' *
                        ((if S.image π = T then (1 : ℝ) else 0) *
                          (if S.image π' = T then 1 else 0)) := fun _ ↦ Finset.sum_comm
              rw [Finset.sum_congr rfl fun π _ ↦ hswap1 π, Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ ↦ ?_
              rw [sq, Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun π' _ ↦ by
                split_ifs <;> ring
      have hT_sq : ∀ S : Finset (Fin m), ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
          (∑ π : Equiv.Perm (Fin m), if S.image π = T then pTerm S π else 0) ^ 2 =
          (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
            (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
          (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
            ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart S).image (I₂.orderEmbOfFin hI₂))
            (T.image (K.orderEmbOfFin hK))) ^ 2 := fun S T hT ↦ by
        have hST : S.card = T.card := (Finset.mem_powersetCard.mp hT).2.symm
        obtain ⟨π₀, hπ₀⟩ := exists_perm_image_eq_of_card_eq hST
        have hre : (∑ π : Equiv.Perm (Fin m), if S.image π = T then pTerm S π else 0) =
            (Equiv.Perm.sign π₀ : ℝ) *
              ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin m) ↦ ∀ i ∈ S, ρ i ∈ S),
                (Equiv.Perm.sign ρ : ℝ) * (∏ i ∈ Sᶜ, E i (π₀ (ρ i))) *
                  (∏ i ∈ S, F0 σ₁ σ₂ τ i (π₀ (ρ i))) := by
          have heq_mul : (∑ π : Equiv.Perm (Fin m), if S.image π = T then pTerm S π else 0) =
              ∑ ρ : Equiv.Perm (Fin m), if ∀ i ∈ S, ρ i ∈ S then
                (Equiv.Perm.sign π₀ : ℝ) * ((Equiv.Perm.sign ρ : ℝ) *
                  (∏ i ∈ Sᶜ, E i (π₀ (ρ i))) * (∏ i ∈ S, F0 σ₁ σ₂ τ i (π₀ (ρ i)))) else 0 := by
            refine (Fintype.sum_equiv (Equiv.mulLeft π₀) _ _ fun ρ ↦ ?_).symm
            have himg_iff : S.image (π₀ * ρ) = T ↔ ∀ i ∈ S, ρ i ∈ S := by
              rw [Equiv.Perm.coe_mul, ← Finset.image_image, ← hπ₀]
              constructor
              · intro heq i hi
                have : π₀ (ρ i) ∈ S.image π₀ :=
                  heq ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi)
                obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
                exact (π₀.injective hji) ▸ hj
              · intro hmem
                rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem)
                  (by rw [Finset.card_image_of_injective _ ρ.injective])]
            change (if ∀ i ∈ S, ρ i ∈ S then _ else _) =
              if S.image (π₀ * ρ) = T then pTerm S (π₀ * ρ) else 0
            by_cases h1 : ∀ i ∈ S, ρ i ∈ S
            · have h2 : S.image (π₀ * ρ) = T := himg_iff.mpr h1
              rw [ite_eq_left h1, ite_eq_left h2]
              simp only [pTerm, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
                Equiv.Perm.coe_mul, Function.comp_apply]; ring
            · have h2 : S.image (π₀ * ρ) ≠ T := fun h ↦ h1 (himg_iff.mp h)
              rw [ite_eq_right h1, ite_eq_right h2]
          rw [heq_mul, ← Finset.sum_filter, ← Finset.mul_sum]
        rw [hre, mul_pow, show ((Equiv.Perm.sign π₀ : ℝ)) ^ 2 = 1 from by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with h | h <;> simp [h], one_mul]
        have hlap := sum_perm_filter_mem_compl S (fun i j ↦ E i (π₀ j))
          (fun i j ↦ F0 σ₁ σ₂ τ i (π₀ j))
        rw [hlap, mul_pow]
        let eS : ↥S ≃ ↥T :=
          { toFun := fun i ↦ ⟨π₀ i.1, hπ₀ ▸ Finset.mem_image_of_mem _ i.2⟩
            invFun := fun j ↦ ⟨π₀.symm j.1, by
              have hj : j.1 ∈ S.image π₀ := hπ₀.symm ▸ j.2
              obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
              rw [← hij, Equiv.symm_apply_apply]; exact hi⟩
            left_inv := fun i ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
            right_inv := fun j ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
        let eSc : ↥Sᶜ ≃ ↥Tᶜ :=
          { toFun := fun i ↦ ⟨π₀ i.1, Finset.mem_compl.mpr fun hmem ↦ by
              have hm : π₀ i.1 ∈ S.image π₀ := hπ₀.symm ▸ hmem
              obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm
              exact (Finset.mem_compl.mp i.2) ((π₀.injective hji) ▸ hj)⟩
            invFun := fun j ↦ ⟨π₀.symm j.1, Finset.mem_compl.mpr fun hmem ↦
              (Finset.mem_compl.mp j.2) (hπ₀ ▸ by simpa using Finset.mem_image_of_mem π₀ hmem)⟩
            left_inv := fun i ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
            right_inv := fun j ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
        have hEsq := det_submatrix_stackedMinor_sq A B hI₁ hI₂ hK Sᶜ Tᶜ
          (by simp [Finset.card_compl, hST]) eSc
        have hFsq := det_submatrix_stackedMinor_sq (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
          hI₁ hI₂ hK S T hST eS
        have hEeq : (Matrix.of fun (i j : Fin m) ↦ E i (π₀ j)).submatrix
            (Subtype.val : ↥Sᶜ → Fin m) (Subtype.val : ↥Sᶜ → Fin m) =
            Matrix.of fun (a b : ↥Sᶜ) ↦ E a.1 (eSc b).1 := by
          ext a b; rfl
        have hFeq : (Matrix.of fun (i j : Fin m) ↦ F0 σ₁ σ₂ τ i (π₀ j)).submatrix
            (Subtype.val : ↥S → Fin m) (Subtype.val : ↥S → Fin m) =
            Matrix.of fun (a b : ↥S) ↦ F0 σ₁ σ₂ τ a.1 (eS b).1 := by
          ext a b; rfl
        rw [hEeq, hFeq, hEsq, hFsq]
      simp_rw [hsum_s12, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∑ S : Finset (Fin m), ∑ t : Fin k → Bool, (gS S t) ^ 2 =
          (2 : ℝ) ^ k * ∑ S : Finset (Fin m),
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
              (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
                ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
                (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
              (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
                ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
                ((splitRightPart S).image (I₂.orderEmbOfFin hI₂))
                (T.image (K.orderEmbOfFin hK))) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hsum_t S]; refine congrArg ((2 : ℝ) ^ k * ·) (Finset.sum_congr rfl (hT_sq S))
      rw [h2, ← mul_assoc, ← pow_add]
    simp_rw [hinner_s_t, ← Finset.mul_sum]
    have hperm_sum : ∀ S : Finset (Fin m), ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
        (∑ σ₁ : Equiv.Perm (Fin n₁), ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k),
          (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
            (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
          (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
            ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart S).image (I₂.orderEmbOfFin hI₂))
            (T.image (K.orderEmbOfFin hK))) ^ 2) =
        (n₁ ! : ℝ) * (n₂ ! : ℝ) * (k ! : ℝ) *
          ((stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
            (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
          (((n₁.choose (splitLeftPart S).card : ℝ)⁻¹ *
            (n₂.choose (splitRightPart S).card : ℝ)⁻¹ *
            (k.choose S.card : ℝ)⁻¹) *
            minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card)) := by
      intro S T hT
      set J₁ := (splitLeftPart S).image (I₁.orderEmbOfFin hI₁)
      set J₂ := (splitRightPart S).image (I₂.orderEmbOfFin hI₂)
      set L := T.image (K.orderEmbOfFin hK)
      have hJ₁ : J₁.card = (splitLeftPart S).card :=
        Finset.card_image_of_injective _ (I₁.orderEmbOfFin hI₁).injective
      have hJ₂ : J₂.card = (splitRightPart S).card :=
        Finset.card_image_of_injective _ (I₂.orderEmbOfFin hI₂).injective
      have hL : L.card = (splitLeftPart S).card + (splitRightPart S).card := by
        rw [Finset.card_image_of_injective _ (K.orderEmbOfFin hK).injective,
          (Finset.mem_powersetCard.mp hT).2, card_splitLeft_add_splitRight]
      simp_rw [← Finset.mul_sum]
      have hτ : ∀ (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)),
          (∑ τ : Equiv.Perm (Fin k),
            (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) J₁ J₂ L) ^ 2) =
          ((k ! : ℝ) / (k.choose S.card : ℝ)) *
            ∑ L' ∈ Finset.univ.powersetCard S.card,
              (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) L') ^ 2 := fun σ₁ σ₂ ↦ by
        have hperm_τ : ∀ τ : Equiv.Perm (Fin k),
            (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) J₁ J₂ L) ^ 2 =
              (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) (L.image τ)) ^ 2 := fun τ ↦
          stackedMinor_submatrix_perm_sq C D σ₁ σ₂ τ J₁ J₂ L hJ₁ hJ₂ hL
        have hL_card : L.card = S.card := hL.trans (card_splitLeft_add_splitRight S)
        calc (∑ τ : Equiv.Perm (Fin k),
              (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ) J₁ J₂ L) ^ 2)
            = ∑ τ : Equiv.Perm (Fin k),
                (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) (L.image τ)) ^ 2 :=
              Finset.sum_congr rfl fun τ _ ↦ hperm_τ τ
          _ = ((k ! : ℝ) / (k.choose S.card : ℝ)) *
                ∑ L' ∈ Finset.univ.powersetCard S.card,
                  (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) L') ^ 2 :=
              sum_perm_image_eq L hL_card
                (fun L' ↦ (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) L') ^ 2)
      simp_rw [hτ, ← Finset.mul_sum]
      have hσ2 : ∀ σ₁ : Equiv.Perm (Fin n₁),
          (∑ σ₂ : Equiv.Perm (Fin n₂), ∑ L' ∈ Finset.univ.powersetCard S.card,
            (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) L') ^ 2) =
          ((n₂ ! : ℝ) / (n₂.choose (splitRightPart S).card : ℝ)) *
            ∑ V₂ ∈ Finset.univ.powersetCard (splitRightPart S).card,
              ∑ L' ∈ Finset.univ.powersetCard S.card,
                (stackedMinor C D (J₁.image σ₁) V₂ L') ^ 2 := fun σ₁ ↦ by
        rw [Finset.sum_comm]
        have h2' : (∑ L' ∈ (Finset.univ : Finset (Fin k)).powersetCard S.card,
            ∑ σ₂ : Equiv.Perm (Fin n₂),
              (stackedMinor C D (J₁.image σ₁) (J₂.image σ₂) L') ^ 2) =
            ((n₂ ! : ℝ) / (n₂.choose (splitRightPart S).card : ℝ)) *
              ∑ L' ∈ (Finset.univ : Finset (Fin k)).powersetCard S.card,
                ∑ V₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard (splitRightPart S).card,
                  (stackedMinor C D (J₁.image σ₁) V₂ L') ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun L' _ ↦
            sum_perm_image_eq J₂ hJ₂ (fun V₂ ↦ (stackedMinor C D (J₁.image σ₁) V₂ L') ^ 2)
        rw [h2', Finset.sum_comm]
      simp_rw [hσ2, ← Finset.mul_sum]
      have hσ1 : (∑ σ₁ : Equiv.Perm (Fin n₁),
            ∑ V₂ ∈ Finset.univ.powersetCard (splitRightPart S).card,
              ∑ L' ∈ Finset.univ.powersetCard S.card,
                (stackedMinor C D (J₁.image σ₁) V₂ L') ^ 2) =
          ((n₁ ! : ℝ) / (n₁.choose (splitLeftPart S).card : ℝ)) *
            minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Equiv.Perm (Fin n₁)))]
        have h1 : ∀ V₂ ∈ Finset.univ.powersetCard (splitRightPart S).card,
            (∑ L' ∈ Finset.univ.powersetCard S.card, ∑ σ₁ : Equiv.Perm (Fin n₁),
              (stackedMinor C D (J₁.image σ₁) V₂ L') ^ 2) =
            ((n₁ ! : ℝ) / (n₁.choose (splitLeftPart S).card : ℝ)) *
              ∑ V₁ ∈ Finset.univ.powersetCard (splitLeftPart S).card,
                ∑ L' ∈ Finset.univ.powersetCard S.card, (stackedMinor C D V₁ V₂ L') ^ 2 :=
          fun V₂ _ ↦ by
            have h1' : (∑ L' ∈ (Finset.univ : Finset (Fin k)).powersetCard S.card,
                ∑ σ₁ : Equiv.Perm (Fin n₁), (stackedMinor C D (J₁.image σ₁) V₂ L') ^ 2) =
                ((n₁ ! : ℝ) / (n₁.choose (splitLeftPart S).card : ℝ)) *
                  ∑ L' ∈ (Finset.univ : Finset (Fin k)).powersetCard S.card,
                    ∑ V₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard (splitLeftPart S).card,
                      (stackedMinor C D V₁ V₂ L') ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun L' _ ↦
                sum_perm_image_eq J₁ hJ₁ (fun V₁ ↦ (stackedMinor C D V₁ V₂ L') ^ 2)
            rw [h1', Finset.sum_comm]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, minorSumCoeff_def,
          card_splitLeft_add_splitRight S]
        congr 1; rw [Finset.sum_comm]
      rw [hσ1]; simp only [div_eq_mul_inv]; ring
    have houter : (∑ σ₁ : Equiv.Perm (Fin n₁), ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k),
        ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
          (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
            (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
          (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
            ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
            ((splitRightPart S).image (I₂.orderEmbOfFin hI₂))
            (T.image (K.orderEmbOfFin hK))) ^ 2) =
        (n₁ ! : ℝ) * (n₂ ! : ℝ) * (k ! : ℝ) *
          ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
              ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
              (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
            (((n₁.choose (splitLeftPart S).card : ℝ)⁻¹ *
              (n₂.choose (splitRightPart S).card : ℝ)⁻¹ *
              (k.choose S.card : ℝ)⁻¹) *
              minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card) := by
      let f : Equiv.Perm (Fin n₁) → Equiv.Perm (Fin n₂) → Equiv.Perm (Fin k) →
          Finset (Fin m) → Finset (Fin m) → ℝ := fun σ₁ σ₂ τ S T ↦
        (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
          ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
          (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
        (stackedMinor (C.submatrix σ₁ τ) (D.submatrix σ₂ τ)
          ((splitLeftPart S).image (I₁.orderEmbOfFin hI₁))
          ((splitRightPart S).image (I₂.orderEmbOfFin hI₂))
          (T.image (K.orderEmbOfFin hK))) ^ 2
      have hswap1 : ∀ σ₁ σ₂, (∑ τ : Equiv.Perm (Fin k), ∑ S : Finset (Fin m),
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card, f σ₁ σ₂ τ S T) =
          ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            ∑ τ : Equiv.Perm (Fin k), f σ₁ σ₂ τ S T := fun σ₁ σ₂ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
      have hswap2 : ∀ σ₁, (∑ σ₂ : Equiv.Perm (Fin n₂), ∑ S : Finset (Fin m),
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            ∑ τ : Equiv.Perm (Fin k), f σ₁ σ₂ τ S T) =
          ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k), f σ₁ σ₂ τ S T := fun σ₁ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
      have hswap3 : (∑ σ₁ : Equiv.Perm (Fin n₁), ∑ S : Finset (Fin m),
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            ∑ σ₂ : Equiv.Perm (Fin n₂), ∑ τ : Equiv.Perm (Fin k), f σ₁ σ₂ τ S T) =
          ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
            ∑ σ₁ : Equiv.Perm (Fin n₁), ∑ σ₂ : Equiv.Perm (Fin n₂),
              ∑ τ : Equiv.Perm (Fin k), f σ₁ σ₂ τ S T := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
      change (∑ σ₁, ∑ σ₂, ∑ τ, ∑ S, ∑ T ∈ _, f σ₁ σ₂ τ S T) = _
      simp_rw [hswap1, hswap2]
      rw [hswap3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T hT ↦ hperm_sum S T hT
    rw [houter]; ring
  have hsum_step :
      (∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
        ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
          ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            ∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
              (stackedMinor (A + signedPermMatrix g₁ * C * signedPermMatrix h)
                (B + signedPermMatrix g₂ * D * signedPermMatrix h) I₁ I₂ K) ^ 2) =
        ((2 : ℝ) ^ (n₁ + n₂ + k) * (n₁ ! : ℝ) * (n₂ ! : ℝ) * (k ! : ℝ)) *
          ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
                  if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
                    (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
                      ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
                      (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
                    (((n₁.choose (splitLeftPart S).card : ℝ)⁻¹ *
                      (n₂.choose (splitRightPart S).card : ℝ)⁻¹ *
                      (k.choose S.card : ℝ)⁻¹) *
                      minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card)
                  else 0 else 0 else 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I₁ hI₁ ↦ Finset.sum_congr rfl fun I₂ hI₂ ↦
      Finset.sum_congr rfl fun K hK ↦ ?_
    have h1 := (Finset.mem_powersetCard.mp hI₁).2
    have h2 := (Finset.mem_powersetCard.mp hI₂).2
    have h3 := (Finset.mem_powersetCard.mp hK).2
    rw [hterm h1 h2 h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
  rw [hsum_step, ← mul_assoc]
  have hcard_cancel :
      ((Fintype.card (SignedPerm n₁) : ℝ)⁻¹ * (Fintype.card (SignedPerm n₂) : ℝ)⁻¹ *
          (Fintype.card (SignedPerm k) : ℝ)⁻¹) *
        ((2 : ℝ) ^ (n₁ + n₂ + k) * (n₁ ! : ℝ) * (n₂ ! : ℝ) * (k ! : ℝ)) = 1 := by
    simp only [SignedPerm.card_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ * (2 : ℝ) ^ k = (2 : ℝ) ^ (n₁ + n₂ + k) := by
      simp [pow_add]
    have hp1 : (2 : ℝ) ^ n₁ * (n₁ ! : ℝ) ≠ 0 := mul_ne_zero (by positivity) (by positivity)
    have hp2 : (2 : ℝ) ^ n₂ * (n₂ ! : ℝ) ≠ 0 := mul_ne_zero (by positivity) (by positivity)
    have hp3 : (2 : ℝ) ^ k * (k ! : ℝ) ≠ 0 := mul_ne_zero (by positivity) (by positivity)
    rw [← h2]; field_simp [hp1, hp2, hp3]
  rw [hcard_cancel, one_mul]
  let G : Finset (Fin n₁) → Finset (Fin n₂) → Finset (Fin k) →
      Finset (Fin r) → Finset (Fin s) → Finset (Fin m) → ℝ := fun I₁ I₂ K U₁ U₂ T ↦
    if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
      (stackedMinor A B (U₁ᶜ.image (I₁.orderEmbOfFin hI₁))
        (U₂ᶜ.image (I₂.orderEmbOfFin hI₂)) (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
      (((n₁.choose U₁.card : ℝ)⁻¹ * (n₂.choose U₂.card : ℝ)⁻¹ *
        (k.choose (U₁.card + U₂.card) : ℝ)⁻¹) * minorSumCoeff C D U₁.card U₂.card)
    else 0 else 0 else 0
  have hreidx_S :
      (∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
        ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
          ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            ∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
              if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
                (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
                  ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
                  (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
                (((n₁.choose (splitLeftPart S).card : ℝ)⁻¹ *
                  (n₂.choose (splitRightPart S).card : ℝ)⁻¹ *
                  (k.choose S.card : ℝ)⁻¹) *
                  minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card)
              else 0 else 0 else 0) =
      ∑ U₁ : Finset (Fin r), ∑ U₂ : Finset (Fin s),
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
              ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
                G I₁ I₂ K U₁ U₂ T := by
    have hsplit : ∀ I₁ I₂ K,
        (∑ S : Finset (Fin m), ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard S.card,
          if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
            (stackedMinor A B ((splitLeftPart Sᶜ).image (I₁.orderEmbOfFin hI₁))
              ((splitRightPart Sᶜ).image (I₂.orderEmbOfFin hI₂))
              (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 *
            (((n₁.choose (splitLeftPart S).card : ℝ)⁻¹ *
              (n₂.choose (splitRightPart S).card : ℝ)⁻¹ *
              (k.choose S.card : ℝ)⁻¹) *
              minorSumCoeff C D (splitLeftPart S).card (splitRightPart S).card)
          else 0 else 0 else 0) =
        ∑ U₁ : Finset (Fin r), ∑ U₂ : Finset (Fin s),
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
            G I₁ I₂ K U₁ U₂ T := fun I₁ I₂ K ↦ by
      rw [← splitPartEquiv.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun U₁ _ ↦ Finset.sum_congr rfl fun U₂ _ ↦ ?_
      have hcard_S : (splitPartEquiv.symm (U₁, U₂)).card = U₁.card + U₂.card := by
        rw [← card_splitLeft_add_splitRight, splitLeftPart_symm, splitRightPart_symm]
      simp only [splitLeftPart_compl, splitRightPart_compl, splitLeftPart_symm,
        splitRightPart_symm, hcard_S, G]
    simp_rw [hsplit]
    have hs1 : ∀ I₁ I₂, (∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
        ∑ U₁ : Finset (Fin r), ∑ U₂ : Finset (Fin s),
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
            G I₁ I₂ K U₁ U₂ T) =
        ∑ U₁ : Finset (Fin r), ∑ U₂ : Finset (Fin s),
          ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
              G I₁ I₂ K U₁ U₂ T := fun I₁ I₂ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun U₁ _ ↦ Finset.sum_comm
    have hs2 : ∀ I₁, (∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
        ∑ U₁ : Finset (Fin r), ∑ U₂ : Finset (Fin s),
          ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
              G I₁ I₂ K U₁ U₂ T) =
        ∑ U₁ : Finset (Fin r), ∑ U₂ : Finset (Fin s),
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
              ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
                G I₁ I₂ K U₁ U₂ T := fun I₁ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun U₁ _ ↦ Finset.sum_comm
    simp_rw [hs1, hs2]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun U₁ _ ↦ Finset.sum_comm
  rw [hreidx_S]
  have hpart_univ : ∀ {N : ℕ} (F : Finset (Fin N) → ℝ), (∑ U : Finset (Fin N), F U) =
      ∑ c ∈ Finset.range (N + 1), ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard c, F U := by
    intro N F
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin N))))
      (t := Finset.range (N + 1)) (g := Finset.card)
      (fun U _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ U).trans_eq (Fintype.card_fin N))))]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext U; simp
  have hpart1 : ∀ U₁ : Finset (Fin r),
      (∑ U₂ : Finset (Fin s),
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
              ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + U₂.card),
                G I₁ I₂ K U₁ U₂ T) =
      ∑ b₂ ∈ Finset.range (s + 1), ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
              ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + b₂),
                G I₁ I₂ K U₁ U₂ T := fun U₁ ↦ by
    rw [hpart_univ]; refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun U₂ hU₂ ↦ ?_
    rw [(Finset.mem_powersetCard.mp hU₂).2]
  simp_rw [hpart1]; rw [hpart_univ (N := r)]
  have hpart2 :
      (∑ a₂ ∈ Finset.range (r + 1), ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
        ∑ b₂ ∈ Finset.range (s + 1), ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
          ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (U₁.card + b₂),
                  G I₁ I₂ K U₁ U₂ T) =
      ∑ a₂ ∈ Finset.range (r + 1), ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
        ∑ b₂ ∈ Finset.range (s + 1), ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
          ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                  G I₁ I₂ K U₁ U₂ T :=
    Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun U₁ hU₁ ↦ by
      rw [(Finset.mem_powersetCard.mp hU₁).2]
  rw [hpart2]
  have hpull :
      (∑ a₂ ∈ Finset.range (r + 1), ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
        ∑ b₂ ∈ Finset.range (s + 1), ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
          ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                  G I₁ I₂ K U₁ U₂ T) =
      ∑ a₂ ∈ Finset.range (r + 1), ∑ b₂ ∈ Finset.range (s + 1),
        ((n₁.choose a₂ : ℝ)⁻¹ * (n₂.choose b₂ : ℝ)⁻¹ * (k.choose (a₂ + b₂) : ℝ)⁻¹ *
          minorSumCoeff C D a₂ b₂) *
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
                ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                  ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                    if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
                      (stackedMinor A B (U₁ᶜ.image (I₁.orderEmbOfFin hI₁))
                        (U₂ᶜ.image (I₂.orderEmbOfFin hI₂)) (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2
                    else 0 else 0 else 0 := by
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hsw_U1 : ∀ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
        (∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
          ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                  G I₁ I₂ K U₁ U₂ T) =
        ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                  G I₁ I₂ K U₁ U₂ T := fun U₁ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hsw_U1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U₁ hU₁ ↦ ?_
    have ha₂ : U₁.card = a₂ := (Finset.mem_powersetCard.mp hU₁).2
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U₂ hU₂ ↦ ?_
    have hb₂ : U₂.card = b₂ := (Finset.mem_powersetCard.mp hU₂).2
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    dsimp only [G]; rw [ha₂, hb₂]; split_ifs <;> ring
  rw [hpull]
  refine Finset.sum_congr rfl fun a₂ ha₂_mem ↦ Finset.sum_congr rfl fun b₂ hb₂_mem ↦ ?_
  have ha₂ : a₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂_mem)
  have hb₂ : b₂ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂_mem)
  have hK_sum : ∀ (I₁' : Finset (Fin n₁)) (I₂' : Finset (Fin n₂)),
      (∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
        ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
          if hK : K.card = m then
            (stackedMinor A B I₁' I₂' (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 else 0) =
      ((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) *
        ∑ K' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r - a₂ + (s - b₂)),
          (stackedMinor A B I₁' I₂' K') ^ 2 := fun I₁' I₂' ↦ by
    have heq := sum_powersetCard_compl_image (N := k) (by omega : a₂ + b₂ ≤ m)
      (fun K' ↦ (stackedMinor A B I₁' I₂' K') ^ 2)
    rwa [show m - (a₂ + b₂) = r - a₂ + (s - b₂) by omega] at heq
  have hI2_sum : ∀ (I₁' : Finset (Fin n₁)),
      (∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
        ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
          ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
              if hI₂ : I₂.card = s then if hK : K.card = m then
                (stackedMinor A B I₁' (U₂ᶜ.image (I₂.orderEmbOfFin hI₂))
                  (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 else 0 else 0) =
      ((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) *
        ((n₂ - (s - b₂)).choose b₂ : ℝ) *
        ∑ I₂' ∈ (Finset.univ : Finset (Fin n₂)).powersetCard (s - b₂),
          ∑ K' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r - a₂ + (s - b₂)),
            (stackedMinor A B I₁' I₂' K') ^ 2 := fun I₁' ↦ by
    have hcon :
        (∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
          ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
            ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
              ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                if hI₂ : I₂.card = s then if hK : K.card = m then
                  (stackedMinor A B I₁' (U₂ᶜ.image (I₂.orderEmbOfFin hI₂))
                    (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2 else 0 else 0) =
        ((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) *
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
              if hI₂ : I₂.card = s then
                ∑ K' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r - a₂ + (s - b₂)),
                  (stackedMinor A B I₁' (U₂ᶜ.image (I₂.orderEmbOfFin hI₂)) K') ^ 2
              else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I₂ hI₂ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U₂ _ ↦ ?_
      have h2 := (Finset.mem_powersetCard.mp hI₂).2
      rw [dite_eq_left h2, ← hK_sum I₁' _]
      refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
      rw [dite_eq_left h2]
    have hI2_raw := sum_powersetCard_compl_image (N := n₂) hb₂
      (fun I₂' ↦ ∑ K' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r - a₂ + (s - b₂)),
        (stackedMinor A B I₁' I₂' K') ^ 2)
    rw [hcon, hI2_raw]; ring
  have hI1_sum :
      (∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
        ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
          ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
            ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
              ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                  if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
                    (stackedMinor A B (U₁ᶜ.image (I₁.orderEmbOfFin hI₁))
                      (U₂ᶜ.image (I₂.orderEmbOfFin hI₂)) (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2
                  else 0 else 0 else 0) =
      ((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) *
        ((n₂ - (s - b₂)).choose b₂ : ℝ) *
        ((n₁ - (r - a₂)).choose a₂ : ℝ) * minorSumCoeff A B (r - a₂) (s - b₂) := by
    have hcon :
        (∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
          ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
              ∑ U₂ ∈ (Finset.univ : Finset (Fin s)).powersetCard b₂,
                ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
                  ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (a₂ + b₂),
                    if hI₁ : I₁.card = r then if hI₂ : I₂.card = s then if hK : K.card = m then
                      (stackedMinor A B (U₁ᶜ.image (I₁.orderEmbOfFin hI₁))
                        (U₂ᶜ.image (I₂.orderEmbOfFin hI₂)) (Tᶜ.image (K.orderEmbOfFin hK))) ^ 2
                    else 0 else 0 else 0) =
        ((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) *
          ((n₂ - (s - b₂)).choose b₂ : ℝ) *
          ∑ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
            ∑ U₁ ∈ (Finset.univ : Finset (Fin r)).powersetCard a₂,
              if hI₁ : I₁.card = r then
                ∑ I₂' ∈ (Finset.univ : Finset (Fin n₂)).powersetCard (s - b₂),
                  ∑ K' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r - a₂ + (s - b₂)),
                    (stackedMinor A B (U₁ᶜ.image (I₁.orderEmbOfFin hI₁)) I₂' K') ^ 2
              else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I₁ hI₁ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U₁ _ ↦ ?_
      have h1 := (Finset.mem_powersetCard.mp hI₁).2
      rw [dite_eq_left h1, ← hI2_sum _]
      refine Finset.sum_congr rfl fun I₂ _ ↦ Finset.sum_congr rfl fun U₂ _ ↦
        Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
      rw [dite_eq_left h1]
    have hI1_raw := sum_powersetCard_compl_image (N := n₁) ha₂
      (fun I₁' ↦ ∑ I₂' ∈ (Finset.univ : Finset (Fin n₂)).powersetCard (s - b₂),
        ∑ K' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r - a₂ + (s - b₂)),
          (stackedMinor A B I₁' I₂' K') ^ 2)
    rw [hcon, hI1_raw, minorSumCoeff_def]; ring
  rw [hI1_sum]; simp only [div_eq_mul_inv]; ring

end Papers.arxiv_2205_00495
