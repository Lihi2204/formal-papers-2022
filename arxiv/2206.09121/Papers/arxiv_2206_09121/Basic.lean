module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Polishchuk, Chen Wang, "Linear
   subspaces in cubic hypersurfaces", arXiv:2206.09121, https://arxiv.org/abs/2206.09121, DOI:
   https://doi.org/10.1007/s11856-024-2675-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09121.Defs

/-!
# Coordinate Linear Ideals, Equivalence Transfer, and Variable Slicing

This module develops the coordinate-ideal, linear-equivalence transfer, and left-variable slicing
lemmas on `MvPolynomial` used across Sections 2–4 of `arXiv:2206.09121v1`, including the
extension-of-ideals principle `I = S · I'` (`[KP, Lemma 3.2]`, cited at `main.tex:258, 383, 500`).

## Main declarations

* `Papers.arxiv_2206_09121.coordSubspace`: subspace of linear forms spanned by a variable set.
* `Papers.arxiv_2206_09121.mem_linearIdeal_coordSubspace_iff`: monomial-support criterion for
  membership in a coordinate linear ideal.
* `Papers.arxiv_2206_09121.homogeneousPartEquiv`: `K`-linear equivalence induced by a linear
  change of coordinates on homogeneous components of an ideal.
* `Papers.arxiv_2206_09121.homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot`: quadratic
  containment `I_2 ⊆ S(W)` when `⋂_i P_i = 0` and `W = ∑_i P_i`.
* `Papers.arxiv_2206_09121.exists_cubic_decomp_of_mem_iInf_linearIdeal`: cubic decomposition
  `f = f₀ + ∑_j ℓ_j q_j` with `f₀ ∈ S(W)_3` and `q_j ∈ I_2` when `⋂_i P_i = 0`.

## Source correspondence

* Section 2.1 (`main.tex:258-269`) and Section 3.1 (`main.tex:380-385`, `[KP, Lemma 3.2]`):
  `homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot` and
  `exists_cubic_decomp_of_mem_iInf_linearIdeal`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

/-! ### Coordinate Linear Subspaces and Monomial Support Characterization -/

/-- The subspace of `LinearForms σ K` spanned by coordinate variables in `S : Set σ`. -/
def coordSubspace {σ : Type*} (K : Type*) [CommSemiring K] (S : Set σ) :
    Submodule K ↥(LinearForms σ K) :=
  Submodule.span K (varLinearForm K '' S)

lemma coordSubspace_def {σ : Type*} (K : Type*) [CommSemiring K] (S : Set σ) :
    coordSubspace K S = Submodule.span K (varLinearForm K '' S) := by
  rfl

lemma linearIdeal_coordSubspace {σ : Type*} (K : Type*) [CommSemiring K] (S : Set σ) :
    linearIdeal (coordSubspace K S) = Ideal.span (MvPolynomial.X '' S) := by
  rw [linearIdeal_def, coordSubspace_def]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨ℓ, hℓ, rfl⟩
    induction hℓ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩
      exact Ideal.subset_span ⟨i, hi, (coe_varLinearForm K i).symm⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Submodule.coe_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hx
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Ideal.subset_span
      ⟨varLinearForm K i, Submodule.subset_span ⟨i, hi, rfl⟩, coe_varLinearForm K i⟩

/-- Algebra endomorphism killing coordinate variables in `S` and fixing variables outside `S`. -/
def killCoord {σ K : Type*} [CommSemiring K] (S : Set σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K := by
  classical
  exact MvPolynomial.aeval fun i ↦ if i ∈ S then 0 else MvPolynomial.X i

lemma killCoord_X {σ K : Type*} [CommSemiring K] (S : Set σ) (i : σ) [Decidable (i ∈ S)] :
    killCoord S (MvPolynomial.X i : MvPolynomial σ K) =
      if i ∈ S then 0 else MvPolynomial.X i := by
  simp only [killCoord, MvPolynomial.aeval_X]
  split_ifs <;> rfl

private lemma killCoord_monomial_of_forall {σ K : Type*} [CommSemiring K] (S : Set σ)
    (d : σ →₀ ℕ) (c : K) (h : ∀ i ∈ S, d i = 0) :
    killCoord S (MvPolynomial.monomial d c) = MvPolynomial.monomial d c := by
  classical
  induction d using Finsupp.induction generalizing c with
  | zero => simp [killCoord]
  | single_add a n d' ha hn ih =>
    have haS : a ∉ S := fun haS ↦ by
      have h0 := h a haS
      simp [Finsupp.single_eq_same, hn] at h0
    have hd' : ∀ i ∈ S, d' i = 0 := fun i hi ↦ by
      have h0 := h i hi
      rw [Finsupp.add_apply, add_eq_zero] at h0
      exact h0.2
    have hmul :
        MvPolynomial.monomial (Finsupp.single a n + d') c =
          (MvPolynomial.X a) ^ n * MvPolynomial.monomial d' c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, map_mul, map_pow, killCoord_X]
    simp only [haS, ↓reduceIte, ih c hd']

private lemma killCoord_monomial_of_not_forall {σ K : Type*} [CommSemiring K] (S : Set σ)
    (d : σ →₀ ℕ) (c : K) (h : ¬ ∀ i ∈ S, d i = 0) :
    killCoord S (MvPolynomial.monomial d c) = 0 := by
  classical
  induction d using Finsupp.induction generalizing c with
  | zero => exact (h fun _ _ ↦ rfl).elim
  | single_add a n d' ha hn ih =>
    have hmul :
        MvPolynomial.monomial (Finsupp.single a n + d') c =
          (MvPolynomial.X a) ^ n * MvPolynomial.monomial d' c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, map_mul, map_pow, killCoord_X]
    by_cases haS : a ∈ S
    · simp only [haS, ↓reduceIte, zero_pow hn, zero_mul]
    · have hd' : ¬ ∀ i ∈ S, d' i = 0 := fun hall ↦ h fun i hi ↦ by
        have hne : i ≠ a := fun hEq ↦ haS (hEq ▸ hi)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, hall i hi, add_zero]
      simp only [haS, ↓reduceIte, ih c hd', mul_zero]

lemma killCoord_monomial {σ K : Type*} [CommSemiring K] (S : Set σ)
    (d : σ →₀ ℕ) (c : K) [Decidable (∀ i ∈ S, d i = 0)] :
    killCoord S (MvPolynomial.monomial d c) =
      if ∀ i ∈ S, d i = 0 then MvPolynomial.monomial d c else 0 := by
  split_ifs with h
  · exact killCoord_monomial_of_forall S d c h
  · exact killCoord_monomial_of_not_forall S d c h

private lemma coeff_killCoord_of_forall {σ K : Type*} [CommSemiring K] (S : Set σ)
    (f : MvPolynomial σ K) (d : σ →₀ ℕ) (hd : ∀ i ∈ S, d i = 0) :
    (killCoord S f).coeff d = f.coeff d := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    by_cases hm : ∀ i ∈ S, m i = 0
    · rw [killCoord_monomial_of_forall S m c hm]
    · rw [killCoord_monomial_of_not_forall S m c hm]
      have hz : (0 : MvPolynomial σ K).coeff d = 0 := rfl
      rw [hz, MvPolynomial.coeff_monomial]
      split_ifs with hmd
      · subst hmd; exact (hm hd).elim
      · rfl
  | add p q hp hq =>
    have hadd : ∀ g₁ g₂ : MvPolynomial σ K, (g₁ + g₂).coeff d = g₁.coeff d + g₂.coeff d :=
      fun _ _ ↦ rfl
    rw [map_add, hadd, hp, hq, hadd]

private lemma coeff_killCoord_of_not_forall {σ K : Type*} [CommSemiring K] (S : Set σ)
    (f : MvPolynomial σ K) (d : σ →₀ ℕ) (hd : ¬ ∀ i ∈ S, d i = 0) :
    (killCoord S f).coeff d = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    by_cases hm : ∀ i ∈ S, m i = 0
    · rw [killCoord_monomial_of_forall S m c hm, MvPolynomial.coeff_monomial]
      split_ifs with hmd
      · subst hmd; exact (hd hm).elim
      · rfl
    · rw [killCoord_monomial_of_not_forall S m c hm]; rfl
  | add p q hp hq =>
    have hadd : ∀ g₁ g₂ : MvPolynomial σ K, (g₁ + g₂).coeff d = g₁.coeff d + g₂.coeff d :=
      fun _ _ ↦ rfl
    rw [map_add, hadd, hp, hq, add_zero]

lemma coeff_killCoord {σ K : Type*} [CommSemiring K] (S : Set σ)
    (f : MvPolynomial σ K) (d : σ →₀ ℕ) [Decidable (∀ i ∈ S, d i = 0)] :
    (killCoord S f).coeff d = if ∀ i ∈ S, d i = 0 then f.coeff d else 0 := by
  split_ifs with h
  · exact coeff_killCoord_of_forall S f d h
  · exact coeff_killCoord_of_not_forall S f d h

/-- A polynomial `f` belongs to the coordinate linear ideal `(X_i : i ∈ S)` if and only if every
monomial in the support of `f` has positive degree in at least one variable from `S`. -/
lemma mem_linearIdeal_coordSubspace_iff {σ K : Type*} [CommRing K]
    (S : Set σ) (f : MvPolynomial σ K) :
    f ∈ linearIdeal (coordSubspace K S) ↔ ∀ d ∈ f.support, ∃ i ∈ S, d i ≠ 0 := by
  classical
  rw [linearIdeal_coordSubspace]
  constructor
  · intro hf
    have hker :
        Ideal.span (MvPolynomial.X '' S) ≤ RingHom.ker (killCoord (K := K) S).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp [RingHom.mem_ker, killCoord_X, hi]
    have h0 : killCoord S f = 0 := hker hf
    intro d hd
    have hcd : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    by_contra hall
    push Not at hall
    have hk : (killCoord S f).coeff d = f.coeff d := by
      rw [coeff_killCoord]
      split_ifs
      rfl
    have h0d : (killCoord S f).coeff d = 0 := by rw [h0]; rfl
    exact hcd (hk.symm.trans h0d)
  · intro hsupp
    rw [← f.support_sum_monomial_coeff]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    obtain ⟨i, hiS, hdi⟩ := hsupp d hd
    have hle : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases hij : i = j
      · subst hij
        rw [Finsupp.single_eq_same]
        exact Nat.pos_of_ne_zero hdi
      · simp [hij]
    have hd_eq : Finsupp.single i 1 + (d - Finsupp.single i 1) = d :=
      add_tsub_cancel_of_le hle
    have hmon :
        MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hd_eq]
    rw [hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hiS, rfl⟩)

lemma finrank_coordSubspace {σ K : Type*} [Field K] [Finite σ] (S : Finset σ) :
    Module.finrank K (coordSubspace K (S : Set σ)) = S.card := by
  cases nonempty_fintype σ
  rw [coordSubspace_def]
  have hli : LinearIndependent K (fun i : S ↦ varLinearForm K (i : σ)) := by
    have h1 := (linearFormsBasis σ K).linearIndependent.comp (Subtype.val : S → σ)
      Subtype.val_injective
    simpa [Function.comp_def] using h1
  have himg : varLinearForm K '' (S : Set σ) = Set.range (fun i : S ↦ varLinearForm K (i : σ)) := by
    ext x
    simp
  rw [himg, finrank_span_eq_card hli, Fintype.card_coe]

/-! ### Equivalence Transfer for Homogeneous Components and Intersections -/

lemma map_liftLinearEquiv_iInf_linearIdeal {ι σ τ K : Type*} [CommSemiring K]
    [Finite σ] [Finite τ] (e : ↥(LinearForms σ K) ≃ₗ[K] ↥(LinearForms τ K))
    (P : ι → Submodule K ↥(LinearForms σ K)) :
    Ideal.map (liftLinearEquiv e).toRingHom (⨅ i, linearIdeal (P i)) =
      ⨅ i, linearIdeal ((P i).map e.toLinearMap) := by
  ext y
  simp only [Ideal.mem_iInf]
  have hmem : ∀ J : Ideal (MvPolynomial σ K),
      y ∈ Ideal.map (liftLinearEquiv e).toRingHom J ↔ (liftLinearEquiv e).symm y ∈ J := by
    intro J
    constructor
    · intro hy
      have h' := Ideal.mem_map_of_mem (liftLinearEquiv e).symm.toRingHom hy
      rw [Ideal.map_map] at h'
      have hcomp :
          (liftLinearEquiv e).symm.toRingHom.comp (liftLinearEquiv e).toRingHom =
            RingHom.id (MvPolynomial σ K) :=
        RingHom.ext fun x ↦ (liftLinearEquiv e).symm_apply_apply x
      rwa [hcomp, Ideal.map_id] at h'
    · intro hy
      have h' := Ideal.mem_map_of_mem (liftLinearEquiv e).toRingHom hy
      have hyy : (liftLinearEquiv e).toRingHom ((liftLinearEquiv e).symm y) = y :=
        (liftLinearEquiv e).apply_symm_apply y
      rwa [hyy] at h'
  rw [hmem, Ideal.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  have hmap_eq :
      Ideal.map (liftLinearEquiv e).toRingHom (linearIdeal (P i)) =
        linearIdeal ((P i).map e.toLinearMap) := by
    have hrh : (liftLinearEquiv e).toRingHom = (liftLinearMap e.toLinearMap).toRingHom :=
      RingHom.ext fun z ↦ liftLinearEquiv_apply e z
    rw [hrh, map_liftLinearMap_linearIdeal]
  rw [← hmap_eq]
  exact (hmem (linearIdeal (P i))).symm

/-- Linear equivalence induced by `liftLinearEquiv e` on degree-`d` homogeneous components of an
ideal. -/
def homogeneousPartEquiv {σ τ K : Type*} [CommSemiring K] [Finite σ] [Finite τ]
    (e : ↥(LinearForms σ K) ≃ₗ[K] ↥(LinearForms τ K))
    (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    ↥(homogeneousPart I d) ≃ₗ[K]
      ↥(homogeneousPart (Ideal.map (liftLinearEquiv e).toRingHom I) d) where
  toFun x :=
    ⟨liftLinearEquiv e x.1,
      mem_homogeneousPart.mpr
        ⟨Ideal.mem_map_of_mem _ (mem_homogeneousPart.mp x.2).1,
          by
            rw [liftLinearEquiv_apply]
            exact isHomogeneous_liftLinearMap e.toLinearMap (mem_homogeneousPart.mp x.2).2⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change liftLinearEquiv e (x.1 + y.1) = liftLinearEquiv e x.1 + liftLinearEquiv e y.1
    exact map_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    change liftLinearEquiv e (c • x.1) = c • liftLinearEquiv e x.1
    exact map_smul _ _ _
  invFun y :=
    ⟨(liftLinearEquiv e).symm y.1,
      mem_homogeneousPart.mpr
        ⟨by
          have hy := (mem_homogeneousPart.mp y.2).1
          have h' := Ideal.mem_map_of_mem (liftLinearEquiv e).symm.toRingHom hy
          rw [Ideal.map_map] at h'
          have hcomp :
              (liftLinearEquiv e).symm.toRingHom.comp (liftLinearEquiv e).toRingHom =
                RingHom.id (MvPolynomial σ K) :=
            RingHom.ext fun z ↦ (liftLinearEquiv e).symm_apply_apply z
          rwa [hcomp, Ideal.map_id] at h',
        by
          rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
          exact isHomogeneous_liftLinearMap e.symm.toLinearMap (mem_homogeneousPart.mp y.2).2⟩⟩
  left_inv x := Subtype.ext ((liftLinearEquiv e).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((liftLinearEquiv e).apply_symm_apply y.1)

lemma finrank_homogeneousPart_map_liftLinearEquiv {σ τ K : Type*} [Field K]
    [Finite σ] [Finite τ] (e : ↥(LinearForms σ K) ≃ₗ[K] ↥(LinearForms τ K))
    (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Module.finrank K (homogeneousPart (Ideal.map (liftLinearEquiv e).toRingHom I) d) =
      Module.finrank K (homogeneousPart I d) :=
  (homogeneousPartEquiv e I d).symm.finrank_eq

/-! ### Degree-0 and Degree-1 Components of Linear Ideals -/

lemma homogeneousPart_zero_linearIdeal {σ K : Type*} [CommRing K]
    (P : Submodule K ↥(LinearForms σ K)) :
    homogeneousPart (linearIdeal P) 0 = ⊥ := by
  ext f
  simp only [mem_homogeneousPart, Submodule.mem_bot]
  refine ⟨fun ⟨hfP, hf0⟩ ↦ ?_,
    fun hf ↦ hf.symm ▸ ⟨Ideal.zero_mem _, MvPolynomial.isHomogeneous_zero σ K 0⟩⟩
  have hconst : f.coeff 0 = 0 := by
    have hker : linearIdeal P ≤ RingHom.ker (MvPolynomial.constantCoeff (R := K) (σ := σ)) := by
      rw [linearIdeal_def, Ideal.span_le]
      rintro _ ⟨ℓ, _, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
      exact ℓ.2.coeff_eq_zero (by simp)
    simpa [MvPolynomial.constantCoeff_eq] using hker hfP
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hf0
  rw [hf0, hconst, map_zero]

lemma mem_linearIdeal_linearForm_iff {σ K : Type*} [Field K] [Finite σ]
    (P : Submodule K ↥(LinearForms σ K)) (ℓ : ↥(LinearForms σ K)) :
    (ℓ : MvPolynomial σ K) ∈ linearIdeal P ↔ ℓ ∈ P := by
  refine ⟨fun h ↦ ?_, mem_linearIdeal_of_mem⟩
  obtain ⟨U, hPU⟩ := Submodule.exists_isCompl P
  let ρ : ↥(LinearForms σ K) →ₗ[K] ↥(LinearForms σ K) := U.projection P hPU.symm
  have hP0 : P.map ρ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨p, hp, rfl⟩
    rw [Submodule.mem_bot]
    exact U.projection_apply_of_mem_right hPU.symm hp
  have himg : liftLinearMap ρ (ℓ : MvPolynomial σ K) ∈
      Ideal.map (liftLinearMap ρ).toRingHom (linearIdeal P) :=
    Ideal.mem_map_of_mem _ h
  rw [map_liftLinearMap_linearIdeal, hP0, linearIdeal_bot, Ideal.mem_bot,
    liftLinearMap_coe_linearForm] at himg
  have hρ0 : ρ ℓ = 0 := Subtype.ext himg
  exact (U.projection_apply_eq_zero_iff hPU.symm).mp hρ0

lemma homogeneousPart_one_iInf_linearIdeal {ι σ K : Type*} [Field K] [Finite σ]
    (P : ι → Submodule K ↥(LinearForms σ K)) :
    homogeneousPart (⨅ i, linearIdeal (P i)) 1 =
      (⨅ i, P i).map (LinearForms σ K).subtype := by
  ext f
  simp only [mem_homogeneousPart, Ideal.mem_iInf, Submodule.mem_map, Submodule.mem_iInf,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨hfI, hf1⟩
    exact ⟨⟨f, hf1⟩, fun i ↦ (mem_linearIdeal_linearForm_iff (P i) ⟨f, hf1⟩).mp (hfI i), rfl⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨fun i ↦ mem_linearIdeal_of_mem (hℓ i), ℓ.2⟩

/-! ### Left-Variable Slicing on `MvPolynomial (α ⊕ β) K` (`[KP, Lemma 3.2]`) -/

section SliceLeft

private def sumFinsupp {α β : Type*} (dL : α →₀ ℕ) (dR : β →₀ ℕ) : α ⊕ β →₀ ℕ :=
  dL.embDomain ⟨Sum.inl, Sum.inl_injective⟩ + dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩

private lemma sumFinsupp_inl {α β : Type*} (dL : α →₀ ℕ) (dR : β →₀ ℕ) (a : α) :
    sumFinsupp dL dR (Sum.inl a) = dL a := by
  rw [sumFinsupp, Finsupp.add_apply,
    Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩),
    Finsupp.embDomain_of_notMem_range]
  · simp
  · simp

private lemma sumFinsupp_inr {α β : Type*} (dL : α →₀ ℕ) (dR : β →₀ ℕ) (b : β) :
    sumFinsupp dL dR (Sum.inr b) = dR b := by
  rw [sumFinsupp, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range,
    Finsupp.embDomain_apply (f := ⟨Sum.inr, Sum.inr_injective⟩)]
  · simp
  · simp

private def fstFinsupp {α β : Type*} [Finite α] (d : α ⊕ β →₀ ℕ) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)

private def sndFinsupp {α β : Type*} [Finite β] (d : α ⊕ β →₀ ℕ) : β →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun b ↦ d (Sum.inr b)

private lemma sumFinsupp_fst_snd {α β : Type*} [Finite α] [Finite β] (d : α ⊕ β →₀ ℕ) :
    sumFinsupp (fstFinsupp d) (sndFinsupp d) = d := by
  ext x
  cases x with
  | inl a => simp [sumFinsupp_inl, fstFinsupp]
  | inr b => simp [sumFinsupp_inr, sndFinsupp]

private lemma degree_sumFinsupp {α β : Type*} (dL : α →₀ ℕ) (dR : β →₀ ℕ) :
    (sumFinsupp dL dR).degree = dL.degree + dR.degree := by
  rw [sumFinsupp, map_add]
  congr 1 <;> simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_embDomain]

private def sliceLeft {α β K : Type*} [CommSemiring K] [Fintype α] (dR : β →₀ ℕ) :
    MvPolynomial (α ⊕ β) K →ₗ[K] MvPolynomial α K := by
  classical
  exact
    { toFun := fun f ↦
        ∑ dL ∈ f.support.image (fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)),
          MvPolynomial.monomial dL (f.coeff (sumFinsupp dL dR))
      map_add' := fun f g ↦ by
        ext dL
        have haddL : ∀ p q : MvPolynomial α K, (p + q).coeff dL = p.coeff dL + q.coeff dL :=
          fun _ _ ↦ rfl
        have haddR :
            ∀ p q : MvPolynomial (α ⊕ β) K, ∀ m, (p + q).coeff m = p.coeff m + q.coeff m :=
          fun _ _ _ ↦ rfl
        rw [haddL]
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        have hmem : ∀ h : MvPolynomial (α ⊕ β) K,
            h.coeff (sumFinsupp dL dR) ≠ 0 →
              dL ∈ h.support.image
                (fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)) := by
          intro h hc
          refine Finset.mem_image.mpr ⟨sumFinsupp dL dR, MvPolynomial.mem_support_iff.mpr hc, ?_⟩
          ext a
          simp [sumFinsupp_inl]
        have heval : ∀ (S : Finset (α →₀ ℕ)) (h : MvPolynomial (α ⊕ β) K),
            (h.coeff (sumFinsupp dL dR) ≠ 0 → dL ∈ S) →
              (∑ x ∈ S, if x = dL then h.coeff (sumFinsupp x dR) else 0) =
                h.coeff (sumFinsupp dL dR) := by
          intro S h hS
          by_cases hc : h.coeff (sumFinsupp dL dR) = 0
          · simp [hc]
          · rw [Finset.sum_ite_eq' S dL]
            simp [hS hc]
        rw [heval _ (f + g) (hmem (f + g)), heval _ f (hmem f), heval _ g (hmem g), haddR]
      map_smul' := fun c f ↦ by
        ext dL
        simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_monomial, Finset.mul_sum]
        by_cases hc : f.coeff (sumFinsupp dL dR) = 0
        · simp [hc]
        · have hdL :
              dL ∈ f.support.image
                (fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)) := by
            refine Finset.mem_image.mpr ⟨sumFinsupp dL dR, MvPolynomial.mem_support_iff.mpr hc, ?_⟩
            ext a; simp [sumFinsupp_inl]
          have hdL' :
              (c • f).coeff (sumFinsupp dL dR) ≠ 0 →
                dL ∈ (c • f).support.image
                  (fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)) := by
            intro hcf
            refine Finset.mem_image.mpr
              ⟨sumFinsupp dL dR, MvPolynomial.mem_support_iff.mpr hcf, ?_⟩
            ext a; simp [sumFinsupp_inl]
          by_cases hcf : (c • f).coeff (sumFinsupp dL dR) = 0
          · have hcf' : c * f.coeff (sumFinsupp dL dR) = 0 := by simpa using hcf
            rw [Finset.sum_eq_zero fun x _ ↦ ?_]
            · symm
              rw [Finset.sum_eq_zero fun x _ ↦ ?_]
              split_ifs with hx
              · subst hx; exact hcf'
              · exact mul_zero c
            · split_ifs with hx
              · subst hx; exact hcf'
              · rfl
          · rw [Finset.sum_ite_eq' _ dL]
            simp only [hdL' hcf, ↓reduceIte]
            have : (∑ x ∈ f.support.image
                (fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)),
                c * if x = dL then f.coeff (sumFinsupp x dR) else 0) =
                  c * f.coeff (sumFinsupp dL dR) := by
              rw [← Finset.mul_sum, Finset.sum_ite_eq' _ dL]
              simp [hdL]
            exact this.symm }

private lemma coeff_sliceLeft {α β K : Type*} [CommSemiring K] [Fintype α]
    (dR : β →₀ ℕ) (f : MvPolynomial (α ⊕ β) K) (dL : α →₀ ℕ) :
    (sliceLeft dR f).coeff dL = f.coeff (sumFinsupp dL dR) := by
  classical
  dsimp [sliceLeft]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hc : f.coeff (sumFinsupp dL dR) = 0
  · simp [hc]
  · have hdL :
        dL ∈ f.support.image (fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)) := by
      refine Finset.mem_image.mpr ⟨sumFinsupp dL dR, MvPolynomial.mem_support_iff.mpr hc, ?_⟩
      ext a; simp [sumFinsupp_inl]
    rw [Finset.sum_ite_eq' _ dL]
    simp [hdL]

private lemma isHomogeneous_sliceLeft {α β K : Type*} [CommSemiring K] [Fintype α]
    {f : MvPolynomial (α ⊕ β) K} {m : ℕ} (hf : f.IsHomogeneous m) (dR : β →₀ ℕ) :
    (sliceLeft dR f).IsHomogeneous (m - dR.degree) := by
  intro dL hdL
  rw [coeff_sliceLeft] at hdL
  have hdeg := hf hdL
  rw [Finsupp.weight_apply, Finsupp.sum] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  have hdeg' : (sumFinsupp dL dR).degree = m := by
    simpa [Finsupp.degree_apply] using hdeg
  rw [degree_sumFinsupp] at hdeg'
  have : dL.degree = m - dR.degree := by omega
  simpa [Finsupp.degree_apply] using this

private lemma sliceLeft_eq_zero_of_lt_degree {α β K : Type*} [CommSemiring K] [Fintype α]
    {f : MvPolynomial (α ⊕ β) K} {m : ℕ} (hf : f.IsHomogeneous m) {dR : β →₀ ℕ}
    (hlt : m < dR.degree) :
    sliceLeft dR f = 0 := by
  ext dL
  have hz : (0 : MvPolynomial α K).coeff dL = 0 := rfl
  rw [coeff_sliceLeft, hz]
  refine hf.coeff_eq_zero ?_
  rw [degree_sumFinsupp]
  omega

private lemma sliceLeft_X_inl_mul {α β K : Type*} [CommSemiring K] [Fintype α]
    (mR : β →₀ ℕ) (a : α) (g : MvPolynomial (α ⊕ β) K) :
    sliceLeft mR (MvPolynomial.X (Sum.inl a) * g) = MvPolynomial.X a * sliceLeft mR g := by
  classical
  ext dL
  rw [coeff_sliceLeft, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
  have hmem : Sum.inl a ∈ (sumFinsupp dL mR).support ↔ a ∈ dL.support := by
    simp [Finsupp.mem_support_iff, sumFinsupp_inl]
  by_cases ha : a ∈ dL.support
  · have ha' : Sum.inl a ∈ (sumFinsupp dL mR).support := hmem.mpr ha
    simp only [ha, ha', ↓reduceIte, coeff_sliceLeft]
    congr 1
    ext x
    cases x with
    | inl i => simp [sumFinsupp_inl, Finsupp.single_apply]
    | inr b => simp [sumFinsupp_inr]
  · have ha' : Sum.inl a ∉ (sumFinsupp dL mR).support := fun h ↦ ha (hmem.mp h)
    simp [ha, ha']

private lemma sliceLeft_X_inr_mul {α β K : Type*} [CommSemiring K] [Fintype α]
    (mR : β →₀ ℕ) (b : β) (g : MvPolynomial (α ⊕ β) K) :
    sliceLeft mR (MvPolynomial.X (Sum.inr b) * g) =
      if 1 ≤ mR b then sliceLeft (mR - Finsupp.single b 1) g else 0 := by
  classical
  have hmem : ∀ dL : α →₀ ℕ, Sum.inr b ∈ (sumFinsupp dL mR).support ↔ 1 ≤ mR b := by
    intro dL
    simp only [Finsupp.mem_support_iff, sumFinsupp_inr]
    omega
  split_ifs with hmb
  · ext dL
    rw [coeff_sliceLeft, coeff_sliceLeft, MvPolynomial.coeff_X_mul']
    have hb_in : Sum.inr b ∈ (sumFinsupp dL mR).support := (hmem dL).mpr hmb
    simp only [hb_in, ↓reduceIte]
    congr 1
    ext x
    cases x with
    | inl i => simp [sumFinsupp_inl]
    | inr b' => simp [sumFinsupp_inr, Finsupp.single_apply]
  · ext dL
    have hz : (0 : MvPolynomial α K).coeff dL = 0 := rfl
    rw [coeff_sliceLeft, hz, MvPolynomial.coeff_X_mul']
    have hb_out : Sum.inr b ∉ (sumFinsupp dL mR).support := fun h ↦ hmb ((hmem dL).mp h)
    simp [hb_out]

private lemma sliceLeft_mem_ideal_of_mem_map_inl {α β K : Type*} [CommRing K] [Fintype α]
    {J : Ideal (MvPolynomial α K)} {f : MvPolynomial (α ⊕ β) K}
    (hf : f ∈ Ideal.map (MvPolynomial.rename (Sum.inl : α → α ⊕ β)).toRingHom J)
    (dR : β →₀ ℕ) :
    sliceLeft dR f ∈ J := by
  classical
  let M : Ideal (MvPolynomial (α ⊕ β) K) :=
    { carrier := {g | ∀ mR : β →₀ ℕ, sliceLeft mR g ∈ J}
      add_mem' := fun {p q} hp hq mR ↦ by rw [map_add]; exact add_mem (hp mR) (hq mR)
      zero_mem' := fun mR ↦ by rw [map_zero]; exact Ideal.zero_mem J
      smul_mem' := fun r {p} hp ↦ by
        induction r using MvPolynomial.induction_on with
        | C c =>
          intro mR
          change sliceLeft mR (MvPolynomial.C c * p) ∈ J
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left J _ (hp mR)
        | add r₁ r₂ hr₁ hr₂ =>
          intro mR
          change sliceLeft mR ((r₁ + r₂) * p) ∈ J
          rw [add_mul, map_add]
          exact add_mem (hr₁ mR) (hr₂ mR)
        | mul_X r' idx hr' =>
          intro mR
          change sliceLeft mR ((r' * MvPolynomial.X idx) * p) ∈ J
          have hcomm : (r' * MvPolynomial.X idx) * p = MvPolynomial.X idx * (r' * p) := by ring
          rw [hcomm]
          cases idx with
          | inl a =>
            rw [sliceLeft_X_inl_mul]
            exact Ideal.mul_mem_left J _ (hr' mR)
          | inr b =>
            rw [sliceLeft_X_inr_mul]
            split_ifs
            · exact hr' _
            · exact Ideal.zero_mem J }
  have hJM : Ideal.map (MvPolynomial.rename (Sum.inl : α → α ⊕ β)).toRingHom J ≤ M := by
    rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨g, hgJ, rfl⟩ mR
    by_cases hmR : mR = 0
    · subst hmR
      have hid : sliceLeft 0 ((MvPolynomial.rename (Sum.inl : α → α ⊕ β)).toRingHom g) = g := by
        ext dL
        rw [coeff_sliceLeft]
        have hsum0 : sumFinsupp dL (0 : β →₀ ℕ) = dL.mapDomain Sum.inl := by
          change sumFinsupp dL (0 : β →₀ ℕ) =
            dL.mapDomain (⟨Sum.inl, Sum.inl_injective⟩ : α ↪ α ⊕ β)
          rw [← Finsupp.embDomain_eq_mapDomain ⟨Sum.inl, Sum.inl_injective⟩]
          ext x
          cases x with
          | inl a =>
            rw [sumFinsupp_inl, Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)]
            simp
          | inr b =>
            rw [sumFinsupp_inr, Finsupp.zero_apply, Finsupp.embDomain_of_notMem_range]
            simp
        rw [hsum0]
        exact MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective g dL
      rw [hid]
      exact hgJ
    · have h0 : sliceLeft mR ((MvPolynomial.rename (Sum.inl : α → α ⊕ β)).toRingHom g) = 0 := by
        ext dL
        have hz : (0 : MvPolynomial α K).coeff dL = 0 := rfl
        rw [coeff_sliceLeft, hz]
        by_contra hne
        have hsupp : sumFinsupp dL mR ∈
            (MvPolynomial.rename (Sum.inl : α → α ⊕ β) g).support :=
          MvPolynomial.mem_support_iff.mpr hne
        obtain ⟨b, hb⟩ : ∃ b, mR b ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hmR (Finsupp.ext hall)
        have hsup_sub := MvPolynomial.support_rename_of_injective (R := K)
          (f := (Sum.inl : α → α ⊕ β)) Sum.inl_injective (p := g)
        rw [hsup_sub] at hsupp
        rcases Finset.mem_image.mp hsupp with ⟨d0, _, hd0⟩
        have hval := congrArg (fun u : α ⊕ β →₀ ℕ ↦ u (Sum.inr b)) hd0
        rw [sumFinsupp_inr, Finsupp.mapDomain_of_notMem_range] at hval
        · exact hb hval.symm
        · simp
      rw [h0]
      exact Ideal.zero_mem J
  exact hJM hf dR

/-- Decomposition of any polynomial `f : MvPolynomial (α ⊕ β) K` into its `β`-monomial slices. -/
private lemma eq_sum_sliceLeft {α β K : Type*} [CommSemiring K] [Fintype α] [Finite β]
    [DecidableEq β] (f : MvPolynomial (α ⊕ β) K) :
    f = ∑ dR ∈ f.support.image (fun d ↦ Finsupp.equivFunOnFinite.symm fun b ↦ d (Sum.inr b)),
      MvPolynomial.rename Sum.inl (sliceLeft dR f) *
        MvPolynomial.monomial (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) 1 := by
  ext d
  rw [MvPolynomial.coeff_sum]
  have hd_eq : sumFinsupp (fstFinsupp d) (sndFinsupp d) = d := sumFinsupp_fst_snd d
  have hterm : ∀ dR : β →₀ ℕ,
      (MvPolynomial.rename Sum.inl (sliceLeft dR f) *
          MvPolynomial.monomial (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) (1 : K)).coeff d =
        if dR = sndFinsupp d then f.coeff d else 0 := by
    intro dR
    rw [mul_comm]
    have hcoeff_mul :
        (MvPolynomial.monomial (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) (1 : K) *
            MvPolynomial.rename (Sum.inl : α → α ⊕ β) (sliceLeft dR f)).coeff d =
          if dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩ ≤ d then
            (1 : K) * (MvPolynomial.rename (Sum.inl : α → α ⊕ β) (sliceLeft dR f)).coeff
              (d - dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩)
          else 0 := by
      classical
      exact MvPolynomial.coeff_monomial_mul' d
        (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) (1 : K)
        (MvPolynomial.rename (Sum.inl : α → α ⊕ β) (sliceLeft dR f))
    rw [hcoeff_mul]
    by_cases hEq : dR = sndFinsupp d
    · subst hEq
      have hle : (sndFinsupp d).embDomain ⟨Sum.inr, Sum.inr_injective⟩ ≤ d := by
        intro x
        cases x with
        | inl a =>
          rw [Finsupp.embDomain_of_notMem_range]
          · exact Nat.zero_le _
          · simp
        | inr b =>
          rw [Finsupp.embDomain_apply (f := ⟨Sum.inr, Sum.inr_injective⟩)]
          simp [sndFinsupp]
      simp only [hle, ↓reduceIte, one_mul]
      have hdiff :
          d - (sndFinsupp d).embDomain ⟨Sum.inr, Sum.inr_injective⟩ =
            (fstFinsupp d).mapDomain Sum.inl := by
        change d - (sndFinsupp d).embDomain ⟨Sum.inr, Sum.inr_injective⟩ =
          (fstFinsupp d).mapDomain (⟨Sum.inl, Sum.inl_injective⟩ : α ↪ α ⊕ β)
        rw [← Finsupp.embDomain_eq_mapDomain ⟨Sum.inl, Sum.inl_injective⟩]
        ext x
        cases x with
        | inl a =>
          rw [Finsupp.tsub_apply, Finsupp.embDomain_of_notMem_range, Nat.sub_zero,
            Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)]
          · simp [fstFinsupp]
          · simp
        | inr b =>
          rw [Finsupp.tsub_apply, Finsupp.embDomain_apply (f := ⟨Sum.inr, Sum.inr_injective⟩),
            Finsupp.embDomain_of_notMem_range]
          · simp [sndFinsupp]
          · simp
      rw [hdiff, MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective,
        coeff_sliceLeft, hd_eq]
    · simp only [hEq, ↓reduceIte]
      split_ifs with hle
      · rw [one_mul]
        have hnot :
            ∃ b : β,
              ((d - dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩ : α ⊕ β →₀ ℕ) (Sum.inr b)) ≠ 0 := by
          by_contra hall
          push Not at hall
          have hgt : ∃ b : β, dR b ≠ sndFinsupp d b := by
            by_contra heq
            push Not at heq
            exact hEq (Finsupp.ext heq)
          obtain ⟨b, hb⟩ := hgt
          have h1 := hle (Sum.inr b)
          rw [Finsupp.embDomain_apply (f := ⟨Sum.inr, Sum.inr_injective⟩)] at h1
          simp at h1
          have h2 := hall b
          rw [Finsupp.tsub_apply,
            Finsupp.embDomain_apply (f := ⟨Sum.inr, Sum.inr_injective⟩)] at h2
          simp at h2
          have hd_b : sndFinsupp d b = d (Sum.inr b) := by simp [sndFinsupp]
          omega
        obtain ⟨b, hb⟩ := hnot
        by_contra hne
        classical
        have hsupp : d - dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩ ∈
            (MvPolynomial.rename (Sum.inl : α → α ⊕ β) (sliceLeft dR f)).support :=
          MvPolynomial.mem_support_iff.mpr hne
        rw [MvPolynomial.support_rename_of_injective Sum.inl_injective] at hsupp
        rcases Finset.mem_image.mp hsupp with ⟨d0, _, hd0⟩
        have hval := congrArg (fun u : α ⊕ β →₀ ℕ ↦ u (Sum.inr b)) hd0
        rw [Finsupp.mapDomain_of_notMem_range] at hval
        · exact hb hval.symm
        · simp
      · rfl
  simp_rw [hterm]
  by_cases hc : f.coeff d = 0
  · simp [hc]
  · have hmem :
        sndFinsupp d ∈
          f.support.image (fun m ↦ Finsupp.equivFunOnFinite.symm fun b ↦ m (Sum.inr b)) :=
      Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, rfl⟩
    rw [Finset.sum_ite_eq' _ (sndFinsupp d)]
    simp [hmem]

end SliceLeft

/-! ### `[KP, Lemma 3.2]` Consequences: Quadratic Containment and Cubic Decomposition -/

section KPLemma32

private def inlLinearMap {α β K : Type*} [CommSemiring K] :
    ↥(LinearForms α K) →ₗ[K] ↥(LinearForms (α ⊕ β) K) where
  toFun ℓ := ⟨MvPolynomial.rename Sum.inl ℓ.1, ℓ.2.rename_isHomogeneous⟩
  map_add' x y := by ext; simp [map_add]
  map_smul' c x := by ext; simp [MvPolynomial.smul_eq_C_mul]

private lemma inlLinearMap_injective {α β K : Type*} [CommSemiring K] :
    Function.Injective (inlLinearMap (α := α) (β := β) (K := K)) := by
  intro x y hxy
  ext1
  exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (congrArg Subtype.val hxy)

private lemma linearIdeal_map_inlLinearMap {α β K : Type*} [CommSemiring K]
    (Q : Submodule K ↥(LinearForms α K)) :
    linearIdeal (Q.map inlLinearMap) =
      Ideal.map (MvPolynomial.rename (Sum.inl : α → α ⊕ β)).toRingHom (linearIdeal Q) := by
  rw [linearIdeal_def, linearIdeal_def, Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨ℓ.1, ⟨ℓ, hℓ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨inlLinearMap ℓ, ⟨ℓ, hℓ, rfl⟩, rfl⟩

/-- Adapted 2-block coordinate equivalence `LinearForms (Fin mW ⊕ Fin mU) K ≃ₗ[K] LinearForms σ K`
for a complementary pair `IsCompl W U`. -/
private def sumCoordEquiv2 {σ K : Type*} [Field K] [Fintype σ]
    (W U : Submodule K ↥(LinearForms σ K)) (hWU : IsCompl W U) :
    ↥(LinearForms (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U)) K) ≃ₗ[K]
      ↥(LinearForms σ K) :=
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let eProd := (bW.equivFun.symm.prodCongr bU.equivFun.symm).trans
    (Submodule.prodEquivOfIsCompl W U hWU)
  let eSum := LinearEquiv.sumArrowLequivProdArrow
    (Fin (Module.finrank K W)) (Fin (Module.finrank K U)) K K
  (coordLinearEquiv _ K).symm.trans (eSum.trans eProd)

private lemma map_inlLinearMap_top_eq_comap_sumCoordEquiv2 {σ K : Type*} [Field K] [Fintype σ]
    (W U : Submodule K ↥(LinearForms σ K)) (hWU : IsCompl W U) :
    (⊤ : Submodule K ↥(LinearForms (Fin (Module.finrank K W)) K)).map inlLinearMap =
      W.comap (sumCoordEquiv2 W U hWU).toLinearMap := by
  let mW := Module.finrank K W
  let mU := Module.finrank K U
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let eProd : ((Fin mW → K) × (Fin mU → K)) ≃ₗ[K] ↥(LinearForms σ K) :=
    (bW.equivFun.symm.prodCongr bU.equivFun.symm).trans (Submodule.prodEquivOfIsCompl W U hWU)
  let eSum : (Fin mW ⊕ Fin mU → K) ≃ₗ[K] ((Fin mW → K) × (Fin mU → K)) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin mW) (Fin mU) K K
  let e := sumCoordEquiv2 W U hWU
  ext x
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, Submodule.mem_comap]
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y = ∑ a : Fin mW, (coordLinearEquiv (Fin mW) K).symm y a • varLinearForm K a := by
      ext1
      simpa [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] using
        linearForm_eq_sum_X y
    rw [hy, map_sum, map_sum]
    refine Submodule.sum_mem W fun a _ ↦ ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem W _ ?_
    have hvar :
        inlLinearMap (β := Fin mU) (varLinearForm K a) =
          varLinearForm K (Sum.inl a : Fin mW ⊕ Fin mU) := by
      ext1; simp [inlLinearMap]
    rw [hvar]
    have hcoord : (coordLinearEquiv (Fin mW ⊕ Fin mU) K).symm
        (varLinearForm K (Sum.inl a)) = Pi.single (Sum.inl a) 1 := by
      have := (coordLinearEquiv (Fin mW ⊕ Fin mU) K).symm_apply_apply (Pi.single (Sum.inl a) 1)
      convert this using 2
      ext1; simp [Pi.single_apply]
    change eProd (eSum ((coordLinearEquiv (Fin mW ⊕ Fin mU) K).symm
      (varLinearForm K (Sum.inl a)))) ∈ W
    rw [hcoord]
    have hsum_single : eSum (Pi.single (Sum.inl a) 1) = (Pi.single a 1, 0) := by
      ext j <;> simp [eSum, Pi.single_apply]
    rw [hsum_single]
    simp [eProd]
  · intro hxW
    obtain ⟨w, rfl⟩ : ∃ w : W, e.symm (w : ↥(LinearForms σ K)) = x :=
      ⟨⟨e x, hxW⟩, e.symm_apply_apply x⟩
    let v : Fin mW → K := bW.equivFun w
    refine ⟨coordLinearEquiv (Fin mW) K v, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    have hv_sum :
        inlLinearMap (coordLinearEquiv (Fin mW) K v) =
          coordLinearEquiv (Fin mW ⊕ Fin mU) K (Sum.elim v 0) := by
      ext1; simp [inlLinearMap, Fintype.sum_sum_type]
    rw [hv_sum]
    change eProd (eSum ((coordLinearEquiv (Fin mW ⊕ Fin mU) K).symm
      (coordLinearEquiv (Fin mW ⊕ Fin mU) K (Sum.elim v 0)))) = (w : ↥(LinearForms σ K))
    rw [LinearEquiv.symm_apply_apply]
    have heSum : eSum (Sum.elim v 0) = (v, 0) := by
      ext j <;> simp [eSum]
    rw [heSum]
    simp [eProd, v, bW.equivFun_symm_apply]

private lemma lift_rename_inl_mem_linearSubalgebra {σ K : Type*} [Field K] [Fintype σ]
    (W U : Submodule K ↥(LinearForms σ K)) (hWU : IsCompl W U)
    (h : MvPolynomial (Fin (Module.finrank K W)) K) :
    liftLinearEquiv (sumCoordEquiv2 W U hWU) (MvPolynomial.rename Sum.inl h) ∈
      linearSubalgebra W := by
  have he_W := map_inlLinearMap_top_eq_comap_sumCoordEquiv2 W U hWU
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, liftLinearEquiv_apply, liftLinearMap_C]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p a hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul]
    refine mul_mem hp ?_
    rw [liftLinearEquiv_apply, liftLinearMap_X]
    refine mem_linearSubalgebra_of_mem ?_
    have hmemW : varLinearForm K (Sum.inl a) ∈ W.comap (sumCoordEquiv2 W U hWU).toLinearMap := by
      rw [← he_W]
      refine ⟨varLinearForm K a, trivial, ?_⟩
      ext1; simp [inlLinearMap]
    exact hmemW

private lemma degree_pos_of_ne_zero {γ : Type*} {m : γ →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ m.degree := by
  obtain ⟨x, hx⟩ : ∃ x, m x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm (Finsupp.ext hall)
  have hx_mem : x ∈ m.support := Finsupp.mem_support_iff.mpr hx
  have hle : m x ≤ ∑ y ∈ m.support, m y :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx_mem
  have hdeg : m.degree = ∑ y ∈ m.support, m y := by simp [Finsupp.degree_apply]
  have hx_pos : 1 ≤ m x := Nat.pos_of_ne_zero hx
  omega

/-- If `⨅ i, P i = ⊥` for a nonempty family `P` of linear-form subspaces and `W = ⨆ i, P i`, then
every element of `I_2` belongs to `S(W)`. -/
lemma homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot {ι σ K : Type*}
    [Field K] [Finite σ] [Nonempty ι]
    (P : ι → Submodule K ↥(LinearForms σ K)) (hP_inf : ⨅ i, P i = ⊥) :
    (homogeneousPart (⨅ i, linearIdeal (P i)) 2 : Submodule K (MvPolynomial σ K)) ≤
      (linearSubalgebra (⨆ i, P i)).toSubmodule := by
  cases nonempty_fintype σ
  let W : Submodule K ↥(LinearForms σ K) := ⨆ i, P i
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let e := sumCoordEquiv2 W U hWU
  have he_W := map_inlLinearMap_top_eq_comap_sumCoordEquiv2 W U hWU
  let Q : ι → Submodule K ↥(LinearForms (Fin (Module.finrank K W)) K) := fun i ↦
    ((P i).comap e.toLinearMap).comap inlLinearMap
  have hQ_map : ∀ i, (Q i).map inlLinearMap = (P i).comap e.toLinearMap := by
    intro i
    refine le_antisymm (Submodule.map_comap_le _ _) fun x hx ↦ ?_
    have hx_range : x ∈ (⊤ : Submodule K _).map inlLinearMap := he_W.symm ▸ le_iSup P i hx
    rcases hx_range with ⟨y, _, rfl⟩
    exact ⟨y, hx, rfl⟩
  have hQ_inf : ⨅ i, Q i = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_iInf] at hy
    have he_y : e (inlLinearMap y) ∈ ⨅ i, P i := (Submodule.mem_iInf _).mpr hy
    rw [hP_inf, Submodule.mem_bot] at he_y
    rw [Submodule.mem_bot]
    exact inlLinearMap_injective (by simpa using e.injective (by simpa using he_y))
  intro g hg
  rcases mem_homogeneousPart.mp hg with ⟨hgI, hg2⟩
  let g' := (liftLinearEquiv e).symm g
  have hg'2 : g'.IsHomogeneous 2 := by
    dsimp only [g']
    rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
    exact isHomogeneous_liftLinearMap e.symm.toLinearMap hg2
  have hg'I : g' ∈ ⨅ i, linearIdeal ((P i).comap e.toLinearMap) := by
    rw [Ideal.mem_iInf] at hgI ⊢
    intro i
    have hmap := Submodule.map_comap_eq_of_surjective e.surjective (P i)
    rw [← mem_linearIdeal_map_liftLinearEquiv_iff e, hmap]
    have hff : liftLinearEquiv e g' = g := (liftLinearEquiv e).apply_symm_apply g
    rw [hff]
    exact hgI i
  have hslice0 : ∀ dR : Fin (Module.finrank K U) →₀ ℕ, dR ≠ 0 → sliceLeft dR g' = 0 := by
    intro dR hdR
    have hmemQ : sliceLeft dR g' ∈ ⨅ i, linearIdeal (Q i) := by
      rw [Ideal.mem_iInf]
      intro i
      have hi := Ideal.mem_iInf.mp hg'I i
      rw [← hQ_map i, linearIdeal_map_inlLinearMap] at hi
      exact sliceLeft_mem_ideal_of_mem_map_inl hi dR
    have hdeg_pos : 1 ≤ dR.degree := degree_pos_of_ne_zero hdR
    by_cases hgt : 2 < dR.degree
    · exact sliceLeft_eq_zero_of_lt_degree hg'2 hgt
    · have h12 : dR.degree = 1 ∨ dR.degree = 2 := by omega
      rcases h12 with hd_deg | hd_deg
      · have hmem1 : sliceLeft dR g' ∈ homogeneousPart (⨅ i, linearIdeal (Q i)) 1 :=
          mem_homogeneousPart.mpr
            ⟨hmemQ, by simpa [hd_deg] using isHomogeneous_sliceLeft hg'2 dR⟩
        rwa [homogeneousPart_one_iInf_linearIdeal, hQ_inf, Submodule.map_bot,
          Submodule.mem_bot] at hmem1
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hmem0 : sliceLeft dR g' ∈ homogeneousPart (linearIdeal (Q i₀)) 0 :=
          mem_homogeneousPart.mpr
            ⟨Ideal.mem_iInf.mp hmemQ i₀,
              by simpa [hd_deg] using isHomogeneous_sliceLeft hg'2 dR⟩
        rwa [homogeneousPart_zero_linearIdeal, Submodule.mem_bot] at hmem0
  have hg'_eq : g' = MvPolynomial.rename Sum.inl (sliceLeft 0 g') := by
    conv_lhs => rw [eq_sum_sliceLeft g']
    by_cases h0_mem :
        (0 : Fin (Module.finrank K U) →₀ ℕ) ∈
          g'.support.image (fun d ↦ Finsupp.equivFunOnFinite.symm fun b ↦ d (Sum.inr b))
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro dR _ hdR; simp [hslice0 dR hdR]
      · intro hnot; exact (hnot h0_mem).elim
    · rw [Finset.sum_eq_zero]
      · have hs0 : sliceLeft 0 g' = 0 := by
          ext dL
          have hz : (0 : MvPolynomial (Fin (Module.finrank K W)) K).coeff dL = 0 := rfl
          rw [coeff_sliceLeft, hz]
          by_contra hc
          refine h0_mem (Finset.mem_image.mpr ⟨sumFinsupp dL 0,
            MvPolynomial.mem_support_iff.mpr hc, ?_⟩)
          ext b; simp [sumFinsupp_inr]
        simp [hs0]
      · intro dR hdR
        simp [hslice0 dR (fun hEq ↦ h0_mem (hEq ▸ hdR))]
  have hg_back : g = liftLinearEquiv e (MvPolynomial.rename Sum.inl (sliceLeft 0 g')) := by
    rw [← hg'_eq]; exact ((liftLinearEquiv e).apply_symm_apply g).symm
  rw [hg_back]
  exact lift_rename_inl_mem_linearSubalgebra W U hWU (sliceLeft 0 g')

private lemma eq_single_of_degree_one_fin {m : ℕ} {d : Fin m →₀ ℕ} (hd : d.degree = 1) :
    ∃ b : Fin m, d = Finsupp.single b 1 := by
  have hsum1 : ∑ x ∈ d.support, d x = 1 := by simpa [Finsupp.degree_apply] using hd
  have hne_supp : d.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hsum1
  obtain ⟨b, hb⟩ := hne_supp
  have hdb_pos : 0 < d b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
  have hdb_le : d b ≤ ∑ x ∈ d.support, d x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb
  have hdb1 : d b = 1 := by omega
  refine ⟨b, Finsupp.ext fun b' ↦ ?_⟩
  by_cases hbb : b' = b
  · subst hbb; simp [hdb1]
  · rw [Finsupp.single_eq_of_ne hbb]
    by_contra hb'0
    have hb'_mem : b' ∈ d.support := Finsupp.mem_support_iff.mpr hb'0
    have hb'_pos : 0 < d b' := Nat.pos_of_ne_zero hb'0
    have hsub : ({b, b'} : Finset (Fin m)) ⊆ d.support := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hb
      · rw [Finset.mem_singleton.mp hz']; exact hb'_mem
    have hpair : d b + d b' ≤ ∑ x ∈ d.support, d x := by
      calc
        d b + d b' = ∑ x ∈ ({b, b'} : Finset (Fin m)), d x :=
          (Finset.sum_pair (Ne.symm hbb)).symm
        _ ≤ ∑ x ∈ d.support, d x := Finset.sum_le_sum_of_subset hsub
    omega

/-- Cubic decomposition in an intersection of linear ideals: if `f` is a homogeneous cubic in
`I = ⨅ i, (P_i)` where `⨅ i, P i = ⊥` (`[Nonempty ι]`), and `W = ⨆ i, P i`, then `f = f₀ + g` for
some `f₀ ∈ S(W)` homogeneous of degree `3` and some `g ∈ S_1 * homogeneousPart I 2`. -/
lemma exists_cubic_decomp_of_mem_iInf_linearIdeal {ι σ K : Type*}
    [Field K] [Finite σ] [Nonempty ι]
    (P : ι → Submodule K ↥(LinearForms σ K)) (hP_inf : ⨅ i, P i = ⊥)
    {f : MvPolynomial σ K} (hfI : f ∈ ⨅ i, linearIdeal (P i)) (hf3 : f.IsHomogeneous 3) :
    ∃ f₀ ∈ linearSubalgebra (⨆ i, P i),
      f₀.IsHomogeneous 3 ∧
        f - f₀ ∈ MvPolynomial.homogeneousSubmodule σ K 1 *
          homogeneousPart (⨅ i, linearIdeal (P i)) 2 := by
  cases nonempty_fintype σ
  let W : Submodule K ↥(LinearForms σ K) := ⨆ i, P i
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let mU := Module.finrank K U
  let e := sumCoordEquiv2 W U hWU
  have he_W := map_inlLinearMap_top_eq_comap_sumCoordEquiv2 W U hWU
  let Q : ι → Submodule K ↥(LinearForms (Fin (Module.finrank K W)) K) := fun i ↦
    ((P i).comap e.toLinearMap).comap inlLinearMap
  have hQ_map : ∀ i, (Q i).map inlLinearMap = (P i).comap e.toLinearMap := by
    intro i
    refine le_antisymm (Submodule.map_comap_le _ _) fun x hx ↦ ?_
    have hx_range : x ∈ (⊤ : Submodule K _).map inlLinearMap := he_W.symm ▸ le_iSup P i hx
    rcases hx_range with ⟨y, _, rfl⟩
    exact ⟨y, hx, rfl⟩
  have hQ_inf : ⨅ i, Q i = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_iInf] at hy
    have he_y : e (inlLinearMap y) ∈ ⨅ i, P i := (Submodule.mem_iInf _).mpr hy
    rw [hP_inf, Submodule.mem_bot] at he_y
    rw [Submodule.mem_bot]
    exact inlLinearMap_injective (by simpa using e.injective (by simpa using he_y))
  let f' := (liftLinearEquiv e).symm f
  have hf'3 : f'.IsHomogeneous 3 := by
    dsimp only [f']
    rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
    exact isHomogeneous_liftLinearMap e.symm.toLinearMap hf3
  have hf'I : f' ∈ ⨅ i, linearIdeal ((P i).comap e.toLinearMap) := by
    rw [Ideal.mem_iInf] at hfI ⊢
    intro i
    have hmap := Submodule.map_comap_eq_of_surjective e.surjective (P i)
    rw [← mem_linearIdeal_map_liftLinearEquiv_iff e, hmap]
    have hff : liftLinearEquiv e f' = f := (liftLinearEquiv e).apply_symm_apply f
    rw [hff]
    exact hfI i
  have hslice_mem : ∀ dR : Fin mU →₀ ℕ, sliceLeft dR f' ∈ ⨅ i, linearIdeal (Q i) := by
    intro dR
    rw [Ideal.mem_iInf]
    intro i
    have hi := Ideal.mem_iInf.mp hf'I i
    rw [← hQ_map i, linearIdeal_map_inlLinearMap] at hi
    exact sliceLeft_mem_ideal_of_mem_map_inl hi dR
  have hslice_ge2 : ∀ dR : Fin mU →₀ ℕ, 2 ≤ dR.degree → sliceLeft dR f' = 0 := by
    intro dR hdR
    by_cases hgt : 3 < dR.degree
    · exact sliceLeft_eq_zero_of_lt_degree hf'3 hgt
    · have h23 : dR.degree = 2 ∨ dR.degree = 3 := by omega
      rcases h23 with hd_deg | hd_deg
      · have hmem1 : sliceLeft dR f' ∈ homogeneousPart (⨅ i, linearIdeal (Q i)) 1 :=
          mem_homogeneousPart.mpr
            ⟨hslice_mem dR, by simpa [hd_deg] using isHomogeneous_sliceLeft hf'3 dR⟩
        rwa [homogeneousPart_one_iInf_linearIdeal, hQ_inf, Submodule.map_bot,
          Submodule.mem_bot] at hmem1
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hmem0 : sliceLeft dR f' ∈ homogeneousPart (linearIdeal (Q i₀)) 0 :=
          mem_homogeneousPart.mpr
            ⟨Ideal.mem_iInf.mp (hslice_mem dR) i₀,
              by simpa [hd_deg] using isHomogeneous_sliceLeft hf'3 dR⟩
        rwa [homogeneousPart_zero_linearIdeal, Submodule.mem_bot] at hmem0
  let f₀ : MvPolynomial σ K := liftLinearEquiv e (MvPolynomial.rename Sum.inl (sliceLeft 0 f'))
  have hf₀_W : f₀ ∈ linearSubalgebra W := lift_rename_inl_mem_linearSubalgebra W U hWU _
  have hf₀_3 : f₀.IsHomogeneous 3 := by
    have h0 : (sliceLeft 0 f').IsHomogeneous 3 := by simpa using isHomogeneous_sliceLeft hf'3 0
    dsimp only [f₀]
    rw [liftLinearEquiv_apply]
    exact isHomogeneous_liftLinearMap e.toLinearMap h0.rename_isHomogeneous
  have hf'_decomp :
      f' = MvPolynomial.rename Sum.inl (sliceLeft 0 f') +
        ∑ b : Fin mU,
          MvPolynomial.X (Sum.inr b) *
            MvPolynomial.rename Sum.inl (sliceLeft (Finsupp.single b 1) f') := by
    conv_lhs => rw [eq_sum_sliceLeft f']
    let S := f'.support.image (fun d ↦ Finsupp.equivFunOnFinite.symm fun b ↦ d (Sum.inr b))
    have hsplit :
        (∑ dR ∈ S,
          MvPolynomial.rename Sum.inl (sliceLeft dR f') *
            MvPolynomial.monomial (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) 1) =
          MvPolynomial.rename Sum.inl (sliceLeft 0 f') +
            ∑ dR ∈ S.erase 0,
              MvPolynomial.rename Sum.inl (sliceLeft dR f') *
                MvPolynomial.monomial (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) 1 := by
      by_cases h0 : (0 : Fin mU →₀ ℕ) ∈ S
      · rw [← Finset.add_sum_erase S _ h0]; simp
      · have hs0 : sliceLeft 0 f' = 0 := by
          ext dL
          have hz : (0 : MvPolynomial (Fin (Module.finrank K W)) K).coeff dL = 0 := rfl
          rw [coeff_sliceLeft, hz]
          by_contra hc
          refine h0 (Finset.mem_image.mpr ⟨sumFinsupp dL 0,
            MvPolynomial.mem_support_iff.mpr hc, ?_⟩)
          ext b; simp [sumFinsupp_inr]
        rw [Finset.erase_eq_of_notMem h0, hs0]; simp
    rw [hsplit]
    congr 1
    have hsum_deg1 :
        (∑ dR ∈ S.erase 0,
          MvPolynomial.rename Sum.inl (sliceLeft dR f') *
            MvPolynomial.monomial (dR.embDomain ⟨Sum.inr, Sum.inr_injective⟩) 1) =
          ∑ b : Fin mU,
            MvPolynomial.rename Sum.inl (sliceLeft (Finsupp.single b 1) f') *
              MvPolynomial.X (Sum.inr b) := by
      classical
      symm
      refine Finset.sum_bij_ne_zero (fun b _ _ ↦ Finsupp.single b 1) ?_ ?_ ?_ ?_
      · intro b _ hne
        have hnot0 : sliceLeft (Finsupp.single b 1) f' ≠ 0 := fun hz ↦ by simp [hz] at hne
        obtain ⟨dL, hdL⟩ := MvPolynomial.exists_coeff_ne_zero hnot0
        rw [coeff_sliceLeft] at hdL
        refine Finset.mem_erase.mpr ⟨Finsupp.single_ne_zero.mpr one_ne_zero, ?_⟩
        refine Finset.mem_image.mpr ⟨sumFinsupp dL (Finsupp.single b 1),
          MvPolynomial.mem_support_iff.mpr hdL, ?_⟩
        ext b'; simp [sumFinsupp_inr]
      · intro b₁ _ _ b₂ _ _ hEq
        have := congrArg (fun u : Fin mU →₀ ℕ ↦ u b₁) hEq
        by_contra hne
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
        exact one_ne_zero this
      · intro dR hdR hne
        have hdR0 : dR ≠ 0 := (Finset.mem_erase.mp hdR).1
        have hdeg_lt2 : dR.degree < 2 := by
          by_contra hge
          simp [hslice_ge2 dR (by omega)] at hne
        have hdeg_pos : 1 ≤ dR.degree := degree_pos_of_ne_zero hdR0
        obtain ⟨b, rfl⟩ := eq_single_of_degree_one_fin (d := dR) (by omega)
        exact ⟨b, Finset.mem_univ b, by simpa [MvPolynomial.X] using hne, rfl⟩
      · intro b _ _; simp [MvPolynomial.X]
    rw [hsum_deg1]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  refine ⟨f₀, hf₀_W, hf₀_3, ?_⟩
  have hf_sub :
      f - f₀ =
        ∑ b : Fin mU,
          liftLinearEquiv e (MvPolynomial.X (Sum.inr b)) *
            liftLinearEquiv e
              (MvPolynomial.rename Sum.inl (sliceLeft (Finsupp.single b 1) f')) := by
    have h1 :
        f = liftLinearEquiv e (MvPolynomial.rename Sum.inl (sliceLeft 0 f') +
          ∑ b : Fin mU,
            MvPolynomial.X (Sum.inr b) *
              MvPolynomial.rename Sum.inl (sliceLeft (Finsupp.single b 1) f')) := by
      rw [← hf'_decomp]
      exact ((liftLinearEquiv e).apply_symm_apply f).symm
    rw [h1, map_add, add_sub_cancel_left, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ map_mul _ _ _
  rw [hf_sub]
  refine Submodule.sum_mem _ fun b _ ↦ Submodule.mul_mem_mul ?_ (mem_homogeneousPart.mpr ⟨?_, ?_⟩)
  · rw [MvPolynomial.mem_homogeneousSubmodule, liftLinearEquiv_apply]
    exact isHomogeneous_liftLinearMap e.toLinearMap (MvPolynomial.isHomogeneous_X K (Sum.inr b))
  · rw [Ideal.mem_iInf]
    intro i
    have hqP' :
        MvPolynomial.rename Sum.inl (sliceLeft (Finsupp.single b 1) f') ∈
          linearIdeal ((P i).comap e.toLinearMap) := by
      rw [← hQ_map i, linearIdeal_map_inlLinearMap]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_iInf.mp (hslice_mem (Finsupp.single b 1)) i)
    have hmap := Submodule.map_comap_eq_of_surjective e.surjective (P i)
    rwa [← hmap, mem_linearIdeal_map_liftLinearEquiv_iff]
  · rw [liftLinearEquiv_apply]
    have h2 : (sliceLeft (Finsupp.single b 1) f').IsHomogeneous 2 := by
      simpa using isHomogeneous_sliceLeft hf'3 (Finsupp.single b 1)
    exact isHomogeneous_liftLinearMap e.toLinearMap h2.rename_isHomogeneous

end KPLemma32

end

end Papers.arxiv_2206_09121
