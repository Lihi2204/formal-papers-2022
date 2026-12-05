module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Bo Hou, "The cohomology of
   left-symmetric conformal algebra and its applications", arXiv:2210.00466,
   https://arxiv.org/abs/2210.00466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00466.LieCohomologySq

/-!
# The Lie Conformal Complex Property $d^2 = 0$ (Part 2)

This module completes the proof of Lemma 2.4 of Zhao and Hou (*The cohomology of left-symmetric
conformal algebra and its applications*, `arXiv:2210.00466`, `main.tex:229-231`):

- `coboundary_sq_part3`: cancellation of all bracket-bracket terms via the conformal Jacobi
  identity on triples and a sign-reversing involution on disjoint pairs.
- `lieCoboundary_comp_lieCoboundary`: $d_{m+2} \circ d_{m+1} = 0$ for every $m \ge 0$.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section ComplexLemmaPart2

variable (K R M : Type*) [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [LieConformalAlgebra K R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LieConformalModule K R M]

private def extendMvPolyFlip {N₁ N₂ M' : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] [AddCommGroup M'] [Module K M'] {σ : Type*}
    (Φ : N₁ →ₗ[K] N₂ →ₗ[K] (MvPolynomial σ K ⊗[K] M'))
    (z₂ : MvPolynomial σ K ⊗[K] N₂) : N₁ →ₗ[K] (MvPolynomial σ K ⊗[K] M') where
  toFun x := extendMvPoly K (Φ x) z₂
  map_add' x y := by rw [map_add, extendMvPoly_add_left]
  map_smul' c x := by rw [map_smul, extendMvPoly_smul_left, RingHom.id_apply]

private lemma extendMvPoly_fubini {N₁ N₂ M' : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] [AddCommGroup M'] [Module K M'] {σ : Type*}
    (Φ : N₁ →ₗ[K] N₂ →ₗ[K] (MvPolynomial σ K ⊗[K] M'))
    (z₁ : MvPolynomial σ K ⊗[K] N₁) (z₂ : MvPolynomial σ K ⊗[K] N₂) :
    extendMvPoly K (extendMvPolyFlip K Φ z₂) z₁ =
      extendMvPoly K (extendMvPolyFlip K Φ.flip z₁) z₂ := by
  induction z₁ using TensorProduct.inductionOn with
  | tmul q₁ x =>
    induction z₂ using TensorProduct.inductionOn with
    | tmul q₂ y => simp [extendMvPolyFlip, smul_comm q₁ q₂]
    | add u v hu hv =>
      have heq : extendMvPolyFlip K Φ (u + v) =
          extendMvPolyFlip K Φ u + extendMvPolyFlip K Φ v :=
        LinearMap.ext fun z ↦ map_add (extendMvPoly K (Φ z)) u v
      rw [heq, extendMvPoly_add_left, map_add, hu, hv]
  | add u v hu hv =>
    have heq : extendMvPolyFlip K Φ.flip (u + v) =
        extendMvPolyFlip K Φ.flip u + extendMvPolyFlip K Φ.flip v :=
      LinearMap.ext fun y ↦ map_add (extendMvPoly K (Φ.flip y)) u v
    rw [map_add, heq, extendMvPoly_add_left, hu, hv]

private lemma extendMvPoly_zero_left {N M' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] {σ : Type*}
    (w : MvPolynomial σ K ⊗[K] N) :
    extendMvPoly K (0 : N →ₗ[K] (MvPolynomial σ K ⊗[K] M')) w = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul q n => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

private lemma extendMvPoly_sum_left {N M' ι : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] {σ : Type*}
    (s : Finset ι) (f : ι → N →ₗ[K] (MvPolynomial σ K ⊗[K] M'))
    (w : MvPolynomial σ K ⊗[K] N) :
    extendMvPoly K (∑ i ∈ s, f i) w = ∑ i ∈ s, extendMvPoly K (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extendMvPoly_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extendMvPoly_add_left, ih]

private lemma polySubst_evalPolyEnd_polyEndHom {N : Type*} [AddCommGroup N] [Module K N]
    {σ τ : Type*} (g : σ → MvPolynomial τ K[X]) (q : MvPolynomial σ K[X])
    (G : N →ₗ[K] (MvPolynomial σ K ⊗[K] M)) (P : PolynomialModule K N) :
    polySubst K M g (evalPolyEnd (polyEndHom K M σ q) G P) =
      evalPolyEnd (polyEndHom K M τ (polySubstAlg K g q)) ((polySubst K M g).comp G) P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d u =>
    rw [evalPolyEnd_single, evalPolyEnd_single, LinearMap.comp_apply,
      ← map_pow (polyEndHom K M σ), polySubst_polyEndHom, map_pow (polySubstAlg K g),
      ← map_pow (polyEndHom K M τ)]

private lemma neg_one_pow_mod_two (n : ℕ) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  norm_num

private def finSuccOrderedPairEquiv (n : ℕ) :
    Fin n ⊕ OrdPair n ≃ OrdPair (n + 1) where
  toFun
    | Sum.inl k => ⟨(0, k.succ), Fin.succ_pos k⟩
    | Sum.inr ⟨(p, q), hpq⟩ => ⟨(p.succ, q.succ), Fin.succ_lt_succ_iff.mpr hpq⟩
  invFun := fun ⟨(c₁, c₂), hc⟩ ↦
    Fin.cases
      (fun hc0 : 0 < c₂ ↦ Sum.inl (c₂.pred (Fin.ne_zero_of_lt hc0)))
      (fun p (hcp : p.succ < c₂) ↦
        Sum.inr ⟨(p, c₂.pred (Fin.ne_zero_of_lt hcp)), by
          rw [Fin.lt_def, Fin.val_pred]
          exact Nat.lt_sub_of_add_lt hcp⟩)
      c₁ hc
  left_inv := by rintro (k | ⟨⟨p, q⟩, hpq⟩) <;> simp
  right_inv := by
    rintro ⟨⟨c₁, c₂⟩, hc⟩
    refine Fin.cases (fun hc0 ↦ ?_) (fun p hcp ↦ ?_) c₁ hc <;> apply Subtype.ext <;> ext <;> simp

private lemma skipTwo_zero_succ {m : ℕ} (k : Fin (m + 1)) (s : Fin m) :
    skipTwo 0 k.succ (Fin.succ_pos k) s = (k.succAbove s).succ := by
  ext
  simp [skipTwo_apply, val_succAbove_eq]

private lemma skipTwo_succ_zero {m : ℕ} {q₁ q₂ : Fin (m + 2)} (hq : q₁ < q₂) :
    skipTwo q₁.succ q₂.succ (Fin.succ_lt_succ_iff.mpr hq) 0 = 0 := by
  ext
  rw [skipTwo_apply, val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred]
  simp

private lemma skipTwo_succ_succ {m : ℕ} {q₁ q₂ : Fin (m + 2)} (hq : q₁ < q₂) (j : Fin m) :
    skipTwo q₁.succ q₂.succ (Fin.succ_lt_succ_iff.mpr hq) j.succ =
      (skipTwo q₁ q₂ hq j).succ := by
  ext
  rw [skipTwo_apply, skipTwo_apply, Fin.val_succ, val_succAbove_eq, val_succAbove_eq,
    val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred, Fin.coe_castPred]
  simp only [Fin.val_succ]
  split_ifs <;> omega

private abbrev OrdTriple (n : ℕ) :=
  {T : Fin n × Fin n × Fin n // T.1 < T.2.1 ∧ T.2.1 < T.2.2}

private def tripleSplitToFun (m : ℕ) :
    OrdTriple (m + 3) × Fin 3 → OrdPair (m + 3) × Fin (m + 1)
  | ⟨⟨(i₀, i₁, i₂), h01, h12⟩, ⟨0, _⟩⟩ =>
    (⟨(i₀, i₁), h01⟩,
      (skipTwoEquiv i₀ i₁ h01).symm
        ⟨i₂, (ne_of_lt (lt_trans h01 h12)).symm, (ne_of_lt h12).symm⟩)
  | ⟨⟨(i₀, i₁, i₂), h01, h12⟩, ⟨1, _⟩⟩ =>
    (⟨(i₀, i₂), lt_trans h01 h12⟩,
      (skipTwoEquiv i₀ i₂ (lt_trans h01 h12)).symm
        ⟨i₁, (ne_of_lt h01).symm, ne_of_lt h12⟩)
  | ⟨⟨(i₀, i₁, i₂), h01, h12⟩, ⟨2, _⟩⟩ =>
    (⟨(i₁, i₂), h12⟩,
      (skipTwoEquiv i₁ i₂ h12).symm
        ⟨i₀, ne_of_lt h01, ne_of_lt (lt_trans h01 h12)⟩)

private def tripleSplitInvFun (m : ℕ) :
    OrdPair (m + 3) × Fin (m + 1) → OrdTriple (m + 3) × Fin 3 :=
  fun ⟨⟨(i, j), hij⟩, k⟩ ↦
    let t := skipTwo i j hij k
    if hti : t < i then
      (⟨(t, i, j), hti, hij⟩, 2)
    else if htj : t < j then
      (⟨(i, t, j), lt_of_le_of_ne (not_lt.mp hti) (skipTwo_ne_left i j hij k).symm, htj⟩, 1)
    else
      (⟨(i, j, t), hij, lt_of_le_of_ne (not_lt.mp htj) (skipTwo_ne_right i j hij k).symm⟩, 0)

private def tripleSplitEquiv (m : ℕ) :
    OrdTriple (m + 3) × Fin 3 ≃ OrdPair (m + 3) × Fin (m + 1) where
  toFun := tripleSplitToFun m
  invFun := tripleSplitInvFun m
  left_inv := by
    rintro ⟨⟨⟨i₀, i₁, i₂⟩, h01, h12⟩, u⟩
    fin_cases u
    · change tripleSplitInvFun m (⟨(i₀, i₁), h01⟩, _) = _
      dsimp only [tripleSplitInvFun]
      have ht : skipTwo i₀ i₁ h01 ((skipTwoEquiv i₀ i₁ h01).symm
          ⟨i₂, (ne_of_lt (lt_trans h01 h12)).symm, (ne_of_lt h12).symm⟩) = i₂ :=
        Subtype.ext_iff.mp ((skipTwoEquiv i₀ i₁ h01).apply_symm_apply _)
      rw [dite_eq_right (by rw [ht]; exact not_lt.mpr (le_of_lt (lt_trans h01 h12))),
        dite_eq_right (by rw [ht]; exact not_lt.mpr (le_of_lt h12))]
      exact Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ht))) rfl
    · change tripleSplitInvFun m (⟨(i₀, i₂), lt_trans h01 h12⟩, _) = _
      dsimp only [tripleSplitInvFun]
      have ht : skipTwo i₀ i₂ (lt_trans h01 h12)
          ((skipTwoEquiv i₀ i₂ (lt_trans h01 h12)).symm
            ⟨i₁, (ne_of_lt h01).symm, ne_of_lt h12⟩) = i₁ :=
        Subtype.ext_iff.mp ((skipTwoEquiv i₀ i₂ (lt_trans h01 h12)).apply_symm_apply _)
      rw [dite_eq_right (by rw [ht]; exact not_lt.mpr (le_of_lt h01)),
        dite_eq_left (by rw [ht]; exact h12)]
      exact Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext ht rfl))) rfl
    · change tripleSplitInvFun m (⟨(i₁, i₂), h12⟩, _) = _
      dsimp only [tripleSplitInvFun]
      have ht : skipTwo i₁ i₂ h12 ((skipTwoEquiv i₁ i₂ h12).symm
          ⟨i₀, ne_of_lt h01, ne_of_lt (lt_trans h01 h12)⟩) = i₀ :=
        Subtype.ext_iff.mp ((skipTwoEquiv i₁ i₂ h12).apply_symm_apply _)
      rw [dite_eq_left (by rw [ht]; exact h01)]
      exact Prod.ext (Subtype.ext (Prod.ext ht rfl)) rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, k⟩
    dsimp only [tripleSplitInvFun]
    split_ifs with hti htj <;> dsimp only [tripleSplitToFun]
    · refine Prod.ext rfl (skipTwo_injective i j hij ?_)
      exact Subtype.ext_iff.mp ((skipTwoEquiv i j hij).apply_symm_apply _)
    · refine Prod.ext rfl (skipTwo_injective i j hij ?_)
      exact Subtype.ext_iff.mp ((skipTwoEquiv i j hij).apply_symm_apply _)
    · refine Prod.ext rfl (skipTwo_injective i j hij ?_)
      exact Subtype.ext_iff.mp ((skipTwoEquiv i j hij).apply_symm_apply _)

private def tripleSubst (m : ℕ) (i₀ i₁ i₂ : Fin (m + 3)) (f : Fin m → Fin (m + 3)) :
    Fin m → MvPolynomial (Fin (m + 2)) K[X] :=
  match m with
  | 0 => Fin.elim0
  | m' + 1 =>
    Fin.cases
      (cochainSpectralCoord K (m' + 3) i₀ + cochainSpectralCoord K (m' + 3) i₁ +
        cochainSpectralCoord K (m' + 3) i₂)
      (fun r' : Fin m' ↦ cochainSpectralCoord K (m' + 3) (f r'.castSucc))

private lemma tripleSubst_zero (m' : ℕ) (i₀ i₁ i₂ : Fin (m' + 4))
    (f : Fin (m' + 1) → Fin (m' + 4)) :
    tripleSubst K (m' + 1) i₀ i₁ i₂ f 0 =
      cochainSpectralCoord K (m' + 3) i₀ + cochainSpectralCoord K (m' + 3) i₁ +
        cochainSpectralCoord K (m' + 3) i₂ := rfl

private lemma tripleSubst_succ (m' : ℕ) (i₀ i₁ i₂ : Fin (m' + 4))
    (f : Fin (m' + 1) → Fin (m' + 4)) (r' : Fin m') :
    tripleSubst K (m' + 1) i₀ i₁ i₂ f r'.succ =
      cochainSpectralCoord K (m' + 3) (f r'.castSucc) := rfl

omit [LieConformalModule K R M] in
private lemma termBB_inl_eq (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (i₀ i₁ i₂ : Fin (m + 3)) (f : Fin m → Fin (m + 3))
    (i j : Fin (m + 3)) (hij : i < j) (k : Fin (m + 1))
    (hf_eq : skipTwo i j hij ∘ k.succAbove = f)
    (hsum_eq :
      cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j +
          cochainSpectralCoord K (m + 2) (skipTwo i j hij k) =
        cochainSpectralCoord K (m + 2) i₀ + cochainSpectralCoord K (m + 2) i₁ +
          cochainSpectralCoord K (m + 2) i₂)
    (H : R →ₗ[K] (MvPolynomial (Fin (m + 2)) K ⊗[K] M))
    (hH_eq : ∀ u : R,
      H u = polySubst K M (tripleSubst K m i₀ i₁ i₂ f) (γ (Fin.cons u (a ∘ f)))) :
    termBB K R M m γ a ⟨(i, j), hij⟩ ⟨(0, k.succ), Fin.succ_pos k⟩ =
      ((-1 : ℤ) ^ (i.val + j.val) * (-1 : ℤ) ^ k.succ.val) •
        extendMvPoly K
          ((evalPolyEnd (polyEndHom K M (Fin (m + 2))
              (cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j)) H).comp
            (LieConformalAlgebra.bracket.flip (a (skipTwo i j hij k))))
          (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
            (LieConformalAlgebra.bracket (a i) (a j))) := by
  rw [termBB_def]
  have htail :
      tailOfSlotZero K R M m a ⟨(i, j), hij⟩
          (fun b ↦ lieBracketTerm K R M m γ b 0 k.succ (Fin.succ_pos k))
          (fun c x y ↦ lieBracketTerm_cons_linear K R M m γ _
            ⟨(0, k.succ), Fin.succ_pos k⟩ c x y) =
        (-1 : ℤ) ^ k.succ.val •
          ((evalPolyEnd (polyEndHom K M (Fin (m + 2))
              (cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j)) H).comp
            (LieConformalAlgebra.bracket.flip (a (skipTwo i j hij k)))) := by
    ext x
    rw [tailOfSlotZero_apply, lieBracketTerm_def, map_zsmul]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [Fin.val_zero, zero_add]
    congr 1
    have h0_val : (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m + 2) → R) 0 = x := Fin.cons_zero _ _
    have hk_val : (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m + 2) → R) k.succ =
        a (skipTwo i j hij k) := Fin.cons_succ _ _ _
    rw [h0_val, hk_val]
    let G : R →ₗ[K] (MvPolynomial (Fin (m + 1)) K ⊗[K] M) :=
      lieBracketTailMap K R M m γ (Fin.cons x (a ∘ skipTwo i j hij)) 0 k.succ (Fin.succ_pos k)
    have hG_part : ∀ u, G ((Polynomial.X : K[X]) • u) =
        polyEndHom K M (Fin (m + 1))
          (-(cochainSpectralCoord K (m + 1) 0 + cochainSpectralCoord K (m + 1) k.succ))
          (G u) :=
      lieBracketTailMap_partial K R M m γ (Fin.cons x (a ∘ skipTwo i j hij)) 0 k.succ
        (Fin.succ_pos k)
    have hsub0 :
        substPartial K
            (-(cochainSpectralCoord K (m + 1) 0 + cochainSpectralCoord K (m + 1) k.succ))
            (cochainSpectralCoord K (m + 1) 0) =
          cochainSpectralCoord K (m + 1) 0 := by
      rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
        cochainSpectralCoord_castSucc, substPartial_X]
    rw [extendMvPoly_evalOnePolyAt K G _ hG_part, hsub0, polySubst_evalPolyEnd_polyEndHom,
      polySubstAlg_cochainBracketSubst_zero]
    have hcomp_G : (polySubst K M (cochainBracketSubst K (m + 1) i j hij)).comp G = H := by
      ext u
      rw [LinearMap.comp_apply, hH_eq u]
      dsimp only [G]
      rw [lieBracketTailMap_apply, polySubst_comp]
      have harg : (Fin.cons u
          ((Fin.cons x (a ∘ skipTwo i j hij) : Fin (m + 2) → R) ∘
            skipTwo 0 k.succ (Fin.succ_pos k)) : Fin (m + 1) → R) =
          Fin.cons u (a ∘ f) := by
        congr 1; ext s
        rw [Function.comp_apply, skipTwo_zero_succ, Fin.cons_succ, Function.comp_apply,
          ← hf_eq, Function.comp_apply]; rfl
      rw [harg]
      have hsub :
          (fun s : Fin m ↦
              polySubstAlg K (cochainBracketSubst K (m + 1) i j hij)
                (cochainBracketSubst K m 0 k.succ (Fin.succ_pos k) s)) =
            tripleSubst K m i₀ i₁ i₂ f := by
        funext s
        cases m with
        | zero => exact Fin.elim0 s
        | succ m' =>
          refine Fin.cases ?_ (fun r' ↦ ?_) s
          · rw [cochainBracketSubst_zero, map_add, polySubstAlg_cochainBracketSubst_zero,
              polySubstAlg_cochainBracketSubst_succ, hsum_eq, tripleSubst_zero]
          · rw [cochainBracketSubst_succ, skipTwo_zero_succ,
              polySubstAlg_cochainBracketSubst_succ, tripleSubst_succ, ← hf_eq,
              Function.comp_apply]
      rw [hsub]
    rw [hcomp_G]
  rw [htail, extendMvPoly_zsmul_left, ← mul_smul]

omit [LieConformalModule K R M] in
private lemma coboundary_sq_part3_nested (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 3) → R) :
    ∑ p : OrdPair (m + 3), ∑ k : Fin (m + 1),
      termBB K R M m γ a p ⟨(0, k.succ), Fin.succ_pos k⟩ = 0 := by
  rw [← Fintype.sum_prod_type (f := fun x : OrdPair (m + 3) × Fin (m + 1) ↦
        termBB K R M m γ a x.1 ⟨(0, x.2.succ), Fin.succ_pos x.2⟩),
    ← Equiv.sum_comp (tripleSplitEquiv m), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun ⟨⟨i₀, i₁, i₂⟩, h01, h12⟩ _ ↦ ?_
  have h02 : i₀ < i₂ := lt_trans h01 h12
  let S : Finset (Fin (m + 3)) := {i₀, i₁, i₂}
  have hi₀_not : i₀ ∉ ({i₁, i₂} : Finset (Fin (m + 3))) := by
    simp [h01.ne, h02.ne]
  have hi₁_not : i₁ ∉ ({i₂} : Finset (Fin (m + 3))) := by
    simp [h12.ne]
  have hS_card : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_insert_of_notMem hi₁_not,
      Finset.card_singleton]
  have hSc_card : (Sᶜ).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]; omega
  let f_S : Fin m → Fin (m + 3) := (Sᶜ).orderEmbOfFin hSc_card
  have hf_S : StrictMono f_S := ((Sᶜ).orderEmbOfFin hSc_card).strictMono
  have hf_skip : ∀ {i j : Fin (m + 3)} (hij : i < j) (k : Fin (m + 1)),
      (skipTwo i j hij k = i₂ ∧ i = i₀ ∧ j = i₁) ∨
      (skipTwo i j hij k = i₁ ∧ i = i₀ ∧ j = i₂) ∨
      (skipTwo i j hij k = i₀ ∧ i = i₁ ∧ j = i₂) →
      skipTwo i j hij ∘ k.succAbove = f_S := by
    intro i j hij k hcases
    refine (eq_of_strictMono_of_subset_range hf_S
      ((skipTwo_strictMono i j hij).comp (Fin.strictMono_succAbove k)) fun s ↦ ?_).symm
    have hmem : skipTwo i j hij (k.succAbove s) ∈ Sᶜ := by
      rw [Finset.mem_compl]
      intro hmemS
      have hne_i : skipTwo i j hij (k.succAbove s) ≠ i := skipTwo_ne_left i j hij _
      have hne_j : skipTwo i j hij (k.succAbove s) ≠ j := skipTwo_ne_right i j hij _
      have hne_t : skipTwo i j hij (k.succAbove s) ≠ skipTwo i j hij k :=
        fun h ↦ Fin.succAbove_ne k s (skipTwo_injective i j hij h)
      rcases hcases with ⟨ht, rfl, rfl⟩ | ⟨ht, rfl, rfl⟩ | ⟨ht, rfl, rfl⟩ <;>
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmemS <;>
        rcases hmemS with h | h | h
      · exact hne_i h
      · exact hne_j h
      · exact hne_t (h.trans ht.symm)
      · exact hne_i h
      · exact hne_t (h.trans ht.symm)
      · exact hne_j h
      · exact hne_t (h.trans ht.symm)
      · exact hne_i h
      · exact hne_j h
    have hrange : skipTwo i j hij (k.succAbove s) ∈ Set.range f_S := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact hrange
  let H_S : R →ₗ[K] (MvPolynomial (Fin (m + 2)) K ⊗[K] M) :=
    { toFun := fun u ↦ polySubst K M (tripleSubst K m i₀ i₁ i₂ f_S) (γ (Fin.cons u (a ∘ f_S)))
      map_add' := fun u₁ u₂ ↦ by
        rw [finCons_zero_eq_update u₁ (u₁ + u₂), γ.map_update_add, finCons_update_self,
          ← finCons_zero_eq_update u₁ u₂, map_add]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        rw [finCons_zero_eq_update u (c • u), γ.map_update_smul, finCons_update_self, map_smul] }
  have hH_S : ∀ x, H_S ((Polynomial.X : K[X]) • x) =
      polyEndHom K M (Fin (m + 2))
        (-(cochainSpectralCoord K (m + 2) i₀ + cochainSpectralCoord K (m + 2) i₁ +
          cochainSpectralCoord K (m + 2) i₂)) (H_S x) := fun x ↦ by
    dsimp only [H_S, LinearMap.coe_mk, AddHom.coe_mk]
    rw [finCons_zero_eq_update x ((Polynomial.X : K[X]) • x),
      show (Polynomial.X : K[X]) • x =
        (Polynomial.X : K[X]) • (Fin.cons x (a ∘ f_S) : Fin (m + 1) → R) 0 from rfl,
      γ.map_partial 0, polySubst_polyEndHom, map_neg]
    congr 2
    cases m with
    | zero =>
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS_card)
      have hsum3 : cochainSpectralCoord K 2 i₀ + cochainSpectralCoord K 2 i₁ +
          cochainSpectralCoord K 2 i₂ = -MvPolynomial.C Polynomial.X := by
        calc cochainSpectralCoord K 2 i₀ + cochainSpectralCoord K 2 i₁ +
              cochainSpectralCoord K 2 i₂
            = ∑ z ∈ S, cochainSpectralCoord K 2 z := by
              dsimp only [S]
              rw [Finset.sum_insert hi₀_not, Finset.sum_insert hi₁_not, Finset.sum_singleton,
                add_assoc]
          _ = ∑ z : Fin 3, cochainSpectralCoord K 2 z := by rw [hS_univ]
          _ = -MvPolynomial.C Polynomial.X := sum_cochainSpectralCoord K 2
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, cochainSpectralCoord_last]
      simp [hsum3]
    | succ m' =>
      rw [show (0 : Fin (m' + 2)) = (0 : Fin (m' + 1)).castSucc from rfl,
        cochainSpectralCoord_castSucc, polySubstAlg_X, tripleSubst_zero]
  let i₀' : Fin (m + 2) := ⟨i₀.val, lt_of_lt_of_le h02 (Fin.le_last _)⟩
  let i₁' : Fin (m + 2) := ⟨i₁.val, lt_of_lt_of_le h12 (Fin.le_last _)⟩
  have hi₀_cast : i₀'.castSucc = i₀ := rfl
  have hi₁_cast : i₁'.castSucc = i₁ := rfl
  have hpi₀ : cochainSpectralCoord K (m + 2) i₀ = MvPolynomial.X i₀' := by
    rw [← hi₀_cast, cochainSpectralCoord_castSucc]
  have hpi₁ : cochainSpectralCoord K (m + 2) i₁ = MvPolynomial.X i₁' := by
    rw [← hi₁_cast, cochainSpectralCoord_castSucc]
  have hjac := conformal_jacobi_at K R M H_S _ hH_S i₀' i₁' (cochainSpectralCoord K (m + 2) i₂)
    (by rw [← hpi₀, ← hpi₁]) (a i₀) (a i₁) (a i₂)
  dsimp only at hjac
  rw [← hpi₀, ← hpi₁] at hjac
  rw [Fin.sum_univ_three]
  change termBB K R M m γ a (tripleSplitToFun m (⟨(i₀, i₁, i₂), h01, h12⟩, 0)).1
        ⟨(0, (tripleSplitToFun m (⟨(i₀, i₁, i₂), h01, h12⟩, 0)).2.succ), Fin.succ_pos _⟩ +
      termBB K R M m γ a (tripleSplitToFun m (⟨(i₀, i₁, i₂), h01, h12⟩, 1)).1
        ⟨(0, (tripleSplitToFun m (⟨(i₀, i₁, i₂), h01, h12⟩, 1)).2.succ), Fin.succ_pos _⟩ +
      termBB K R M m γ a (tripleSplitToFun m (⟨(i₀, i₁, i₂), h01, h12⟩, 2)).1
        ⟨(0, (tripleSplitToFun m (⟨(i₀, i₁, i₂), h01, h12⟩, 2)).2.succ), Fin.succ_pos _⟩ = 0
  dsimp only [tripleSplitToFun]
  let k0 := (skipTwoEquiv i₀ i₁ h01).symm
    ⟨i₂, (ne_of_lt h02).symm, (ne_of_lt h12).symm⟩
  let k1 := (skipTwoEquiv i₀ i₂ h02).symm
    ⟨i₁, (ne_of_lt h01).symm, ne_of_lt h12⟩
  let k2 := (skipTwoEquiv i₁ i₂ h12).symm
    ⟨i₀, ne_of_lt h01, ne_of_lt h02⟩
  have hk0 : skipTwo i₀ i₁ h01 k0 = i₂ :=
    Subtype.ext_iff.mp ((skipTwoEquiv i₀ i₁ h01).apply_symm_apply _)
  have hk1 : skipTwo i₀ i₂ h02 k1 = i₁ :=
    Subtype.ext_iff.mp ((skipTwoEquiv i₀ i₂ h02).apply_symm_apply _)
  have hk2 : skipTwo i₁ i₂ h12 k2 = i₀ :=
    Subtype.ext_iff.mp ((skipTwoEquiv i₁ i₂ h12).apply_symm_apply _)
  have hterm0 := termBB_inl_eq K R M m γ a i₀ i₁ i₂ f_S i₀ i₁ h01 k0
    (hf_skip h01 k0 (Or.inl ⟨hk0, rfl, rfl⟩)) (by rw [hk0]) H_S (fun _ ↦ rfl)
  have hterm1 := termBB_inl_eq K R M m γ a i₀ i₁ i₂ f_S i₀ i₂ h02 k1
    (hf_skip h02 k1 (Or.inr (Or.inl ⟨hk1, rfl, rfl⟩)))
    (by rw [hk1]; abel) H_S (fun _ ↦ rfl)
  have hterm2 := termBB_inl_eq K R M m γ a i₀ i₁ i₂ f_S i₁ i₂ h12 k2
    (hf_skip h12 k2 (Or.inr (Or.inr ⟨hk2, rfl, rfl⟩)))
    (by rw [hk2]; abel) H_S (fun _ ↦ rfl)
  rw [hterm0, hterm1, hterm2, hk0, hk1, hk2]
  have hk0_val : k0.val + 2 = i₂.val := by
    have hv : i₂.val =
        if (if k0.val < i₀.val then k0.val else k0.val + 1) < i₁.val then
          (if k0.val < i₀.val then k0.val else k0.val + 1)
        else (if k0.val < i₀.val then k0.val else k0.val + 1) + 1 := by
      conv_lhs => rw [← hk0, skipTwo_apply, val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred]
    have h01' : i₀.val < i₁.val := h01
    have h12' : i₁.val < i₂.val := h12
    split_ifs at hv <;> omega
  have hk1_val : k1.val + 1 = i₁.val := by
    have hv : i₁.val =
        if (if k1.val < i₀.val then k1.val else k1.val + 1) < i₂.val then
          (if k1.val < i₀.val then k1.val else k1.val + 1)
        else (if k1.val < i₀.val then k1.val else k1.val + 1) + 1 := by
      conv_lhs => rw [← hk1, skipTwo_apply, val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred]
    have h01' : i₀.val < i₁.val := h01
    have h12' : i₁.val < i₂.val := h12
    split_ifs at hv <;> omega
  have hk2_val : k2.val = i₀.val := by
    have hv : i₀.val =
        if (if k2.val < i₁.val then k2.val else k2.val + 1) < i₂.val then
          (if k2.val < i₁.val then k2.val else k2.val + 1)
        else (if k2.val < i₁.val then k2.val else k2.val + 1) + 1 := by
      conv_lhs => rw [← hk2, skipTwo_apply, val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred]
    have h01' : i₀.val < i₁.val := h01
    have h12' : i₁.val < i₂.val := h12
    split_ifs at hv <;> omega
  have hs0 : (-1 : ℤ) ^ (i₀.val + i₁.val) * (-1 : ℤ) ^ k0.succ.val =
      -((-1 : ℤ) ^ (i₀.val + i₁.val + i₂.val)) := by
    rw [← pow_add, Fin.val_succ]
    calc (-1 : ℤ) ^ (i₀.val + i₁.val + (k0.val + 1))
        = -((-1 : ℤ) ^ (i₀.val + i₁.val + (k0.val + 1) + 1)) := by
          rw [pow_succ, mul_neg_one, neg_neg]
      _ = -((-1 : ℤ) ^ (i₀.val + i₁.val + i₂.val)) := by
          rw [show i₀.val + i₁.val + (k0.val + 1) + 1 = i₀.val + i₁.val + i₂.val by omega]
  have hs1 : (-1 : ℤ) ^ (i₀.val + i₂.val) * (-1 : ℤ) ^ k1.succ.val =
      (-1 : ℤ) ^ (i₀.val + i₁.val + i₂.val) := by
    rw [← pow_add, Fin.val_succ]
    congr 1; omega
  have hs2 : (-1 : ℤ) ^ (i₁.val + i₂.val) * (-1 : ℤ) ^ k2.succ.val =
      -((-1 : ℤ) ^ (i₀.val + i₁.val + i₂.val)) := by
    rw [← pow_add, Fin.val_succ, hk2_val,
      show i₁.val + i₂.val + (i₀.val + 1) = (i₀.val + i₁.val + i₂.val) + 1 by omega,
      pow_succ, mul_neg_one]
  rw [hs0, hs1, hs2]
  set sgn : ℤ := (-1 : ℤ) ^ (i₀.val + i₁.val + i₂.val)
  set T₀ := extendMvPoly K
    ((evalPolyEnd (polyEndHom K M (Fin (m + 2))
        (cochainSpectralCoord K (m + 2) i₀ + cochainSpectralCoord K (m + 2) i₁)) H_S).comp
      (LieConformalAlgebra.bracket.flip (a i₂)))
    (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i₀)
      (LieConformalAlgebra.bracket (a i₀) (a i₁)))
  set T₁ := extendMvPoly K
    ((evalPolyEnd (polyEndHom K M (Fin (m + 2))
        (cochainSpectralCoord K (m + 2) i₀ + cochainSpectralCoord K (m + 2) i₂)) H_S).comp
      (LieConformalAlgebra.bracket.flip (a i₁)))
    (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i₀)
      (LieConformalAlgebra.bracket (a i₀) (a i₂)))
  set T₂ := extendMvPoly K
    ((evalPolyEnd (polyEndHom K M (Fin (m + 2))
        (cochainSpectralCoord K (m + 2) i₁ + cochainSpectralCoord K (m + 2) i₂)) H_S).comp
      (LieConformalAlgebra.bracket.flip (a i₀)))
    (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i₁)
      (LieConformalAlgebra.bracket (a i₁) (a i₂)))
  calc (-sgn) • T₀ + sgn • T₁ + (-sgn) • T₂
      = (-sgn) • (T₀ - T₁ + T₂) := by simp only [neg_smul, smul_sub, smul_add]; abel
    _ = (-sgn) • 0 := by rw [hjac]
    _ = 0 := smul_zero _

private def disjointPairInv (m' : ℕ) :
    OrdPair (m' + 4) × OrdPair (m' + 2) → OrdPair (m' + 4) × OrdPair (m' + 2) :=
  fun ⟨⟨(i, j), hij⟩, ⟨(q₁, q₂), hq⟩⟩ ↦
    let u := skipTwo i j hij q₁
    let v := skipTwo i j hij q₂
    have huv : u < v := skipTwo_strictMono i j hij hq
    let q₁' := (skipTwoEquiv u v huv).symm
      ⟨i, (skipTwo_ne_left i j hij q₁).symm, (skipTwo_ne_left i j hij q₂).symm⟩
    let q₂' := (skipTwoEquiv u v huv).symm
      ⟨j, (skipTwo_ne_right i j hij q₁).symm, (skipTwo_ne_right i j hij q₂).symm⟩
    have hq' : q₁' < q₂' := by
      have hu' : skipTwo u v huv q₁' = i :=
        Subtype.ext_iff.mp ((skipTwoEquiv u v huv).apply_symm_apply _)
      have hv' : skipTwo u v huv q₂' = j :=
        Subtype.ext_iff.mp ((skipTwoEquiv u v huv).apply_symm_apply _)
      exact (skipTwo_strictMono u v huv).lt_iff_lt.mp (by rw [hu', hv']; exact hij)
    (⟨(u, v), huv⟩, ⟨(q₁', q₂'), hq'⟩)

private lemma disjointPairInv_ne (m' : ℕ) (x : OrdPair (m' + 4) × OrdPair (m' + 2)) :
    disjointPairInv m' x ≠ x := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨q₁, q₂⟩, hq⟩⟩
  intro h
  have h1 : skipTwo i j hij q₁ = i := congrArg (fun z ↦ z.1.1.1) h
  exact skipTwo_ne_left i j hij q₁ h1

private lemma disjointPairInv_involutive (m' : ℕ) (x : OrdPair (m' + 4) × OrdPair (m' + 2)) :
    disjointPairInv m' (disjointPairInv m' x) = x := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨q₁, q₂⟩, hq⟩⟩
  dsimp only [disjointPairInv]
  set u := skipTwo i j hij q₁
  set v := skipTwo i j hij q₂
  have huv : u < v := skipTwo_strictMono i j hij hq
  set q₁' := (skipTwoEquiv u v huv).symm
    ⟨i, (skipTwo_ne_left i j hij q₁).symm, (skipTwo_ne_left i j hij q₂).symm⟩
  set q₂' := (skipTwoEquiv u v huv).symm
    ⟨j, (skipTwo_ne_right i j hij q₁).symm, (skipTwo_ne_right i j hij q₂).symm⟩
  have hu' : skipTwo u v huv q₁' = i :=
    Subtype.ext_iff.mp ((skipTwoEquiv u v huv).apply_symm_apply _)
  have hv' : skipTwo u v huv q₂' = j :=
    Subtype.ext_iff.mp ((skipTwoEquiv u v huv).apply_symm_apply _)
  have hinv : ∀ {i' j' : Fin (m' + 4)} (hij' : i' < j') (hi' : i' = i) (hj' : j' = j)
      {q : Fin (m' + 2)} (hne₁ : skipTwo i j hij q ≠ i') (hne₂ : skipTwo i j hij q ≠ j'),
      (skipTwoEquiv i' j' hij').symm ⟨skipTwo i j hij q, hne₁, hne₂⟩ = q := by
    rintro i' j' hij' rfl rfl q hne₁ hne₂
    exact skipTwo_injective i' j' hij'
      (Subtype.ext_iff.mp ((skipTwoEquiv i' j' hij').apply_symm_apply _))
  exact Prod.ext (Subtype.ext (Prod.ext hu' hv'))
    (Subtype.ext (Prod.ext
      (hinv _ hu' hv' (skipTwo_ne_left u v huv q₁').symm (skipTwo_ne_left u v huv q₂').symm)
      (hinv _ hu' hv' (skipTwo_ne_right u v huv q₁').symm (skipTwo_ne_right u v huv q₂').symm)))

private def disjointSubst (m' : ℕ) (i j u v : Fin (m' + 4)) (f : Fin m' → Fin (m' + 4)) :
    Fin (m' + 1) → MvPolynomial (Fin (m' + 3)) K[X] :=
  Fin.cases
    (cochainSpectralCoord K (m' + 3) u + cochainSpectralCoord K (m' + 3) v)
    (match m' with
      | 0 => Fin.elim0
      | m'' + 1 =>
        Fin.cases
          (cochainSpectralCoord K (m'' + 4) i + cochainSpectralCoord K (m'' + 4) j)
          (fun k : Fin m'' ↦ cochainSpectralCoord K (m'' + 4) (f k.castSucc)))

private lemma disjointSubst_zero (m' : ℕ) (i j u v : Fin (m' + 4)) (f : Fin m' → Fin (m' + 4)) :
    disjointSubst K m' i j u v f 0 =
      cochainSpectralCoord K (m' + 3) u + cochainSpectralCoord K (m' + 3) v := rfl

private lemma disjointSubst_one (m'' : ℕ) (i j u v : Fin (m'' + 5))
    (f : Fin (m'' + 1) → Fin (m'' + 5)) :
    disjointSubst K (m'' + 1) i j u v f 1 =
      cochainSpectralCoord K (m'' + 4) i + cochainSpectralCoord K (m'' + 4) j := rfl

private lemma disjointSubst_succ_succ (m'' : ℕ) (i j u v : Fin (m'' + 5))
    (f : Fin (m'' + 1) → Fin (m'' + 5)) (k : Fin m'') :
    disjointSubst K (m'' + 1) i j u v f k.succ.succ =
      cochainSpectralCoord K (m'' + 4) (f k.castSucc) := rfl

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
private def disjointBilinearMap (m' : ℕ) (γ : LieConformalCochain K R M (m' + 1))
    (a : Fin (m' + 4) → R) (i j u v : Fin (m' + 4)) (f : Fin m' → Fin (m' + 4)) :
    R →ₗ[K] R →ₗ[K] (MvPolynomial (Fin (m' + 3)) K ⊗[K] M) where
  toFun x :=
    { toFun := fun y ↦
        polySubst K M (disjointSubst K m' i j u v f) (γ (Fin.cons y (Fin.cons x (a ∘ f))))
      map_add' := fun y₁ y₂ ↦ by
        rw [finCons_zero_eq_update y₁ (y₁ + y₂), γ.map_update_add, finCons_update_self,
          ← finCons_zero_eq_update y₁ y₂, map_add]
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply]
        rw [finCons_zero_eq_update y (c • y), γ.map_update_smul, finCons_update_self, map_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [finCons_zero_eq_update x₁ (x₁ + x₂), finCons_zero_eq_update x₁ x₂,
      finCons_update_succ, finCons_update_succ, γ.map_update_add, ← finCons_update_succ,
      finCons_update_self, map_add]
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    rw [finCons_zero_eq_update x (c • x), finCons_update_succ, γ.map_update_smul,
      ← finCons_update_succ, finCons_update_self, map_smul]

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
private lemma disjointBilinearMap_apply (m' : ℕ) (γ : LieConformalCochain K R M (m' + 1))
    (a : Fin (m' + 4) → R) (i j u v : Fin (m' + 4)) (f : Fin m' → Fin (m' + 4)) (x y : R) :
    disjointBilinearMap K R M m' γ a i j u v f x y =
      polySubst K M (disjointSubst K m' i j u v f) (γ (Fin.cons y (Fin.cons x (a ∘ f)))) := rfl

omit [LieConformalModule K R M] in
private lemma termBB_inr_eq (m' : ℕ) (γ : LieConformalCochain K R M (m' + 1))
    (a : Fin (m' + 4) → R)
    (i j : Fin (m' + 4)) (hij : i < j) (q₁ q₂ : Fin (m' + 2)) (hq : q₁ < q₂)
    (f : Fin m' → Fin (m' + 4)) (hf_eq : skipTwo i j hij ∘ skipTwo q₁ q₂ hq = f) :
    termBB K R M (m' + 1) γ a ⟨(i, j), hij⟩
        ⟨(q₁.succ, q₂.succ), Fin.succ_lt_succ_iff.mpr hq⟩ =
      (-1 : ℤ) ^ (i.val + j.val + q₁.val + q₂.val) •
        extendMvPoly K
          (extendMvPolyFlip K
            (disjointBilinearMap K R M m' γ a i j
              (skipTwo i j hij q₁) (skipTwo i j hij q₂) f)
            (evalOnePolyAt K R (Fin (m' + 3))
              (cochainSpectralCoord K (m' + 3) (skipTwo i j hij q₁))
              (LieConformalAlgebra.bracket (a (skipTwo i j hij q₁)) (a (skipTwo i j hij q₂)))))
          (evalOnePolyAt K R (Fin (m' + 3)) (cochainSpectralCoord K (m' + 3) i)
            (LieConformalAlgebra.bracket (a i) (a j))) := by
  let u := skipTwo i j hij q₁
  let v := skipTwo i j hij q₂
  rw [termBB_def]
  have htail :
      tailOfSlotZero K R M (m' + 1) a ⟨(i, j), hij⟩
          (fun b ↦ lieBracketTerm K R M (m' + 1) γ b q₁.succ q₂.succ
            (Fin.succ_lt_succ_iff.mpr hq))
          (fun c x y ↦ lieBracketTerm_cons_linear K R M (m' + 1) γ _
            ⟨(q₁.succ, q₂.succ), Fin.succ_lt_succ_iff.mpr hq⟩ c x y) =
        (-1 : ℤ) ^ (q₁.val + q₂.val) •
          extendMvPolyFlip K (disjointBilinearMap K R M m' γ a i j u v f)
            (evalOnePolyAt K R (Fin (m' + 3)) (cochainSpectralCoord K (m' + 3) u)
              (LieConformalAlgebra.bracket (a u) (a v))) := by
    ext x
    rw [tailOfSlotZero_apply, lieBracketTerm_def, map_zsmul]
    simp only [LinearMap.smul_apply, extendMvPolyFlip, LinearMap.coe_mk, AddHom.coe_mk]
    have hsign_q : (-1 : ℤ) ^ (q₁.succ.val + q₂.succ.val) = (-1 : ℤ) ^ (q₁.val + q₂.val) := by
      rw [Fin.val_succ, Fin.val_succ, show q₁.val + 1 + (q₂.val + 1) = (q₁.val + q₂.val) + 2 by
        omega, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one]
    rw [hsign_q]
    congr 1
    have hq1_val : (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m' + 3) → R) q₁.succ = a u :=
      Fin.cons_succ _ _ _
    have hq2_val : (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m' + 3) → R) q₂.succ = a v :=
      Fin.cons_succ _ _ _
    rw [hq1_val, hq2_val]
    let q₁_c : Fin (m' + 1) := ⟨q₁.val, hq.trans_le (Fin.le_last _)⟩
    have hq1_cast : q₁_c.succ.castSucc = q₁.succ := rfl
    let u' : Fin (m' + 3) := ⟨u.val, (skipTwo_strictMono i j hij hq).trans_le (Fin.le_last _)⟩
    have hu_cast : u'.castSucc = u := rfl
    have hcoord_q1 : cochainSpectralCoord K (m' + 2) q₁.succ = MvPolynomial.X q₁_c.succ := by
      rw [← hq1_cast, cochainSpectralCoord_castSucc]
    have hcoord_u : cochainSpectralCoord K (m' + 3) u = MvPolynomial.X u' := by
      rw [← hu_cast, cochainSpectralCoord_castSucc]
    have hg_q1 : cochainBracketSubst K (m' + 2) i j hij q₁_c.succ = MvPolynomial.X u' := by
      rw [cochainBracketSubst_succ, ← hcoord_u]
      rfl
    rw [hcoord_q1, hcoord_u,
      polySubst_extendMvPoly_evalOnePolyAt_X K M (cochainBracketSubst K (m' + 2) i j hij)
        q₁_c.succ u' hg_q1]
    refine congrArg (fun Z ↦ extendMvPoly K Z _) ?_
    ext y
    rw [LinearMap.comp_apply, lieBracketTailMap_apply, polySubst_comp, disjointBilinearMap_apply]
    have harg :
        (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m' + 3) → R) ∘
            skipTwo q₁.succ q₂.succ (Fin.succ_lt_succ_iff.mpr hq) =
          Fin.cons x (a ∘ f) := by
      ext s; refine Fin.cases ?_ (fun j' ↦ ?_) s
      · rw [Function.comp_apply, skipTwo_succ_zero hq, Fin.cons_zero, Fin.cons_zero]
      · rw [Function.comp_apply, skipTwo_succ_succ hq j', Fin.cons_succ, Fin.cons_succ,
          Function.comp_apply, ← hf_eq, Function.comp_apply]; rfl
    rw [harg]
    have hsub :
        (fun s : Fin (m' + 1) ↦
            polySubstAlg K (cochainBracketSubst K (m' + 2) i j hij)
              (cochainBracketSubst K (m' + 1) q₁.succ q₂.succ
                (Fin.succ_lt_succ_iff.mpr hq) s)) =
          disjointSubst K m' i j u v f := by
      funext s
      refine Fin.cases ?_ (fun r' ↦ ?_) s
      · rw [cochainBracketSubst_zero, map_add, polySubstAlg_cochainBracketSubst_succ,
          polySubstAlg_cochainBracketSubst_succ, disjointSubst_zero]
      · cases m' with
        | zero => exact Fin.elim0 r'
        | succ m'' =>
          refine Fin.cases ?_ (fun k ↦ ?_) r'
          · rw [cochainBracketSubst_succ, show (0 : Fin (m'' + 1)).castSucc = 0 from rfl,
              skipTwo_succ_zero hq,
              show (0 : Fin (m'' + 4)) = (0 : Fin (m'' + 3)).castSucc from rfl,
              cochainSpectralCoord_castSucc, polySubstAlg_X, cochainBracketSubst_zero,
              show (Fin.succ (0 : Fin (m'' + 1)) : Fin (m'' + 2)) = 1 from rfl,
              disjointSubst_one]
          · rw [cochainBracketSubst_succ, show k.succ.castSucc = k.castSucc.succ from rfl,
              skipTwo_succ_succ hq k.castSucc,
              polySubstAlg_cochainBracketSubst_succ, disjointSubst_succ_succ, ← hf_eq,
              Function.comp_apply]
    rw [hsub]
  rw [htail, extendMvPoly_zsmul_left, ← mul_smul, ← pow_add, ← add_assoc]

omit [LieConformalModule K R M] in
private lemma coboundary_sq_part3_disjoint (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 3) → R) :
    ∑ p : OrdPair (m + 3), ∑ q' : OrdPair (m + 1),
      termBB K R M m γ a p ⟨(q'.1.1.succ, q'.1.2.succ), Fin.succ_lt_succ_iff.mpr q'.2⟩ = 0 := by
  cases m with
  | zero =>
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q' _ ↦ ?_
    exfalso; have h := q'.2; omega
  | succ m' =>
    let F : OrdPair (m' + 4) × OrdPair (m' + 2) → MvPolynomial (Fin (m' + 3)) K ⊗[K] M :=
      fun x ↦ termBB K R M (m' + 1) γ a x.1
        ⟨(x.2.1.1.succ, x.2.1.2.succ), Fin.succ_lt_succ_iff.mpr x.2.2⟩
    change ∑ p : OrdPair (m' + 4), ∑ q' : OrdPair (m' + 2), F (p, q') = 0
    rw [← Fintype.sum_prod_type]
    refine Finset.sum_involution (fun x _ ↦ disjointPairInv m' x) ?_
      (fun x _ _ ↦ disjointPairInv_ne m' x) (fun x _ ↦ Finset.mem_univ _)
      (fun x _ ↦ disjointPairInv_involutive m' x)
    rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨q₁, q₂⟩, hq⟩⟩ _
    dsimp only [F, disjointPairInv]
    set u := skipTwo i j hij q₁
    set v := skipTwo i j hij q₂
    have huv : u < v := skipTwo_strictMono i j hij hq
    set q₁' := (skipTwoEquiv u v huv).symm
      ⟨i, (skipTwo_ne_left i j hij q₁).symm, (skipTwo_ne_left i j hij q₂).symm⟩
    set q₂' := (skipTwoEquiv u v huv).symm
      ⟨j, (skipTwo_ne_right i j hij q₁).symm, (skipTwo_ne_right i j hij q₂).symm⟩
    have hu' : skipTwo u v huv q₁' = i :=
      Subtype.ext_iff.mp ((skipTwoEquiv u v huv).apply_symm_apply _)
    have hv' : skipTwo u v huv q₂' = j :=
      Subtype.ext_iff.mp ((skipTwoEquiv u v huv).apply_symm_apply _)
    have hq' : q₁' < q₂' :=
      (skipTwo_strictMono u v huv).lt_iff_lt.mp (by rw [hu', hv']; exact hij)
    let S₄ : Finset (Fin (m' + 4)) := {i, j, u, v}
    have hne_ui : u ≠ i := skipTwo_ne_left i j hij q₁
    have hne_uj : u ≠ j := skipTwo_ne_right i j hij q₁
    have hne_vi : v ≠ i := skipTwo_ne_left i j hij q₂
    have hne_vj : v ≠ j := skipTwo_ne_right i j hij q₂
    have hS4_card : S₄.card = 4 := by
      have hi_not : i ∉ ({j, u, v} : Finset (Fin (m' + 4))) := by
        simp [hij.ne, hne_ui.symm, hne_vi.symm]
      have hj_not : j ∉ ({u, v} : Finset (Fin (m' + 4))) := by
        simp [hne_uj.symm, hne_vj.symm]
      have hu_not : u ∉ ({v} : Finset (Fin (m' + 4))) := by
        simp [huv.ne]
      dsimp only [S₄]
      rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not,
        Finset.card_insert_of_notMem hu_not, Finset.card_singleton]
    have hS4c_card : (S₄ᶜ).card = m' := by
      rw [Finset.card_compl, Fintype.card_fin, hS4_card]; omega
    let f₄ : Fin m' → Fin (m' + 4) := (S₄ᶜ).orderEmbOfFin hS4c_card
    have hf₄ : StrictMono f₄ := ((S₄ᶜ).orderEmbOfFin hS4c_card).strictMono
    have hf_pq : skipTwo i j hij ∘ skipTwo q₁ q₂ hq = f₄ := by
      refine (eq_of_strictMono_of_subset_range hf₄
        ((skipTwo_strictMono i j hij).comp (skipTwo_strictMono q₁ q₂ hq)) fun s ↦ ?_).symm
      have hmem : skipTwo i j hij (skipTwo q₁ q₂ hq s) ∈ S₄ᶜ := by
        rw [Finset.mem_compl]; intro hs
        have h1 := skipTwo_ne_left i j hij (skipTwo q₁ q₂ hq s)
        have h2 := skipTwo_ne_right i j hij (skipTwo q₁ q₂ hq s)
        have h3 := fun h ↦ skipTwo_ne_left q₁ q₂ hq s (skipTwo_injective i j hij h)
        have h4 := fun h ↦ skipTwo_ne_right q₁ q₂ hq s (skipTwo_injective i j hij h)
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
      have hrange : skipTwo i j hij (skipTwo q₁ q₂ hq s) ∈ Set.range f₄ := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      exact hrange
    have hf_uv : skipTwo u v huv ∘ skipTwo q₁' q₂' hq' = f₄ := by
      refine (eq_of_strictMono_of_subset_range hf₄
        ((skipTwo_strictMono u v huv).comp (skipTwo_strictMono q₁' q₂' hq')) fun s ↦ ?_).symm
      have hmem : skipTwo u v huv (skipTwo q₁' q₂' hq' s) ∈ S₄ᶜ := by
        rw [Finset.mem_compl]; intro hs
        have h1 := skipTwo_ne_left u v huv (skipTwo q₁' q₂' hq' s)
        have h2 := skipTwo_ne_right u v huv (skipTwo q₁' q₂' hq' s)
        have h3 : skipTwo u v huv (skipTwo q₁' q₂' hq' s) ≠ i := by
          rw [← hu']; exact fun h ↦ skipTwo_ne_left q₁' q₂' hq' s (skipTwo_injective u v huv h)
        have h4 : skipTwo u v huv (skipTwo q₁' q₂' hq' s) ≠ j := by
          rw [← hv']; exact fun h ↦ skipTwo_ne_right q₁' q₂' hq' s (skipTwo_injective u v huv h)
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with h | h | h | h
        · exact h3 h
        · exact h4 h
        · exact h1 h
        · exact h2 h
      have hrange : skipTwo u v huv (skipTwo q₁' q₂' hq' s) ∈ Set.range f₄ := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      exact hrange
    have hlhs := termBB_inr_eq K R M m' γ a i j hij q₁ q₂ hq f₄ hf_pq
    have hrhs := termBB_inr_eq K R M m' γ a u v huv q₁' q₂' hq' f₄ hf_uv
    conv_rhs at hrhs => rw [hu', hv']
    rw [hlhs, hrhs]
    set P_uv := evalOnePolyAt K R (Fin (m' + 3)) (cochainSpectralCoord K (m' + 3) u)
      (LieConformalAlgebra.bracket (a u) (a v))
    set P_ij := evalOnePolyAt K R (Fin (m' + 3)) (cochainSpectralCoord K (m' + 3) i)
      (LieConformalAlgebra.bracket (a i) (a j))
    set Φ₁ := disjointBilinearMap K R M m' γ a i j u v f₄
    set Φ₂ := disjointBilinearMap K R M m' γ a u v i j f₄
    have hΦ_swap : Φ₂ = -Φ₁.flip := by
      ext y x
      simp only [Φ₁, Φ₂, LinearMap.neg_apply, LinearMap.flip_apply, disjointBilinearMap_apply]
      have harg : (Fin.cons x (Fin.cons y (a ∘ f₄)) : Fin (m' + 2) → R) =
          (Fin.cons y (Fin.cons x (a ∘ f₄)) : Fin (m' + 2) → R) ∘
            Equiv.swap (0 : Fin (m' + 2)) (1 : Fin (m' + 2)) := by
        ext s; refine Fin.cases ?_ (fun t ↦ ?_) s
        · simp
        · refine Fin.cases ?_ (fun r ↦ ?_) t
          · simp
          · have hswap : Equiv.swap (0 : Fin (m' + 2)) (1 : Fin (m' + 2)) r.succ.succ =
                r.succ.succ := by
              rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
            rw [Function.comp_apply, hswap, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
              Fin.cons_succ]
      rw [harg, γ.map_swap 0 1 Fin.zero_ne_one, map_neg, polySubst_comp]
      refine congrArg (fun g ↦ -polySubst K M g (γ (Fin.cons y (Fin.cons x (a ∘ f₄))))) ?_
      funext s
      cases m' with
      | zero =>
        fin_cases s
        rw [cochainPermSubst_apply]
        change polySubstAlg K (disjointSubst K 0 u v i j f₄)
            (cochainSpectralCoord K 1 (Equiv.swap (0 : Fin 2) 1 0)) =
          disjointSubst K 0 i j u v f₄ 0
        rw [Equiv.swap_apply_left, show (1 : Fin 2) = Fin.last 1 from rfl,
          cochainSpectralCoord_last, Fin.sum_univ_one, map_sub, map_neg, polySubstAlg_C,
          polySubstAlg_X, disjointSubst_zero, disjointSubst_zero]
        have hS4_univ : S₄ = Finset.univ := Finset.eq_univ_of_card S₄ hS4_card
        have hi_not : i ∉ ({j, u, v} : Finset (Fin 4)) := by
          simp [hij.ne, hne_ui.symm, hne_vi.symm]
        have hj_not : j ∉ ({u, v} : Finset (Fin 4)) := by
          simp [hne_uj.symm, hne_vj.symm]
        have hu_not : u ∉ ({v} : Finset (Fin 4)) := by
          simp [huv.ne]
        have hsum4 : cochainSpectralCoord K 3 i + cochainSpectralCoord K 3 j +
            cochainSpectralCoord K 3 u + cochainSpectralCoord K 3 v =
            -MvPolynomial.C Polynomial.X := by
          calc cochainSpectralCoord K 3 i + cochainSpectralCoord K 3 j +
                cochainSpectralCoord K 3 u + cochainSpectralCoord K 3 v
              = ∑ z ∈ S₄, cochainSpectralCoord K 3 z := by
                dsimp only [S₄]
                rw [Finset.sum_insert hi_not, Finset.sum_insert hj_not,
                  Finset.sum_insert hu_not, Finset.sum_singleton]
                abel
            _ = ∑ z : Fin 4, cochainSpectralCoord K 3 z := by rw [hS4_univ]
            _ = -MvPolynomial.C Polynomial.X := sum_cochainSpectralCoord K 3
        calc -MvPolynomial.C Polynomial.X -
              (cochainSpectralCoord K 3 i + cochainSpectralCoord K 3 j)
            = cochainSpectralCoord K 3 i + cochainSpectralCoord K 3 j +
                cochainSpectralCoord K 3 u + cochainSpectralCoord K 3 v -
                (cochainSpectralCoord K 3 i + cochainSpectralCoord K 3 j) := by rw [hsum4]
          _ = cochainSpectralCoord K 3 u + cochainSpectralCoord K 3 v := by abel
      | succ m'' =>
        refine Fin.cases ?_ (fun t ↦ ?_) s
        · rw [cochainPermSubst_apply]
          change polySubstAlg K (disjointSubst K (m'' + 1) u v i j f₄)
              (cochainSpectralCoord K (m'' + 2)
                (Equiv.swap (0 : Fin (m'' + 3)) 1 0)) =
            disjointSubst K (m'' + 1) i j u v f₄ 0
          rw [Equiv.swap_apply_left, show (1 : Fin (m'' + 3)) = (1 : Fin (m'' + 2)).castSucc from
            rfl, cochainSpectralCoord_castSucc, polySubstAlg_X, disjointSubst_one,
            disjointSubst_zero]
        · refine Fin.cases ?_ (fun k ↦ ?_) t
          · rw [cochainPermSubst_apply]
            change polySubstAlg K (disjointSubst K (m'' + 1) u v i j f₄)
                (cochainSpectralCoord K (m'' + 2)
                  (Equiv.swap (0 : Fin (m'' + 3)) 1 1)) =
              disjointSubst K (m'' + 1) i j u v f₄ 1
            rw [Equiv.swap_apply_right, show (0 : Fin (m'' + 3)) = (0 : Fin (m'' + 2)).castSucc
              from rfl, cochainSpectralCoord_castSucc, polySubstAlg_X, disjointSubst_zero,
              disjointSubst_one]
          · rw [cochainPermSubst_apply]
            have hswap : Equiv.swap (0 : Fin (m'' + 3)) (1 : Fin (m'' + 3)) k.succ.succ.castSucc =
                k.succ.succ.castSucc := by
              rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
            rw [hswap, cochainSpectralCoord_castSucc, polySubstAlg_X,
              disjointSubst_succ_succ, disjointSubst_succ_succ]
    have hflip_neg :
        extendMvPolyFlip K (-Φ₁.flip) P_ij = -extendMvPolyFlip K Φ₁.flip P_ij := by
      ext y
      simp only [extendMvPolyFlip, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        extendMvPoly_neg_left]
    have hpar :
        (i.val + j.val + q₁.val + q₂.val) % 2 =
          (u.val + v.val + q₁'.val + q₂'.val) % 2 := by
      have hskip_eq : ∀ {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (k : Fin n),
          (skipTwo a b hab k).val =
            k.val + (if a < skipTwo a b hab k then 1 else 0) +
              (if b < skipTwo a b hab k then 1 else 0) := by
        intro n a b hab k
        set x := skipTwo a b hab k
        have hne_a : x ≠ a := skipTwo_ne_left a b hab k
        have hne_b : x ≠ b := skipTwo_ne_right a b hab k
        have hx : x.val =
            if (if k.val < a.val then k.val else k.val + 1) < b.val then
              (if k.val < a.val then k.val else k.val + 1)
            else (if k.val < a.val then k.val else k.val + 1) + 1 := by
          dsimp only [x]; rw [skipTwo_apply, val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred]
        have hab' : a.val < b.val := hab
        rcases lt_or_gt_of_ne hne_a with hxa | hax <;> rcases lt_or_gt_of_ne hne_b with hxb | hbx
        · have hxa' : x.val < a.val := hxa
          have hxb' : x.val < b.val := hxb
          simp only [not_lt_of_gt hxa, not_lt_of_gt hxb, ite_false, add_zero]
          split_ifs at hx <;> omega
        · exact absurd (lt_trans hab hbx) (not_lt.mpr (le_of_lt hxa))
        · have hax' : a.val < x.val := hax
          have hxb' : x.val < b.val := hxb
          simp only [hax, not_lt_of_gt hxb, ite_true, ite_false, add_zero]
          split_ifs at hx <;> omega
        · have hax' : a.val < x.val := hax
          have hbx' : b.val < x.val := hbx
          simp only [hax, hbx, ite_true]
          split_ifs at hx <;> omega
      have h1 := hskip_eq hij q₁
      have h2 := hskip_eq hij q₂
      have h3 := hskip_eq huv q₁'
      have h4 := hskip_eq huv q₂'
      change u.val = q₁.val + (if i < u then 1 else 0) + (if j < u then 1 else 0) at h1
      change v.val = q₂.val + (if i < v then 1 else 0) + (if j < v then 1 else 0) at h2
      rw [hu'] at h3
      rw [hv'] at h4
      have hpair : ∀ (x y : Fin (m' + 4)), x ≠ y →
          (if x < y then (1 : ℕ) else 0) + (if y < x then 1 else 0) = 1 := fun x y hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, not_lt_of_gt hlt]
        · simp [hgt, not_lt_of_gt hgt]
      have p_ui := hpair u i hne_ui
      have p_uj := hpair u j hne_uj
      have p_vi := hpair v i hne_vi
      have p_vj := hpair v j hne_vj
      omega
    have hsgn : (-1 : ℤ) ^ (u.val + v.val + q₁'.val + q₂'.val) =
        (-1 : ℤ) ^ (i.val + j.val + q₁.val + q₂.val) := by
      rw [neg_one_pow_mod_two, neg_one_pow_mod_two (i.val + j.val + q₁.val + q₂.val), hpar]
    rw [hΦ_swap, hflip_neg, extendMvPoly_neg_left, extendMvPoly_fubini K Φ₁ P_ij P_uv,
      hsgn, smul_neg, add_neg_cancel]

omit [LieConformalModule K R M] in
/-- Cancellation of all bracket-bracket terms in `(d_{m+2} (d_{m+1} γ)) a`. -/
theorem coboundary_sq_part3 (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 3) → R) :
    ∑ p : OrdPair (m + 3), ∑ q : OrdPair (m + 2), termBB K R M m γ a p q = 0 := by
  have hinner : ∀ p : OrdPair (m + 3),
      (∑ q : OrdPair (m + 2), termBB K R M m γ a p q) =
        (∑ k : Fin (m + 1), termBB K R M m γ a p ⟨(0, k.succ), Fin.succ_pos k⟩) +
          ∑ q' : OrdPair (m + 1),
            termBB K R M m γ a p ⟨(q'.1.1.succ, q'.1.2.succ), Fin.succ_lt_succ_iff.mpr q'.2⟩ :=
    fun p ↦ by
      rw [← Equiv.sum_comp (finSuccOrderedPairEquiv (m + 1)), Fintype.sum_sum_type]
      rfl
  simp_rw [hinner, Finset.sum_add_distrib]
  rw [coboundary_sq_part3_nested, coboundary_sq_part3_disjoint, add_zero]

/-- Lemma 2.4 (degree $m + 1$): $d_{m+2} \circ d_{m+1} = 0$ (`main.tex:229-231`). -/
theorem lieCoboundary_comp_lieCoboundary (m : ℕ) :
    (lieCoboundaryLinearMap K R M (m + 1)).comp (lieCoboundaryLinearMap K R M m) = 0 := by
  have hcoe : ∀ (n : ℕ) (η : LieConformalCochain K R M n),
      lieCoboundaryLinearMap K R M n η = lieCoboundary K R M n η := fun n η ↦
    LieConformalCochain.ext fun b ↦ lieCoboundaryLinearMap_apply K R M n η b
  apply LinearMap.ext; intro γ
  apply LieConformalCochain.ext; intro a
  rw [LinearMap.comp_apply, hcoe, hcoe, lieCoboundary_apply, LinearMap.zero_apply,
    LieConformalCochain.zero_apply, lieCoboundaryFun_def]
  have hface :
      (∑ r : Fin (m + 3), lieFaceTerm K R M (m + 1) (lieCoboundary K R M m γ) a r) =
        (∑ r : Fin (m + 3), ∑ u : Fin (m + 2), termFF K R M m γ a r u) +
          ∑ r : Fin (m + 3), ∑ q : OrdPair (m + 2), termFB K R M m γ a r q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lieFaceTerm_def, lieCoboundary_apply, lieCoboundaryFun_def]
    simp only [map_add, smul_add, map_sum, Finset.smul_sum, termFF_def, termFB_def]
  have hbr :
      (∑ p : OrdPair (m + 3),
          lieBracketTerm K R M (m + 1) (lieCoboundary K R M m γ) a p.1.1 p.1.2 p.2) =
        (∑ p : OrdPair (m + 3), ∑ r : Fin (m + 2), termBF K R M m γ a p r) +
          ∑ p : OrdPair (m + 3), ∑ q : OrdPair (m + 2), termBB K R M m γ a p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [lieBracketTerm_def]
    have htail :
        lieBracketTailMap K R M (m + 1) (lieCoboundary K R M m γ) a p.1.1 p.1.2 p.2 =
          (∑ r : Fin (m + 2),
              tailOfSlotZero K R M m a p (fun b ↦ lieFaceTerm K R M m γ b r)
                (fun c x y ↦ lieFaceTerm_cons_linear K R M m γ _ r c x y)) +
            ∑ q : OrdPair (m + 2),
              tailOfSlotZero K R M m a p (fun b ↦ lieBracketTerm K R M m γ b q.1.1 q.1.2 q.2)
                (fun c x y ↦ lieBracketTerm_cons_linear K R M m γ _ q c x y) := by
      ext x
      simp only [lieBracketTailMap_apply, lieCoboundary_apply, lieCoboundaryFun_def,
        LinearMap.add_apply, LinearMap.sum_apply, tailOfSlotZero_apply, map_add, map_sum]
    rw [htail, extendMvPoly_add_left, extendMvPoly_sum_left, extendMvPoly_sum_left, smul_add,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
  have hbf_split :
      (∑ p : OrdPair (m + 3), ∑ r : Fin (m + 2), termBF K R M m γ a p r) =
        (∑ p : OrdPair (m + 3), termBF K R M m γ a p 0) +
          ∑ p : OrdPair (m + 3), ∑ k : Fin (m + 1), termBF K R M m γ a p k.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Fin.sum_univ_succ _
  have hp1 := coboundary_sq_part1 K R M m γ a
  have hp2 := coboundary_sq_part2 K R M m γ a
  have hp3 := coboundary_sq_part3 K R M m γ a
  rw [hface, hbr, hbf_split, hp3, add_zero, add_add_add_comm, hp1, hp2, zero_add]

end ComplexLemmaPart2

end Papers.arxiv_2210_00466
