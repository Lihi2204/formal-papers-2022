module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Construction
public import Papers.arxiv_2203_15657.LinearityAndKernel

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Sylvester $\mathbb{Z}_p$-Linear Generalized Hadamard Codes

This module formalizes the Sylvester linear generalized Hadamard codes of type
$(p^t, 0; 0, t + 1)$ over $\mathbb{Z}_p$ for any prime $p$ and $t \ge 1$
(`arXiv:2203.15657v1`, Section 6 and Table 1), proving:

* `hasCodeType_sylvesterAdditiveCode`: additive type $(p^t, 0; 0, t + 1)$,
* `isZpZp2AdditiveGHCodeOfType_sylvesterAdditiveCode`: $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive
  generalized Hadamard code of type $(p^t, 0; 0, t + 1)$,
* `isLinearCode_sylvesterLinearCode`: $\mathbb{F}_p$-linearity,
* `codeRank_sylvesterLinearCode` and `codeKernelDim_sylvesterLinearCode`: exact rank
  $r = t + 1$ and kernel dimension $k = t + 1$.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

section SylvesterCodes

private def finZModEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun k := (k.val : ZMod p)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private def snocProdEquiv (t : ℕ) (p : ℕ) :
    (Fin t → ZMod p) × ZMod p ≃ (Fin (t + 1) → ZMod p) where
  toFun q := Fin.snoc q.1 q.2
  invFun f := (Fin.init f, f (Fin.last t))
  left_inv q := Prod.ext (by ext i; simp) (by simp)
  right_inv f := Fin.snoc_init_self f

/-- Canonical bijection `Fin (p ^ t) ≃ (Fin t → ZMod p)` sending `0` to `0`. -/
def sylvesterColEquiv (p : ℕ) [Fact p.Prime] : ∀ t : ℕ, Fin (p ^ t) ≃ (Fin t → ZMod p)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, pow_pos (Fact.out : p.Prime).pos 0⟩
      left_inv := fun i ↦ Fin.ext (by
        have h : i.val < 1 := by simpa using i.isLt
        exact (Nat.lt_one_iff.mp h).symm)
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | t + 1 =>
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ((finCongr (pow_succ p t)).trans finProdFinEquiv.symm).trans
      ((Equiv.prodCongr (sylvesterColEquiv p t) (finZModEquiv p)).trans (snocProdEquiv t p))

theorem sylvesterColEquiv_zero (p : ℕ) [Fact p.Prime] (t : ℕ) :
    sylvesterColEquiv p t ⟨0, pow_pos (Fact.out : p.Prime).pos t⟩ = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  induction t with
  | zero => ext i; exact Fin.elim0 i
  | succ t ih =>
    dsimp only [sylvesterColEquiv, Equiv.trans_apply]
    have h1 : finProdFinEquiv.symm (finCongr (pow_succ p t) ⟨0, pow_pos hp.pos (t + 1)⟩) =
        (⟨0, pow_pos hp.pos t⟩, ⟨0, hp.pos⟩) := by
      ext <;> simp [finProdFinEquiv_symm_apply]
    rw [h1]
    simp only [Equiv.prodCongr_apply, Prod.map, ih]
    have hfz : finZModEquiv p ⟨0, hp.pos⟩ = 0 := by simp [finZModEquiv]
    rw [hfz]
    ext i
    induction i using Fin.lastCases with
    | last => simp [snocProdEquiv]
    | cast j => simp [snocProdEquiv]

private def sylvesterLenEquiv (p t : ℕ) : Fin (p ^ t + p * 0) ≃ Fin (p ^ t) :=
  finCongr (by simp)

/-- Linear generator map `(lam, u) ↦ fun col ↦ lam + ∑ k, u k * (col k)` for the Sylvester
$\mathbb{Z}_p$-linear code of length `p ^ t`. -/
def sylvesterLinearMap (p t : ℕ) [Fact p.Prime] :
    (ZMod p × (Fin t → ZMod p)) →ₗ[ZMod p] (Fin (p ^ t) → ZMod p) where
  toFun x col := x.1 + ∑ k : Fin t, x.2 k * sylvesterColEquiv p t col k
  map_add' x y := by
    ext col; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext col
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

theorem sylvesterLinearMap_injective (p t : ℕ) [Fact p.Prime] :
    Function.Injective (sylvesterLinearMap p t) := by
  have hp : p.Prime := Fact.out
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hlam : x.1 = 0 := by
    have h0 := congrFun hx ⟨0, pow_pos hp.pos t⟩
    dsimp only [sylvesterLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [sylvesterColEquiv_zero] at h0
    simpa using h0
  have hu : x.2 = 0 := by
    ext i
    let col := (sylvesterColEquiv p t).symm (Pi.single i 1)
    have hcol := congrFun hx col
    simp only [sylvesterLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hlam, zero_add,
      Equiv.apply_symm_apply, Pi.zero_apply, col] at hcol
    rw [Finset.sum_eq_single i] at hcol
    · simpa using hcol
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact Prod.ext hlam hu

/-- The Sylvester $\mathbb{Z}_p$-linear code as a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code
of type $(p^t, 0; 0, t + 1)$. -/
def sylvesterAdditiveCode (p t : ℕ) [Fact p.Prime] : ZpZp2AdditiveCode p (p ^ t) 0 :=
  ((AddMonoidHom.inl (Fin (p ^ t) → ZMod p) (Fin 0 → ZMod (p ^ 2))).comp
    (sylvesterLinearMap p t).toAddMonoidHom).range

/-- Canonical $\mathbb{F}_p$-linear identification between `Fin (p ^ t) → ZMod p` and the
mixed-Gray output space `Fin (p ^ t + p * 0) → ZMod p`. -/
def sylvesterGrayEquiv (p t : ℕ) :
    (Fin (p ^ t) → ZMod p) ≃ₗ[ZMod p] (Fin (p ^ t + p * 0) → ZMod p) where
  toFun v idx := v (sylvesterLenEquiv p t idx)
  invFun w col := w ((sylvesterLenEquiv p t).symm col)
  left_inv v := by ext col; simp
  right_inv w := by ext idx; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sylvesterGrayEquiv_eq_mixedGrayMap (p t : ℕ)
    (v : Fin (p ^ t) → ZMod p) :
    sylvesterGrayEquiv p t v = Coding.mixedGrayMap p (p ^ t) 0 (v, 0) := by
  ext idx
  obtain ⟨s, hs⟩ := (Coding.mixedGrayIndexEquiv p (p ^ t) 0).surjective idx
  subst hs
  rcases s with col | ⟨c, _⟩
  · rw [Coding.mixedGrayMap_inl]
    dsimp only [sylvesterGrayEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    ext
    simp only [sylvesterLenEquiv, finCongr_apply, Fin.val_cast, Coding.mixedGrayIndexEquiv_inl]
  · exact Fin.elim0 c

/-- The Gray image of `sylvesterAdditiveCode p t` (the Sylvester linear code over $\mathbb{Z}_p$
of length $p^t$). -/
def sylvesterLinearCode (p t : ℕ) [Fact p.Prime] : Set (Fin (p ^ t + p * 0) → ZMod p) :=
  Coding.mixedGrayMap p (p ^ t) 0 '' (sylvesterAdditiveCode p t : Set (MixedWord p (p ^ t) 0))

theorem sylvesterLinearCode_eq_range (p t : ℕ) [Fact p.Prime] :
    sylvesterLinearCode p t =
      Set.range ((sylvesterGrayEquiv p t).toLinearMap.comp (sylvesterLinearMap p t)) := by
  ext w
  simp only [sylvesterLinearCode, sylvesterAdditiveCode, Set.mem_image, SetLike.mem_coe,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply,
    Set.mem_range, LinearMap.coe_comp, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, sylvesterGrayEquiv_eq_mixedGrayMap p t _⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(sylvesterLinearMap p t x, 0), ⟨x, rfl⟩, (sylvesterGrayEquiv_eq_mixedGrayMap p t _).symm⟩

private def prodUnitFinEquiv (t : ℕ) (p : ℕ) :
    (ZMod p × (Fin t → ZMod p)) ≃+ ((Fin 0 → ZMod (p ^ 2)) × (Fin (t + 1) → ZMod p)) where
  toFun x := (0, Fin.cons x.1 x.2)
  invFun y := (y.2 0, Fin.tail y.2)
  left_inv x := Prod.ext rfl (by ext i; simp)
  right_inv y := Prod.ext (funext fun i ↦ Fin.elim0 i) (Fin.cons_self_tail y.2)
  map_add' x y := by
    ext i
    · exact Fin.elim0 i
    · induction i using Fin.cases with
      | zero => simp
      | succ j => simp

/-- `sylvesterAdditiveCode p t` has additive type `(p ^ t, 0; 0, t + 1)`. -/
theorem hasCodeType_sylvesterAdditiveCode (p t : ℕ) [Fact p.Prime] :
    HasCodeType p (p ^ t) 0 0 (t + 1) (sylvesterAdditiveCode p t) := by
  let hom : (ZMod p × (Fin t → ZMod p)) →+ MixedWord p (p ^ t) 0 :=
    (AddMonoidHom.inl (Fin (p ^ t) → ZMod p) (Fin 0 → ZMod (p ^ 2))).comp
      (sylvesterLinearMap p t).toAddMonoidHom
  have hinj : Function.Injective hom := by
    intro x y hxy
    exact sylvesterLinearMap_injective p t (congrArg Prod.fst hxy)
  rw [hasCodeType_def]
  let e : (ZMod p × (Fin t → ZMod p)) ≃+ hom.range :=
    AddEquiv.ofBijective hom.rangeRestrict
      ⟨fun x y h ↦ hinj (congrArg Subtype.val h), hom.rangeRestrict_surjective⟩
  exact ⟨e.symm.trans (prodUnitFinEquiv t p)⟩

private lemma card_filter_linear_eq {p t : ℕ} [Fact p.Prime]
    (d : Fin t → ZMod p) (hd : d ≠ 0) (a : ZMod p) :
    #{s : Fin (p ^ t + p * 0) |
        (∑ k : Fin t, d k * sylvesterColEquiv p t (sylvesterLenEquiv p t s) k) = a} =
      p ^ (t - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin t, d k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact Fin.elim0 k₀
    · exact ht
  let L : (Fin t → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ ∑ k : Fin t, d k * x k
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring }
  let Y := {y : Fin t → ZMod p // y k₀ = 0}
  let splitEquiv : (Fin t → ZMod p) ≃ ZMod p × Y :=
    { toFun := fun x ↦ (L x, ⟨Function.update x k₀ 0, by simp⟩)
      invFun := fun ⟨b, y⟩ ↦ Function.update y.1 k₀ ((b - L y.1) * (d k₀)⁻¹)
      left_inv := fun x ↦ by
        let y : Fin t → ZMod p := Function.update x k₀ 0
        have hxy : x - y = x k₀ • Pi.single k₀ 1 := by
          ext k
          by_cases hk : k = k₀
          · subst hk; simp [y]
          · simp [y, hk]
        have hdiff : L x - L y = x k₀ * d k₀ := by
          rw [← map_sub, hxy, map_smul, smul_eq_mul]
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single k₀]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        have hcoeff : (L x - L y) * (d k₀)⁻¹ = x k₀ := by
          rw [hdiff, mul_assoc, mul_inv_cancel₀ hk₀, mul_one]
        ext k
        by_cases hk : k = k₀
        · rw [hk]; simp only [Function.update_self]; exact hcoeff
        · simp [hk]
      right_inv := fun ⟨b, ⟨y, hy⟩⟩ ↦ by
        let c : ZMod p := (b - L y) * (d k₀)⁻¹
        have hadd : Function.update y k₀ c = y + c • Pi.single k₀ 1 := by
          ext k
          by_cases hk : k = k₀
          · rw [hk]; simp [hy]
          · simp [hk]
        have hLc : L (Function.update y k₀ c) = b := by
          rw [hadd, map_add, map_smul, smul_eq_mul]
          have hL1 : L (Pi.single k₀ 1) = d k₀ := by
            simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single k₀]
            · simp
            · intro k _ hk; simp [Pi.single_eq_of_ne hk]
            · intro hk; exact absurd (Finset.mem_univ k₀) hk
          rw [hL1, show c * d k₀ = b - L y by simp [c, mul_assoc, inv_mul_cancel₀ hk₀]]
          ring
        refine Prod.ext hLc (Subtype.ext ?_)
        ext k
        by_cases hk : k = k₀
        · rw [hk]; simp [hy]
        · simp [hk] }
  let totalEquiv : Fin (p ^ t + p * 0) ≃ ZMod p × Y :=
    ((sylvesterLenEquiv p t).trans (sylvesterColEquiv p t)).trans splitEquiv
  have hfilter :
      #{s : Fin (p ^ t + p * 0) |
          (∑ k : Fin t, d k * sylvesterColEquiv p t (sylvesterLenEquiv p t s) k) = a} =
        #{q : ZMod p × Y | q.1 = a} := by
    refine Finset.card_bij (fun s _ ↦ totalEquiv s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simpa [totalEquiv, splitEquiv, L] using hs
    · intro s₁ _ s₂ _ h; exact totalEquiv.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨totalEquiv.symm q, ?_, totalEquiv.apply_symm_apply q⟩
      have hfst := congrArg Prod.fst (splitEquiv.apply_symm_apply q)
      simpa [totalEquiv, splitEquiv, L, hq] using hfst
  have hcard_a : #{q : ZMod p × Y | q.1 = a} = Fintype.card Y := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun q ↦ q.1.2
        invFun := fun y ↦ ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        left_inv := fun ⟨⟨b, y⟩, hby⟩ ↦ by
          have hb : b = a := (Finset.mem_filter.mp hby).2
          subst hb; rfl
        right_inv := fun y ↦ rfl }
  have hcard_prod : p * Fintype.card Y = p * p ^ (t - 1) := by
    have h1 : Fintype.card (Fin (p ^ t + p * 0)) = Fintype.card (ZMod p × Y) :=
      Fintype.card_congr totalEquiv
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card] at h1
    have hpow : p ^ t + p * 0 = p * p ^ (t - 1) := by
      have ht1 : t = (t - 1) + 1 := by omega
      calc p ^ t + p * 0 = p ^ t := by simp
        _ = p ^ ((t - 1) + 1) := by rw [← ht1]
        _ = p * p ^ (t - 1) := by rw [pow_succ']
    omega
  rw [hfilter, hcard_a]
  exact Nat.eq_of_mul_eq_mul_left hp.pos hcard_prod

/-- For every prime $p$ and $t \ge 1$, `sylvesterAdditiveCode p t` is a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code of type $(p^t, 0; 0, t + 1)$. -/
theorem isZpZp2AdditiveGHCodeOfType_sylvesterAdditiveCode (p t : ℕ) [Fact p.Prime]
    (ht : 1 ≤ t) :
    IsZpZp2AdditiveGHCodeOfType p (p ^ t) 0 0 (t + 1) (sylvesterAdditiveCode p t) := by
  rw [isZpZp2AdditiveGHCodeOfType_def]
  refine ⟨hasCodeType_sylvesterAdditiveCode p t, ?_⟩
  rw [isZpZp2AdditiveGHCode_def]
  change Coding.IsGenHadamardCode p (sylvesterLinearCode p t)
  have hp : p.Prime := Fact.out
  let lam := p ^ (t - 1)
  have hlen : p ^ t + p * 0 = p * lam := by
    have ht1 : t = (t - 1) + 1 := by omega
    calc p ^ t + p * 0 = p ^ t := by simp
      _ = p ^ ((t - 1) + 1) := by rw [← ht1]
      _ = p * lam := by rw [pow_succ']
  let eIdx : Fin (p * lam) ≃ Fin (p ^ t + p * 0) := finCongr hlen.symm
  let H : Matrix (Fin (p * lam)) (Fin (p * lam)) (ZMod p) :=
    Matrix.of fun i j ↦
      ∑ k : Fin t,
        sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx i)) k *
          sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx j)) k
  have hH : H.IsNormalizedGenHadamard p lam := by
    rw [Matrix.isNormalizedGenHadamard_def, Matrix.isGenHadamard_def]
    refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
    · intro i j hij a
      let ui := sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx i))
      let uj := sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx j))
      have hd : ui - uj ≠ 0 := by
        intro h0
        apply hij
        have heq : ui = uj := sub_eq_zero.mp h0
        exact eIdx.injective
          ((sylvesterLenEquiv p t).injective ((sylvesterColEquiv p t).injective heq))
      have hcard := card_filter_linear_eq (ui - uj) hd a
      have hfilt :
          #{s : Fin (p * lam) | H i s - H j s = a} =
            #{s : Fin (p ^ t + p * 0) |
                (∑ k : Fin t, (ui - uj) k * sylvesterColEquiv p t (sylvesterLenEquiv p t s) k) =
                  a} := by
        refine Finset.card_bij (fun s _ ↦ eIdx s) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          dsimp only [H, Matrix.of_apply] at hs
          rw [← Finset.sum_sub_distrib] at hs
          simpa [ui, uj, Pi.sub_apply, sub_mul] using hs
        · intro s₁ _ s₂ _ h; exact eIdx.injective h
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨eIdx.symm s, ?_, eIdx.apply_symm_apply s⟩
          dsimp only [H, Matrix.of_apply]
          rw [eIdx.apply_symm_apply, ← Finset.sum_sub_distrib]
          simpa [ui, uj, Pi.sub_apply, sub_mul] using hs
      rw [hfilt, hcard]
    · intro i j hi
      have hi0 : sylvesterLenEquiv p t (eIdx i) = ⟨0, pow_pos hp.pos t⟩ := Fin.ext hi
      have h0 : sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx i)) = 0 := by
        rw [hi0, sylvesterColEquiv_zero]
      simp [H, h0]
    · intro i j hj
      have hj0 : sylvesterLenEquiv p t (eIdx j) = ⟨0, pow_pos hp.pos t⟩ := Fin.ext hj
      have h0 : sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx j)) = 0 := by
        rw [hj0, sylvesterColEquiv_zero]
      simp [H, h0]
  rw [Matrix.isNormalizedGenHadamard_def] at hH
  obtain ⟨hH_gh, hH_row, hH_col⟩ := hH
  rw [Coding.isGenHadamardCode_def]
  refine ⟨lam, H.submatrix eIdx.symm eIdx.symm, hlen, hH_gh.submatrix_equiv eIdx.symm eIdx.symm,
    ?_, ?_, ?_⟩
  · intro i j hi
    exact hH_row (eIdx.symm i) (eIdx.symm j) (by simp [eIdx, hi])
  · intro i j hj
    exact hH_col (eIdx.symm i) (eIdx.symm j) (by simp [eIdx, hj])
  · rw [sylvesterLinearCode_eq_range]
    ext w
    simp only [Set.mem_range, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Coding.genHadamardCode_def, Set.mem_ofPred_eq, Matrix.submatrix_apply]
    constructor
    · rintro ⟨⟨lam0, u⟩, rfl⟩
      refine ⟨(sylvesterLenEquiv p t).symm ((sylvesterColEquiv p t).symm u), lam0, ?_⟩
      ext s
      simp only [sylvesterGrayEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply, sylvesterLinearMap, H, Matrix.of_apply, eIdx.apply_symm_apply]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_comm lam0]
    · rintro ⟨i, lam0, rfl⟩
      refine ⟨(lam0, sylvesterColEquiv p t (sylvesterLenEquiv p t (eIdx (eIdx.symm i)))), ?_⟩
      ext s
      simp only [sylvesterGrayEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply, sylvesterLinearMap, H, Matrix.of_apply, eIdx.apply_symm_apply]
      rw [add_comm lam0]

/-- `sylvesterLinearCode p t` is $\mathbb{F}_p$-linear. -/
theorem isLinearCode_sylvesterLinearCode (p t : ℕ) [Fact p.Prime] :
    Coding.IsLinearCode (ZMod p) (sylvesterLinearCode p t) := by
  rw [sylvesterLinearCode_eq_range, Coding.isLinearCode_def]
  exact ⟨LinearMap.range ((sylvesterGrayEquiv p t).toLinearMap.comp (sylvesterLinearMap p t)), rfl⟩

/-- Exact linear-span rank $r = t + 1$ of `sylvesterLinearCode p t`. -/
theorem codeRank_sylvesterLinearCode (p t : ℕ) [Fact p.Prime] :
    Coding.codeRank (ZMod p) (sylvesterLinearCode p t) = t + 1 := by
  rw [sylvesterLinearCode_eq_range, Coding.codeRank_def, ← LinearMap.coe_range,
    Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
  have hinj : Function.Injective
      ((sylvesterGrayEquiv p t).toLinearMap.comp (sylvesterLinearMap p t)) :=
    (sylvesterGrayEquiv p t).injective.comp (sylvesterLinearMap_injective p t)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- Exact kernel dimension $k = t + 1$ of `sylvesterLinearCode p t`. -/
theorem codeKernelDim_sylvesterLinearCode (p t : ℕ) [Fact p.Prime] :
    Coding.codeKernelDim p (sylvesterLinearCode p t) = t + 1 := by
  rw [← Coding.codeRank_eq_codeKernelDim_of_isLinearCode (isLinearCode_sylvesterLinearCode p t),
    codeRank_sylvesterLinearCode]

end SylvesterCodes

end Papers.arxiv_2203_15657
