module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.DiagonalEmbeddings
public import Mathlib.Algebra.DirectSum.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Obstruction to Effective Line Actions of $\mathbb{R}_{>0} \ltimes \bigoplus_{i \ge 1} \mathbb{R}$

This module defines the semidirect product `BigAffineGroup`
($\mathbb{R}_{>0} \ltimes \bigoplus_{i \in [1, \infty)} \mathbb{R}$) and proves that it
cannot act effectively on $\mathbb{R}$ by homeomorphisms when the $\mathbb{R}_{>0}$-factor acts
via a topologically diagonal embedding of translations, under standard Lean axioms.

## Main declarations

- `scaleRealAddHom`, `bigAffineAct`, `BigAffineGroup`, `bigAffineA`, `bigAffineB`,
  `expToBigAffine`: construction and generator relations of `BigAffineGroup`.
- `theorem_4_8_generators`, `theorem_4_8`: non-effectiveness of `BigAffineGroup` on $\mathbb{R}$
  when $\mathbb{R}_{>0}$ acts diagonally as translations.

## Source correspondence

- `main.tex` (Section 4):
  - `\label{th3}`: `BigAffineGroup`, `theorem_4_8_generators`, `theorem_4_8`.

-/

@[expose] public section

open Filter Function Set Topology
open scoped DirectSum

namespace Papers.arxiv_2202_04911

/-! ### The Large Semidirect Product and Non-Effectiveness -/

section BigAffine

/-- Scaling endomorphism `x ↦ c * x` on `ℝ` as an `AddMonoidHom`. -/
def scaleRealAddHom (c : ℝ) : ℝ →+ ℝ where
  toFun := fun x ↦ c * x; map_zero' := mul_zero c; map_add' := fun x y ↦ mul_add c x y

/-- The scaling action of `{t : ℝ // 0 < t}` on `Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)`
where `t` scales coordinate `i` by `t.1 ^ (i.1 / (i.1 + 1))`. -/
noncomputable def bigAffineAct :
    {t : ℝ // 0 < t} →* MulAut (Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)) where
  toFun t :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((DirectSum.map fun i : Set.Ici (1 : ℝ) ↦
        scaleRealAddHom (t.1 ^ (i.1 / (i.1 + 1)))) (Multiplicative.toAdd x))
      invFun := fun x ↦ Multiplicative.ofAdd ((DirectSum.map fun i : Set.Ici (1 : ℝ) ↦
        scaleRealAddHom (t.1⁻¹ ^ (i.1 / (i.1 + 1)))) (Multiplicative.toAdd x))
      left_inv := fun x ↦ Multiplicative.toAdd.injective (DirectSum.ext fun i ↦ by
        rw [toAdd_ofAdd, DirectSum.map_apply, toAdd_ofAdd, DirectSum.map_apply]
        dsimp only [scaleRealAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← mul_assoc, ← Real.mul_rpow (inv_pos.mpr t.2).le t.2.le, inv_mul_cancel₀ t.2.ne',
          Real.one_rpow, one_mul])
      right_inv := fun x ↦ Multiplicative.toAdd.injective (DirectSum.ext fun i ↦ by
        rw [toAdd_ofAdd, DirectSum.map_apply, toAdd_ofAdd, DirectSum.map_apply]
        dsimp only [scaleRealAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← mul_assoc, ← Real.mul_rpow t.2.le (inv_pos.mpr t.2).le, mul_inv_cancel₀ t.2.ne',
          Real.one_rpow, one_mul])
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
        simp only [toAdd_ofAdd, toAdd_mul, map_add]) }
  map_one' := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (DirectSum.ext fun i ↦ by
    rw [MulAut.one_apply]
    change (DirectSum.map fun j : Set.Ici (1 : ℝ) ↦
      scaleRealAddHom ((1 : ℝ) ^ (j.1 / (j.1 + 1)))) (Multiplicative.toAdd x) i =
      Multiplicative.toAdd x i
    rw [DirectSum.map_apply]; dsimp only [scaleRealAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp)
  map_mul' t₁ t₂ := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (DirectSum.ext fun i ↦ by
    rw [MulAut.mul_apply]
    change (DirectSum.map fun j : Set.Ici (1 : ℝ) ↦
      scaleRealAddHom ((t₁.1 * t₂.1) ^ (j.1 / (j.1 + 1)))) (Multiplicative.toAdd x) i =
      (DirectSum.map fun j : Set.Ici (1 : ℝ) ↦ scaleRealAddHom (t₁.1 ^ (j.1 / (j.1 + 1))))
        ((DirectSum.map fun j : Set.Ici (1 : ℝ) ↦
          scaleRealAddHom (t₂.1 ^ (j.1 / (j.1 + 1)))) (Multiplicative.toAdd x)) i
    rw [DirectSum.map_apply, DirectSum.map_apply, DirectSum.map_apply]
    dsimp only [scaleRealAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Real.mul_rpow t₁.2.le t₂.2.le, mul_assoc])

/-- Definitional unfolding of `bigAffineAct`. -/
theorem bigAffineAct_def (t : {t : ℝ // 0 < t}) (x : Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)) :
    bigAffineAct t x = Multiplicative.ofAdd
      ((DirectSum.map fun i : Set.Ici (1 : ℝ) ↦
        scaleRealAddHom (t.1 ^ (i.1 / (i.1 + 1)))) (Multiplicative.toAdd x)) := rfl

/-- Coordinatewise evaluation of `bigAffineAct`. -/
@[simp, grind =]
theorem bigAffineAct_apply (t : {t : ℝ // 0 < t})
    (x : Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)) (i : Set.Ici (1 : ℝ)) :
    Multiplicative.toAdd (bigAffineAct t x) i =
      t.1 ^ (i.1 / (i.1 + 1)) * Multiplicative.toAdd x i := by
  rw [bigAffineAct_def, toAdd_ofAdd, DirectSum.map_apply]; rfl

/-- The semidirect product `ℝ_{>0} ⋊ (⨁_{i ≥ 1} ℝ)` acting with exponents `i / (i + 1)`. -/
abbrev BigAffineGroup : Type :=
  Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ) ⋊[bigAffineAct] {t : ℝ // 0 < t}

/-- The dilation generator `A_t` inside `BigAffineGroup`. -/
noncomputable def bigAffineA (t : {t : ℝ // 0 < t}) : BigAffineGroup := SemidirectProduct.inr t

/-- Definitional unfolding of `bigAffineA`. -/
theorem bigAffineA_def (t : {t : ℝ // 0 < t}) : bigAffineA t = SemidirectProduct.inr t := rfl

/-- The translation generator `B_{i, s}` inside `BigAffineGroup`. -/
noncomputable def bigAffineB (i : Set.Ici (1 : ℝ)) (s : ℝ) : BigAffineGroup :=
  SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s))

/-- Definitional unfolding of `bigAffineB`. -/
theorem bigAffineB_def (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    bigAffineB i s = SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s)) :=
  rfl

/-- Embedding of `Multiplicative ℝ` into `BigAffineGroup` via `a ↦ bigAffineA (exp a)`. -/
noncomputable def expToBigAffine : Multiplicative ℝ →* BigAffineGroup where
  toFun a := bigAffineA ⟨Real.exp (Multiplicative.toAdd a), Real.exp_pos _⟩
  map_one' := by
    rw [bigAffineA_def, show (⟨Real.exp (Multiplicative.toAdd (1 : Multiplicative ℝ)),
      Real.exp_pos _⟩ : {t : ℝ // 0 < t}) = 1 from Subtype.ext (by simp), map_one]
  map_mul' a b := by
    rw [bigAffineA_def, bigAffineA_def, bigAffineA_def, ← map_mul]
    congr 1; exact Subtype.ext (by simp [Real.exp_add])

/-- Definitional unfolding of `expToBigAffine`. -/
theorem expToBigAffine_def (a : Multiplicative ℝ) :
    expToBigAffine a = bigAffineA ⟨Real.exp (Multiplicative.toAdd a), Real.exp_pos _⟩ := rfl

/-- Evaluation of `expToBigAffine` on `Multiplicative.ofAdd a`. -/
@[simp, grind =]
theorem expToBigAffine_apply (a : ℝ) :
    expToBigAffine (Multiplicative.ofAdd a) = bigAffineA ⟨Real.exp a, Real.exp_pos a⟩ := rfl

/-- Multiplication of `bigAffineA` generators. -/
theorem bigAffineA_mul (t₁ t₂ : {t : ℝ // 0 < t}) :
    bigAffineA t₁ * bigAffineA t₂ = bigAffineA ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ := by
  rw [bigAffineA_def, bigAffineA_def, bigAffineA_def, ← map_mul]; congr 1

/-- Addition of `bigAffineB` generators with the same index. -/
theorem bigAffineB_add (i : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ) :
    bigAffineB i s₁ * bigAffineB i s₂ = bigAffineB i (s₁ + s₂) := by
  rw [bigAffineB_def, bigAffineB_def, bigAffineB_def, ← map_mul, ← ofAdd_add, ← map_add]

/-- Commutativity of `bigAffineB` generators. -/
theorem bigAffineB_comm (i j : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ) :
    bigAffineB i s₁ * bigAffineB j s₂ = bigAffineB j s₂ * bigAffineB i s₁ := by
  rw [bigAffineB_def, bigAffineB_def]
  calc SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s₁)) *
        SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) j s₂))
    _ = SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s₁) *
          Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) j s₂)) := (map_mul _ _ _).symm
    _ = SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) j s₂) *
          Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s₁)) := by rw [mul_comm]
    _ = SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) j s₂)) *
          SemidirectProduct.inl (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s₁)) :=
        map_mul _ _ _

/-- Conjugation relation `A_t B_{i, s} A_t⁻¹ = B_{i, s * t^(i/(i+1))}` in `BigAffineGroup`. -/
theorem bigAffineA_conj_bigAffineB (t : {t : ℝ // 0 < t}) (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    bigAffineA t * bigAffineB i s * (bigAffineA t)⁻¹ =
      bigAffineB i (s * t.1 ^ (i.1 / (i.1 + 1))) := by
  rw [bigAffineA_def, bigAffineB_def, bigAffineB_def, ← map_inv SemidirectProduct.inr t,
    ← SemidirectProduct.inl_aut]
  congr 1; rw [bigAffineAct_def]; congr 1; simp only [toAdd_ofAdd, DirectSum.map_of]; congr 1
  change t.1 ^ (i.1 / (i.1 + 1)) * s = s * t.1 ^ (i.1 / (i.1 + 1)); ring

private lemma bigAffineB_ne_one (i : Set.Ici (1 : ℝ)) : bigAffineB i 1 ≠ 1 := fun h ↦ by
  have h1 := congr_arg (fun g : BigAffineGroup ↦ Multiplicative.toAdd g.left i) h
  change (DirectSum.of (fun _ ↦ ℝ) i (1 : ℝ)) i = 0 at h1
  rw [DirectSum.of_eq_same] at h1; norm_num at h1

/-- Homomorphism `Multiplicative ℝ →* (ℝ ≃ₜ ℝ)` induced by `a ↦ A ⟨Real.exp a, _⟩`. -/
noncomputable def expMonoidHomOfA (A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ))
    (hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩) :
    Multiplicative ℝ →* (ℝ ≃ₜ ℝ) where
  toFun a := A ⟨Real.exp (Multiplicative.toAdd a), Real.exp_pos _⟩
  map_one' := by
    have heq : (⟨Real.exp (Multiplicative.toAdd (1 : Multiplicative ℝ)),
        Real.exp_pos _⟩ : {t : ℝ // 0 < t}) = ⟨1, zero_lt_one⟩ := Subtype.ext (by simp)
    rw [heq, homeo_pos_one hAmul]
  map_mul' a b := by rw [hAmul]; congr 1; exact Subtype.ext (by simp [Real.exp_add])

private lemma expMonoidHom_of_A_log (A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ))
    (hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (t : {t : ℝ // 0 < t}) :
    expMonoidHomOfA A hAmul (Multiplicative.ofAdd (Real.log t.1)) = A t := by
  dsimp only [expMonoidHomOfA, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [show (⟨Real.exp (Real.log t.1), Real.exp_pos _⟩ : {t : ℝ // 0 < t}) = t from
    Subtype.ext (Real.exp_log t.2)]

private lemma continuous_A_of_diag (A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ))
    (hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (hdiag : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom (expMonoidHomOfA A hAmul))
    (x : ℝ) : Continuous (fun t : {t : ℝ // 0 < t} ↦ A t x) := by
  have hcont_exp : Continuous (fun a : ℝ ↦ A ⟨Real.exp a, Real.exp_pos a⟩ x) :=
    (continuous_uncurry_of_isTopologicallyDiagonalEmbedding_addRightHom hdiag).comp
      (continuous_id.prodMk continuous_const)
  have hcont_log : Continuous (fun t : {t : ℝ // 0 < t} ↦ Real.log t.1) :=
    Real.continuousOn_log.comp_continuous continuous_subtype_val fun t ↦ t.2.ne'
  refine (hcont_exp.comp hcont_log).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (⟨Real.exp (Real.log t.1), Real.exp_pos _⟩ : {t : ℝ // 0 < t}) = t from
    Subtype.ext (Real.exp_log t.2)]

private lemma fix_B_all_of_fix_A_and_pos {A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)}
    {Bi : ℝ → (ℝ ≃ₜ ℝ)} {p q_inv : ℝ}
    (hBmul : ∀ s₁ s₂, Bi s₁ * Bi s₂ = Bi (s₁ + s₂))
    (hconj : ∀ t s, A t * Bi s * (A t)⁻¹ = Bi (s * t.1 ^ p)) (hpq : q_inv * p = 1)
    {z s₀ : ℝ} (hs₀ : 0 < s₀) (hz_A : ∀ t : {t : ℝ // 0 < t}, A t z = z) (hz_B : Bi s₀ z = z) :
    ∀ s : ℝ, Bi s z = z := by
  have hpos : ∀ s' : ℝ, 0 < s' → Bi s' z = z := fun s' hs' ↦ by
    let t : {t : ℝ // 0 < t} := ⟨(s' / s₀) ^ q_inv, Real.rpow_pos_of_pos (div_pos hs' hs₀) _⟩
    have ht_pow : t.1 ^ p = s' / s₀ := by
      dsimp only [t]; rw [← Real.rpow_mul (div_pos hs' hs₀).le, hpq, Real.rpow_one]
    have hconj_z := DFunLike.congr_fun (hconj t s₀) z
    have ht_inv : (A t)⁻¹ z = z := (A t).injective (by
      change A t ((A t).symm z) = A t z; rw [(A t).apply_symm_apply, hz_A t])
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, ht_inv, hz_B, hz_A t, ht_pow,
      mul_div_cancel₀ _ hs₀.ne'] at hconj_z; exact hconj_z.symm
  intro s; rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rw [show s = -(-s) by ring, homeo_add_neg hBmul (-s)]
    exact (Bi (-s)).injective (by
      change Bi (-s) ((Bi (-s)).symm z) = Bi (-s) z
      rw [(Bi (-s)).apply_symm_apply, hpos (-s) (neg_pos.mpr hs_neg)])
  · rw [homeo_add_zero hBmul]; rfl
  · exact hpos s hs_pos

/-- Generator-relation form of the large-semidirect-product obstruction: no generator family
`A_t, B_{i, s}`
satisfying the relations of `BigAffineGroup` with `B_{i, 1} ≠ 1` for all `i ≥ 1` can have
`a ↦ A_{exp a}` acting as a topologically diagonal embedding of translations. -/
theorem theorem_4_8_generators
    (A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)) (B : Set.Ici (1 : ℝ) → ℝ → (ℝ ≃ₜ ℝ))
    (hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (hBmul : ∀ i s₁ s₂, B i s₁ * B i s₂ = B i (s₁ + s₂))
    (hBcomm : ∀ i j s₁ s₂, B i s₁ * B j s₂ = B j s₂ * B i s₁)
    (hconj : ∀ t i s, A t * B i s * (A t)⁻¹ = B i (s * t.1 ^ (i.1 / (i.1 + 1))))
    (hBne : ∀ i : Set.Ici (1 : ℝ), B i 1 ≠ 1)
    (hdiag : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom (expMonoidHomOfA A hAmul)) :
    False := by
  classical
  have hB_strict : ∀ i s, StrictMono (B i s) := fun i ↦ homeo_add_strictMono (hBmul i)
  have hA_strict : ∀ t, StrictMono (A t) := homeo_pos_strictMono hAmul
  have hA_cont := continuous_A_of_diag A hAmul hdiag
  obtain ⟨_, ι, J, fJ, hJ_open, hJ_disj, hfJ, hJ_out⟩ := hdiag
  let U : Set.Ici (1 : ℝ) → Set ℝ := fun i ↦
    {x : ℝ | (∃ t : {t : ℝ // 0 < t}, A t x ≠ x) ∨ (∃ s : ℝ, B i s x ≠ x)}
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    have heq : U i = (⋃ t : {t : ℝ // 0 < t}, {x : ℝ | A t x ≠ x}) ∪
        (⋃ s : ℝ, {x : ℝ | B i s x ≠ x}) := by ext x; simp [U]
    rw [heq]
    exact (isOpen_iUnion fun t ↦ (isClosed_eq (A t).continuous continuous_id).isOpen_compl).union
      (isOpen_iUnion fun s ↦ (isClosed_eq (B i s).continuous continuous_id).isOpen_compl)
  have hx_ex : ∀ i : Set.Ici (1 : ℝ), ∃ x : ℝ, B i 1 x ≠ x := fun i ↦ by
    by_contra hall; push Not at hall; exact hBne i (DFunLike.ext _ _ hall)
  let x_pt : Set.Ici (1 : ℝ) → ℝ := fun i ↦ Classical.choose (hx_ex i)
  have hx_pt : ∀ i, B i 1 (x_pt i) ≠ x_pt i := fun i ↦ Classical.choose_spec (hx_ex i)
  have hx_in_U : ∀ i, x_pt i ∈ U i := fun i ↦ Or.inr ⟨1, hx_pt i⟩
  let I : Set.Ici (1 : ℝ) → Set ℝ := fun i ↦ connectedComponentIn (U i) (x_pt i)
  have hI_open : ∀ i, IsOpen (I i) := fun i ↦ (hU_open i).connectedComponentIn
  have hI_conn : ∀ i, IsConnected (I i) := fun i ↦ isConnected_connectedComponentIn (hx_in_U i)
  have hx_in_I : ∀ i, x_pt i ∈ I i := fun i ↦ mem_connectedComponentIn (hx_in_U i)
  have hBi_free : ∀ i (s : ℝ), s ≠ 0 → ∀ x ∈ I i, B i s x ≠ x := fun i s hs x hx_mem hfix ↦ by
    have hpos_case : ∀ s₀ : ℝ, 0 < s₀ → ∀ x ∈ I i, B i s₀ x = x → False :=
        fun s₀ hs₀ x hxI hfix₀ ↦ by
      have hi_pos : 0 < i.1 := lt_of_lt_of_le zero_lt_one i.2
      have hi1_pos : 0 < i.1 + 1 := by linarith
      have hexp_inv : (i.1 + 1) / i.1 * (i.1 / (i.1 + 1)) = 1 := by
        field_simp [hi_pos.ne', hi1_pos.ne']
      let p : ℝ := i.1 / (i.1 + 1); have hxU := connectedComponentIn_subset (U i) (x_pt i) hxI
      by_cases hxJ : ∃ m : ι, x ∈ J m
      · obtain ⟨m, hxm⟩ := hxJ
        let q : {t : ℝ // 0 < t} :=
          ⟨(2 : ℝ) ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos (by norm_num) _⟩
        have hq_pow : q.1 ^ p = 2 := by
          dsimp only [q, p]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hexp_inv, Real.rpow_one]
        have hq_conj : A q * B i s₀ * (A q)⁻¹ = B i s₀ ^ 2 := by
          rw [hconj q i s₀, hq_pow, sq, hBmul, ← two_mul, mul_comm s₀ 2]
        have hq_fix_zpow : ∀ n : ℤ, B i s₀ ((A q ^ n) x) = (A q ^ n) x := fun n ↦ by
          induction n using Int.induction_on with
          | zero => simpa using hfix₀
          | succ k ih =>
            rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
            have hsq_fix : (B i s₀ ^ 2) (A q ((A q ^ (k : ℤ)) x)) = A q ((A q ^ (k : ℤ)) x) := by
              rw [← hq_conj, Homeomorph.mul_apply, Homeomorph.mul_apply]
              change A q (B i s₀ ((A q).symm (A q ((A q ^ (k : ℤ)) x)))) = _
              rw [(A q).symm_apply_apply, ih]
            exact (fix_sq_iff_of_strictMono (hB_strict i s₀) _).mp hsq_fix
          | pred k ih =>
            rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one,
              Homeomorph.mul_apply]
            have hcomm_inv : B i s₀ * (A q)⁻¹ = (A q)⁻¹ * B i s₀ ^ 2 := by
              calc B i s₀ * (A q)⁻¹ = (A q)⁻¹ * (A q * B i s₀ * (A q)⁻¹) := by group
                _ = (A q)⁻¹ * B i s₀ ^ 2 := by rw [hq_conj]
            have hpt := DFunLike.congr_fun hcomm_inv ((A q ^ (-(k : ℤ))) x)
            rw [Homeomorph.mul_apply, Homeomorph.mul_apply] at hpt
            rw [hpt, sq, Homeomorph.mul_apply, ih, ih]
        have hlog_q_pos : 0 < Real.log q.1 := by
          dsimp only [q]; rw [Real.log_rpow (by norm_num)]
          exact mul_pos (div_pos hi1_pos hi_pos) (Real.log_pos (by norm_num))
        have hJm_sub_U : J m ⊆ U i := fun w hw ↦ Or.inl ⟨q, fun hqw ↦ by
          have h1 := hfJ (Multiplicative.ofAdd (Real.log q.1)) m w hw
          rw [expMonoidHom_of_A_log A hAmul q, hqw] at h1
          have hsub : fJ m ((fJ m).symm ⟨w, hw⟩) = fJ m (Homeomorph.addRightHom
              (Multiplicative.ofAdd (Real.log q.1)) ((fJ m).symm ⟨w, hw⟩)) := by
            apply Subtype.ext; rw [(fJ m).apply_symm_apply]; exact h1
          have hadd := (fJ m).injective hsub
          rw [Homeomorph.addRightHom_apply, toAdd_ofAdd] at hadd; linarith⟩
        have hJm_conn : IsConnected (J m) := by
          have hr : range (fun t : ℝ ↦ (fJ m t : ℝ)) = J m := by
            ext y; exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (fJ m t).2,
              fun hy ↦ ⟨(fJ m).symm ⟨y, hy⟩, congrArg Subtype.val ((fJ m).apply_symm_apply _)⟩⟩
          rw [← hr]; exact isConnected_range (continuous_subtype_val.comp (fJ m).continuous)
        have hJm_sub_Ii : J m ⊆ I i :=
          (hJm_conn.isPreconnected.subset_connectedComponentIn hxm hJm_sub_U).trans
            (Eq.subset (connectedComponentIn_eq hxI).symm)
        have hfr_notU : ∀ z ∈ frontier (J m), z ∉ U i := fun z hz hzu ↦ by
          have hz_not_J : ∀ m' : ι, z ∉ J m' := fun m' hzm' ↦ by
            by_cases hmm : m' = m
            · rw [hmm] at hzm'; exact hz.2 (by rwa [(hJ_open m).interior_eq])
            · exact ((hJ_open m').isClosed_compl.closure_subset_iff.mpr
                (Set.subset_compl_iff_disjoint_right.mpr (hJ_disj (Ne.symm hmm)))) hz.1 hzm'
          have hz_fix_A : ∀ t : {t : ℝ // 0 < t}, A t z = z := fun t ↦ by
            have h1 := hJ_out (Multiplicative.ofAdd (Real.log t.1)) z hz_not_J
            rwa [expMonoidHom_of_A_log A hAmul t] at h1
          have hz_fix_Bs0 : B i s₀ z = z := by
            let t₀ : ℝ := (fJ m).symm ⟨x, hxm⟩
            have hAq_pow : ∀ k : ℤ, (A q ^ k) x =
                (fJ m (t₀ + (k : ℝ) * Real.log q.1) : ℝ) := fun k ↦ by
              have hexp_k : expMonoidHomOfA A hAmul
                  (Multiplicative.ofAdd ((k : ℝ) * Real.log q.1)) = A q ^ k := by
                rw [← expMonoidHom_of_A_log A hAmul q, ← map_zpow]
                congr 1; exact Multiplicative.toAdd.injective (by simp [zsmul_eq_mul])
              have hk_val := hfJ (Multiplicative.ofAdd ((k : ℝ) * Real.log q.1)) m x hxm
              rw [hexp_k] at hk_val
              simpa [t₀, Homeomorph.addRightHom_apply, toAdd_ofAdd] using hk_val
            rcases tendsto_frontier_of_homeomorph_open_connected (hJ_open m) hJm_conn (fJ m) hz with
              htop | hbot
            · have hseq : Tendsto (fun n : ℕ ↦ (A q ^ (n : ℤ)) x) atTop (𝓝 z) :=
                (htop.comp (tendsto_const_nhds.add_atTop
                  (Tendsto.atTop_mul_const hlog_q_pos tendsto_natCast_atTop_atTop))).congr
                  fun n ↦ (hAq_pow (n : ℤ)).symm
              exact tendsto_nhds_unique (((B i s₀).continuous.tendsto z).comp hseq)
                (hseq.congr fun n ↦ (hq_fix_zpow (n : ℤ)).symm)
            · have hneg := tendsto_neg_atTop_atBot.comp
                (Tendsto.atTop_mul_const hlog_q_pos tendsto_natCast_atTop_atTop)
              have hseq : Tendsto (fun n : ℕ ↦ (A q ^ (-(n : ℤ))) x) atTop (𝓝 z) :=
                (hbot.comp ((tendsto_const_nhds (x := t₀).add_atBot hneg).congr
                  fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring)).congr
                  fun n ↦ (hAq_pow (-(n : ℤ))).symm
              exact tendsto_nhds_unique (((B i s₀).continuous.tendsto z).comp hseq)
                (hseq.congr fun n ↦ (hq_fix_zpow (-(n : ℤ))).symm)
          have hz_fix_B := fix_B_all_of_fix_A_and_pos (hBmul i) (fun t s ↦ hconj t i s)
            hexp_inv hs₀ hz_fix_A hz_fix_Bs0
          rcases hzu with ⟨t, ht⟩ | ⟨s', hs'⟩
          · exact ht (hz_fix_A t)
          · exact hs' (hz_fix_B s')
        have hJm_eq_Ii : J m = I i := Subset.antisymm hJm_sub_Ii
          (subset_of_frontier_disjoint (hJ_open m) (hI_conn i) ⟨x, hxm, hxI⟩
            (by ext z; exact ⟨fun ⟨hzf, hzI⟩ ↦
              hfr_notU z hzf (connectedComponentIn_subset (U i) (x_pt i) hzI), fun h ↦ h.elim⟩))
        have hB_img_Ii : ∀ s' : ℝ, B i s' '' I i = I i := fun s' ↦
          strictMono_image_eq_of_fix_compl (hU_open i) (hx_in_U i) (hB_strict i s')
            fun z hz ↦ by_contra fun hne ↦ hz (Or.inr ⟨s', hne⟩)
        have hA_img_Ii : ∀ t : {t : ℝ // 0 < t}, A t '' I i = I i := fun t ↦
          strictMono_image_eq_of_fix_compl (hU_open i) (hx_in_U i) (hA_strict t)
            fun z hz ↦ by_contra fun hne ↦ hz (Or.inl ⟨t, hne⟩)
        let f_i : ℝ ≃ₜ I i := (fJ m).trans (Homeomorph.setCongr hJm_eq_Ii)
        let A_i : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ) := fun t ↦
          restrictToReal f_i (A ⟨t.1 ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos t.2 _⟩) (hA_img_Ii _)
        let B_i : ℝ → (ℝ ≃ₜ ℝ) := fun s' ↦ restrictToReal f_i (B i s') (hB_img_Ii s')
        have hAi_conj : ∀ t s', A_i t * B_i s' * (A_i t)⁻¹ = B_i (t.1 * s') := fun t s' ↦ by
          ext y; apply f_i.injective; apply Subtype.ext
          let t' : {t : ℝ // 0 < t} := ⟨t.1 ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos t.2 _⟩
          have ht'_pow : t'.1 ^ p = t.1 := by
            dsimp only [t', p]; rw [← Real.rpow_mul t.2.le, hexp_inv, Real.rpow_one]
          simp only [A_i, B_i, Homeomorph.mul_apply, val_e_restrictToReal,
            val_e_restrictToReal_symm]
          have h1 := DFunLike.congr_fun (hconj t' i s') (f_i y).1
          rw [ht'_pow, mul_comm s' t.1] at h1; simpa [Homeomorph.mul_apply] using h1
        have hBi_mul : ∀ s₁ s₂, B_i s₁ * B_i s₂ = B_i (s₁ + s₂) := fun s₁ s₂ ↦ by
          ext y; apply f_i.injective; apply Subtype.ext
          simp only [B_i, Homeomorph.mul_apply, val_e_restrictToReal]
          simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hBmul i s₁ s₂) (f_i y).1
        have hAi_mul : ∀ t₁ t₂, A_i t₁ * A_i t₂ = A_i ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ :=
          fun t₁ t₂ ↦ by
            ext y; apply f_i.injective; apply Subtype.ext
            simp only [A_i, Homeomorph.mul_apply, val_e_restrictToReal]
            have h1 := DFunLike.congr_fun (hAmul ⟨t₁.1 ^ ((i.1 + 1) / i.1),
              Real.rpow_pos_of_pos t₁.2 _⟩ ⟨t₂.1 ^ ((i.1 + 1) / i.1),
              Real.rpow_pos_of_pos t₂.2 _⟩) (f_i y).1
            rw [Homeomorph.mul_apply] at h1; rw [h1]; congr 2
            exact Subtype.ext (Real.mul_rpow t₁.2.le t₂.2.le).symm
        have hAi_eval : ∀ (t : {t : ℝ // 0 < t}) (y : ℝ),
            A_i t y = y + ((i.1 + 1) / i.1) * Real.log t.1 := fun t y ↦ by
          let t' : {t : ℝ // 0 < t} := ⟨t.1 ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos t.2 _⟩
          have hmem_Jm : (f_i y).1 ∈ J m := by rw [hJm_eq_Ii]; exact (f_i y).2
          have hf1 := hfJ (Multiplicative.ofAdd (Real.log t'.1)) m (f_i y).1 hmem_Jm
          rw [expMonoidHom_of_A_log A hAmul t'] at hf1
          have hy_eq : (fJ m).symm ⟨(f_i y).1, hmem_Jm⟩ = y := (fJ m).symm_apply_apply y
          apply f_i.injective; apply Subtype.ext; rw [val_e_restrictToReal, hf1]
          dsimp only [t']; rw [Homeomorph.addRightHom_apply, toAdd_ofAdd, hy_eq,
            Real.log_rpow t.2, mul_comm]; rfl
        have hAi_2 : A_i ⟨2, by norm_num⟩ ≠ 1 := fun h1 ↦ by
          have h0 := congr_arg (fun g : ℝ ≃ₜ ℝ ↦ g 0) h1
          rw [hAi_eval ⟨2, by norm_num⟩ 0, zero_add, Homeomorph.one_apply] at h0
          rcases mul_eq_zero.mp h0 with _ | _
          · linarith [div_pos hi1_pos hi_pos]
          · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have hBi_1 := lemma_4_1_strong A_i B_i hAi_conj hBi_mul hAi_mul
          (fun t ↦ ⟨_, hAi_eval t⟩) hAi_2 1
        have hB1_xi : B i 1 (x_pt i) = x_pt i := by
          have hpt := congr_arg
            (fun g : ℝ ≃ₜ ℝ ↦ (f_i (g (f_i.symm ⟨x_pt i, hx_in_I i⟩))).1) hBi_1
          rw [val_e_restrictToReal, f_i.apply_symm_apply] at hpt; simpa using hpt
        exact hx_pt i hB1_xi
      · push Not at hxJ
        have hx_fix_A : ∀ t : {t : ℝ // 0 < t}, A t x = x := fun t ↦ by
          have h1 := hJ_out (Multiplicative.ofAdd (Real.log t.1)) x hxJ
          rwa [expMonoidHom_of_A_log A hAmul t] at h1
        have hx_fix_B := fix_B_all_of_fix_A_and_pos (hBmul i) (fun t s ↦ hconj t i s)
          hexp_inv hs₀ hx_fix_A hfix₀
        rcases hxU with ⟨t, ht⟩ | ⟨s', hs'⟩
        · exact ht (hx_fix_A t)
        · exact hs' (hx_fix_B s')
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have hfix' : B i (-s) x = x := by
        rw [homeo_add_neg (hBmul i) s]
        exact (B i s).injective (by
          change B i s ((B i s).symm x) = B i s x; rw [(B i s).apply_symm_apply, hfix])
      exact hpos_case (-s) (neg_pos.mpr hs_neg) x hx_mem hfix'
    · exact hpos_case s hs_pos x hx_mem hfix
  let V : Set.Ici (1 : ℝ) → Set ℝ := fun i ↦ {x : ℝ | ∃ s : ℝ, B i s x ≠ x}
  have hI_eq_V_comp : ∀ i, I i = connectedComponentIn (V i) (x_pt i) := fun i ↦
    Subset.antisymm ((hI_conn i).isPreconnected.subset_connectedComponentIn (hx_in_I i)
      fun x hx ↦ ⟨1, hBi_free i 1 one_ne_zero x hx⟩)
      (connectedComponentIn_mono _ fun _ hx ↦ Or.inr hx)
  have hI_dich : ∀ i j : Set.Ici (1 : ℝ), I i = I j ∨ Disjoint (I i) (I j) := fun i j ↦ by
    by_cases hne : I i = I j
    · exact Or.inl hne
    · by_cases hdisj : Disjoint (I i) (I j)
      · exact Or.inr hdisj
      · exfalso; rw [not_disjoint_iff] at hdisj; obtain ⟨w, hwi, hwj⟩ := hdisj
        have hcontra : ∀ (a b : Set.Ici (1 : ℝ)), (frontier (I a) ∩ I b).Nonempty → False := by
          intro a b ⟨z, hza_fr, hzb⟩
          have hB_pres_Va : ∀ (u y : ℝ), y ∈ V a ↔ B b u y ∈ V a := fun u y ↦ by
            have hcom : ∀ s, B a s (B b u y) = B b u (B a s y) := fun s ↦ by
              simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hBcomm a b s u) y
            exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, fun heq ↦ hs ((B b u).injective (hcom s ▸ heq))⟩,
              fun ⟨s, hs⟩ ↦ ⟨s, fun heq ↦ hs (by rw [hcom s, heq])⟩⟩
          have hB_img_Va : ∀ u : ℝ, B b u '' V a = V a := fun u ↦ by
            ext y; exact ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ (hB_pres_Va u v).mp hv,
              fun hy ↦ ⟨(B b u).symm y, (hB_pres_Va u _).mpr (by simpa using hy),
                (B b u).apply_symm_apply y⟩⟩
          let K : ℝ → Set ℝ := fun u ↦ B b u '' I a
          have hx_Va : x_pt a ∈ V a := ⟨1, hBi_free a 1 one_ne_zero (x_pt a) (hx_in_I a)⟩
          have hK_comp : ∀ u : ℝ, K u = connectedComponentIn (V a) (B b u (x_pt a)) := fun u ↦ by
            dsimp only [K]
            rw [hI_eq_V_comp a, (B b u).image_connectedComponentIn hx_Va, hB_img_Va u]
          have hK_disj : Pairwise (Function.onFun Disjoint K) := fun u₁ u₂ hu ↦ by
            rw [Function.onFun]; by_contra hnd; rw [not_disjoint_iff] at hnd
            obtain ⟨y, hy₁, hy₂⟩ := hnd
            have hK_eq : K u₁ = K u₂ := by
              rw [hK_comp u₁, hK_comp u₂]; rw [hK_comp u₁] at hy₁; rw [hK_comp u₂] at hy₂
              rw [connectedComponentIn_eq hy₁, connectedComponentIn_eq hy₂]
            let u := u₂ - u₁
            have hK_u : B b u '' I a = I a := by
              have hB_u : B b u = (B b u₁)⁻¹ * B b u₂ := by
                rw [← homeo_add_neg (hBmul b) u₁, hBmul, add_comm, ← sub_eq_add_neg]
              ext y; rw [hB_u]; constructor
              · rintro ⟨v, hv, rfl⟩
                have hv2 : B b u₂ v ∈ K u₂ := mem_image_of_mem _ hv
                rw [← hK_eq] at hv2; obtain ⟨v', hv', hv'_eq⟩ := hv2
                change (B b u₁).symm (B b u₂ v) ∈ I a
                rw [← hv'_eq, (B b u₁).symm_apply_apply]; exact hv'
              · intro hyI
                have hy1 : B b u₁ y ∈ K u₁ := mem_image_of_mem _ hyI
                rw [hK_eq] at hy1; obtain ⟨v, hv, hv_eq⟩ := hy1
                refine ⟨v, hv, (B b u₁).injective ?_⟩
                change B b u₁ ((B b u₁).symm (B b u₂ v)) = B b u₁ y
                rw [(B b u₁).apply_symm_apply, hv_eq]
            exact hBi_free b u (sub_ne_zero.mpr hu.symm) z hzb
              (strictMono_fix_frontier_of_image_eq (hI_open a) (hI_conn a)
                (hB_strict b u) hK_u z hza_fr)
          exact not_countable (Real.countable_of_pairwiseDisjoint_nonempty_isOpen
            (fun u ↦ (B b u).isOpen_image.mpr (hI_open a))
            (fun u ↦ ⟨B b u (x_pt a), mem_image_of_mem _ (hx_in_I a)⟩) hK_disj)
        rcases frontier_nonempty_of_ne_of_not_disjoint (hI_open i) (hI_conn i)
            (hI_open j) (hI_conn j) hne ⟨w, hwi, hwj⟩ with hfr1 | hfr2
        · exact hcontra i j hfr1
        · exact hcontra j i hfr2
  have hex_eq : ∃ i j : Set.Ici (1 : ℝ), i ≠ j ∧ I i = I j := by
    by_contra hnone; push Not at hnone
    have hIci_count := Real.countable_of_pairwiseDisjoint_nonempty_isOpen hI_open
      (fun i ↦ ⟨x_pt i, hx_in_I i⟩) fun i j hij ↦ (hI_dich i j).resolve_left (hnone i j hij)
    have hIoo_count : (Ioo (1 : ℝ) 2).Countable :=
      (Set.countable_coe_iff.mp hIci_count).mono fun _ hx ↦ hx.1.le
    rw [Cardinal.Real.Ioo_countable_iff] at hIoo_count; norm_num at hIoo_count
  obtain ⟨i, j, hij, hI_eq⟩ := hex_eq
  have hAi_img : ∀ t : {t : ℝ // 0 < t}, A t '' I i = I i := fun t ↦
    strictMono_image_eq_of_fix_compl (hU_open i) (hx_in_U i) (hA_strict t)
      fun z hz ↦ by_contra fun hne ↦ hz (Or.inl ⟨t, hne⟩)
  have hBi_img : ∀ s : ℝ, B i s '' I i = I i := fun s ↦
    strictMono_image_eq_of_fix_compl (hU_open i) (hx_in_U i) (hB_strict i s)
      fun z hz ↦ by_contra fun hne ↦ hz (Or.inr ⟨s, hne⟩)
  have hBj_img : ∀ u : ℝ, B j u '' I i = I i := fun u ↦ by
    rw [hI_eq]; exact strictMono_image_eq_of_fix_compl (hU_open j) (hx_in_U j) (hB_strict j u)
      fun z hz ↦ by_contra fun hne ↦ hz (Or.inr ⟨u, hne⟩)
  obtain ⟨e, _⟩ := Real.exists_homeomorph_connectedComponentIn_of_isOpen (hU_open i) (hx_in_U i)
  let A_hat := fun t ↦ restrictToReal e (A t) (hAi_img t)
  let B_i := fun s ↦ restrictToReal e (B i s) (hBi_img s)
  let B_j := fun u ↦ restrictToReal e (B j u) (hBj_img u)
  have hi_pos : 0 < i.1 := lt_of_lt_of_le zero_lt_one i.2; have hi1_pos : 0 < i.1 + 1 := by linarith
  have hj_pos : 0 < j.1 := lt_of_lt_of_le zero_lt_one j.2; have hj1_pos : 0 < j.1 + 1 := by linarith
  let p : ℝ := i.1 / (i.1 + 1); let q : ℝ := j.1 / (j.1 + 1)
  have hq_pos : 0 < q := div_pos hj_pos hj1_pos
  have hp_inv : (i.1 + 1) / i.1 * p = 1 := by dsimp only [p]; field_simp [hi_pos.ne', hi1_pos.ne']
  have hAhat_mul : ∀ t₁ t₂, A_hat t₁ * A_hat t₂ = A_hat ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ :=
    fun t₁ t₂ ↦ by
      ext y; apply e.injective; apply Subtype.ext
      simp only [A_hat, Homeomorph.mul_apply, val_e_restrictToReal]
      simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hAmul t₁ t₂) (e y).1
  have hBi_mul : ∀ s₁ s₂, B_i s₁ * B_i s₂ = B_i (s₁ + s₂) := fun s₁ s₂ ↦ by
    ext y; apply e.injective; apply Subtype.ext
    simp only [B_i, Homeomorph.mul_apply, val_e_restrictToReal]
    simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hBmul i s₁ s₂) (e y).1
  have hBj_mul : ∀ u₁ u₂, B_j u₁ * B_j u₂ = B_j (u₁ + u₂) := fun u₁ u₂ ↦ by
    ext y; apply e.injective; apply Subtype.ext
    simp only [B_j, Homeomorph.mul_apply, val_e_restrictToReal]
    simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hBmul j u₁ u₂) (e y).1
  have hBi_Bj_comm : ∀ s u, B_i s * B_j u = B_j u * B_i s := fun s u ↦ by
    ext y; apply e.injective; apply Subtype.ext
    simp only [B_i, B_j, Homeomorph.mul_apply, val_e_restrictToReal]
    simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hBcomm i j s u) (e y).1
  have hAhat_conj_Bi : ∀ t s, A_hat t * B_i s * (A_hat t)⁻¹ = B_i (s * t.1 ^ p) := fun t s ↦ by
    ext y; apply e.injective; apply Subtype.ext
    simp only [A_hat, B_i, Homeomorph.mul_apply, val_e_restrictToReal, val_e_restrictToReal_symm]
    simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hconj t i s) (e y).1
  have hAhat_conj_Bj : ∀ t u, A_hat t * B_j u * (A_hat t)⁻¹ = B_j (u * t.1 ^ q) := fun t u ↦ by
    ext y; apply e.injective; apply Subtype.ext
    simp only [A_hat, B_j, Homeomorph.mul_apply, val_e_restrictToReal, val_e_restrictToReal_symm]
    simpa [Homeomorph.mul_apply] using DFunLike.congr_fun (hconj t j u) (e y).1
  have hBi_free' : ∀ s : ℝ, s ≠ 0 → ∀ y : ℝ, B_i s y ≠ y := fun s hs y hy ↦ by
    have h1 := congr_arg (fun z : ℝ ↦ (e z).1) hy; rw [val_e_restrictToReal] at h1
    exact hBi_free i s hs (e y).1 (e y).2 h1
  have hBj_free' : ∀ u : ℝ, u ≠ 0 → ∀ y : ℝ, B_j u y ≠ y := fun u hu y hy ↦ by
    have h1 := congr_arg (fun z : ℝ ↦ (e z).1) hy; rw [val_e_restrictToReal] at h1
    exact hBi_free j u hu (e y).1 (hI_eq ▸ (e y).2) h1
  let A_tilde : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ) := fun t ↦
    A_hat ⟨t.1 ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos t.2 _⟩
  have hAtilde_mul : ∀ t₁ t₂, A_tilde t₁ * A_tilde t₂ =
      A_tilde ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ := fun t₁ t₂ ↦ by
    dsimp only [A_tilde]; rw [hAhat_mul]; congr 1
    exact Subtype.ext (Real.mul_rpow t₁.2.le t₂.2.le).symm
  have hAtilde_conj : ∀ t s, A_tilde t * B_i s * (A_tilde t)⁻¹ = B_i (t.1 * s) := fun t s ↦ by
    dsimp only [A_tilde]
    rw [hAhat_conj_Bi, ← Real.rpow_mul t.2.le, hp_inv, Real.rpow_one, mul_comm]
  have hAtilde_cont : ∀ y : ℝ, Continuous (fun t : {t : ℝ // 0 < t} ↦ A_tilde t y) := fun y ↦ by
    have hlog : Continuous (fun t : {t : ℝ // 0 < t} ↦ Real.log t.1) :=
      Real.continuousOn_log.comp_continuous continuous_subtype_val fun t ↦ t.2.ne'
    have hpow : Continuous (fun t : {t : ℝ // 0 < t} ↦
        (⟨t.1 ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos t.2 _⟩ : {t : ℝ // 0 < t})) :=
      ((Real.continuous_exp.comp (hlog.mul continuous_const)).congr
        fun t ↦ (Real.rpow_def_of_pos t.2 _).symm).subtype_mk _
    exact e.symm.continuous.comp (((hA_cont (e y).1).comp hpow).subtype_mk fun t ↦ by
      change _ ∈ I i; rw [← hAi_img ⟨t.1 ^ ((i.1 + 1) / i.1), Real.rpow_pos_of_pos t.2 _⟩]
      exact mem_image_of_mem _ (e y).2)
  obtain ⟨φ_i, ψ_i, hφ_add, hφ_lin, hφ_inj, hψ_cont, hψ_mono, hψ_surj, hψ_semi⟩ :=
    corollary_4_7 A_tilde B_i hAtilde_mul hBi_mul hAtilde_conj hBi_free' hAtilde_cont
  let c_i : ℝ := φ_i 1
  have hc_i_ne : c_i ≠ 0 := fun h0 ↦ one_ne_zero (hφ_inj (by
    have h0' : φ_i 0 = 0 := by have h := hφ_add 0 0; rw [add_zero] at h; linarith
    exact h0.trans h0'.symm))
  have hφ_eq : ∀ s : ℝ, φ_i s = c_i * s := fun s ↦ by
    have h := hφ_lin s 1; rw [mul_one] at h; rw [h, mul_comm]
  have hψ_inj : Injective ψ_i := fun y₁ y₂ hy ↦ by
    by_contra hne; wlog hlt : y₁ < y₂ generalizing y₁ y₂
    · exact this y₂ y₁ hy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hK_const : ∀ y ∈ Ioo y₁ y₂, ψ_i y = ψ_i y₁ := fun y hyK ↦
      le_antisymm (hy ▸ hψ_mono hyK.2.le) (hψ_mono hyK.1.le)
    have hM_disj : Pairwise (Function.onFun Disjoint fun s : ℝ ↦ B_i s '' Ioo y₁ y₂) := by
      intro s₁ s₂ hs; rw [Function.onFun, disjoint_left]
      rintro z ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hzu⟩
      have hψz := congr_arg ψ_i hzu
      rw [hψ_semi s₂ u₂, hψ_semi s₁ u₁, hK_const u₁ hu₁, hK_const u₂ hu₂,
        hφ_eq s₁, hφ_eq s₂] at hψz
      exact hs (mul_left_cancel₀ hc_i_ne (by linarith))
    exact not_countable (Real.countable_of_pairwiseDisjoint_nonempty_isOpen
      (fun s ↦ (B_i s).isOpen_image.mpr isOpen_Ioo)
      (fun s ↦ ⟨B_i s ((y₁ + y₂) / 2), mem_image_of_mem _ ⟨by linarith, by linarith⟩⟩) hM_disj)
  let ψHomeo : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective ψ_i
    (hψ_mono.strictMono_of_injective hψ_inj) hψ_surj).toHomeomorph
  let B_i' := fun s ↦ conjHomeo ψHomeo (B_i s)
  let B_j' := fun u ↦ conjHomeo ψHomeo (B_j u)
  let A' := fun t ↦ conjHomeo ψHomeo (A_hat t)
  have hBi'_eq : ∀ s y : ℝ, B_i' s y = y + c_i * s := fun s y ↦ by
    change ψ_i (B_i s (ψHomeo.symm y)) = y + c_i * s
    rw [hψ_semi s (ψHomeo.symm y), hφ_eq s]
    change ψHomeo (ψHomeo.symm y) + c_i * s = y + c_i * s; rw [ψHomeo.apply_symm_apply]
  have hBj'_trans : ∀ u y : ℝ, B_j' u y = y + B_j' u 0 := fun u y ↦ by
    have hcomm_yu : B_j' u * B_i' (y / c_i) = B_i' (y / c_i) * B_j' u := by
      dsimp only [B_j', B_i']; rw [← conjHomeo_mul, ← conjHomeo_mul, hBi_Bj_comm]
    have hpt := DFunLike.congr_fun hcomm_yu 0
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hBi'_eq, hBi'_eq, zero_add,
      mul_div_cancel₀ _ hc_i_ne] at hpt; linarith
  let d : ℝ → ℝ := fun u ↦ B_j' u 0
  have hd_add : ∀ u₁ u₂ : ℝ, d (u₁ + u₂) = d u₁ + d u₂ := fun u₁ u₂ ↦ by
    dsimp only [d]
    have hmul : B_j' (u₁ + u₂) = B_j' u₁ * B_j' u₂ := by
      dsimp only [B_j']; rw [← hBj_mul u₁ u₂, conjHomeo_mul]
    rw [hmul, Homeomorph.mul_apply, hBj'_trans u₁ (B_j' u₂ 0), add_comm]
  have hd_ne : ∀ u : ℝ, u ≠ 0 → d u ≠ 0 := fun u hu h0 ↦ hBj_free' u hu (ψHomeo.symm 0)
    (ψHomeo.injective (by
      have h0' : conjHomeo ψHomeo (B_j u) 0 = 0 := h0
      rw [← conjHomeo_apply, h0', ψHomeo.apply_symm_apply]))
  have hA'_aff : ∀ (t : {t : ℝ // 0 < t}) (y : ℝ), A' t y = A' t 0 + t.1 ^ p * y := fun t y ↦ by
    have hconj_i : A' t * B_i' (y / c_i) = B_i' ((y / c_i) * t.1 ^ p) * A' t := by
      dsimp only [A', B_i']; simp only [conjHomeo_def]
      calc ψHomeo * A_hat t * ψHomeo⁻¹ * (ψHomeo * B_i (y / c_i) * ψHomeo⁻¹)
        _ = ψHomeo * (A_hat t * B_i (y / c_i) * (A_hat t)⁻¹ * A_hat t) * ψHomeo⁻¹ := by group
        _ = ψHomeo * (B_i ((y / c_i) * t.1 ^ p) * A_hat t) * ψHomeo⁻¹ := by rw [hAhat_conj_Bi]
        _ = (ψHomeo * B_i ((y / c_i) * t.1 ^ p) * ψHomeo⁻¹) *
              (ψHomeo * A_hat t * ψHomeo⁻¹) := by group
    have hpt := DFunLike.congr_fun hconj_i 0
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hBi'_eq, hBi'_eq, zero_add,
      mul_div_cancel₀ _ hc_i_ne] at hpt
    rwa [show c_i * (y / c_i * t.1 ^ p) = t.1 ^ p * y by field_simp [hc_i_ne]] at hpt
  have hd_scale : ∀ (t : {t : ℝ // 0 < t}) (u : ℝ), d (u * t.1 ^ q) = t.1 ^ p * d u := fun t u ↦ by
    have hconj_j : A' t * B_j' u = B_j' (u * t.1 ^ q) * A' t := by
      dsimp only [A', B_j']; simp only [conjHomeo_def]
      calc ψHomeo * A_hat t * ψHomeo⁻¹ * (ψHomeo * B_j u * ψHomeo⁻¹)
        _ = ψHomeo * (A_hat t * B_j u * (A_hat t)⁻¹ * A_hat t) * ψHomeo⁻¹ := by group
        _ = ψHomeo * (B_j (u * t.1 ^ q) * A_hat t) * ψHomeo⁻¹ := by rw [hAhat_conj_Bj]
        _ = (ψHomeo * B_j (u * t.1 ^ q) * ψHomeo⁻¹) * (ψHomeo * A_hat t * ψHomeo⁻¹) := by group
    have hpt := DFunLike.congr_fun hconj_j 0
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hA'_aff t (B_j' u 0),
      hBj'_trans (u * t.1 ^ q) (A' t 0)] at hpt
    change A' t 0 + t.1 ^ p * d u = A' t 0 + d (u * t.1 ^ q) at hpt; linarith
  let t₀ : {t : ℝ // 0 < t} := ⟨(2 : ℝ) ^ (1 / q), Real.rpow_pos_of_pos (by norm_num) _⟩
  have ht₀_q : t₀.1 ^ q = 2 := by
    dsimp only [t₀]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hq_pos.ne',
      Real.rpow_one]
  have ht₀_p : t₀.1 ^ p = (2 : ℝ) ^ (p / q) := by
    dsimp only [t₀]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_eq_div]
  have hd2_add : d 2 = 2 * d 1 := by
    have h := hd_add 1 1; rw [show (1 : ℝ) + 1 = 2 by norm_num] at h; linarith
  have hd2_scale : d 2 = (2 : ℝ) ^ (p / q) * d 1 := by
    have h := hd_scale t₀ 1; rw [one_mul, ht₀_q, ht₀_p] at h; exact h
  have h2_eq : (2 : ℝ) ^ (p / q) = (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact mul_right_cancel₀ (hd_ne 1 one_ne_zero) (hd2_scale.symm.trans hd2_add)
  have hp_eq_q : p = q := (div_eq_one_iff_eq hq_pos.ne').mp
    ((Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp h2_eq)
  exact hij (Subtype.ext (by
    dsimp only [p, q] at hp_eq_q; linarith [(div_eq_div_iff hi1_pos.ne' hj1_pos.ne').mp hp_eq_q]))

/-- `BigAffineGroup` cannot act effectively on `ℝ` by
homeomorphisms when `expToBigAffine` acts as a topologically diagonal embedding of translations. -/
theorem theorem_4_8 (ρ : BigAffineGroup →* (ℝ ≃ₜ ℝ))
    (hdiag : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom (ρ.comp expToBigAffine)) :
    ¬ Function.Injective ρ := by
  intro hinj
  let A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ) := fun t ↦ ρ (bigAffineA t)
  let B : Set.Ici (1 : ℝ) → ℝ → (ℝ ≃ₜ ℝ) := fun i s ↦ ρ (bigAffineB i s)
  have hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ := fun t₁ t₂ ↦ by
    dsimp only [A]; rw [← map_mul, bigAffineA_mul]
  have heq : expMonoidHomOfA A hAmul = ρ.comp expToBigAffine := by ext a; rfl
  rw [← heq] at hdiag
  exact theorem_4_8_generators A B hAmul
    (fun i s₁ s₂ ↦ by dsimp only [B]; rw [← map_mul, bigAffineB_add])
    (fun i j s₁ s₂ ↦ by dsimp only [B]; rw [← map_mul, ← map_mul, bigAffineB_comm])
    (fun t i s ↦ by
      dsimp only [A, B]; rw [← map_inv, ← map_mul, ← map_mul, bigAffineA_conj_bigAffineB])
    (fun i h1 ↦ bigAffineB_ne_one i (hinj (h1.trans (map_one ρ).symm))) hdiag

end BigAffine


end Papers.arxiv_2202_04911

end
