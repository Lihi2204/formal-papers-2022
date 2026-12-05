module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09282.Defs

/-!
# Half-Filled `𝔰𝔲(N)`-Singlet Subspace and Symmetric Dicke Basis

Half-filled `𝔰𝔲(N)`-singlet subspace on `SpinFermionFock X`, equivalence with vanishing shifted
site charge density, single-occupancy product states, and symmetric Dicke basis for Gordon W.
Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *J. Math. Phys.* 64, 072301 (2023)
(`arXiv:2211.09282v1`):

1. **Half-filled `𝔰𝔲(N)`-singlet subspace** (`suNSingletSubspace`): equivalence between the
   off-diagonal root, Cartan-difference, and half-filling constraints and annihilation by all
   off-diagonal spin hoppings together with everywhere vanishing shifted site charge density.
2. **Single-occupancy states and symmetric Dicke basis** (`singleOccState`, `dickeBasis`,
   `orthonormalDickeBasis`): orthonormality and charge-neutrality spanning of `singleOccState`,
   complete symmetric Dicke classification and dimension `|X| + 1` of `suNSingletSubspace X`, and
   explicit spin-ladder formulas matching `TauCeti.Sl2Std`.

## Main declarations

* `suNSingletSubspace`, `mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero`: half-filled
  `𝔰𝔲(N)`-singlet submodule and charge-neutrality equivalence.
* `singleOccState`, `unnormDickeState`, `sl2DickeBasisVec`, `orthonormalDickeVec`: single-occupancy
  product states and symmetric Dicke vectors.
* `dickeBasis`, `orthonormalDickeBasis`, `finrank_suNSingletSubspace`: linear and orthonormal Dicke
  bases of `suNSingletSubspace X` of rank `|X| + 1`.

## Source correspondence

* , , and half-filling (lines 630–662):
  `suNSingletSubspace`, `mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero`,
  `mem_suNSingletSubspace_iff_mem_span_sl2DickeBasisVec`, `dickeBasis`, `orthonormalDickeBasis`,
  `finrank_suNSingletSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace

/-! ### Part B: Half-Filled `𝔰𝔲(N)`-Singlet Subspace and Symmetric Dicke Basis -/

section SingletSubspace

/-- The half-filled `𝔰𝔲(N)`-singlet submodule of `SpinFermionFock X`, consisting of states `F`
annihilated by all off-diagonal spin hoppings `spinHopping x y` (`x ≠ y`), all site-number
differences `siteElectronNumber x - siteElectronNumber y`, and satisfying half-filling
`totalCharge F = (Fintype.card X : ℂ) • F`. -/
noncomputable def suNSingletSubspace (X : Type*) [Fintype X] :
    Submodule ℂ (SpinFermionFock X) where
  carrier := {F : SpinFermionFock X | (∀ x y : X, x ≠ y → spinHopping x y F = 0) ∧
    (∀ x y : X, (siteElectronNumber x - siteElectronNumber y) F = 0) ∧
    totalCharge F = (Fintype.card X : ℂ) • F}
  zero_mem' := ⟨fun _ _ _ ↦ map_zero _, fun _ _ ↦ map_zero _, by rw [map_zero, smul_zero]⟩
  add_mem' {u v} hu hv := ⟨fun x y h ↦ by rw [map_add, hu.1 x y h, hv.1 x y h, add_zero],
    fun x y ↦ by rw [map_add, hu.2.1 x y, hv.2.1 x y, add_zero],
    by rw [map_add, hu.2.2, hv.2.2, smul_add]⟩
  smul_mem' c {u} hu := ⟨fun x y h ↦ by rw [map_smul, hu.1 x y h, smul_zero],
    fun x y ↦ by rw [map_smul, hu.2.1 x y, smul_zero], by rw [map_smul, hu.2.2, smul_comm]⟩

/-- Defining membership characterization of `suNSingletSubspace X`. -/
theorem mem_suNSingletSubspace_iff {X : Type*} [Fintype X] {F : SpinFermionFock X} :
    F ∈ suNSingletSubspace X ↔
      (∀ x y : X, x ≠ y → spinHopping x y F = 0) ∧
        (∀ x y : X, (siteElectronNumber x - siteElectronNumber y) F = 0) ∧
        totalCharge F = (Fintype.card X : ℂ) • F := Iff.rfl

/-- **Charge-neutrality characterization of `suNSingletSubspace X`**: a vector `F` lies in the
half-filled `𝔰𝔲(N)`-singlet subspace if and only if every off-diagonal spin hopping
`spinHopping x y` (`x ≠ y`) and every shifted site charge density `siteChargeDensity x` annihilate
`F`. -/
theorem mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero {X : Type*} [Fintype X]
    {F : SpinFermionFock X} :
    F ∈ suNSingletSubspace X ↔
      (∀ x y : X, x ≠ y → spinHopping x y F = 0) ∧
        (∀ x : X, siteChargeDensity x F = 0) := by
  rw [mem_suNSingletSubspace_iff]
  constructor
  · rintro ⟨hoff, hdiff, htot⟩
    refine ⟨hoff, fun x ↦ ?_⟩
    have hy_eq : ∀ y : X, siteElectronNumber y F = siteElectronNumber x F := fun y ↦ by
      have h := hdiff x y; rw [LinearMap.sub_apply, sub_eq_zero] at h; exact h.symm
    have hsum : totalCharge F = (Fintype.card X : ℂ) • siteElectronNumber x F := by
      rw [totalCharge_def, LinearMap.sum_apply, Finset.sum_congr rfl fun y _ ↦ hy_eq y,
        Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
    rw [siteChargeDensity_apply, smul_right_inj hcard_ne |>.mp (hsum.symm.trans htot), sub_self]
  · rintro ⟨hoff, hrho⟩
    have hnx : ∀ x : X, siteElectronNumber x F = F := fun x ↦
      sub_eq_zero.mp (siteChargeDensity_apply x F ▸ hrho x)
    refine ⟨hoff, fun x y ↦ by rw [LinearMap.sub_apply, hnx x, hnx y, sub_self], ?_⟩
    rw [totalCharge_def, LinearMap.sum_apply, Finset.sum_congr rfl fun x _ ↦ hnx x,
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

end SingletSubspace

section DickeCombinatorics

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma fermionCreate_swap {X : Type*} (σ τ : Fin 2) (x y : X) (v : SpinFermionFock X) :
    fermionCreate σ x (fermionCreate τ y v) = -fermionCreate τ y (fermionCreate σ x v) :=
  eq_neg_of_add_eq_zero_left (fermionCreate_fermionCreate_add σ τ x y v)

private lemma fermionCreate_fermionAnnih_of_ne {X : Type*} {σ τ : Fin 2} {x y : X}
    (h : (σ, x) ≠ (τ, y)) (v : SpinFermionFock X) :
    fermionCreate τ y (fermionAnnih σ x v) = -fermionAnnih σ x (fermionCreate τ y v) := by
  rw [fermionAnnih_fermionCreate_of_ne h, neg_neg]

private def dickeConfigs (N k : ℕ) : Finset (Fin N → Fin 2) :=
  Finset.univ.filter fun σ ↦ (Finset.univ.filter fun j ↦ σ j = 1).card = k

private lemma card_dickeConfigs (N k : ℕ) : (dickeConfigs N k).card = Nat.choose N k := by
  rw [show Nat.choose N k = ((Finset.univ : Finset (Fin N)).powersetCard k).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter fun j ↦ σ j = 1)
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩)
    (fun σ _ τ _ h ↦ funext fun j ↦ ?_) (fun s hs ↦ ⟨fun j ↦ if j ∈ s then 1 else 0, ?_, ?_⟩)
  · have hj := Finset.ext_iff.mp h j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases fin2_cases (σ j) with hσ | hσ <;> rcases fin2_cases (τ j) with hτ | hτ <;> simp_all
  · simp only [dickeConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (Finset.univ.filter fun j : Fin N ↦ (if j ∈ s then (1 : Fin 2) else 0) = 1) = s by
      ext j; by_cases hj : j ∈ s <;> simp [hj], (Finset.mem_powersetCard.mp hs).2]
  · ext j; by_cases hj : j ∈ s <;> simp [hj]

private lemma choose_pos_of_fin {N : ℕ} (k : Fin (N + 1)) : 0 < Nat.choose N k.1 :=
  Nat.choose_pos (Nat.lt_succ_iff.mp k.2)

private lemma choose_cast_ne_zero {N : ℕ} (k : Fin (N + 1)) : (Nat.choose N k.1 : ℂ) ≠ 0 := by
  exact_mod_cast (choose_pos_of_fin k).ne'

private lemma swap_mem_dickeConfigs {N k : ℕ} {σ : Fin N → Fin 2} (hσ : σ ∈ dickeConfigs N k)
    (i j : Fin N) : σ ∘ Equiv.swap i j ∈ dickeConfigs N k := by
  simp only [dickeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rw [← hσ]
  exact Finset.card_bij (fun m _ ↦ Equiv.swap i j m)
    (fun m hm ↦ by simpa using hm) (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
    (fun m hm ↦ ⟨Equiv.swap i j m, by simpa using hm, Equiv.swap_apply_self i j m⟩)

private lemma exists_one_zero_of_ne_of_card_le {N : ℕ} {σ τ : Fin N → Fin 2} (hne : σ ≠ τ)
    (hle : (Finset.univ.filter fun m ↦ τ m = 1).card ≤ (Finset.univ.filter fun m ↦ σ m = 1).card) :
    ∃ i : Fin N, σ i = 1 ∧ τ i = 0 := by
  by_contra hall; push Not at hall
  have hsub : (Finset.univ.filter fun m ↦ σ m = 1) ⊆ Finset.univ.filter fun m ↦ τ m = 1 :=
    fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rcases fin2_cases (τ m) with h0 | h1
      · exact False.elim (hall m hm h0)
      · exact h1
  have heq_s := Finset.eq_of_subset_of_card_le hsub hle
  refine hne (funext fun m ↦ ?_); have hm := Finset.ext_iff.mp heq_s m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rcases fin2_cases (σ m) with hs | hs <;> rcases fin2_cases (τ m) with ht | ht <;> simp_all

private lemma eq_of_swap_invariant_of_card_eq {N : ℕ} {c : (Fin N → Fin 2) → ℂ}
    (hc : ∀ (σ : Fin N → Fin 2) (i j : Fin N), c (σ ∘ Equiv.swap i j) = c σ) :
    ∀ (d : ℕ) (σ τ : Fin N → Fin 2),
      (Finset.univ.filter fun m ↦ σ m ≠ τ m).card = d →
      (Finset.univ.filter fun m ↦ σ m = 1).card = (Finset.univ.filter fun m ↦ τ m = 1).card →
      c σ = c τ := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro σ τ hd hcard
    by_cases hd0 : d = 0
    · subst hd0; suffices hστ : σ = τ by rw [hστ]
      funext m; by_contra hne
      have : 0 < (Finset.univ.filter fun m ↦ σ m ≠ τ m).card :=
        Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩⟩
      omega
    have hne : σ ≠ τ := fun h ↦ by subst h; simp at hd; exact hd0 hd.symm
    obtain ⟨i, hσi, hτi⟩ := exists_one_zero_of_ne_of_card_le hne hcard.ge
    obtain ⟨j, hτj, hσj⟩ := exists_one_zero_of_ne_of_card_le hne.symm hcard.le
    let σ' := σ ∘ Equiv.swap i j
    have hlt : (Finset.univ.filter fun m ↦ σ' m ≠ τ m).card < d := by
      rw [← hd]; refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ', Function.comp_apply] at hm ⊢
        by_cases hmi : m = i
        · subst hmi; rw [Equiv.swap_apply_left, hσj, hτi] at hm; exact False.elim (hm rfl)
        by_cases hmj : m = j
        · subst hmj; rw [Equiv.swap_apply_right, hσi, hτj] at hm; exact False.elim (hm rfl)
        rwa [Equiv.swap_apply_of_ne_of_ne hmi hmj] at hm
      · have hi' := hsub (by simp [hσi, hτi] : i ∈ Finset.univ.filter fun m ↦ σ m ≠ τ m)
        simp [σ', Equiv.swap_apply_left, hσj, hτi] at hi'
    exact (hc σ i j).symm.trans (ih _ hlt σ' τ rfl
      ((Finset.mem_filter.mp (swap_mem_dickeConfigs (N := N) (by simp [dickeConfigs]) i j)).2.trans
        hcard))

private lemma card_filter_eq_zero_of_mem_dickeConfigs {N m : ℕ} {τ : Fin N → Fin 2}
    (hτ : τ ∈ dickeConfigs N m) :
    (Finset.univ.filter fun j : Fin N ↦ τ j = 0).card = N - m := by
  have h1 := (Finset.mem_filter.mp hτ).2
  have hpart : (Finset.univ.filter fun j : Fin N ↦ τ j = 0).card +
      (Finset.univ.filter fun j : Fin N ↦ τ j = 1).card = N := by
    rw [← show (Finset.univ.filter fun j : Fin N ↦ ¬ τ j = 0) =
      Finset.univ.filter fun j : Fin N ↦ τ j = 1 by
      ext j; rcases fin2_cases (τ j) with h | h <;> simp [h],
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

private lemma update_zero_mem_dickeConfigs {N m : ℕ} {σ : Fin N → Fin 2} {j : Fin N}
    (hσ : σ ∈ dickeConfigs N (m + 1)) (hj : σ j = 1) :
    Function.update σ j 0 ∈ dickeConfigs N m := by
  simp only [dickeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  rw [show (Finset.univ.filter fun i : Fin N ↦ Function.update σ j 0 i = 1) =
    (Finset.univ.filter fun i : Fin N ↦ σ i = 1).erase j by ext i; by_cases h : i = j <;> simp [h],
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), hσ]; rfl

private lemma update_one_mem_dickeConfigs {N m : ℕ} {τ : Fin N → Fin 2} {j : Fin N}
    (hτ : τ ∈ dickeConfigs N m) (hj : τ j = 0) :
    Function.update τ j 1 ∈ dickeConfigs N (m + 1) := by
  simp only [dickeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
  rw [show (Finset.univ.filter fun i : Fin N ↦ Function.update τ j 1 i = 1) =
    insert j (Finset.univ.filter fun i : Fin N ↦ τ i = 1) by ext i; by_cases h : i = j <;> simp [h],
    Finset.card_insert_of_notMem (by simp [hj]), hτ]

private lemma sum_dickeConfigs_flip_eq {M : Type*} [AddCommMonoid M] {N m : ℕ}
    (f : (Fin N → Fin 2) → (Fin N → Fin 2) → Fin N → M) :
    (∑ p ∈ (dickeConfigs N (m + 1) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.1 p.2 = 1), f p.1 (Function.update p.1 p.2 0) p.2) =
      ∑ q ∈ (dickeConfigs N m ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun q ↦ q.1 q.2 = 0), f (Function.update q.1 q.2 1) q.1 q.2 :=
  Finset.sum_nbij' (fun p ↦ (Function.update p.1 p.2 0, p.2))
    (fun q ↦ (Function.update q.1 q.2 1, q.2))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨update_zero_mem_dickeConfigs (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        (Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩, Function.update_self p.2 0 p.1⟩)
    (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨update_one_mem_dickeConfigs (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        (Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩, Function.update_self q.2 1 q.1⟩)
    (fun p hp ↦ by
      ext1 <;> dsimp
      rw [Function.update_idem, ← (Finset.mem_filter.mp hp).2, Function.update_eq_self])
    (fun q hq ↦ by
      ext1 <;> dsimp
      rw [Function.update_idem, ← (Finset.mem_filter.mp hq).2, Function.update_eq_self])
    (fun p hp ↦ by
      dsimp; rw [Function.update_idem, ← (Finset.mem_filter.mp hp).2, Function.update_eq_self])

private lemma inv_mul_eq_mul_inv {a b c d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) (h : a * c = d * b) :
    a⁻¹ * b = c * d⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul₀ ha, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ hd]; linear_combination -h

private noncomputable def spinFockBasis (X : Type*) [Fintype X] [LinearOrder (Fin 2 × X)] :
    OrthonormalBasis (Finset (Fin 2 × X)) ℂ (SpinFermionFock X) := fockBasis (Fin 2 × X)

private lemma siteChargeDensity_spinFockBasis {X : Type*} [Fintype X] [LinearOrder (Fin 2 × X)]
    (x : X) (s : Finset (Fin 2 × X)) :
    siteChargeDensity x (spinFockBasis X s) =
      ((if (0, x) ∈ s then (1 : ℂ) else 0) + (if (1, x) ∈ s then (1 : ℂ) else 0) - 1) •
        spinFockBasis X s := by
  have hnum (τ : Fin 2) : fermionNumber τ x (spinFockBasis X s) =
      if (τ, x) ∈ s then spinFockBasis X s else 0 := by
    rw [fermionNumber_eq_fockNumber, spinFockBasis]; exact fockNumber_fockBasis (τ, x) s
  rw [siteChargeDensity_apply, siteElectronNumber_def, Fin.sum_univ_two, LinearMap.add_apply,
    hnum 0, hnum 1, sub_smul, add_smul, one_smul]
  congr 1; congr 1 <;> split_ifs <;> simp

end DickeCombinatorics

/-! ### Single-Occupancy Product States and Symmetric Dicke Basis -/

section DickeBasis

variable {X : Type*} [Fintype X] (e : Fin (Fintype.card X) ≃ X)

/-- Ordered single-occupancy product state
`ψ_{σ 0}†(e 0) ⋯ ψ_{σ (N - 1)}†(e (N - 1)) |0⟩` on `SpinFermionFock X`. -/
noncomputable def singleOccState (σ : Fin (Fintype.card X) → Fin 2) : SpinFermionFock X :=
  (List.ofFn fun j : Fin (Fintype.card X) ↦ fermionCreate (σ j) (e j)).foldr
    (fun op v ↦ op v) fermionVacuum

theorem singleOccState_def (σ : Fin (Fintype.card X) → Fin 2) :
    singleOccState e σ =
      (List.ofFn fun j : Fin (Fintype.card X) ↦ fermionCreate (σ j) (e j)).foldr
        (fun op v ↦ op v) fermionVacuum := (rfl)

@[instance_reducible]
private noncomputable def siteLexOrder : LinearOrder (Fin 2 × X) :=
  LinearOrder.lift' (fun p : Fin 2 × X ↦ toLex (e.symm p.2, p.1)) fun _ _ h ↦
    Prod.ext (Prod.mk.inj (ofLex_inj.mp h)).2 (e.symm.injective (Prod.mk.inj (ofLex_inj.mp h)).1)

private noncomputable def singleOccList (σ : Fin (Fintype.card X) → Fin 2)
    (L : List (Fin (Fintype.card X))) : SpinFermionFock X :=
  (L.map fun j ↦ fermionCreate (σ j) (e j)).foldr (fun op v ↦ op v) fermionVacuum

private lemma singleOccList_cons (σ : Fin (Fintype.card X) → Fin 2)
    (m : Fin (Fintype.card X)) (tl : List (Fin (Fintype.card X))) :
    singleOccList e σ (m :: tl) = fermionCreate (σ m) (e m) (singleOccList e σ tl) := rfl

private lemma singleOccState_eq_singleOccList (σ : Fin (Fintype.card X) → Fin 2) :
    singleOccState e σ = singleOccList e σ (List.finRange (Fintype.card X)) := by
  rw [singleOccState_def, singleOccList, List.ofFn_eq_map]

private lemma singleOccState_eq_spinFockBasis (σ : Fin (Fintype.card X) → Fin 2) :
    let _ : LinearOrder (Fin 2 × X) := siteLexOrder e
    singleOccState e σ = spinFockBasis X (Finset.univ.image fun j ↦ (σ j, e j)) := by
  let _ : LinearOrder (Fin 2 × X) := siteLexOrder e
  have hlist : ∀ (L : List (Fin (Fintype.card X))), L.Pairwise (· < ·) →
      singleOccList e σ L = spinFockBasis X (L.toFinset.image fun j ↦ (σ j, e j)) := by
    intro L; induction L with
    | nil =>
      intro _; simp only [singleOccList, List.map_nil, List.toFinset_nil, Finset.image_empty,
        spinFockBasis, fermionVacuum_def]
      exact (fockBasis_empty (ι := Fin 2 × X)).symm
    | cons j tl ih =>
      intro hL; rw [List.pairwise_cons] at hL
      rw [singleOccList_cons, ih hL.2, List.toFinset_cons, Finset.image_insert,
        fermionCreate_def, spinFockBasis]
      refine fockCreate_fockBasis_of_forall_lt fun p hp ↦ ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      change toLex (e.symm (e j), σ j) < toLex (e.symm (e m), σ m)
      rw [e.symm_apply_apply, e.symm_apply_apply, Prod.Lex.toLex_lt_toLex]
      exact Or.inl (hL.1 m (List.mem_toFinset.mp hm))
  rw [singleOccState_eq_singleOccList, hlist _ (List.pairwise_lt_finRange _)]
  congr 2; ext j; simp

private lemma image_singleOcc_inj [DecidableEq (Fin 2 × X)] {σ τ : Fin (Fintype.card X) → Fin 2}
    (h : (Finset.univ.image fun j ↦ (σ j, e j)) = Finset.univ.image fun j ↦ (τ j, e j)) :
    σ = τ := by
  funext j
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  cases e.injective (Prod.mk.inj hm).2; exact (Prod.mk.inj hm).1.symm

/-- Inner product of two single-occupancy product states: `⟪singleOccState e σ, singleOccState e τ⟫`
equals `1` if `σ = τ` and `0` otherwise. -/
theorem inner_singleOccState (σ τ : Fin (Fintype.card X) → Fin 2) :
    ⟪singleOccState e σ, singleOccState e τ⟫_ℂ = if σ = τ then 1 else 0 := by
  let _ : LinearOrder (Fin 2 × X) := siteLexOrder e
  rw [singleOccState_eq_spinFockBasis e σ, singleOccState_eq_spinFockBasis e τ,
    orthonormal_iff_ite.mp (spinFockBasis X).orthonormal]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [ite_eq_right hστ]; exact ite_eq_right fun himg ↦ hστ (image_singleOcc_inj e himg)

/-- The `2 ^ |X|` single-occupancy product states `singleOccState e` form an orthonormal family in
`SpinFermionFock X`. -/
theorem orthonormal_singleOccState : Orthonormal ℂ (singleOccState e) :=
  orthonormal_iff_ite.mpr (inner_singleOccState e)

/-- Every single-occupancy product state has vanishing shifted charge density at every site. -/
theorem siteChargeDensity_singleOccState (σ : Fin (Fintype.card X) → Fin 2) (x : X) :
    siteChargeDensity x (singleOccState e σ) = 0 := by
  let _ : LinearOrder (Fin 2 × X) := siteLexOrder e
  rw [singleOccState_eq_spinFockBasis e σ, siteChargeDensity_spinFockBasis]
  have hmem (τ : Fin 2) :
      (τ, x) ∈ (Finset.univ.image fun j ↦ (σ j, e j)) ↔ σ (e.symm x) = τ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨j, hσ, hj⟩ ↦ by rw [← hj, e.symm_apply_apply]; exact hσ,
      fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩⟩
  suffices hc : (if (0, x) ∈ (Finset.univ.image fun j ↦ (σ j, e j)) then (1 : ℂ) else 0) +
      (if (1, x) ∈ (Finset.univ.image fun j ↦ (σ j, e j)) then (1 : ℂ) else 0) - 1 = 0 by
    rw [hc, zero_smul]
  rcases fin2_cases (σ (e.symm x)) with hs | hs
  · rw [ite_eq_left ((hmem 0).mpr hs), ite_eq_right (by rw [hmem 1, hs]; decide)]; ring
  · rw [ite_eq_right (by rw [hmem 0, hs]; decide), ite_eq_left ((hmem 1).mpr hs)]; ring

/-- Exact coordinate expansion of any state with everywhere vanishing `siteChargeDensity` in the
orthonormal single-occupancy family `singleOccState e`. -/
theorem eq_sum_singleOccState_of_siteChargeDensity_eq_zero {F : SpinFermionFock X}
    (hF : ∀ x : X, siteChargeDensity x F = 0) :
    F = ∑ σ : Fin (Fintype.card X) → Fin 2, ⟪singleOccState e σ, F⟫_ℂ • singleOccState e σ := by
  let _ : LinearOrder (Fin 2 × X) := siteLexOrder e
  let b := spinFockBasis X
  let f : (Fin (Fintype.card X) → Fin 2) → Finset (Fin 2 × X) :=
    fun σ ↦ Finset.univ.image fun j ↦ (σ j, e j)
  have hsupp : ∀ s : Finset (Fin 2 × X), s ∉ Finset.univ.image f → ⟪b s, F⟫_ℂ = 0 := by
    intro s hs; by_contra hne
    have hexact : ∀ x : X, ((0, x) ∈ s ↔ (1, x) ∉ s) := fun x ↦ by
      have h0 : ⟪b s, siteChargeDensity x F⟫_ℂ = 0 := by rw [hF x, inner_zero_right]
      rw [← LinearMap.adjoint_inner_left, adjoint_siteChargeDensity,
        siteChargeDensity_spinFockBasis, inner_smul_left] at h0
      have hc0 := (mul_eq_zero.mp h0).resolve_right hne
      rw [starRingEnd_apply, star_eq_zero] at hc0
      by_cases hx0 : (0, x) ∈ s <;> by_cases hx1 : (1, x) ∈ s <;> simp_all
    let σ : Fin (Fintype.card X) → Fin 2 := fun j ↦ if (0, e j) ∈ s then 0 else 1
    refine hs (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, Finset.ext fun ⟨τ, x⟩ ↦ ?_⟩)
    change (τ, x) ∈ Finset.univ.image (fun j ↦ (σ j, e j)) ↔ (τ, x) ∈ s
    rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and, Prod.mk.injEq]
    refine ⟨?_, fun hmem ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩⟩
    · rintro ⟨j, rfl, rfl⟩
      by_cases h0 : (0, e j) ∈ s
      · simp [σ, h0]
      · simp [σ, h0, show (1, e j) ∈ s by by_contra hn1; exact h0 ((hexact (e j)).mpr hn1)]
    · rcases fin2_cases τ with rfl | rfl
      · simp [σ, e.apply_symm_apply, hmem]
      · simp [σ, e.apply_symm_apply, show (0, x) ∉ s from fun h0 ↦ (hexact x).mp h0 hmem]
  conv_lhs => rw [← b.sum_repr' F]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun s _ hs ↦ by rw [hsupp s hs, zero_smul]),
    Finset.sum_image (fun _ _ _ _ h ↦ image_singleOcc_inj e h)]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [← singleOccState_eq_spinFockBasis e σ]

/-- **Exact kernel of `siteChargeDensity`**: a vector `F : SpinFermionFock X` satisfies
`∀ x : X, siteChargeDensity x F = 0` if and only if `F` lies in the span of `singleOccState e`. -/
theorem forall_siteChargeDensity_eq_zero_iff_mem_span_singleOccState {F : SpinFermionFock X} :
    (∀ x : X, siteChargeDensity x F = 0) ↔
      F ∈ Submodule.span ℂ (Set.range (singleOccState e)) := by
  refine ⟨fun hF ↦ ?_, fun hmem x ↦ ?_⟩
  · rw [eq_sum_singleOccState_of_siteChargeDensity_eq_zero e hF]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  · induction hmem using Submodule.span_induction with
    | mem _ hu => obtain ⟨σ, rfl⟩ := hu; exact siteChargeDensity_singleOccState e σ x
    | zero => exact map_zero _
    | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul _ _ _ hu => rw [map_smul, hu, smul_zero]

private lemma fermionAnnih_singleOccList_of_notMem (σ : Fin (Fintype.card X) → Fin 2) (ρ : Fin 2)
    {j : Fin (Fintype.card X)} {L : List (Fin (Fintype.card X))} (hj : j ∉ L) :
    fermionAnnih ρ (e j) (singleOccList e σ L) = 0 := by
  induction L with
  | nil => simp [singleOccList]
  | cons m tl ih =>
    rw [List.mem_cons, not_or] at hj
    rw [singleOccList_cons,
      fermionAnnih_fermionCreate_of_ne (fun h ↦ hj.1 (e.injective (Prod.mk.inj h).2)),
      ih hj.2, map_zero, neg_zero]

private lemma singleOccList_update_of_notMem (σ : Fin (Fintype.card X) → Fin 2) (τ : Fin 2)
    {j : Fin (Fintype.card X)} {L : List (Fin (Fintype.card X))} (hj : j ∉ L) :
    singleOccList e (Function.update σ j τ) L = singleOccList e σ L := by
  induction L with
  | nil => rfl
  | cons m tl ih =>
    rw [List.mem_cons, not_or] at hj
    rw [singleOccList_cons, singleOccList_cons, Function.update_of_ne (Ne.symm hj.1), ih hj.2]

private lemma fermionCreate_fermionAnnih_singleOccList (σ : Fin (Fintype.card X) → Fin 2)
    (τ ρ : Fin 2) {j : Fin (Fintype.card X)} {L : List (Fin (Fintype.card X))}
    (hnd : L.Nodup) (hj : j ∈ L) :
    fermionCreate τ (e j) (fermionAnnih ρ (e j) (singleOccList e σ L)) =
      if σ j = ρ then singleOccList e (Function.update σ j τ) L else 0 := by
  induction L with
  | nil => cases hj
  | cons m tl ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hj with rfl | hjtl
    · rw [singleOccList_cons]
      by_cases hσ : σ j = ρ
      · rw [hσ, ite_eq_left rfl, fermionAnnih_fermionCreate_same,
          fermionAnnih_singleOccList_of_notMem e σ ρ hnd.1, map_zero, sub_zero,
          singleOccList_cons, Function.update_self, singleOccList_update_of_notMem e σ τ hnd.1]
      · rw [ite_eq_right hσ, fermionAnnih_fermionCreate_of_ne (fun h ↦ hσ (Prod.mk.inj h).1.symm),
          fermionAnnih_singleOccList_of_notMem e σ ρ hnd.1, map_zero, neg_zero, map_zero]
    · have hjm : j ≠ m := fun h ↦ hnd.1 (h ▸ hjtl)
      rw [singleOccList_cons,
        fermionAnnih_fermionCreate_of_ne (fun h ↦ hjm (e.injective (Prod.mk.inj h).2)), map_neg,
        fermionCreate_swap τ (σ m) (e j) (e m), neg_neg, ih hnd.2 hjtl]
      split_ifs with hσ
      · rw [singleOccList_cons, Function.update_of_ne hjm.symm]
      · exact map_zero _

/-- Action of a single-site spin bilinear `ψ_τ†(e j) ψ_ρ(e j)` on `singleOccState e σ`. -/
theorem fermionCreate_fermionAnnih_singleOccState (σ : Fin (Fintype.card X) → Fin 2)
    (τ ρ : Fin 2) (j : Fin (Fintype.card X)) :
    fermionCreate τ (e j) (fermionAnnih ρ (e j) (singleOccState e σ)) =
      if σ j = ρ then singleOccState e (Function.update σ j τ) else 0 := by
  rw [singleOccState_eq_singleOccList, singleOccState_eq_singleOccList]
  exact fermionCreate_fermionAnnih_singleOccList e σ τ ρ (List.nodup_finRange _)
    (List.mem_finRange j)

private lemma fermionNumber_singleOccState (σ : Fin (Fintype.card X) → Fin 2)
    (τ : Fin 2) (j : Fin (Fintype.card X)) :
    fermionNumber τ (e j) (singleOccState e σ) = if σ j = τ then singleOccState e σ else 0 := by
  rw [fermionNumber_def, LinearMap.comp_apply, fermionCreate_fermionAnnih_singleOccState]
  split_ifs with h
  · rw [← h, Function.update_eq_self]
  · rfl

private lemma spinHopping_spinHopping_singleOccState (σ : Fin (Fintype.card X) → Fin 2)
    {i j : Fin (Fintype.card X)} (hij : i ≠ j) :
    spinHopping (e j) (e i) (spinHopping (e i) (e j) (singleOccState e σ)) =
      singleOccState e σ - singleOccState e (σ ∘ Equiv.swap i j) := by
  have hxy : e i ≠ e j := e.injective.ne hij
  have hsame (ρ : Fin 2) (v : SpinFermionFock X) :
      fermionCreate ρ (e j) (fermionAnnih ρ (e i) (fermionCreate ρ (e i) (fermionAnnih ρ (e j) v)))
        = fermionNumber ρ (e j) v - fermionNumber ρ (e i) (fermionNumber ρ (e j) v) := by
    rw [fermionAnnih_fermionCreate_same, map_sub]; congr 1
    · rw [fermionNumber_def, LinearMap.comp_apply]
    · rw [fermionCreate_swap ρ ρ (e j) (e i),
        fermionCreate_fermionAnnih_of_ne (fun h ↦ hxy (Prod.mk.inj h).2)]
      simp only [map_neg, neg_neg, fermionNumber_def, LinearMap.comp_apply]
  have hdiff (τ ρ : Fin 2) (hτρ : τ ≠ ρ) (v : SpinFermionFock X) :
      fermionCreate τ (e j) (fermionAnnih τ (e i) (fermionCreate ρ (e i) (fermionAnnih ρ (e j) v)))
        = -fermionCreate ρ (e i) (fermionAnnih τ (e i)
            (fermionCreate τ (e j) (fermionAnnih ρ (e j) v))) := by
    rw [fermionAnnih_fermionCreate_of_ne (fun h ↦ hτρ (Prod.mk.inj h).1), map_neg,
      fermionCreate_swap τ ρ (e j) (e i), neg_neg,
      fermionCreate_fermionAnnih_of_ne (fun h ↦ hxy (Prod.mk.inj h).2), map_neg]
  have hswap_eq (h : σ i = σ j) : σ ∘ Equiv.swap i j = σ := by
    funext m; simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
  have hupd_eq : Function.update (Function.update σ j (σ i)) i (σ j) = σ ∘ Equiv.swap i j := by
    funext m; simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [spinHopping_apply (e j) (e i), Fin.sum_univ_two, spinHopping_apply (e i) (e j),
    Fin.sum_univ_two]
  simp only [map_add, hsame 0, hsame 1, hdiff 0 1 (by decide), hdiff 1 0 (by decide)]
  rcases fin2_cases (σ i) with hi | hi <;> rcases fin2_cases (σ j) with hj | hj <;>
    rw [hi, hj] at hupd_eq <;>
    simp [fermionNumber_singleOccState, fermionCreate_fermionAnnih_singleOccState,
      Function.update_of_ne hij, hi, hj, hswap_eq, hupd_eq] <;> abel

/-- Unnormalized symmetric Dicke vector on `SpinFermionFock X` with `k` spin-`1` (`↓`) and
`|X| - k` spin-`0` (`↑`) electrons. -/
noncomputable def unnormDickeState (k : Fin (Fintype.card X + 1)) : SpinFermionFock X :=
  ∑ σ ∈ Finset.univ.filter
    (fun σ : Fin (Fintype.card X) → Fin 2 ↦ (Finset.univ.filter (fun j ↦ σ j = 1)).card = k.1),
    singleOccState e σ

theorem unnormDickeState_def (k : Fin (Fintype.card X + 1)) :
    unnormDickeState e k = ∑ σ ∈ Finset.univ.filter
      (fun σ : Fin (Fintype.card X) → Fin 2 ↦ (Finset.univ.filter (fun j ↦ σ j = 1)).card = k.1),
      singleOccState e σ := (rfl)

/-- `𝔰𝔩₂`-normalized symmetric Dicke basis vector `((|X|).choose k)⁻¹ • unnormDickeState e k`,
matching the standard `TauCeti.Sl2Std` ladder normalization. -/
noncomputable def sl2DickeBasisVec (k : Fin (Fintype.card X + 1)) : SpinFermionFock X :=
  ((Nat.choose (Fintype.card X) k.1 : ℂ))⁻¹ • unnormDickeState e k

theorem sl2DickeBasisVec_def (k : Fin (Fintype.card X + 1)) :
    sl2DickeBasisVec e k = ((Nat.choose (Fintype.card X) k.1 : ℂ))⁻¹ • unnormDickeState e k := (rfl)

/-- `L²`-normalized symmetric Dicke vector
`(Real.sqrt ((|X|).choose k))⁻¹ • unnormDickeState e k`. -/
noncomputable def orthonormalDickeVec (k : Fin (Fintype.card X + 1)) : SpinFermionFock X :=
  ((Real.sqrt (Nat.choose (Fintype.card X) k.1 : ℝ) : ℝ) : ℂ)⁻¹ • unnormDickeState e k

theorem orthonormalDickeVec_def (k : Fin (Fintype.card X + 1)) :
    orthonormalDickeVec e k =
      ((Real.sqrt (Nat.choose (Fintype.card X) k.1 : ℝ) : ℝ) : ℂ)⁻¹ • unnormDickeState e k := (rfl)

/-- Highest-weight polarization of `unnormDickeState e 0`: all electrons have spin `0` (`↑`). -/
@[simp]
theorem unnormDickeState_zero : unnormDickeState e 0 = singleOccState e (fun _ ↦ 0) := by
  rw [unnormDickeState_def, Fin.val_zero]
  refine Finset.sum_eq_single (fun _ ↦ 0) (fun σ hσ hne ↦ ?_) (fun h ↦ False.elim (h (by simp)))
  have hc0 := Finset.card_eq_zero.mp (Finset.mem_filter.mp hσ).2
  refine False.elim (hne (funext fun j ↦ (fin2_cases (σ j)).resolve_right fun hj ↦
    Finset.notMem_empty j (hc0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))

/-- Highest-weight polarization of `sl2DickeBasisVec e 0`. -/
@[simp]
theorem sl2DickeBasisVec_zero : sl2DickeBasisVec e 0 = singleOccState e (fun _ ↦ 0) := by
  rw [sl2DickeBasisVec_def, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, inv_one,
    one_smul, unnormDickeState_zero]

/-- Highest-weight polarization of `orthonormalDickeVec e 0`. -/
@[simp]
theorem orthonormalDickeVec_zero : orthonormalDickeVec e 0 = singleOccState e (fun _ ↦ 0) := by
  rw [orthonormalDickeVec_def, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_smul, unnormDickeState_zero]

/-- Inner product and squared norm of unnormalized Dicke states:
`⟪unnormDickeState e k, unnormDickeState e k'⟫ = δ_{k,k'} (|X|).choose k`. -/
theorem inner_unnormDickeState (k k' : Fin (Fintype.card X + 1)) :
    ⟪unnormDickeState e k, unnormDickeState e k'⟫_ℂ =
      if k = k' then (Nat.choose (Fintype.card X) k.1 : ℂ) else 0 := by
  rw [unnormDickeState_def, unnormDickeState_def]
  change ⟪∑ σ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e σ,
    ∑ τ ∈ dickeConfigs (Fintype.card X) k'.1, singleOccState e τ⟫_ℂ = _
  rw [sum_inner]; simp_rw [inner_sum, inner_singleOccState]
  by_cases hkk : k = k'
  · subst hkk; rw [ite_eq_left rfl, ← card_dickeConfigs]
    trans ∑ _σ ∈ dickeConfigs (Fintype.card X) k.1, (1 : ℂ)
    · exact Finset.sum_congr rfl fun σ hσ ↦ by
        rw [Finset.sum_eq_single σ (fun τ _ hτσ ↦ ite_eq_right hτσ.symm)
          (fun h ↦ absurd hσ h), ite_eq_left rfl]
    · simp
  · rw [ite_eq_right hkk]
    refine Finset.sum_eq_zero fun σ hσ ↦ Finset.sum_eq_zero fun τ hτ ↦ ite_eq_right fun hστ ↦ ?_
    subst hστ
    exact hkk (Fin.ext ((Finset.mem_filter.mp hσ).2.symm.trans (Finset.mem_filter.mp hτ).2))

/-- Orthonormality inner-product formula for `orthonormalDickeVec e`. -/
theorem inner_orthonormalDickeVec (k k' : Fin (Fintype.card X + 1)) :
    ⟪orthonormalDickeVec e k, orthonormalDickeVec e k'⟫_ℂ = if k = k' then 1 else 0 := by
  rw [orthonormalDickeVec_def, orthonormalDickeVec_def, inner_smul_left, inner_smul_right,
    inner_unnormDickeState]
  split_ifs with hkk
  · subst hkk
    have hpos : (0 : ℝ) < (Nat.choose (Fintype.card X) k.1 : ℝ) := by
      exact_mod_cast choose_pos_of_fin k
    rw [map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast, inv_mul_cancel₀ (choose_cast_ne_zero k)]
  · simp

/-- The `|X| + 1` vectors `orthonormalDickeVec e` are orthonormal in `SpinFermionFock X`. -/
theorem orthonormal_orthonormalDickeVec : Orthonormal ℂ (orthonormalDickeVec e) :=
  orthonormal_iff_ite.mpr (inner_orthonormalDickeVec e)

@[simp]
theorem norm_orthonormalDickeVec (k : Fin (Fintype.card X + 1)) :
    ‖orthonormalDickeVec e k‖ = 1 := (orthonormal_orthonormalDickeVec e).1 k

/-- Every unnormalized Dicke vector lies in `suNSingletSubspace X`. -/
theorem unnormDickeState_mem_suNSingletSubspace (k : Fin (Fintype.card X + 1)) :
    unnormDickeState e k ∈ suNSingletSubspace X := by
  rw [mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hij : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
    have hsq : spinHopping (e (e.symm y)) (e (e.symm x))
        (spinHopping (e (e.symm x)) (e (e.symm y)) (unnormDickeState e k)) = 0 := by
      rw [unnormDickeState_def]
      change spinHopping _ _ (spinHopping _ _
        (∑ σ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e σ)) = 0
      rw [map_sum, map_sum]
      simp_rw [spinHopping_spinHopping_singleOccState e _ hij, Finset.sum_sub_distrib, sub_eq_zero]
      exact (Finset.sum_nbij' (fun σ ↦ σ ∘ Equiv.swap (e.symm x) (e.symm y))
        (fun σ ↦ σ ∘ Equiv.swap (e.symm x) (e.symm y))
        (fun _ hσ ↦ swap_mem_dickeConfigs hσ _ _) (fun _ hσ ↦ swap_mem_dickeConfigs hσ _ _)
        (fun _ _ ↦ by funext m; simp) (fun _ _ ↦ by funext m; simp) (fun _ _ ↦ rfl)).symm
    refine inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_
    rw [← LinearMap.adjoint_inner_right, adjoint_spinHopping, hsq, inner_zero_right]
  · rw [unnormDickeState_def, map_sum]
    exact Finset.sum_eq_zero fun σ _ ↦ siteChargeDensity_singleOccState e σ x

/-- Every `𝔰𝔩₂`-normalized Dicke vector lies in `suNSingletSubspace X`. -/
theorem sl2DickeBasisVec_mem_suNSingletSubspace (k : Fin (Fintype.card X + 1)) :
    sl2DickeBasisVec e k ∈ suNSingletSubspace X :=
  (suNSingletSubspace X).smul_mem _ (unnormDickeState_mem_suNSingletSubspace e k)

/-- Every `L²`-normalized Dicke vector lies in `suNSingletSubspace X`. -/
theorem orthonormalDickeVec_mem_suNSingletSubspace (k : Fin (Fintype.card X + 1)) :
    orthonormalDickeVec e k ∈ suNSingletSubspace X :=
  (suNSingletSubspace X).smul_mem _ (unnormDickeState_mem_suNSingletSubspace e k)

/-- Coordinate expansion of any state in `suNSingletSubspace X` along `sl2DickeBasisVec e`. -/
theorem eq_sum_sl2DickeBasisVec_of_mem_suNSingletSubspace {F : SpinFermionFock X}
    (hF : F ∈ suNSingletSubspace X) :
    F = ∑ k : Fin (Fintype.card X + 1), ⟪unnormDickeState e k, F⟫_ℂ • sl2DickeBasisVec e k := by
  obtain ⟨hoff, hrho⟩ := mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero.mp hF
  let c : (Fin (Fintype.card X) → Fin 2) → ℂ := fun σ ↦ ⟪singleOccState e σ, F⟫_ℂ
  have hF_exp : F = ∑ σ, c σ • singleOccState e σ :=
    eq_sum_singleOccState_of_siteChargeDensity_eq_zero e hrho
  have hc_swap : ∀ (σ : Fin (Fintype.card X) → Fin 2) (i j : Fin (Fintype.card X)),
      c (σ ∘ Equiv.swap i j) = c σ := fun σ i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    have h0 : spinHopping (e j) (e i) (spinHopping (e i) (e j) F) = 0 := by
      rw [hoff (e i) (e j) (e.injective.ne hij), map_zero]
    rw [hF_exp, map_sum, map_sum] at h0
    simp_rw [map_smul, spinHopping_spinHopping_singleOccState e _ hij] at h0
    have hinner := congrArg (fun w ↦ ⟪singleOccState e σ, w⟫_ℂ) h0
    simp only [inner_zero_right, inner_sum, inner_smul_right, inner_sub_right,
      inner_singleOccState] at hinner
    have hsum1 : (∑ τ, c τ * ((if σ = τ then (1 : ℂ) else 0) -
        if σ = τ ∘ Equiv.swap i j then 1 else 0)) = c σ - c (σ ∘ Equiv.swap i j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
      · rw [Finset.sum_eq_single σ (fun τ _ hτσ ↦ by rw [ite_eq_right hτσ.symm, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
      · rw [Finset.sum_eq_single (σ ∘ Equiv.swap i j) (fun τ _ hτ ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (by funext m; simp), mul_one]
        rw [ite_eq_right (fun h ↦ hτ ?_), mul_zero]
        funext m; have hm := congrFun h (Equiv.swap i j m)
        rw [Function.comp_apply, Equiv.swap_apply_self] at hm; exact hm.symm
    exact (sub_eq_zero.mp (hsum1.symm.trans hinner)).symm
  have hc_const : ∀ (k : Fin (Fintype.card X + 1)) (σ : Fin (Fintype.card X) → Fin 2),
      σ ∈ dickeConfigs (Fintype.card X) k.1 →
      c σ = ((Nat.choose (Fintype.card X) k.1 : ℂ))⁻¹ * ⟪unnormDickeState e k, F⟫_ℂ :=
    fun k σ hσ ↦ by
      have hunn : ⟪unnormDickeState e k, F⟫_ℂ = (Nat.choose (Fintype.card X) k.1 : ℂ) * c σ := by
        rw [unnormDickeState_def]
        change ⟪∑ τ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e τ, F⟫_ℂ = _
        rw [sum_inner]
        trans ∑ _τ ∈ dickeConfigs (Fintype.card X) k.1, c σ
        · exact Finset.sum_congr rfl fun τ hτ ↦ eq_of_swap_invariant_of_card_eq hc_swap _ τ σ rfl
            ((Finset.mem_filter.mp hτ).2.trans (Finset.mem_filter.mp hσ).2.symm)
        · rw [Finset.sum_const, card_dickeConfigs, nsmul_eq_mul]
      rw [hunn, inv_mul_cancel_left₀ (choose_cast_ne_zero k)]
  let wt : (Fin (Fintype.card X) → Fin 2) → Fin (Fintype.card X + 1) := fun σ ↦
    ⟨(Finset.univ.filter fun j ↦ σ j = 1).card,
      Nat.lt_succ_of_le ((Finset.card_le_card (Finset.subset_univ _)).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin]))⟩
  conv_lhs => rw [hF_exp]
  rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Finset.univ.filter fun σ ↦ wt σ = k) = dickeConfigs (Fintype.card X) k.1 by
    ext σ; simp [wt, dickeConfigs, Fin.ext_iff],
    Finset.sum_congr rfl fun σ hσ ↦ by rw [hc_const k σ hσ],
    ← Finset.smul_sum, mul_comm, mul_smul, sl2DickeBasisVec_def, unnormDickeState_def]; rfl

/-- **Complete classification of `suNSingletSubspace X`**: a vector `F : SpinFermionFock X` lies in
the half-filled `𝔰𝔲(N)`-singlet subspace if and only if it belongs to the complex span of the
`𝔰𝔩₂`-normalized symmetric Dicke vectors `sl2DickeBasisVec e`. -/
theorem mem_suNSingletSubspace_iff_mem_span_sl2DickeBasisVec {F : SpinFermionFock X} :
    F ∈ suNSingletSubspace X ↔ F ∈ Submodule.span ℂ (Set.range (sl2DickeBasisVec e)) := by
  refine ⟨fun hF ↦ ?_, fun h ↦
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (sl2DickeBasisVec_mem_suNSingletSubspace e)) h⟩
  rw [eq_sum_sl2DickeBasisVec_of_mem_suNSingletSubspace e hF]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The complex span of `sl2DickeBasisVec e` equals `suNSingletSubspace X`. -/
theorem span_sl2DickeBasisVec_eq_suNSingletSubspace :
    Submodule.span ℂ (Set.range (sl2DickeBasisVec e)) = suNSingletSubspace X :=
  Submodule.ext fun _ ↦ (mem_suNSingletSubspace_iff_mem_span_sl2DickeBasisVec e).symm

private lemma eq_sum_dicke_subtype (u : suNSingletSubspace X) :
    u = ∑ k : Fin (Fintype.card X + 1), ⟪unnormDickeState e k, (u : SpinFermionFock X)⟫_ℂ •
      (⟨sl2DickeBasisVec e k, sl2DickeBasisVec_mem_suNSingletSubspace e k⟩ :
        suNSingletSubspace X) :=
  Subtype.ext (by simpa using eq_sum_sl2DickeBasisVec_of_mem_suNSingletSubspace e u.2)

/-- Linear basis of `suNSingletSubspace X` given by `sl2DickeBasisVec e k`. -/
noncomputable def dickeBasis : Module.Basis (Fin (Fintype.card X + 1)) ℂ (suNSingletSubspace X) :=
  Module.Basis.mk
    (v := fun k ↦ ⟨sl2DickeBasisVec e k, sl2DickeBasisVec_mem_suNSingletSubspace e k⟩)
    (Fintype.linearIndependent_iff.mpr fun g hg k₀ ↦ by
      have hinn := congrArg (fun w ↦ ⟪unnormDickeState e k₀, w⟫_ℂ)
        (show ∑ k, g k • sl2DickeBasisVec e k = 0 by simpa using congrArg Subtype.val hg)
      rw [inner_zero_right, inner_sum] at hinn
      have hterm (k : Fin (Fintype.card X + 1)) :
          ⟪unnormDickeState e k₀, g k • sl2DickeBasisVec e k⟫_ℂ = if k₀ = k then g k else 0 := by
        rw [sl2DickeBasisVec_def, smul_smul, inner_smul_right, inner_unnormDickeState]
        split_ifs with hk
        · subst hk; exact inv_mul_cancel_right₀ (choose_cast_ne_zero k₀) (g k₀)
        · simp
      simp_rw [hterm] at hinn
      rwa [Finset.sum_eq_single k₀ (fun k _ hk ↦ ite_eq_right hk.symm)
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl] at hinn)
    (fun u _ ↦ eq_sum_dicke_subtype e u ▸
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp]
theorem dickeBasis_apply (k : Fin (Fintype.card X + 1)) :
    dickeBasis e k = ⟨sl2DickeBasisVec e k, sl2DickeBasisVec_mem_suNSingletSubspace e k⟩ := by
  rw [dickeBasis, Module.Basis.mk_apply]

/-- Orthonormal Hilbert-space basis of `suNSingletSubspace X` given by `orthonormalDickeVec e k`. -/
noncomputable def orthonormalDickeBasis :
    OrthonormalBasis (Fin (Fintype.card X + 1)) ℂ (suNSingletSubspace X) :=
  let w : Fin (Fintype.card X + 1) → suNSingletSubspace X :=
    fun k ↦ ⟨orthonormalDickeVec e k, orthonormalDickeVec_mem_suNSingletSubspace e k⟩
  OrthonormalBasis.mk (orthonormal_iff_ite.mpr fun k k' ↦ inner_orthonormalDickeVec e k k')
    (fun u _ ↦ by
      rw [eq_sum_dicke_subtype e u]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      have hpos : (0 : ℝ) < (Nat.choose (Fintype.card X) k.1 : ℝ) := by
        exact_mod_cast choose_pos_of_fin k
      have hne : ((Real.sqrt (Nat.choose (Fintype.card X) k.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      rw [show (⟨sl2DickeBasisVec e k, sl2DickeBasisVec_mem_suNSingletSubspace e k⟩ :
            suNSingletSubspace X) = (((Nat.choose (Fintype.card X) k.1 : ℂ))⁻¹ *
              ((Real.sqrt (Nat.choose (Fintype.card X) k.1 : ℝ) : ℝ) : ℂ)) • w k from
        Subtype.ext (by simp [w, sl2DickeBasisVec_def, orthonormalDickeVec_def, smul_smul, hne])]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp]
theorem orthonormalDickeBasis_apply (k : Fin (Fintype.card X + 1)) :
    orthonormalDickeBasis e k =
      ⟨orthonormalDickeVec e k, orthonormalDickeVec_mem_suNSingletSubspace e k⟩ := by
  rw [orthonormalDickeBasis, OrthonormalBasis.coe_mk]

/-- **Spin-raising action on `sl2DickeBasisVec`**:
`(∑ x : X, ψ_0†(x) ψ_1(x)) (sl2DickeBasisVec e k) = k • sl2DickeBasisVec e (k - 1)` for `k > 0`,
and `0` at highest weight `k = 0`. -/
theorem sum_fermionCreate_zero_fermionAnnih_one_sl2DickeBasisVec (k : Fin (Fintype.card X + 1)) :
    (∑ x : X, fermionCreate 0 x (fermionAnnih 1 x (sl2DickeBasisVec e k))) =
      if hk : 0 < k.1 then (k.1 : ℂ) • sl2DickeBasisVec e ⟨k.1 - 1, by omega⟩ else 0 := by
  rw [← e.sum_comp]
  by_cases hk : 0 < k.1
  · rw [dite_eq_left hk]; set m := k.1 - 1; have hkm : k.1 = m + 1 := by omega
    have hunn : (∑ j, fermionCreate 0 (e j) (fermionAnnih 1 (e j) (unnormDickeState e k))) =
        ((Fintype.card X - m : ℕ) : ℂ) • unnormDickeState e ⟨m, by omega⟩ := by
      rw [unnormDickeState_def, unnormDickeState_def]
      change (∑ j, fermionCreate 0 (e j) (fermionAnnih 1 (e j)
          (∑ σ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e σ))) =
        ((Fintype.card X - m : ℕ) : ℂ) • ∑ τ ∈ dickeConfigs (Fintype.card X) m, singleOccState e τ
      simp_rw [map_sum, fermionCreate_fermionAnnih_singleOccState]
      rw [Finset.sum_comm, hkm, ← Finset.sum_product', ← Finset.sum_filter,
        sum_dickeConfigs_flip_eq (fun _ τ _ ↦ singleOccState e τ),
        Finset.sum_filter, Finset.sum_product, Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_; dsimp only
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_eq_zero_of_mem_dickeConfigs hτ,
        Nat.cast_smul_eq_nsmul]
    simp_rw [sl2DickeBasisVec_def, map_smul, ← Finset.smul_sum]
    rw [hunn, smul_smul, smul_smul]; congr 1
    refine inv_mul_eq_mul_inv (choose_cast_ne_zero k) (choose_cast_ne_zero ⟨m, by omega⟩) ?_
    rw [hkm]; exact_mod_cast Nat.choose_succ_right_eq (Fintype.card X) m
  · rw [dite_eq_right hk, show k = 0 from Fin.ext (by rw [Fin.val_zero]; omega),
      sl2DickeBasisVec_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [fermionCreate_fermionAnnih_singleOccState, ite_eq_right (by decide)]

/-- **Spin-lowering action on `sl2DickeBasisVec`**:
`(∑ x : X, ψ_1†(x) ψ_0(x)) (sl2DickeBasisVec e k) = (|X| - k) • sl2DickeBasisVec e (k + 1)` for
`k < |X|`, and `0` at lowest weight `k = |X|`. -/
theorem sum_fermionCreate_one_fermionAnnih_zero_sl2DickeBasisVec (k : Fin (Fintype.card X + 1)) :
    (∑ x : X, fermionCreate 1 x (fermionAnnih 0 x (sl2DickeBasisVec e k))) =
      if hk : k.1 < Fintype.card X then
        ((Fintype.card X - k.1 : ℕ) : ℂ) • sl2DickeBasisVec e ⟨k.1 + 1, by omega⟩
      else 0 := by
  rw [← e.sum_comp]
  by_cases hk : k.1 < Fintype.card X
  · rw [dite_eq_left hk]
    have hunn : (∑ j, fermionCreate 1 (e j) (fermionAnnih 0 (e j) (unnormDickeState e k))) =
        ((k.1 + 1 : ℕ) : ℂ) • unnormDickeState e ⟨k.1 + 1, by omega⟩ := by
      rw [unnormDickeState_def, unnormDickeState_def]
      change (∑ j, fermionCreate 1 (e j) (fermionAnnih 0 (e j)
          (∑ τ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e τ))) =
        ((k.1 + 1 : ℕ) : ℂ) • ∑ σ ∈ dickeConfigs (Fintype.card X) (k.1 + 1), singleOccState e σ
      simp_rw [map_sum, fermionCreate_fermionAnnih_singleOccState]
      rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter,
        ← sum_dickeConfigs_flip_eq (fun σ _ _ ↦ singleOccState e σ),
        Finset.sum_filter, Finset.sum_product, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_; dsimp only
      rw [← Finset.sum_filter, Finset.sum_const, (Finset.mem_filter.mp hσ).2,
        Nat.cast_smul_eq_nsmul]
    simp_rw [sl2DickeBasisVec_def, map_smul, ← Finset.smul_sum]
    rw [hunn, smul_smul, smul_smul]; congr 1
    refine inv_mul_eq_mul_inv (choose_cast_ne_zero k) (choose_cast_ne_zero ⟨k.1 + 1, by omega⟩) ?_
    exact_mod_cast (Nat.choose_succ_right_eq (Fintype.card X) k.1).symm
  · rw [dite_eq_right hk]; have hkN : k.1 = Fintype.card X := by omega
    simp_rw [sl2DickeBasisVec_def, map_smul, ← Finset.smul_sum]
    suffices h0 : (∑ j, fermionCreate 1 (e j) (fermionAnnih 0 (e j) (unnormDickeState e k))) = 0 by
      rw [h0, smul_zero]
    rw [unnormDickeState_def]; simp_rw [map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ hσ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have huniv : (Finset.univ.filter fun m ↦ σ m = 1) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simp [(Finset.mem_filter.mp hσ).2, hkN, Fintype.card_fin])
    have hj_mem : j ∈ (Finset.univ : Finset (Fin (Fintype.card X))) := Finset.mem_univ j
    rw [← huniv] at hj_mem
    rw [fermionCreate_fermionAnnih_singleOccState,
      ite_eq_right (by rw [(Finset.mem_filter.mp hj_mem).2]; decide)]

/-- **Spin-Cartan action on `sl2DickeBasisVec`**:
`(∑ x : X, (fermionNumber 0 x - fermionNumber 1 x)) (sl2DickeBasisVec e k) =
  (|X| - 2k) • sl2DickeBasisVec e k`. -/
theorem sum_fermionNumber_sub_sl2DickeBasisVec (k : Fin (Fintype.card X + 1)) :
    (∑ x : X, (fermionNumber 0 x - fermionNumber 1 x) (sl2DickeBasisVec e k)) =
      ((Fintype.card X : ℂ) - 2 * (k.1 : ℂ)) • sl2DickeBasisVec e k := by
  rw [← e.sum_comp]
  simp_rw [sl2DickeBasisVec_def, map_smul, ← Finset.smul_sum]
  rw [smul_comm]; congr 1; rw [unnormDickeState_def]
  change (∑ j, (fermionNumber 0 (e j) - fermionNumber 1 (e j))
      (∑ σ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e σ)) =
    ((Fintype.card X : ℂ) - 2 * (k.1 : ℂ)) •
      ∑ σ ∈ dickeConfigs (Fintype.card X) k.1, singleOccState e σ
  simp_rw [map_sum]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hterm (j : Fin (Fintype.card X)) :
      (fermionNumber 0 (e j) - fermionNumber 1 (e j)) (singleOccState e σ) =
        ((if σ j = 0 then (1 : ℂ) else 0) - if σ j = 1 then 1 else 0) • singleOccState e σ := by
    rw [LinearMap.sub_apply, fermionNumber_singleOccState, fermionNumber_singleOccState, sub_smul]
    congr 1 <;> split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_smul, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    card_filter_eq_zero_of_mem_dickeConfigs hσ, (Finset.mem_filter.mp hσ).2]
  congr 1; simp [Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]; ring

end DickeBasis

/-- **Dimension of the half-filled `𝔰𝔲(N)`-singlet subspace**:
`Module.finrank ℂ (suNSingletSubspace X) = Fintype.card X + 1`. -/
@[simp]
theorem finrank_suNSingletSubspace (X : Type*) [Fintype X] :
    Module.finrank ℂ (suNSingletSubspace X) = Fintype.card X + 1 := by
  rw [Module.finrank_eq_card_basis (dickeBasis (Fintype.equivFin X).symm), Fintype.card_fin]


end Papers.arxiv_2211_09282
