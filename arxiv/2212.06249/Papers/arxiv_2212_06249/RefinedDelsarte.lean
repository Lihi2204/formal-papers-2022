module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06249.RefinedClosure
public import Papers.arxiv_2212_06249.ZetaRavagnani

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Single-Slot Delsarte and Ravagnani Refined Identities

This module establishes the single-slot refined identities in Sections 5–6 (`sec:zetaR`,
`sec:refined`) of Giuseppe Cotardo, *Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under
standard Lean axioms:

* Second single-slot Ravagnani Möbius relation `thm:BaWbcl`(2) when $|\delta_1| = 1$.
* Characterization of unique active Delsarte coordinate (`r = 2 ∧ firstDim dims < lastDim dims`)
  and equivalence with inf-closure of `delsarteAnticodes`.
* Bridge theorem comparing `.D` and `.R` refined invariants when families and predicates agree.
* Single-slot Delsarte theorems `thm:BaWbcl`(1)–(2), `prop:WclB`, and `prop:varphicl`.
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

/-! ### Private Helpers -/

private lemma hr0_of_dims {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) : 0 < r :=
  lt_of_lt_of_le (by decide) (isTensorDims_iff.mp h).1

private lemma dims_pos {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) (i : Fin r) :
    0 < dims i :=
  lt_of_lt_of_le (by decide) ((isTensorDims_iff.mp h).2.1.trans ((isTensorDims_iff.mp h).2.2.1 i))

private lemma one_lt_card_rat (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℚ) < (Fintype.card Fq : ℚ) := by
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq)

private lemma nLatCl_nonneg {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} (ha : a ∈ nLatCl dims)
    (i : Fin r) : 0 ≤ a i :=
  le_trans (by decide) (mem_nLatCl_iff.mp ha i).1

private lemma slotTuple_map_self {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r)
    (h : dims i = dims i) (W : Submodule Fq (Fin (dims i) → Fq)) :
    W.map (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = W := by
  rw [show (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = LinearMap.id from by
    ext _ _; simp, Submodule.map_id]

private lemma slotAnticode_bot_eq {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r) :
    slotAnticode (Fq := Fq) (dims := dims) i ⊥ = ⊥ :=
  (slotAnticode_def i _).trans
    (closureSubspace_eq_bot_iff.mpr ⟨i, by rw [dite_eq_left rfl, Submodule.map_bot]⟩)

private lemma slotAnticode_inj {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < dims j) (i : Fin r) :
    Function.Injective (slotAnticode (Fq := Fq) (dims := dims) i) := fun _ _ h ↦ le_antisymm
  ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.le)
  ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.ge)

private lemma qBinom_inv_int {q : ℚ} (hq : 1 < q) {N : ℕ} {b' b : ℤ}
    (hb'0 : 0 ≤ b') (hb'b : b' ≤ b) (hbN : b ≤ (N : ℤ)) :
    (∑ x ∈ Finset.Icc b' b, (qBinom q (N - b'.toNat) (x - b').toNat : ℚ) *
        ((-1 : ℚ) ^ (b - x).toNat * q ^ ((b - x).toNat.choose 2) *
          qBinom q (N - x.toNat) (b - x).toNat)) = if b' = b then 1 else 0 := by
  let B' := b'.toNat; let B := b.toNat; let m := B - B'
  have hBN : B ≤ N := by zify; rw [Int.toNat_of_nonneg (hb'0.trans hb'b)]; exact hbN
  have hsum : (∑ x ∈ Finset.Icc b' b, (qBinom q (N - B') (x - b').toNat : ℚ) *
        ((-1 : ℚ) ^ (b - x).toNat * q ^ ((b - x).toNat.choose 2) *
          qBinom q (N - x.toNat) (b - x).toNat)) =
      qBinom q (N - B') m * ∑ s ∈ Finset.range (m + 1), qBinom q m s *
        (-1 : ℚ) ^ s * q ^ (s.choose 2) * (1 : ℚ) ^ (m - s) * (1 : ℚ) ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun x _ ↦ (b - x).toNat)
      (fun x hx ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hx with ⟨_, _⟩; omega))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rcases Finset.mem_Icc.mp hx₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hx₂ with ⟨_, _⟩; omega)
      (fun s hs ↦ ⟨b - (s : ℤ), Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hs; omega,
        by omega⟩, by omega⟩) fun x hx ↦ by
      rcases Finset.mem_Icc.mp hx with ⟨_, _⟩; set s := (b - x).toNat
      have hxN : x.toNat = B - s := by omega
      have h1 := qBinom_symm q (by omega : m - s ≤ N - B')
      have h2 := qBinom_symm q (by omega : s ≤ N - x.toNat)
      have h3 := qBinom_rat_mul_qBinom hq (by omega : N - B ≤ N - B + s)
        (by omega : N - B + s ≤ N - B')
      have h4 := qBinom_symm q (by omega : m ≤ N - B')
      rw [show N - B' - (m - s) = N - (B - s) by omega] at h1
      rw [show N - x.toNat - s = N - B by omega, hxN] at h2
      rw [show N - B' - (N - B) = m by omega, show N - B + s - (N - B) = s by omega,
        show N - B + s = N - (B - s) by omega] at h3
      rw [show N - B' - m = N - B by omega] at h4
      rw [show (x - b').toNat = m - s by omega, hxN, one_pow, one_pow, mul_one, mul_one,
        ← h1, ← h2, ← h4]
      linear_combination (-1 : ℚ) ^ s * q ^ (s.choose 2) * h3
  rw [hsum, sum_qBinom_neg_one_pow_mul q 1 1 m]; rcases eq_or_ne b' b with rfl | hne
  · simp [m, B', B]
  · rw [ite_eq_right hne, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < m))
      (by simp), mul_zero]

/-! ### 1. Second Single-Slot Ravagnani Möbius Relation (`thm:BaWbcl`(2), $|\delta_1| = 1$) -/

/-- Second single-slot Ravagnani refined Möbius relation (`thm:BaWbcl`(2) when $|\delta_1| = 1$). -/
theorem refinedWeightDist_R_eq_sum_refinedBinomMoment_of_card_eq_one {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hδ1 : (firstDeltaSet dims).card = 1) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    {b : ZTuple r} (hb : b ∈ insert (zeroTuple r) (nLatR dims)) :
    refinedWeightDist .R C j b =
      ∑ a' ∈ (nLatR dims).filter (· ≤ b),
        refinedBinomMoment .R C j a' *
          ∏ i : Fin r,
            ((-1 : ℚ) ^ ((b i - a' i).toNat) *
              (Fintype.card Fq : ℚ) ^ (((b i - a' i).toNat).choose 2) *
              (qBinom (Fintype.card Fq) (dims i - (a' i).toNat) ((b i - a' i).toNat) : ℚ)) := by
  classical
  have hr0 := hr0_of_dims hdims; have hq1 := one_lt_card_rat Fq
  rcases Finset.mem_insert.mp hb with rfl | hbR
  · rw [refinedWeightDist_def, refinedAnticodesOfDist_zeroTuple hdims .R, Finset.sum_singleton,
      weightDistAt_eq_zero_of_forall_ne _ C ⊥ j fun D hD hDj ↦ by
        have := Submodule.finrank_mono (hD.trans inf_le_right); rw [finrank_bot] at this; omega,
      Finset.filter_eq_empty_iff.mpr fun a ha hle ↦ by
        have h1 := (mem_nLatCl_iff.mp (mem_nLatR_iff.mp ha).1 ⟨0, hr0⟩).1
        have h0 : a ⟨0, hr0⟩ ≤ 0 := (hle ⟨0, hr0⟩).trans_eq (zeroTuple_apply _)
        exact absurd (h1.trans h0) (by decide),
      Finset.sum_empty]
  · symm
    have hbCl : b ∈ nLatCl dims := (mem_nLatR_iff.mp hbR).1
    have hbCl_i : ∀ i : Fin r, b i ≤ (dims i : ℤ) := fun i ↦ (mem_nLatCl_iff.mp hbCl i).2
    let K (i : Fin r) (x y : ℤ) : ℚ := (-1 : ℚ) ^ ((y - x).toNat) *
      (Fintype.card Fq : ℚ) ^ (((y - x).toNat).choose 2) *
      (qBinom (Fintype.card Fq) (dims i - x.toNat) ((y - x).toNat) : ℚ)
    have hsubst : (∑ a' ∈ (nLatR dims).filter (· ≤ b), refinedBinomMoment .R C j a' *
          ∏ i : Fin r, K i (a' i) (b i)) =
        ∑ a' ∈ (nLatR dims).filter (· ≤ b), ∑ b' ∈ (nLatR dims).filter (· ≤ a'),
          refinedWeightDist .R C j b' * ∏ i : Fin r,
            ((qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a' i - b' i).toNat) : ℚ) *
              K i (a' i) (b i)) := Finset.sum_congr rfl fun a' ha' ↦ by
      rw [refinedBinomMoment_R_eq_sum_refinedWeightDist_of_card_eq_one hdims hδ1 C hj
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp ha').1), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [hsubst, Finset.sum_comm' (t' := (nLatR dims).filter (· ≤ b))
      (s' := fun b' ↦ Fintype.piFinset fun i : Fin r ↦ Finset.Icc (b' i) (b i)) fun a' b' ↦ by
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, mem_nLatR_iff,
          mem_nLatCl_iff, inZLatR_iff, inZLatRAt_iff]
        constructor
        · rintro ⟨⟨_, ha'b⟩, ⟨⟨hb'cl, hb'R⟩, hb'a'⟩⟩
          exact ⟨fun i ↦ ⟨hb'a' i, ha'b i⟩, ⟨⟨hb'cl, hb'R⟩, fun i ↦ (hb'a' i).trans (ha'b i)⟩⟩
        · rintro ⟨hIcc, ⟨⟨hb'cl, i₀, hi₀, hall⟩, _⟩⟩
          refine ⟨⟨⟨fun i ↦ ⟨(hb'cl i).1.trans (hIcc i).1, (hIcc i).2.trans (hbCl_i i)⟩,
              i₀, hi₀, fun ℓ hℓ ↦ ?_⟩, fun i ↦ (hIcc i).2⟩, ⟨⟨hb'cl, i₀, hi₀, hall⟩,
              fun i ↦ (hIcc i).1⟩⟩
          · have hb'l := hall ℓ hℓ; have hbl := hbCl_i ℓ
            have h1 := (hIcc ℓ).1; have h2 := (hIcc ℓ).2; omega,
      Finset.sum_eq_single b]
    · have hself : (Fintype.piFinset fun i : Fin r ↦ Finset.Icc (b i) (b i)) = {b} := by
        ext x; simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ le_antisymm (h i).2 (h i).1, fun h i ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hself, Finset.sum_singleton]; simp [K]
    · intro b' hb' hne; rcases Finset.mem_filter.mp hb' with ⟨hb'R, hb'b⟩
      have hb'cl := (mem_nLatR_iff.mp hb'R).1
      rw [← Finset.mul_sum]; obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ hne (funext h)
      have hinv := qBinom_inv_int hq1 (nLatCl_nonneg hb'cl i₀) (hb'b i₀)
        (mem_nLatCl_iff.mp hbCl i₀).2
      rw [ite_eq_right hi₀, ← Finset.prod_univ_sum (t := fun i : Fin r ↦ Finset.Icc (b' i) (b i))
        (f := fun i x ↦ (qBinom (Fintype.card Fq) (dims i - (b' i).toNat)
          ((x - b' i).toNat) : ℚ) * K i x (b i))] at *
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa [K] using hinv), mul_zero]
    · intro hnot; simp [hbR] at hnot

/-! ### 2. Unique Active Delsarte Slot Characterization & Single-Slot `.D` Theorems -/

/-- Set of active Delsarte coordinate slots for ambient dimensions `dims`. -/
def activeDelsarteSlots {r : ℕ} (dims : Fin r → ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i : Fin r ↦
    i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card

theorem activeDelsarteSlots_def {r : ℕ} (dims : Fin r → ℕ) :
    activeDelsarteSlots dims =
      Finset.univ.filter fun i : Fin r ↦
        i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card := by
  rfl

@[simp]
theorem mem_activeDelsarteSlots_iff {r : ℕ} {dims : Fin r → ℕ} {i : Fin r} :
    i ∈ activeDelsarteSlots dims ↔
      i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card := by
  simp [activeDelsarteSlots]

/-- Under `IsTensorDims dims`, there is a unique active Delsarte slot if and only if
$r = 2$ and $n_1 < n_2$. -/
theorem activeDelsarteSlots_card_eq_one_iff {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) :
    (activeDelsarteSlots dims).card = 1 ↔ r = 2 ∧ firstDim dims < lastDim dims := by
  have hr2 := (isTensorDims_iff.mp hdims).1; have hr0 : 0 < r := by omega
  let Pmax := Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s
  constructor
  · intro hcard
    have hr_eq : r = 2 := by
      by_contra hne
      have hlt : (⟨0, hr0⟩ : Fin r) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
      have h1lt : 1 < (activeDelsarteSlots dims).card := Finset.one_lt_card.mpr
        ⟨⟨0, hr0⟩, mem_activeDelsarteSlots_iff.mpr (Or.inl (by dsimp; omega)),
         ⟨1, by omega⟩, mem_activeDelsarteSlots_iff.mpr (Or.inl (by dsimp; omega)), hlt⟩
      omega
    refine ⟨hr_eq, lt_of_le_of_ne ((isTensorDims_iff.mp hdims).2.2.1 ⟨r - 1, by omega⟩ |>.trans_eq
      (lastDim_of_pos dims hr0).symm) fun heq ↦ ?_⟩
    have h01 : (⟨0, hr0⟩ : Fin r) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have hm0 : (⟨0, hr0⟩ : Fin r) ∈ Pmax := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [← heq, firstDim_of_pos dims hr0]⟩
    have hm1 : (⟨1, by omega⟩ : Fin r) ∈ Pmax := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [lastDim_of_pos dims hr0]; congr 1; exact Fin.ext (by dsimp; omega)⟩
    have hP2 : 1 < Pmax.card := Finset.one_lt_card.mpr ⟨_, hm0, _, hm1, h01⟩
    have hD2 : 1 < (activeDelsarteSlots dims).card := Finset.one_lt_card.mpr
      ⟨⟨0, hr0⟩, mem_activeDelsarteSlots_iff.mpr (Or.inr hP2),
       ⟨1, by omega⟩, mem_activeDelsarteSlots_iff.mpr (Or.inr hP2), h01⟩
    omega
  · rintro ⟨rfl, hlt⟩
    have hP : Pmax = {1} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [lastDim_of_pos dims (by decide)]; rfl⟩,
        fun s hs ↦ by
          fin_cases s
          · exfalso; have h0 := (Finset.mem_filter.mp hs).2
            rw [← firstDim_of_pos dims (by decide)] at h0; omega
          · rfl⟩
    have hA : activeDelsarteSlots dims = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_activeDelsarteSlots_iff.mpr (Or.inl (by decide)), fun s hs ↦ by
        rcases mem_activeDelsarteSlots_iff.mp hs with hs1 | hPcard
        · fin_cases s
          · rfl
          · simp at hs1
        · dsimp only [Pmax] at hP; rw [hP, Finset.card_singleton] at hPcard; omega⟩
    rw [hA, Finset.card_singleton]

/-- Under `IsTensorDims dims`, `delsarteAnticodes Fq dims` is inf-closed (forms a lattice)
if and only if `(activeDelsarteSlots dims).card = 1` (i.e., $r = 2$ and $n_1 < n_2$). -/
theorem delsarteAnticodes_inf_closed_iff (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) :
    (∀ A₁ ∈ delsarteAnticodes Fq dims, ∀ A₂ ∈ delsarteAnticodes Fq dims,
      A₁ ⊓ A₂ ∈ delsarteAnticodes Fq dims) ↔ (activeDelsarteSlots dims).card = 1 := by
  have hr2 := (isTensorDims_iff.mp hdims).1; have hr0 : 0 < r := by omega
  have hpos := dims_pos hdims
  constructor
  · intro hInf; by_contra hne
    have hmem0 : (⟨0, hr0⟩ : Fin r) ∈ activeDelsarteSlots dims :=
      mem_activeDelsarteSlots_iff.mpr (Or.inl (by dsimp; omega))
    have hge1 : 1 ≤ (activeDelsarteSlots dims).card := Finset.card_pos.mpr ⟨_, hmem0⟩
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (activeDelsarteSlots dims).card)
    have hmem_slot : ∀ {i : Fin r}, i ∈ activeDelsarteSlots dims →
        ∀ W : Submodule Fq (Fin (dims i) → Fq), slotAnticode i W ∈ delsarteAnticodes Fq dims :=
      fun {i} hi W ↦ by
        rcases mem_activeDelsarteSlots_iff.mp hi with hlt | hcard
        · exact mem_delsarteAnticodes_iff.mpr ⟨⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩,
            (lastDim_of_pos dims hr0).symm, i, fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega, W, rfl⟩
        · obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hcard
          rw [Finset.mem_filter] at hp₁ hp₂
          exact mem_delsarteAnticodes_iff.mpr (if h : p₁ = i then
            ⟨p₂, hp₂.2.symm, i, h ▸ hpne, W, rfl⟩ else ⟨p₁, hp₁.2.symm, i, Ne.symm h, W, rfl⟩)
    let W₁ : Submodule Fq (Fin (dims i₁) → Fq) :=
      Submodule.span Fq {Pi.single (⟨0, hpos i₁⟩ : Fin (dims i₁)) (1 : Fq)}
    let W₂ : Submodule Fq (Fin (dims i₂) → Fq) :=
      Submodule.span Fq {Pi.single (⟨0, hpos i₂⟩ : Fin (dims i₂)) (1 : Fq)}
    have hW₁ : Module.finrank Fq ↥W₁ = 1 :=
      finrank_span_singleton fun h ↦ by have := congrFun h ⟨0, hpos i₁⟩; simp at this
    have hW₂ : Module.finrank Fq ↥W₂ = 1 :=
      finrank_span_singleton fun h ↦ by have := congrFun h ⟨0, hpos i₂⟩; simp at this
    obtain ⟨p, _, i, _, W, hW_eq⟩ := mem_delsarteAnticodes_iff.mp
      (hInf _ (hmem_slot hi₁ W₁) _ (hmem_slot hi₂ W₂))
    let U : ∀ ℓ : Fin r, Submodule Fq (Fin (dims ℓ) → Fq) := fun ℓ ↦
      (if h : ℓ = i₁ then
        W₁.map (LinearEquiv.funCongrLeft Fq Fq (finCongr (congrArg dims h))).toLinearMap
        else ⊤) ⊓
      (if h : ℓ = i₂ then
        W₂.map (LinearEquiv.funCongrLeft Fq Fq (finCongr (congrArg dims h))).toLinearMap
        else ⊤)
    have hcl_inf : slotAnticode i₁ W₁ ⊓ slotAnticode i₂ W₂ = closureSubspace U := by
      rw [slotAnticode_def, slotAnticode_def, closureSubspace_inf]
    have hne_bot : closureSubspace U ≠ ⊥ := mt closureSubspace_eq_bot_iff.mp (by
      rintro ⟨ℓ, hℓ⟩; have hdim0 : Module.finrank Fq ↥(U ℓ) = 0 := by rw [hℓ, finrank_bot]
      by_cases h1 : ℓ = i₁ <;> by_cases h2 : ℓ = i₂
      · exact hi12 (h1.symm.trans h2)
      · subst h1
        have hU : U ℓ = W₁ := by
          dsimp only [U]
          rw [dite_eq_left rfl, dite_eq_right hi12, inf_top_eq, slotTuple_map_self _ rfl]
        rw [hU, hW₁] at hdim0; omega
      · subst h2
        have hU : U ℓ = W₂ := by
          dsimp only [U]
          rw [dite_eq_right (Ne.symm hi12), dite_eq_left rfl, top_inf_eq, slotTuple_map_self _ rfl]
        rw [hU, hW₂] at hdim0; omega
      · have hU : U ℓ = ⊤ := by dsimp only [U]; rw [dite_eq_right h1, dite_eq_right h2, top_inf_eq]
        rw [hU, finrank_top, Module.finrank_fin_fun] at hdim0; exact (hpos ℓ).ne' hdim0)
    rw [hcl_inf, slotAnticode_def] at hW_eq
    have hU_eq := closureSubspace_inj_of_ne_bot hne_bot hW_eq.symm
    have h2dim := (isTensorDims_iff.mp hdims).2.1
    by_cases hi1 : i = i₁
    · have h_at2 : U i₂ = ⊤ :=
        (congrFun hU_eq i₂).trans (dite_eq_right fun h ↦ hi12 (hi1.symm.trans h.symm))
      dsimp only [U] at h_at2
      rw [dite_eq_right hi12.symm, dite_eq_left rfl, top_inf_eq, slotTuple_map_self _ rfl] at h_at2
      have hdim2 := congrArg
        (fun S : Submodule Fq (Fin (dims i₂) → Fq) ↦ Module.finrank Fq ↥S) h_at2
      rw [finrank_top, Module.finrank_fin_fun, hW₂] at hdim2
      have := h2dim.trans ((isTensorDims_iff.mp hdims).2.2.1 i₂); omega
    · have h_at1 : U i₁ = ⊤ := (congrFun hU_eq i₁).trans (dite_eq_right (Ne.symm hi1))
      dsimp only [U] at h_at1
      rw [dite_eq_left rfl, dite_eq_right hi12, inf_top_eq, slotTuple_map_self _ rfl] at h_at1
      have hdim1 := congrArg
        (fun S : Submodule Fq (Fin (dims i₁) → Fq) ↦ Module.finrank Fq ↥S) h_at1
      rw [finrank_top, Module.finrank_fin_fun, hW₁] at hdim1
      have := h2dim.trans ((isTensorDims_iff.mp hdims).2.2.1 i₁); omega
  · intro hD1 A₁ hA₁ A₂ hA₂
    obtain ⟨hr_eq, hlt⟩ := (activeDelsarteSlots_card_eq_one_iff hdims).mp hD1
    let i₀ : Fin r := ⟨0, hr0⟩; let i₁ : Fin r := ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have hcases : ∀ s : Fin r, s = i₀ ∨ s = i₁ := fun s ↦ by
      by_cases hs : s.1 = 0
      · exact Or.inl (Fin.ext hs)
      · exact Or.inr (Fin.ext (by dsimp [i₁]; omega))
    have hslot : ∀ A ∈ delsarteAnticodes Fq dims, ∃ W, slotAnticode i₀ W = A := fun A hA ↦ by
      obtain ⟨p, hp, i, hip, W, rfl⟩ := mem_delsarteAnticodes_iff.mp hA
      have hp1 : p = i₁ := (hcases p).resolve_left fun hp0 ↦ by
        rw [hp0, ← firstDim_of_pos dims hr0] at hp; omega
      have hi0 : i = i₀ := (hcases i).resolve_right (hp1 ▸ hip)
      subst hi0; exact ⟨W, rfl⟩
    obtain ⟨W₁, rfl⟩ := hslot A₁ hA₁; obtain ⟨W₂, rfl⟩ := hslot A₂ hA₂
    rw [slotAnticode_inf_same]
    exact mem_delsarteAnticodes_iff.mpr ⟨i₁, (lastDim_of_pos dims hr0).symm, i₀, h01, W₁ ⊓ W₂, rfl⟩

section SingleSlotDelsarteBridge
variable {r : ℕ} {dims : Fin r → ℕ}

private lemma firstDeltaSet_eq_singleton_of_D1 (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) :
    firstDeltaSet dims = {⟨0, hr0_of_dims hdims⟩} := by
  have hr0 := hr0_of_dims hdims
  obtain ⟨hr_eq, hlt⟩ := (activeDelsarteSlots_card_eq_one_iff hdims).mp hD1
  refine Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr0), fun s hs ↦ Fin.ext ?_⟩
  by_contra hs0
  dsimp at hs0
  have hlt_s : s.1 < 2 := hr_eq ▸ s.isLt
  have hs1 : s.1 = r - 1 := by omega
  have hse : s = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ := Fin.ext hs1
  have hmem := mem_firstDeltaSet_iff.mp hs
  rw [hse, ← lastDim_of_pos dims hr0] at hmem; omega

private lemma delsarteAnticodes_eq_ravagnani_of_D1 (Fq : Type*) [Field Fq] [Fintype Fq]
    (hdims : IsTensorDims dims) (hD1 : (activeDelsarteSlots dims).card = 1) :
    delsarteAnticodes Fq dims = ravagnaniAnticodes Fq dims := by
  have hr0 := hr0_of_dims hdims
  obtain ⟨hr_eq, hlt⟩ := (activeDelsarteSlots_card_eq_one_iff hdims).mp hD1
  let i₀ : Fin r := ⟨0, hr0⟩; let i₁ : Fin r := ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hcases : ∀ s : Fin r, s = i₀ ∨ s = i₁ := fun s ↦ by
    by_cases hs : s.1 = 0
    · exact Or.inl (Fin.ext hs)
    · exact Or.inr (Fin.ext (by dsimp [i₁]; omega))
  ext A; rw [mem_delsarteAnticodes_iff, mem_ravagnaniAnticodes_iff]; constructor
  · rintro ⟨p, hp, i, hip, W, rfl⟩
    have hp1 : p = i₁ := (hcases p).resolve_left fun hp0 ↦ by
      rw [hp0, ← firstDim_of_pos dims hr0] at hp; omega
    have hi0 : i = i₀ := (hcases i).resolve_right (hp1 ▸ hip)
    exact ⟨i, hi0 ▸ (firstDim_of_pos dims hr0).symm, W, rfl⟩
  · rintro ⟨i, hi, W, rfl⟩
    have hi0 : i = i₀ := (hcases i).resolve_right fun hi1 ↦ by
      rw [hi1, ← lastDim_of_pos dims hr0] at hi; omega
    exact ⟨i₁, (lastDim_of_pos dims hr0).symm, i, hi0 ▸ h01, W, rfl⟩

private lemma inZLat_D_iff_R_of_D1 (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) (a : ZTuple r) :
    InZLat dims .D a ↔ InZLat dims .R a := by
  have hr0 := hr0_of_dims hdims
  obtain ⟨hr_eq, hlt⟩ := (activeDelsarteSlots_card_eq_one_iff hdims).mp hD1
  have hPmax : ¬1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card := by
    intro hcard; have hlt1 : 1 < (activeDelsarteSlots dims).card := Finset.one_lt_card.mpr
      ⟨⟨0, hr0⟩, mem_activeDelsarteSlots_iff.mpr (Or.inr hcard),
       ⟨1, by omega⟩, mem_activeDelsarteSlots_iff.mpr (Or.inr hcard),
       Fin.ne_of_val_ne (by simp)⟩
    omega
  simp only [inZLat_D, inZLatD_iff, inZLatDAt_iff, inZLat_R, inZLatR_iff, inZLatRAt_iff,
    firstDeltaSet_eq_singleton_of_D1 hdims hD1, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi | hc, hall⟩
    · exact ⟨⟨0, hr0⟩, rfl, fun j hj ↦ hall j (by
        have hi1 : i.1 + 1 < 2 := hr_eq ▸ hi
        have hi0 : i = ⟨0, hr0⟩ := Fin.ext (by dsimp; omega)
        exact hi0 ▸ hj)⟩
    · exact absurd hc hPmax
  · rintro ⟨i, rfl, hall⟩
    exact ⟨⟨0, hr0⟩, Or.inl (by dsimp; omega), hall⟩

private lemma nLatD_eq_nLatR_of_D1 (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) : nLatD dims = nLatR dims := by
  ext a; simp only [mem_nLatD_iff, mem_nLatR_iff]
  have h := inZLat_D_iff_R_of_D1 hdims hD1 a
  simp only [inZLat_D, inZLat_R] at h; rw [h]

private lemma refinedZetaPred_D_iff_R_of_D1 (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) (a : ZTuple r) :
    RefinedZetaPred dims .D a ↔ RefinedZetaPred dims .R a := by
  have hr0 := hr0_of_dims hdims
  obtain ⟨hr_eq, hlt⟩ := (activeDelsarteSlots_card_eq_one_iff hdims).mp hD1
  have hPmax : ¬1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card := by
    intro hcard; have hlt1 : 1 < (activeDelsarteSlots dims).card := Finset.one_lt_card.mpr
      ⟨⟨0, hr0⟩, mem_activeDelsarteSlots_iff.mpr (Or.inr hcard),
       ⟨1, by omega⟩, mem_activeDelsarteSlots_iff.mpr (Or.inr hcard),
       Fin.ne_of_val_ne (by simp)⟩
    omega
  have hΔ : deltaDimSet dims = {firstDim dims} := by
    rw [deltaDimSet_def, ite_eq_right hPmax]
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨s, hs, hsm⟩ ↦ by
        have hs1 : s.1 + 1 < 2 := hr_eq ▸ hs
        have hs0 : s = ⟨0, hr0⟩ := Fin.ext (by dsimp; omega)
        rw [← hsm, hs0, firstDim_of_pos dims hr0],
      fun hm ↦ ⟨⟨0, hr0⟩, by dsimp; omega, (firstDim_of_pos dims hr0).symm.trans hm.symm⟩⟩
  simp [refinedZetaPred_D, refinedZetaPred_R, hΔ]

/-- Bridge transferring all Delsarte refined invariants to Ravagnani refined invariants whenever the
anticode families, finite lattices, support predicates, and zeta predicates agree. -/
theorem refined_D_eq_R_of_bridge {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hfam : delsarteAnticodes Fq dims = ravagnaniAnticodes Fq dims)
    (hnlat : nLatD dims = nLatR dims) (hInZ : ∀ a, InZLat dims .D a ↔ InZLat dims .R a)
    (hPred : ∀ a, RefinedZetaPred dims .D a ↔ RefinedZetaPred dims .R a)
    (C : TensorCode Fq dims) (j : ℕ) :
    (∀ a, refinedBinomMoment .D C j a = refinedBinomMoment .R C j a) ∧
    (∀ a, refinedWeightDist .D C j a = refinedWeightDist .R C j a) ∧
    (∀ a, refinedNormMoment .D C j a = refinedNormMoment .R C j a) ∧
    refinedWeightEnum .D C j = refinedWeightEnum .R C j ∧
    refinedZeta .D C j = refinedZeta .R C j ∧
    (∀ q a, refinedVarphi q dims .D a = refinedVarphi q dims .R a) := by
  classical
  have hfam' : anticodeFamily Fq dims RefinedKind.D.toAnticodeKind =
      anticodeFamily Fq dims RefinedKind.R.toAnticodeKind := by
    rw [RefinedKind.toAnticodeKind_D, RefinedKind.toAnticodeKind_R, anticodeFamily_D,
      anticodeFamily_R, hfam]
  have hdist : ∀ a, refinedAnticodesOfDist Fq dims .D a = refinedAnticodesOfDist Fq dims .R a :=
    fun a ↦ by ext A; rw [mem_refinedAnticodesOfDist_iff, mem_refinedAnticodesOfDist_iff, hfam']
  have hbm : ∀ a, refinedBinomMoment .D C j a = refinedBinomMoment .R C j a := fun a ↦ by
    rw [refinedBinomMoment_def, refinedBinomMoment_def, hdist]
  have hwd : ∀ a, refinedWeightDist .D C j a = refinedWeightDist .R C j a := fun a ↦ by
    rw [refinedWeightDist_def, refinedWeightDist_def, hdist, hfam']
  have hnlat' : nLat dims .D = nLat dims .R := by rw [nLat_D, nLat_R, hnlat]
  have hnm : ∀ a, refinedNormMoment .D C j a = refinedNormMoment .R C j a := fun a ↦ by
    by_cases hZ : InZLat dims .D a
    · have hZR := (hInZ a).mp hZ
      by_cases hlt : tupleProd a <
          (tensorWeight (anticodeFamily Fq dims RefinedKind.D.toAnticodeKind) C j : ℤ)
      · have hltR : tupleProd a <
            (tensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind) C j : ℤ) := by
          rw [← hfam']; exact hlt
        rw [refinedNormMoment_of_lt .D C j hlt, refinedNormMoment_of_lt .R C j hltR]
      · have hgeD := not_lt.mp hlt
        have hgeR : (tensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind) C j : ℤ) ≤
            tupleProd a := by
          rw [← hfam']; exact hgeD
        by_cases hle : tupleProd a ≤ (totalDim dims : ℤ) -
            (dualTensorWeight (anticodeFamily Fq dims RefinedKind.D.toAnticodeKind)
              (dualCode C) 1 : ℤ)
        · have hleR : tupleProd a ≤ (totalDim dims : ℤ) -
              (dualTensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind)
                (dualCode C) 1 : ℤ) := by
            rw [← hfam']; exact hle
          by_cases hmem : a ∈ nLat dims .D ∧ RefinedZetaPred dims .D a
          · have hmemR : a ∈ nLat dims .R ∧ RefinedZetaPred dims .R a :=
              ⟨hnlat' ▸ hmem.1, (hPred a).mp hmem.2⟩
            rw [refinedNormMoment_of_le_of_mem .D C j hZ hgeD hle hmem.1 hmem.2,
              refinedNormMoment_of_le_of_mem .R C j hZR hgeR hleR hmemR.1 hmemR.2, hbm a]
          · have hnotR : ¬(a ∈ nLat dims .R ∧ RefinedZetaPred dims .R a) := fun ⟨h1, h2⟩ ↦
              hmem ⟨hnlat'.symm ▸ h1, (hPred a).mpr h2⟩
            rw [refinedNormMoment_of_le_of_not_mem .D C j hgeD hle hmem,
              refinedNormMoment_of_le_of_not_mem .R C j hgeR hleR hnotR]
        · have hgtD := not_le.mp hle
          have hgtR : (totalDim dims : ℤ) -
              (dualTensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind)
                (dualCode C) 1 : ℤ) < tupleProd a := by
            rw [← hfam']; exact hgtD
          by_cases hQ : RefinedZetaPred dims .D a
          · rw [refinedNormMoment_of_gt_of_pred .D C j hZ hgeD hgtD hQ,
              refinedNormMoment_of_gt_of_pred .R C j hZR hgeR hgtR ((hPred a).mp hQ)]
          · have hQR : ¬RefinedZetaPred dims .R a := fun h ↦ hQ ((hPred a).mpr h)
            rw [refinedNormMoment_of_gt_of_not_pred .D C j hgeD hgtD hQ,
              refinedNormMoment_of_gt_of_not_pred .R C j hgeR hgtR hQR]
    · rw [refinedNormMoment_of_not_inZLat .D C j hZ,
        refinedNormMoment_of_not_inZLat .R C j fun h ↦ hZ ((hInZ a).mpr h)]
  refine ⟨hbm, hwd, hnm, ?_, ?_, ?_⟩
  · rw [refinedWeightEnum_def, refinedWeightEnum_def, hnlat']
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hwd a]
  · ext d
    by_cases h : InZLat dims .D (fun i ↦ (d i : ℤ)) ∧
        RefinedZetaPred dims .D (fun i ↦ (d i : ℤ))
    · have hR : InZLat dims .R (fun i ↦ (d i : ℤ)) ∧
          RefinedZetaPred dims .R (fun i ↦ (d i : ℤ)) :=
        ⟨(hInZ _).mp h.1, (hPred _).mp h.2⟩
      rw [coeff_refinedZeta_of_mem .D C j d h, coeff_refinedZeta_of_mem .R C j d hR, hnm _]
    · have hR : ¬(InZLat dims .R (fun i ↦ (d i : ℤ)) ∧
          RefinedZetaPred dims .R (fun i ↦ (d i : ℤ))) :=
        fun ⟨h1, h2⟩ ↦ h ⟨(hInZ _).mpr h1, (hPred _).mpr h2⟩
      rw [coeff_refinedZeta_of_not_mem .D C j d h, coeff_refinedZeta_of_not_mem .R C j d hR]
  · intro q a; rw [refinedVarphi_def, refinedVarphi_def, hnlat']

private lemma refined_D_eq_R_of_D1 {Fq : Type*} [Field Fq] [Fintype Fq]
    (hdims : IsTensorDims dims) (hD1 : (activeDelsarteSlots dims).card = 1)
    (C : TensorCode Fq dims) (j : ℕ) :
    (∀ a, refinedBinomMoment .D C j a = refinedBinomMoment .R C j a) ∧
    (∀ a, refinedWeightDist .D C j a = refinedWeightDist .R C j a) ∧
    (∀ a, refinedNormMoment .D C j a = refinedNormMoment .R C j a) ∧
    refinedWeightEnum .D C j = refinedWeightEnum .R C j ∧
    refinedZeta .D C j = refinedZeta .R C j ∧
    (∀ q a, refinedVarphi q dims .D a = refinedVarphi q dims .R a) :=
  refined_D_eq_R_of_bridge (delsarteAnticodes_eq_ravagnani_of_D1 Fq hdims hD1)
    (nLatD_eq_nLatR_of_D1 hdims hD1) (inZLat_D_iff_R_of_D1 hdims hD1)
    (refinedZetaPred_D_iff_R_of_D1 hdims hD1) C j

end SingleSlotDelsarteBridge

/-- First single-slot Delsarte refined Möbius relation (`thm:BaWbcl`(1) for $\mathrm{D}$ when
`(activeDelsarteSlots dims).card = 1`, i.e., $r = 2$ and $n_1 < n_2$). -/
theorem refinedBinomMoment_D_eq_sum_refinedWeightDist_of_card_eq_one {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLatD dims)) :
    refinedBinomMoment .D C j a =
      ∑ b' ∈ (nLatD dims).filter (· ≤ a),
        refinedWeightDist .D C j b' *
          ∏ i : Fin r,
            (qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat) : ℚ) := by
  have hδ1 : (firstDeltaSet dims).card = 1 := by
    rw [firstDeltaSet_eq_singleton_of_D1 hdims hD1, Finset.card_singleton]
  obtain ⟨hbm, hwd, _, _, _, _⟩ := refined_D_eq_R_of_D1 hdims hD1 C j
  rw [nLatD_eq_nLatR_of_D1 hdims hD1] at ha ⊢
  rw [hbm a, refinedBinomMoment_R_eq_sum_refinedWeightDist_of_card_eq_one hdims hδ1 C hj ha]
  exact Finset.sum_congr rfl fun b' _ ↦ by rw [hwd b']

/-- Second single-slot Delsarte refined Möbius relation (`thm:BaWbcl`(2) for $\mathrm{D}$ when
`(activeDelsarteSlots dims).card = 1`, i.e., $r = 2$ and $n_1 < n_2$). -/
theorem refinedWeightDist_D_eq_sum_refinedBinomMoment_of_card_eq_one {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    {b : ZTuple r} (hb : b ∈ insert (zeroTuple r) (nLatD dims)) :
    refinedWeightDist .D C j b =
      ∑ a' ∈ (nLatD dims).filter (· ≤ b),
        refinedBinomMoment .D C j a' *
          ∏ i : Fin r,
            ((-1 : ℚ) ^ ((b i - a' i).toNat) *
              (Fintype.card Fq : ℚ) ^ (((b i - a' i).toNat).choose 2) *
              (qBinom (Fintype.card Fq) (dims i - (a' i).toNat) ((b i - a' i).toNat) : ℚ)) := by
  have hδ1 : (firstDeltaSet dims).card = 1 := by
    rw [firstDeltaSet_eq_singleton_of_D1 hdims hD1, Finset.card_singleton]
  obtain ⟨hbm, hwd, _, _, _, _⟩ := refined_D_eq_R_of_D1 hdims hD1 C j
  rw [nLatD_eq_nLatR_of_D1 hdims hD1] at hb ⊢
  rw [hwd b, refinedWeightDist_R_eq_sum_refinedBinomMoment_of_card_eq_one hdims hδ1 C hj hb]
  exact Finset.sum_congr rfl fun a' _ ↦ by rw [hbm a']

/-- Single-slot Delsarte refined $q$-Bernstein expansion (`prop:WclB` for $\mathrm{D}$ when
`(activeDelsarteSlots dims).card = 1`). -/
theorem refinedWeightEnum_D_eq_sum_qBernstein_of_card_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) :
    refinedWeightEnum .D C j =
      ∑ a ∈ (nLatD dims).filter
          (fun a ↦ (tensorWeight (delsarteAnticodes Fq dims) C j : ℤ) ≤ tupleProd a),
        MvPolynomial.C (refinedNormMoment .D C j a) *
          ∏ i : Fin r,
            qBernsteinEval (MvPolynomial.C (Fintype.card Fq : ℚ)) (dims i) (a i).toNat
              (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)) := by
  have hδ1 : (firstDeltaSet dims).card = 1 := by
    rw [firstDeltaSet_eq_singleton_of_D1 hdims hD1, Finset.card_singleton]
  obtain ⟨_, _, hnm, hwe, _, _⟩ := refined_D_eq_R_of_D1 hdims hD1 C j
  rw [hwe, nLatD_eq_nLatR_of_D1 hdims hD1, delsarteAnticodes_eq_ravagnani_of_D1 Fq hdims hD1,
    refinedWeightEnum_R_eq_sum_qBernstein_of_card_eq_one hdims hδ1 C hj]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hnm a]

/-- Single-slot Delsarte generating-function identity (`prop:varphicl` for $\mathrm{D}$ when
`(activeDelsarteSlots dims).card = 1`). -/
theorem coeff_refinedZeta_mul_refinedVarphi_D_of_card_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hD1 : (activeDelsarteSlots dims).card = 1) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
        (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin r ⊕ Fin r) ℚ)
            (refinedZeta .D C j) *
          (refinedVarphi (Fintype.card Fq : ℚ) dims .D dims :
            MvPowerSeries (Fin r) (MvPolynomial (Fin r ⊕ Fin r) ℚ))) =
      refinedWeightEnum .D C j := by
  have hδ1 : (firstDeltaSet dims).card = 1 := by
    rw [firstDeltaSet_eq_singleton_of_D1 hdims hD1, Finset.card_singleton]
  obtain ⟨_, _, _, hwe, hζ, hφ⟩ := refined_D_eq_R_of_D1 hdims hD1 C j
  rw [hwe, hζ, hφ, coeff_refinedZeta_mul_refinedVarphi_R_of_card_eq_one hdims hδ1 C hj]

end Papers.arxiv_2212_06249
