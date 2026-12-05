module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", lipics-ccc-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_38.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.TakeDrop
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Appendix A: Word Polynomials and Balanced Symmetric Construction

This module formalizes Definition 16 and the Appendix A results of Kush and Saraf (LIPIcs CCC
2022): bit-labelled word specifications `BitWordSpec`, the word polynomial `P_w` (`wordPoly`),
set-multilinearity, full rank `min(|M_w^P|, |M_w^N|)` of `M_w(P_w)`, the exact relative rank
`relrk_w(P_w) = 2 ^ (-|w_{[d]}| / 2)`, the balanced symmetric factorization, and the explicit
depth-3 (product-depth 2) set-multilinear formula `symWordPolyFormula`.
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

section WordPolynomials

/-- A `WordSpec` over `Finset.univ` equipped with integer bit-lengths `|w_i| = bitLen i` and
Boolean-string labellings `X_i(w) ≃ {0, 1}^{|w_i|}` (Definition 16). -/
structure BitWordSpec (n d : ℕ) where
  /-- Underlying word specification on `Finset.univ`. -/
  word : WordSpec n (Finset.univ : Finset (Fin d))
  /-- Bit-length `|w_i| ∈ ℕ` for each coordinate `i`. -/
  bitLen : Fin d → ℕ
  /-- Consistency `|w_i| = bitLen i`. -/
  abs_val_eq : ∀ i : (Finset.univ : Finset (Fin d)), |word.val i| = (bitLen i.1 : ℝ)
  /-- Labelling of variables in `X_i(w)` by Boolean strings of length `bitLen i`. -/
  label : ∀ i : (Finset.univ : Finset (Fin d)),
    { x : Fin n // x ∈ word.sub i } ≃ (Fin (bitLen i.1) → Bool)

/-- Concatenated bit-string labelling a positive monomial `m₁ ∈ M_w^P` (Definition 16). -/
noncomputable def posBits {n d : ℕ} (bw : BitWordSpec n d) (m₁ : PosMon bw.word) : List Bool :=
  ((posIdx bw.word).sort (· ≤ ·)).flatMap fun i =>
    if h : i ∈ posIdx bw.word then List.ofFn (bw.label i (m₁ ⟨i, h⟩)) else []

/-- Concatenated bit-string labelling a negative monomial `m₂ ∈ M_w^N` (Definition 16). -/
noncomputable def negBits {n d : ℕ} (bw : BitWordSpec n d) (m₂ : NegMon bw.word) : List Bool :=
  ((negIdx bw.word).sort (· ≤ ·)).flatMap fun i =>
    if h : i ∈ negIdx bw.word then List.ofFn (bw.label i (m₂ ⟨i, h⟩)) else []

/-- Prefix-compatibility relation `σ(m_+) ~ σ(m_-)` on Boolean strings (Definition 16): the
shorter string is a prefix of the longer string. -/
@[expose] def IsPrefixCompat (s t : List Bool) : Prop :=
  s <+: t ∨ t <+: s

private theorem isPrefixOf_eq_true_iff_prefix (s t : List Bool) :
    s.isPrefixOf t = true ↔ s <+: t := by
  induction s generalizing t with
  | nil => simp
  | cons a s' ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq, ih, List.cons_prefix_cons]

instance instDecidableIsPrefixCompat (s t : List Bool) : Decidable (IsPrefixCompat s t) :=
  decidable_of_iff (s.isPrefixOf t = true ∨ t.isPrefixOf s = true) (by
    simp only [IsPrefixCompat, isPrefixOf_eq_true_iff_prefix])

/-- Definition 16 word polynomial `P_w(X)` over any commutative semiring `F`. -/
noncomputable def wordPoly {F : Type*} [CommSemiring F] {n d : ℕ} (bw : BitWordSpec n d) :
    MvPolynomial (Fin n × Fin d) F :=
  ∑ m₁ : PosMon bw.word, ∑ m₂ : NegMon bw.word,
    if IsPrefixCompat (posBits bw m₁) (negBits bw m₂) then
      MvPolynomial.monomial (combineMon bw.word m₁ m₂) 1
    else 0

theorem isSetMultilinear_wordPoly {F : Type*} [CommSemiring F] {n d : ℕ} (bw : BitWordSpec n d) :
    IsSetMultilinear Finset.univ (wordPoly (F := F) bw) := by
  unfold wordPoly
  refine isSetMultilinear_sum _ _ fun m₁ _ => isSetMultilinear_sum _ _ fun m₂ _ => ?_
  split_ifs
  · exact isSetMultilinear_monomial_smMonomial _ _ _
  · exact isSetMultilinear_zero _

private theorem combineMon_injective {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S)
    {m₁ m₁' : PosMon w} {m₂ m₂' : NegMon w}
    (h : combineMon w m₁ m₂ = combineMon w m₁' m₂') : m₁ = m₁' ∧ m₂ = m₂' := by
  have hf := smMonomial_injective S h
  constructor
  · funext i
    have hi := congrFun hf i.1
    have hpos : 0 < w.val i.1 := (mem_posIdx_iff w i.1).mp i.2
    simp only [hpos, ↓reduceDIte] at hi
    exact Subtype.ext hi
  · funext i
    have hi := congrFun hf i.1
    have hneg : w.val i.1 < 0 := (mem_negIdx_iff w i.1).mp i.2
    have hnot : ¬ 0 < w.val i.1 := not_lt.mpr hneg.le
    simp only [hnot, ↓reduceDIte] at hi
    exact Subtype.ext hi

theorem partialDerivMatrix_wordPoly_apply {F : Type*} [CommSemiring F] {n d : ℕ}
    (bw : BitWordSpec n d) (m₁ : PosMon bw.word) (m₂ : NegMon bw.word) :
    partialDerivMatrix bw.word (wordPoly (F := F) bw) m₁ m₂ =
      if IsPrefixCompat (posBits bw m₁) (negBits bw m₂) then 1 else 0 := by
  rw [partialDerivMatrix_apply]
  unfold wordPoly
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₁]
  · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₂]
    · split_ifs with h <;> simp
    · intro m₂' _ hm₂'
      split_ifs
      · rw [MvPolynomial.coeff_monomial]
        have hne : combineMon bw.word m₁ m₂' ≠ combineMon bw.word m₁ m₂ :=
          fun hc => hm₂' (combineMon_injective bw.word hc).2
        simp [hne]
      · simp
    · intro hm₂; exact absurd (Finset.mem_univ m₂) hm₂
  · intro m₁' _ hm₁'
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m₂' _ => ?_
    split_ifs
    · rw [MvPolynomial.coeff_monomial]
      have hne : combineMon bw.word m₁' m₂' ≠ combineMon bw.word m₁ m₂ :=
        fun hc => hm₁' (combineMon_injective bw.word hc).1
      simp [hne]
    · simp
  · intro hm₁; exact absurd (Finset.mem_univ m₁) hm₁

end WordPolynomials

section BitEncoding

private def flatMapFn {α : Type*} (len : α → ℕ) :
    (l : List α) → ((i : α) → i ∈ l → Fin (len i) → Bool) → List Bool
  | [], _ => []
  | a :: l', g =>
    List.ofFn (g a List.mem_cons_self) ++
      flatMapFn len l' (fun i hi => g i (List.mem_cons_of_mem a hi))

private theorem length_flatMapFn {α : Type*} (len : α → ℕ) :
    ∀ (l : List α) (g : (i : α) → i ∈ l → Fin (len i) → Bool),
      (flatMapFn len l g).length = (l.map len).sum
  | [], _ => rfl
  | a :: l', g => by
    simp only [flatMapFn, List.length_append, List.length_ofFn, List.map_cons, List.sum_cons]
    rw [length_flatMapFn len l']

private theorem flatMapFn_inj {α : Type*} (len : α → ℕ) :
    ∀ (l : List α) (g₁ g₂ : (i : α) → i ∈ l → Fin (len i) → Bool),
      flatMapFn len l g₁ = flatMapFn len l g₂ → ∀ i (hi : i ∈ l), g₁ i hi = g₂ i hi
  | [], _, _, _, _, hi => absurd hi List.not_mem_nil
  | a :: l', g₁, g₂, h, i, hi => by
    simp only [flatMapFn] at h
    have hlen : (List.ofFn (g₁ a List.mem_cons_self)).length =
        (List.ofFn (g₂ a List.mem_cons_self)).length := by simp
    obtain ⟨hhead, htail⟩ := List.append_inj h hlen
    rcases List.mem_cons.mp hi with rfl | hil
    · exact List.ofFn_inj.mp hhead
    · exact flatMapFn_inj len l' _ _ htail i hil

private theorem flatMapFn_surj {α : Type*} (len : α → ℕ) :
    ∀ (l : List α), l.Nodup →
      ∀ (xs : List Bool), xs.length = (l.map len).sum →
        ∃ g : (i : α) → i ∈ l → Fin (len i) → Bool, flatMapFn len l g = xs
  | [], _, xs, hlen => by
    simp only [List.map_nil, List.sum_nil] at hlen
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨fun _ hi => absurd hi List.not_mem_nil, rfl⟩
  | a :: l', hnodup, xs, hlen => by
    classical
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons] at hlen
    have hdrop : (xs.drop (len a)).length = (l'.map len).sum := by rw [List.length_drop]; omega
    obtain ⟨g', hg'⟩ := flatMapFn_surj len l' hnodup.2 (xs.drop (len a)) hdrop
    let head : Fin (len a) → Bool := fun k => xs[k.1]'(by omega)
    let g : (i : α) → i ∈ a :: l' → Fin (len i) → Bool := fun i hi =>
      if h : i = a then h ▸ head else g' i (List.mem_of_ne_of_mem h hi)
    refine ⟨g, ?_⟩
    simp only [flatMapFn]
    have hhead : List.ofFn (g a List.mem_cons_self) = xs.take (len a) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2; simp [g, head]
    have htail : flatMapFn len l' (fun i hi => g i (List.mem_cons_of_mem a hi)) =
      xs.drop (len a) := by
      rw [← hg']; congr 1; funext i hi
      have hne : i ≠ a := fun h => hnodup.1 (h ▸ hi)
      simp [g, hne]
    rw [hhead, htail, List.take_append_drop]

private theorem flatMap_eq_flatMapFn {α : Type*} [DecidableEq α] (s : Finset α) (len : α → ℕ)
    (f : (i : s) → Fin (len i.1) → Bool) :
    ∀ (l : List α) (hl : ∀ i ∈ l, i ∈ s),
      (l.flatMap fun i => if h : i ∈ s then List.ofFn (f ⟨i, h⟩) else []) =
        flatMapFn len l (fun i hi => f ⟨i, hl i hi⟩)
  | [], _ => rfl
  | a :: l', hl => by
    have ha : a ∈ s := hl a List.mem_cons_self
    simp only [List.flatMap_cons, flatMapFn]
    split_ifs
    rw [flatMap_eq_flatMapFn s len f l' (fun i hi => hl i (List.mem_cons_of_mem a hi))]

private noncomputable def finsetBitsFun {α : Type*} [LinearOrder α] (s : Finset α)
    (len : α → ℕ) (f : (i : s) → Fin (len i.1) → Bool) :
    { xs : List Bool // xs.length = ∑ i ∈ s, len i } :=
  ⟨(s.sort (· ≤ ·)).flatMap fun i => if h : i ∈ s then List.ofFn (f ⟨i, h⟩) else [], by
    have hl_nodup : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
    have hl_mem : ∀ i, i ∈ s.sort (· ≤ ·) ↔ i ∈ s := fun i => Finset.mem_sort (· ≤ ·)
    have hsum : ((s.sort (· ≤ ·)).map len).sum = ∑ i ∈ s, len i := by
      rw [← List.sum_toFinset len hl_nodup]; congr 1; ext i; rw [List.mem_toFinset]; exact hl_mem i
    rw [flatMap_eq_flatMapFn s len f (s.sort (· ≤ ·)) (fun i hi => (hl_mem i).mp hi),
      length_flatMapFn, hsum]⟩

private theorem finsetBitsFun_bijective {α : Type*} [LinearOrder α] (s : Finset α) (len : α → ℕ) :
    Function.Bijective (finsetBitsFun s len) := by
  let l := s.sort (· ≤ ·)
  have hl_nodup : l.Nodup := s.sort_nodup (· ≤ ·)
  have hl_mem : ∀ i, i ∈ l ↔ i ∈ s := fun i => Finset.mem_sort (· ≤ ·)
  have hsum : (l.map len).sum = ∑ i ∈ s, len i := by
    rw [← List.sum_toFinset len hl_nodup]; congr 1; ext i; rw [List.mem_toFinset]; exact hl_mem i
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hf
    have heq : flatMapFn len l (fun i hi => f₁ ⟨i, (hl_mem i).mp hi⟩) =
        flatMapFn len l (fun i hi => f₂ ⟨i, (hl_mem i).mp hi⟩) := by
      have h1 := congrArg Subtype.val hf
      dsimp [finsetBitsFun] at h1
      rwa [flatMap_eq_flatMapFn s len f₁ l (fun i hi => (hl_mem i).mp hi),
        flatMap_eq_flatMapFn s len f₂ l (fun i hi => (hl_mem i).mp hi)] at h1
    funext ⟨i, hi⟩
    exact flatMapFn_inj len l _ _ heq i ((hl_mem i).mpr hi)
  · rintro ⟨xs, hxs⟩
    obtain ⟨g, hg⟩ := flatMapFn_surj len l hl_nodup xs (hxs.trans hsum.symm)
    let f : (i : s) → Fin (len i.1) → Bool := fun i => g i.1 ((hl_mem i.1).mpr i.2)
    refine ⟨f, Subtype.ext ?_⟩
    dsimp [finsetBitsFun]
    change ((s.sort (· ≤ ·)).flatMap fun i => if h : i ∈ s then List.ofFn (f ⟨i, h⟩) else []) = xs
    rw [flatMap_eq_flatMapFn s len f (s.sort (· ≤ ·)) (fun i hi => (hl_mem i).mp hi)]
    exact hg

private noncomputable def finsetBitsEquiv {α : Type*} [LinearOrder α] (s : Finset α)
    (len : α → ℕ) :
    ((i : s) → Fin (len i.1) → Bool) ≃ { xs : List Bool // xs.length = ∑ i ∈ s, len i } :=
  Equiv.ofBijective (finsetBitsFun s len) (finsetBitsFun_bijective s len)

private noncomputable def posBitsEquiv {n d : ℕ} (bw : BitWordSpec n d) :
    PosMon bw.word ≃
      { xs : List Bool // xs.length = ∑ i ∈ posIdx bw.word, bw.bitLen i.1 } :=
  (Equiv.piCongrRight fun i : posIdx bw.word => bw.label i.1).trans
    (finsetBitsEquiv (posIdx bw.word) (fun i => bw.bitLen i.1))

private noncomputable def negBitsEquiv {n d : ℕ} (bw : BitWordSpec n d) :
    NegMon bw.word ≃
      { xs : List Bool // xs.length = ∑ i ∈ negIdx bw.word, bw.bitLen i.1 } :=
  (Equiv.piCongrRight fun i : negIdx bw.word => bw.label i.1).trans
    (finsetBitsEquiv (negIdx bw.word) (fun i => bw.bitLen i.1))

private theorem posBitsEquiv_apply {n d : ℕ} (bw : BitWordSpec n d) (m₁ : PosMon bw.word) :
    (posBitsEquiv bw m₁).1 = posBits bw m₁ := by
  simp only [posBitsEquiv, finsetBitsEquiv, Equiv.trans_apply, Equiv.ofBijective_apply,
    finsetBitsFun, posBits]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

private theorem negBitsEquiv_apply {n d : ℕ} (bw : BitWordSpec n d) (m₂ : NegMon bw.word) :
    (negBitsEquiv bw m₂).1 = negBits bw m₂ := by
  simp only [negBitsEquiv, finsetBitsEquiv, Equiv.trans_apply, Equiv.ofBijective_apply,
    finsetBitsFun, negBits]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

private theorem isPrefixCompat_of_le {s t : List Bool} (hst : s.length ≤ t.length) :
    IsPrefixCompat s t ↔ s = t.take s.length := by
  constructor
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · simp
    · simp only [List.length_append] at hst
      obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp
  · intro h; left; rw [h]; exact List.take_prefix s.length t

private theorem isPrefixCompat_of_ge {s t : List Bool} (hts : t.length ≤ s.length) :
    IsPrefixCompat s t ↔ t = s.take t.length := by
  have h : IsPrefixCompat s t ↔ IsPrefixCompat t s := or_comm
  rw [h]
  exact isPrefixCompat_of_le hts

end BitEncoding

section RankAndRelrk

private theorem rank_eq_card_of_surj_col_map {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    [DecidableEq m] (M : Matrix m n F) (ψ : n → m) (hψ : Function.Surjective ψ)
    (hM : ∀ i j, M i j = if i = ψ j then 1 else 0) :
    M.rank = Fintype.card m := by
  classical
  let v₁ := Pi.basisFun F n
  let v₂ := Pi.basisFun F m
  rw [Matrix.rank_eq_finrank_range_toLin M v₂ v₁]
  have hrange : LinearMap.range (Matrix.toLin v₁ v₂ M) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← v₂.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    obtain ⟨j, rfl⟩ := hψ i
    refine ⟨v₁ j, ?_⟩
    rw [Matrix.toLin_self]
    simp [hM]
  rw [hrange, finrank_top, Module.finrank_pi]

private theorem rank_eq_card_of_surj_row_map {F m n : Type*} [Field F] [Finite m] [Fintype n]
    [DecidableEq n] (M : Matrix m n F) (φ : m → n) (hφ : Function.Surjective φ)
    (hM : ∀ i j, M i j = if φ i = j then 1 else 0) :
    M.rank = Fintype.card n := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let v₁ := Pi.basisFun F n
  let v₂ := Pi.basisFun F m
  rw [Matrix.rank_eq_finrank_range_toLin M v₂ v₁]
  have hinj : Function.Injective (Matrix.toLin v₁ v₂ M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.toLin_apply] at hw
    have hcoeff : ∀ i, M.mulVec (v₁.repr w) i = 0 := fun i => by
      have h := congrFun hw i
      simpa [v₂, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply] using h
    have hw_zero : v₁.repr w = 0 := by
      ext j
      obtain ⟨i, rfl⟩ := hφ j
      have hi := hcoeff i
      simp only [Matrix.mulVec, dotProduct, hM, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      exact hi
    exact v₁.repr.injective (by simpa using hw_zero)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

theorem rank_partialDerivMatrix_wordPoly {F : Type*} [Field F] {n d : ℕ} (bw : BitWordSpec n d) :
    (partialDerivMatrix bw.word (wordPoly (F := F) bw)).rank =
      min (Fintype.card (PosMon bw.word)) (Fintype.card (NegMon bw.word)) := by
  classical
  let M := partialDerivMatrix bw.word (wordPoly (F := F) bw)
  let eP := posBitsEquiv bw
  let eN := negBitsEquiv bw
  let L_P := ∑ i ∈ posIdx bw.word, bw.bitLen i.1
  let L_N := ∑ i ∈ negIdx bw.word, bw.bitLen i.1
  have hcardP : Fintype.card (PosMon bw.word) = 2 ^ L_P := by
    have h1 : (Fintype.card (PosMon bw.word) : ℝ) = (2 : ℝ) ^ (L_P : ℝ) := by
      rw [card_posMon]; congr 1; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => bw.abs_val_eq i
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hcardN : Fintype.card (NegMon bw.word) = 2 ^ L_N := by
    have h1 : (Fintype.card (NegMon bw.word) : ℝ) = (2 : ℝ) ^ (L_N : ℝ) := by
      rw [card_negMon]; congr 1; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => bw.abs_val_eq i
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  rcases le_total L_P L_N with hLP | hLN
  · have hmin : min (Fintype.card (PosMon bw.word)) (Fintype.card (NegMon bw.word)) =
        Fintype.card (PosMon bw.word) := by
      rw [hcardP, hcardN, min_eq_left]
      exact Nat.pow_le_pow_right (by norm_num) hLP
    rw [hmin]
    let ψ : NegMon bw.word → PosMon bw.word := fun m₂ =>
      eP.symm ⟨(negBits bw m₂).take L_P, by
        rw [List.length_take, ← negBitsEquiv_apply bw m₂, (eN m₂).2]
        exact min_eq_left hLP⟩
    refine rank_eq_card_of_surj_col_map M ψ ?_ ?_
    · intro m₁
      let t : List Bool := posBits bw m₁ ++ List.replicate (L_N - L_P) false
      have ht : t.length = L_N := by
        simp only [t, ← posBitsEquiv_apply bw m₁, List.length_append, List.length_replicate]
        rw [(eP m₁).2]
        omega
      have hneg : negBits bw (eN.symm ⟨t, ht⟩) = t :=
        (negBitsEquiv_apply bw _).symm.trans (congrArg Subtype.val (eN.apply_symm_apply ⟨t, ht⟩))
      refine ⟨eN.symm ⟨t, ht⟩, ?_⟩
      apply eP.injective
      ext1
      dsimp [ψ]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [hneg]
      dsimp only [t]
      rw [← posBitsEquiv_apply bw m₁]
      have htake : (eP m₁).1.length = L_P := (eP m₁).2
      rw [← htake, List.take_left]
    · intro m₁ m₂
      dsimp [M]
      rw [partialDerivMatrix_wordPoly_apply]
      have hlen : (posBits bw m₁).length ≤ (negBits bw m₂).length := by
        rw [← posBitsEquiv_apply bw m₁, ← negBitsEquiv_apply bw m₂, (eP m₁).2, (eN m₂).2]
        exact hLP
      have hiff : posBits bw m₁ = (negBits bw m₂).take (posBits bw m₁).length ↔ m₁ = ψ m₂ := by
        rw [← posBitsEquiv_apply bw m₁, (eP m₁).2]
        constructor
        · intro h
          apply eP.injective
          have hsub : ((eP (eP.symm ⟨(negBits bw m₂).take L_P, by
              rw [List.length_take, ← negBitsEquiv_apply bw m₂, (eN m₂).2]
              exact min_eq_left hLP⟩)).1) = (negBits bw m₂).take L_P :=
            congrArg Subtype.val (eP.apply_symm_apply _)
          exact Subtype.ext (h.trans hsub.symm)
        · intro h
          subst h
          exact congrArg Subtype.val (eP.apply_symm_apply _)
      by_cases h1 : IsPrefixCompat (posBits bw m₁) (negBits bw m₂) <;>
        by_cases h2 : m₁ = ψ m₂
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      · exact absurd ((isPrefixCompat_of_le hlen |>.trans hiff).mp h1) h2
      · exact absurd ((isPrefixCompat_of_le hlen |>.trans hiff).mpr h2) h1
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
  · have hmin : min (Fintype.card (PosMon bw.word)) (Fintype.card (NegMon bw.word)) =
        Fintype.card (NegMon bw.word) := by
      rw [hcardP, hcardN, min_eq_right]
      exact Nat.pow_le_pow_right (by norm_num) hLN
    rw [hmin]
    let φ : PosMon bw.word → NegMon bw.word := fun m₁ =>
      eN.symm ⟨(posBits bw m₁).take L_N, by
        rw [List.length_take, ← posBitsEquiv_apply bw m₁, (eP m₁).2]
        exact min_eq_left hLN⟩
    refine rank_eq_card_of_surj_row_map M φ ?_ ?_
    · intro m₂
      let s : List Bool := negBits bw m₂ ++ List.replicate (L_P - L_N) false
      have hs : s.length = L_P := by
        simp only [s, ← negBitsEquiv_apply bw m₂, List.length_append, List.length_replicate]
        rw [(eN m₂).2]
        omega
      have hpos : posBits bw (eP.symm ⟨s, hs⟩) = s :=
        (posBitsEquiv_apply bw _).symm.trans (congrArg Subtype.val (eP.apply_symm_apply ⟨s, hs⟩))
      refine ⟨eP.symm ⟨s, hs⟩, ?_⟩
      apply eN.injective
      ext1
      dsimp [φ]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [hpos]
      simp only [s, ← negBitsEquiv_apply bw m₂]
      have htake : (eN m₂).1.length = L_N := (eN m₂).2
      rw [← htake, List.take_left]
    · intro m₁ m₂
      dsimp [M]
      rw [partialDerivMatrix_wordPoly_apply]
      have hlen : (negBits bw m₂).length ≤ (posBits bw m₁).length := by
        rw [← posBitsEquiv_apply bw m₁, ← negBitsEquiv_apply bw m₂, (eP m₁).2, (eN m₂).2]
        exact hLN
      have hiff : negBits bw m₂ = (posBits bw m₁).take (negBits bw m₂).length ↔ φ m₁ = m₂ := by
        rw [← negBitsEquiv_apply bw m₂, (eN m₂).2]
        constructor
        · intro h
          apply eN.injective
          have hsub : ((eN (eN.symm ⟨(posBits bw m₁).take L_N, by
              rw [List.length_take, ← posBitsEquiv_apply bw m₁, (eP m₁).2]
              exact min_eq_left hLN⟩)).1) = (posBits bw m₁).take L_N :=
            congrArg Subtype.val (eN.apply_symm_apply _)
          exact Subtype.ext (hsub.trans h.symm)
        · intro h
          subst h
          dsimp only [φ]
          rw [eN.apply_symm_apply]
      by_cases h1 : IsPrefixCompat (posBits bw m₁) (negBits bw m₂) <;>
        by_cases h2 : φ m₁ = m₂
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      · exact absurd ((isPrefixCompat_of_ge hlen |>.trans hiff).mp h1) h2
      · exact absurd ((isPrefixCompat_of_ge hlen |>.trans hiff).mpr h2) h1
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_right_iff.mpr (fun hp => absurd hp h2)]

theorem relrk_wordPoly_eq {F : Type*} [Field F] {n d : ℕ} (bw : BitWordSpec n d) :
    relrk bw.word (wordPoly (F := F) bw) = (2 : ℝ) ^ (-|wordSum bw.word| / 2) := by
  change ((partialDerivMatrix bw.word (wordPoly (F := F) bw)).rank : ℝ) /
      (2 : ℝ) ^ (wordAbsSum bw.word / 2) = _
  rw [rank_partialDerivMatrix_wordPoly, Nat.cast_min, card_posMon, card_negMon]
  let P_sum : ℝ := ∑ i ∈ posIdx bw.word, |bw.word.val i|
  let N_sum : ℝ := ∑ i ∈ negIdx bw.word, |bw.word.val i|
  have hsum_add : P_sum + N_sum = wordAbsSum bw.word := by
    rw [← Finset.sum_union (disjoint_posIdx_negIdx bw.word), posIdx_union_negIdx]; rfl
  have hP_eq : P_sum = ∑ i ∈ posIdx bw.word, bw.word.val i :=
    Finset.sum_congr rfl fun i hi => abs_of_pos ((mem_posIdx_iff bw.word i).mp hi)
  have hN_eq : N_sum = -∑ i ∈ negIdx bw.word, bw.word.val i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_neg ((mem_negIdx_iff bw.word i).mp hi)
  have hsum_sub : P_sum - N_sum = wordSum bw.word := by
    rw [hP_eq, hN_eq, sub_neg_eq_add, ← Finset.sum_union (disjoint_posIdx_negIdx bw.word),
      posIdx_union_negIdx]; rfl
  have hmin_rpow : min ((2 : ℝ) ^ P_sum) ((2 : ℝ) ^ N_sum) = (2 : ℝ) ^ (min P_sum N_sum) := by
    rcases le_total P_sum N_sum with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)]
  have hmin_eq : min P_sum N_sum = (wordAbsSum bw.word - |wordSum bw.word|) / 2 := by
    rw [← hsum_add, ← hsum_sub]
    rcases le_total P_sum N_sum with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
  rw [hmin_rpow, hmin_eq, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring

end RankAndRelrk

section BalancedSymmetricFormula

private noncomputable def eBits (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin k → Bool) = 2 ^ k)).symm

/-- Canonical `BitWordSpec` for a symmetric word `w ∈ {k, -k}^d` encoded by `σ : Fin d → Bool`. -/
noncomputable def symBitWord (k : ℕ) (hk : 1 ≤ k) {d : ℕ} (σ : Fin d → Bool) :
    BitWordSpec (2 ^ k) d where
  word := symWord k hk Finset.univ fun j => σ j.1
  bitLen _ := k
  abs_val_eq i := by
    change |if σ i.1 then (k : ℝ) else -(k : ℝ)| = (k : ℝ)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    split_ifs
    · exact abs_of_nonneg hk0
    · rw [abs_neg, abs_of_nonneg hk0]
  label _ := (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).trans (eBits k)

private theorem card_posIdx_eq_card_negIdx {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card =
      (negIdx (symWord k hk Finset.univ fun j => σ j.1)).card := by
  let w := symWord k hk Finset.univ fun j => σ j.1
  have hsumP : ∑ i ∈ posIdx w, w.val i = ((posIdx w).card : ℝ) * (k : ℝ) := by
    calc
      ∑ i ∈ posIdx w, w.val i = ∑ _i ∈ posIdx w, (k : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          have hpos : 0 < w.val i := (mem_posIdx_iff w i).mp hi
          change (if σ i.1 then (k : ℝ) else -(k : ℝ)) = (k : ℝ)
          split_ifs with hs
          · rfl
          · exfalso; change (if σ i.1 then (k : ℝ) else -(k : ℝ)) > 0 at hpos
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpos
            linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = ((posIdx w).card : ℝ) * (k : ℝ) := by simp
  have hsumN : ∑ i ∈ negIdx w, w.val i = -(((negIdx w).card : ℝ) * (k : ℝ)) := by
    calc
      ∑ i ∈ negIdx w, w.val i = ∑ _i ∈ negIdx w, -(k : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          have hneg : w.val i < 0 := (mem_negIdx_iff w i).mp hi
          change (if σ i.1 then (k : ℝ) else -(k : ℝ)) = -(k : ℝ)
          split_ifs with hs
          · exfalso; change (if σ i.1 then (k : ℝ) else -(k : ℝ)) < 0 at hneg
            simp only [hs, ↓reduceIte] at hneg
            linarith [Nat.cast_nonneg (α := ℝ) k]
          · rfl
      _ = -(((negIdx w).card : ℝ) * (k : ℝ)) := by simp
  have htot : (((posIdx w).card : ℝ) - ((negIdx w).card : ℝ)) * (k : ℝ) = 0 := by
    have hadd : ∑ i ∈ posIdx w, w.val i + ∑ i ∈ negIdx w, w.val i = 0 := by
      rw [← Finset.sum_union (disjoint_posIdx_negIdx w), posIdx_union_negIdx]
      exact hbal
    rw [hsumP, hsumN] at hadd
    linarith
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardR : ((posIdx w).card : ℝ) = ((negIdx w).card : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp htot).resolve_right hk0)
  exact_mod_cast hcardR

/-- Order-preserving bijection between `posIdx w` and `negIdx w` for balanced `w ∈ {k, -k}^d`. -/
noncomputable def posNegEquiv {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    posIdx (symWord k hk Finset.univ fun j => σ j.1) ≃
      negIdx (symWord k hk Finset.univ fun j => σ j.1) :=
  ((posIdx (symWord k hk Finset.univ fun j => σ j.1)).orderIsoOfFin rfl).toEquiv.symm.trans
    ((negIdx (symWord k hk Finset.univ fun j => σ j.1)).orderIsoOfFin
      (card_posIdx_eq_card_negIdx hk σ hbal).symm).toEquiv

private theorem sort_eq_ofFn_orderIsoOfFin {α : Type*} [LinearOrder α] (s : Finset α) {m : ℕ}
    (h : s.card = m) :
    s.sort (· ≤ ·) = List.ofFn (fun r : Fin m => (s.orderIsoOfFin h r).1) := by
  apply List.ext_getElem
  · simp [Finset.length_sort, h]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    rfl

private theorem flatMap_const_len_inj {α : Type*} {k : ℕ} (g₁ g₂ : α → List Bool)
    (hg₁ : ∀ x, (g₁ x).length = k) (hg₂ : ∀ x, (g₂ x).length = k) :
    ∀ l : List α, l.flatMap g₁ = l.flatMap g₂ ↔ ∀ x ∈ l, g₁ x = g₂ x
  | [] => by simp
  | a :: l' => by
    simp only [List.flatMap_cons]
    have hlen : (g₁ a).length = (g₂ a).length := (hg₁ a).trans (hg₂ a).symm
    constructor
    · intro h x hx
      obtain ⟨hhead, htail⟩ := List.append_inj h hlen
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hhead
      · exact (flatMap_const_len_inj g₁ g₂ hg₁ hg₂ l').mp htail x hx'
    · intro h
      have hhead := h a List.mem_cons_self
      have htail := (flatMap_const_len_inj g₁ g₂ hg₁ hg₂ l').mpr
        (fun x hx => h x (List.mem_cons_of_mem a hx))
      rw [hhead, htail]

private theorem isPrefixCompat_symBitWord_iff {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0)
    (m₁ : PosMon (symWord k hk Finset.univ fun j => σ j.1))
    (m₂ : NegMon (symWord k hk Finset.univ fun j => σ j.1)) :
    IsPrefixCompat (posBits (symBitWord k hk σ) m₁) (negBits (symBitWord k hk σ) m₂) ↔
      ∀ j : posIdx (symWord k hk Finset.univ fun j => σ j.1),
        (m₁ j).1 = (m₂ (posNegEquiv hk σ hbal j)).1 := by
  have hcard : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card =
      (negIdx (symWord k hk Finset.univ fun j => σ j.1)).card :=
    card_posIdx_eq_card_negIdx hk σ hbal
  have hlen1 : (posBits (symBitWord k hk σ) m₁).length =
      (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card * k := by
    rw [← posBitsEquiv_apply (symBitWord k hk σ) m₁, (posBitsEquiv (symBitWord k hk σ) m₁).2]
    simp [symBitWord]
  have hlen2 : (negBits (symBitWord k hk σ) m₂).length =
      (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card * k := by
    rw [← negBitsEquiv_apply (symBitWord k hk σ) m₂, (negBitsEquiv (symBitWord k hk σ) m₂).2]
    simp [symBitWord, hcard]
  have hlen_le : (posBits (symBitWord k hk σ) m₁).length ≤
      (negBits (symBitWord k hk σ) m₂).length := by rw [hlen1, hlen2]
  have hcompat : IsPrefixCompat (posBits (symBitWord k hk σ) m₁) (negBits (symBitWord k hk σ) m₂) ↔
      posBits (symBitWord k hk σ) m₁ = negBits (symBitWord k hk σ) m₂ := by
    rw [isPrefixCompat_of_le hlen_le]
    constructor
    · intro h
      have htake : (negBits (symBitWord k hk σ) m₂).take (posBits (symBitWord k hk σ) m₁).length =
          negBits (symBitWord k hk σ) m₂ := by
        rw [hlen1, ← hlen2]; exact List.take_length
      exact h.trans htake
    · intro h
      have htake : (negBits (symBitWord k hk σ) m₂).take (posBits (symBitWord k hk σ) m₁).length =
          negBits (symBitWord k hk σ) m₂ := by
        rw [hlen1, ← hlen2]; exact List.take_length
      exact h.trans htake.symm
  rw [hcompat]
  let isoP := (posIdx (symWord k hk Finset.univ fun j => σ j.1)).orderIsoOfFin rfl
  let isoN := (negIdx (symWord k hk Finset.univ fun j => σ j.1)).orderIsoOfFin hcard.symm
  have hpos_eq : posBits (symBitWord k hk σ) m₁ =
      (List.finRange (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card).flatMap
        fun r => List.ofFn (eBits k (m₁ (isoP r)).1) := by
    unfold posBits
    rw [sort_eq_ofFn_orderIsoOfFin (posIdx (symBitWord k hk σ).word) rfl,
      List.ofFn_eq_map, List.flatMap_map]
    refine List.flatMap_congr fun r _ => ?_
    split_ifs with hr
    · rfl
    · exact absurd (isoP r).2 hr
  have hneg_eq : negBits (symBitWord k hk σ) m₂ =
      (List.finRange (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card).flatMap
        fun r => List.ofFn (eBits k (m₂ (isoN r)).1) := by
    unfold negBits
    rw [sort_eq_ofFn_orderIsoOfFin (negIdx (symBitWord k hk σ).word) hcard.symm,
      List.ofFn_eq_map, List.flatMap_map]
    refine List.flatMap_congr fun r _ => ?_
    split_ifs with hr
    · rfl
    · exact absurd (isoN r).2 hr
  rw [hpos_eq, hneg_eq, flatMap_const_len_inj (k := k) _ _ (fun _ => by simp) (fun _ => by simp)]
  have hiso : ∀ j : posIdx (symWord k hk Finset.univ fun j => σ j.1),
      isoN (isoP.symm j) = posNegEquiv hk σ hbal j := fun j => rfl
  constructor
  · intro h j
    have hr := h (isoP.symm j) (List.mem_finRange _)
    rw [List.ofFn_inj] at hr
    have hbits := (eBits k).injective hr
    rw [isoP.apply_symm_apply j, hiso j] at hbits
    exact hbits
  · intro h r _
    rw [List.ofFn_inj]
    have h1 := h (isoP r)
    have h2 : posNegEquiv hk σ hbal (isoP r) = isoN r := by
      have := (hiso (isoP r)).symm
      simpa [isoP.symm_apply_apply] using this
    rw [h2] at h1
    exact congrArg (eBits k) h1

theorem wordPoly_symBitWord_eq_prod_sum {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    wordPoly (F := F) (symBitWord k hk σ) =
      ∏ j : posIdx (symWord k hk Finset.univ fun j => σ j.1),
        ∑ i : Fin (2 ^ k),
          MvPolynomial.X (i, j.1.1) *
            MvPolynomial.X (i, (posNegEquiv hk σ hbal j).1.1) := by
  let w := symWord k hk Finset.univ fun j => σ j.1
  let φ := posNegEquiv hk σ hbal
  unfold wordPoly
  dsimp only [symBitWord]
  have hinner : ∀ m₁ : PosMon w,
      (∑ m₂ : NegMon w,
        if IsPrefixCompat (posBits (symBitWord k hk σ) m₁) (negBits (symBitWord k hk σ) m₂) then
          MvPolynomial.monomial (combineMon w m₁ m₂) (1 : F)
        else 0) =
      ∏ j : posIdx w,
        MvPolynomial.X ((m₁ j).1, j.1.1) * MvPolynomial.X ((m₁ j).1, (φ j).1.1) := by
    intro m₁
    let m₂₀ : NegMon w := fun j' => ⟨(m₁ (φ.symm j')).1, Finset.mem_univ _⟩
    have hm₂₀_compat : ∀ j : posIdx w, (m₁ j).1 = (m₂₀ (φ j)).1 := fun j => by
      dsimp [m₂₀]; rw [φ.symm_apply_apply]
    rw [Finset.sum_eq_single m₂₀]
    · have hcompat : IsPrefixCompat (posBits (symBitWord k hk σ) m₁)
          (negBits (symBitWord k hk σ) m₂₀) :=
        (isPrefixCompat_symBitWord_iff hk σ hbal m₁ m₂₀).mpr hm₂₀_compat
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcompat hn)]
      change MvPolynomial.monomial (smMonomial Finset.univ fun i : (Finset.univ : Finset (Fin d)) =>
        if h : 0 < w.val i then (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
        else (m₂₀ ⟨i, (mem_negIdx_iff w i).mpr
          (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1) (1 : F) = _
      rw [← prod_X_eq_monomial_smMonomial]
      have huniv :
          (∏ i : ↥(Finset.univ : Finset (Fin d)), MvPolynomial.X (R := F)
            (if h : 0 < w.val i then (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
              else (m₂₀ ⟨i, (mem_negIdx_iff w i).mpr
                (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1, i.1)) =
          (∏ i ∈ posIdx w, MvPolynomial.X (R := F)
            (if h : 0 < w.val i then (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
              else (m₂₀ ⟨i, (mem_negIdx_iff w i).mpr
                (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1, i.1)) *
          (∏ i ∈ negIdx w, MvPolynomial.X (R := F)
            (if h : 0 < w.val i then (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
              else (m₂₀ ⟨i, (mem_negIdx_iff w i).mpr
                (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1, i.1)) := by
        rw [← Finset.prod_union (disjoint_posIdx_negIdx w), posIdx_union_negIdx]
      rw [huniv]
      have hP : (∏ i ∈ posIdx w, MvPolynomial.X (R := F)
          (if h : 0 < w.val i then (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
            else (m₂₀ ⟨i, (mem_negIdx_iff w i).mpr
              (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1, i.1)) =
          ∏ j : posIdx w, MvPolynomial.X (R := F) ((m₁ j).1, j.1.1) := by
        rw [← Finset.prod_coe_sort (posIdx w)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hpos : 0 < w.val j.1 := (mem_posIdx_iff w j.1).mp j.2
        simp [hpos]
      have hN : (∏ i ∈ negIdx w, MvPolynomial.X (R := F)
          (if h : 0 < w.val i then (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
            else (m₂₀ ⟨i, (mem_negIdx_iff w i).mpr
              (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1, i.1)) =
          ∏ j : posIdx w, MvPolynomial.X (R := F) ((m₁ j).1, (φ j).1.1) := by
        rw [← Finset.prod_coe_sort (negIdx w)]
        refine Fintype.prod_equiv φ.symm _ _ fun j' => ?_
        have hneg : w.val j'.1 < 0 := (mem_negIdx_iff w j'.1).mp j'.2
        have hnot : ¬ 0 < w.val j'.1 := not_lt.mpr hneg.le
        simp only [hnot, ↓reduceDIte, m₂₀]
        congr 2
        exact congrArg (fun x => x.1.1) (φ.apply_symm_apply j').symm
      rw [hP, hN, ← Finset.prod_mul_distrib]
    · intro m₂ _ hm₂
      refine ite_eq_right_iff.mpr fun hcompat => ?_
      exfalso
      apply hm₂
      have hc := (isPrefixCompat_symBitWord_iff hk σ hbal m₁ m₂).mp hcompat
      funext j'
      apply Subtype.ext
      have h := hc (φ.symm j')
      rw [φ.apply_symm_apply] at h
      exact h.symm
    · intro hm₂₀; exact absurd (Finset.mem_univ m₂₀) hm₂₀
  have hsum : (∑ m₁ : PosMon w, ∑ m₂ : NegMon w,
        if IsPrefixCompat (posBits (symBitWord k hk σ) m₁) (negBits (symBitWord k hk σ) m₂) then
          MvPolynomial.monomial (combineMon w m₁ m₂) (1 : F)
        else 0) =
      ∑ m₁ : PosMon w, ∏ j : posIdx w,
        MvPolynomial.X ((m₁ j).1, j.1.1) * MvPolynomial.X ((m₁ j).1, (φ j).1.1) :=
    Finset.sum_congr rfl fun m₁ _ => hinner m₁
  change (∑ m₁ : PosMon w, ∑ m₂ : NegMon w,
        if IsPrefixCompat (posBits (symBitWord k hk σ) m₁) (negBits (symBitWord k hk σ) m₂) then
          MvPolynomial.monomial (combineMon w m₁ m₂) (1 : F)
        else 0) = _
  rw [hsum]
  let ePos : PosMon w ≃ (posIdx w → Fin (2 ^ k)) :=
    Equiv.piCongrRight fun _ => Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _
  refine (Fintype.sum_equiv ePos _ (fun f : posIdx w → Fin (2 ^ k) =>
      ∏ j : posIdx w, MvPolynomial.X (f j, j.1.1) * MvPolynomial.X (f j, (φ j).1.1))
      (fun m₁ => ?_)).trans ?_
  · rfl
  · exact (Fintype.prod_sum (fun j i =>
      MvPolynomial.X (R := F) (i, j.1.1) * MvPolynomial.X (R := F) (i, (φ j).1.1))).symm

/-- Explicit depth-3 (product-depth 2) set-multilinear formula computing `P_w` for balanced
symmetric `w ∈ {k, -k}^d` (Appendix A). -/
noncomputable def symWordPolyFormula (F : Type*) [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    AlgFormula F (Fin (2 ^ k) × Fin d) :=
  .prod (((posIdx (symWord k hk Finset.univ fun j => σ j.1)).attach.toList).map fun j =>
    (1, .sum ((List.finRange (2 ^ k)).map fun i =>
      (1, .prod [(1, .var (i, j.1.1)),
                 (1, .var (i, (posNegEquiv hk σ hbal j).1.1))]))))

theorem symWordPolyFormula_evalComm {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    (symWordPolyFormula F hk σ hbal).evalComm = wordPoly (F := F) (symBitWord k hk σ) := by
  rw [wordPoly_symBitWord_eq_prod_sum hk σ hbal]
  unfold symWordPolyFormula
  rw [AlgFormula.evalComm_prod, List.map_map]
  have hinner : ∀ j : posIdx (symWord k hk Finset.univ fun j => σ j.1),
      ((1 : F) • (AlgFormula.sum ((List.finRange (2 ^ k)).map fun i =>
        ((1 : F), AlgFormula.prod [((1 : F), .var (i, j.1.1)),
          ((1 : F), .var (i, (posNegEquiv hk σ hbal j).1.1))]))).evalComm) =
      ∑ i : Fin (2 ^ k),
        MvPolynomial.X (i, j.1.1) * MvPolynomial.X (i, (posNegEquiv hk σ hbal j).1.1) := by
    intro j
    rw [one_smul, AlgFormula.evalComm_sum, List.map_map]
    simp only [Function.comp_def, one_smul, AlgFormula.evalComm_prod, List.map_cons,
      List.map_nil, AlgFormula.evalComm_var, List.prod_cons, List.prod_nil, mul_one]
    rw [← List.sum_toFinset _ (List.nodup_finRange (2 ^ k))]
    have htoFin : (List.finRange (2 ^ k)).toFinset = Finset.univ := by ext i; simp
    rw [htoFin]
  have hmap : (((posIdx (symWord k hk Finset.univ fun j => σ j.1)).attach.toList).map
      ((fun cg : F × AlgFormula F (Fin (2 ^ k) × Fin d) => cg.1 • cg.2.evalComm) ∘
        fun j => ((1 : F), AlgFormula.sum ((List.finRange (2 ^ k)).map fun i =>
          ((1 : F), AlgFormula.prod [((1 : F), .var (i, j.1.1)),
            ((1 : F), .var (i, (posNegEquiv hk σ hbal j).1.1))]))))) =
      (((posIdx (symWord k hk Finset.univ fun j => σ j.1)).attach.toList).map fun j =>
        ∑ i : Fin (2 ^ k),
          MvPolynomial.X (i, j.1.1) * MvPolynomial.X (i, (posNegEquiv hk σ hbal j).1.1)) :=
    List.map_congr_left fun j _ => hinner j
  rw [hmap, ← List.prod_toFinset _ (Finset.nodup_toList _)]
  have htoFin : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).attach.toList.toFinset =
      Finset.univ := by ext j; simp
  rw [htoFin]

private theorem isSetMultilinear_list_sum {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} (l : List (MvPolynomial (Fin n × Fin d) F))
    (hl : ∀ p ∈ l, IsSetMultilinear S p) : IsSetMultilinear S l.sum := by
  induction l with
  | nil => simpa using isSetMultilinear_zero S
  | cons a l' ih =>
    simp only [List.sum_cons]
    exact isSetMultilinear_add (hl a List.mem_cons_self)
      (ih fun p hp => hl p (List.mem_cons_of_mem a hp))

theorem symWordPolyFormula_isSetMultilinearFormula {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    IsSetMultilinearFormula (symWordPolyFormula F hk σ hbal) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · unfold symWordPolyFormula at hg
    cases hg with
    | refl =>
      refine ⟨Finset.univ, ?_⟩
      change IsSetMultilinear Finset.univ (symWordPolyFormula F hk σ hbal).evalComm
      rw [symWordPolyFormula_evalComm]
      exact isSetMultilinear_wordPoly _
    | child_prod hmem hsub =>
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, _, rfl⟩
      dsimp only at hsub
      let j' := posNegEquiv hk σ hbal j
      have hne : j.1.1 ≠ j'.1.1 := by
        intro h
        have h1 : j.1 ∈ posIdx (symWord k hk Finset.univ fun j => σ j.1) := j.2
        have h2 : j'.1 ∈ negIdx (symWord k hk Finset.univ fun j => σ j.1) := j'.2
        rw [Subtype.ext h] at h1
        exact Finset.disjoint_left.mp (disjoint_posIdx_negIdx _) h1 h2
      have hdisj_j : Disjoint ({j.1.1} : Finset (Fin d)) {j'.1.1} :=
        Finset.disjoint_singleton.mpr hne
      have hpair : ({j.1.1} : Finset (Fin d)) ∪ {j'.1.1} = {j.1.1, j'.1.1} := by
        ext x; simp
      cases hsub with
      | refl =>
        refine ⟨{j.1.1, j'.1.1}, ?_⟩
        rw [AlgFormula.evalComm_sum, List.map_map]
        refine isSetMultilinear_list_sum _ fun p hp => ?_
        rw [List.mem_map] at hp
        rcases hp with ⟨i, _, rfl⟩
        simp only [Function.comp_def, one_smul, AlgFormula.evalComm_prod, List.map_cons,
          List.map_nil, AlgFormula.evalComm_var, List.prod_cons, List.prod_nil, mul_one]
        rw [← hpair]
        exact isSetMultilinear_mul hdisj_j
          (isSetMultilinear_X (F := F) i j.1.1) (isSetMultilinear_X (F := F) i j'.1.1)
      | child_sum hmem2 hsub2 =>
        rw [List.mem_map] at hmem2
        rcases hmem2 with ⟨i, _, rfl⟩
        dsimp only at hsub2
        cases hsub2 with
        | refl =>
          refine ⟨{j.1.1, j'.1.1}, ?_⟩
          simp only [AlgFormula.evalComm_prod, List.map_cons, List.map_nil, one_smul,
            AlgFormula.evalComm_var, List.prod_cons, List.prod_nil, mul_one]
          rw [← hpair]
          exact isSetMultilinear_mul hdisj_j
            (isSetMultilinear_X (F := F) i j.1.1) (isSetMultilinear_X (F := F) i j'.1.1)
        | child_prod hmem3 hsub3 =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
          rcases hmem3 with rfl | rfl <;> cases hsub3
          · refine ⟨{j.1.1}, ?_⟩
            rw [AlgFormula.evalComm_var]
            exact isSetMultilinear_X (F := F) i j.1.1
          · refine ⟨{j'.1.1}, ?_⟩
            rw [AlgFormula.evalComm_var]
            exact isSetMultilinear_X (F := F) i j'.1.1
  · rw [symWordPolyFormula_evalComm]
    exact isSetMultilinear_wordPoly _

private theorem foldr_max_le {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ l, f x ≤ m) : (l.map f).foldr max 0 ≤ m := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem symWordPolyFormula_depth_le {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    (symWordPolyFormula F hk σ hbal).depth ≤ 3 := by
  unfold symWordPolyFormula
  rw [AlgFormula.depth_prod, List.map_map]
  refine Nat.le_trans (Nat.add_le_add_left (foldr_max_le _ _ 2 fun j _ => ?_) 1) (by omega)
  dsimp only [Function.comp_def]
  rw [AlgFormula.depth_sum, List.map_map]
  refine Nat.le_trans (Nat.add_le_add_left (foldr_max_le _ _ 1 fun i _ => ?_) 1) (by omega)
  simp [AlgFormula.depth_prod, AlgFormula.depth_var]

theorem symWordPolyFormula_prodDepth_le {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    (symWordPolyFormula F hk σ hbal).prodDepth ≤ 2 := by
  unfold symWordPolyFormula
  rw [AlgFormula.prodDepth_prod, List.map_map]
  refine Nat.le_trans (Nat.add_le_add_left (foldr_max_le _ _ 1 fun j _ => ?_) 1) (by omega)
  dsimp only [Function.comp_def]
  rw [AlgFormula.prodDepth_sum, List.map_map]
  refine foldr_max_le _ _ 1 fun i _ => ?_
  simp [AlgFormula.prodDepth_prod, AlgFormula.prodDepth_var]

private theorem two_mul_card_posIdx_eq {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    2 * (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card = d := by
  let w := symWord k hk Finset.univ fun j => σ j.1
  have hsum : (posIdx w).card + (negIdx w).card = d := by
    rw [← Finset.card_union_of_disjoint (disjoint_posIdx_negIdx w), posIdx_union_negIdx,
      Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_fin]
  have heq : (posIdx w).card = (negIdx w).card := card_posIdx_eq_card_negIdx hk σ hbal
  change 2 * (posIdx w).card = d
  omega

theorem symWordPolyFormula_size {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    (symWordPolyFormula F hk σ hbal).size = d * 2 ^ k := by
  unfold symWordPolyFormula
  rw [AlgFormula.size_prod, List.map_map]
  have hinner : ∀ j : posIdx (symWord k hk Finset.univ fun j => σ j.1),
      (AlgFormula.sum ((List.finRange (2 ^ k)).map fun i =>
        ((1 : F), AlgFormula.prod [((1 : F), .var (i, j.1.1)),
          ((1 : F), .var (i, (posNegEquiv hk σ hbal j).1.1))]))).size = 2 * 2 ^ k := by
    intro j
    rw [AlgFormula.size_sum, List.map_map]
    simp only [Function.comp_def, AlgFormula.size_prod, List.map_cons, List.map_nil,
      AlgFormula.size_var, List.sum_cons, List.sum_nil, add_zero, List.map_const',
      List.length_finRange, List.sum_replicate, smul_eq_mul]
    ring
  have hmap : (((posIdx (symWord k hk Finset.univ fun j => σ j.1)).attach.toList).map fun j =>
      (AlgFormula.sum ((List.finRange (2 ^ k)).map fun i =>
        ((1 : F), AlgFormula.prod [((1 : F), .var (i, j.1.1)),
          ((1 : F), .var (i, (posNegEquiv hk σ hbal j).1.1))]))).size) =
      List.replicate (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card (2 * 2 ^ k) := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, fun a ha => ?_⟩
    · simp [Finset.length_toList]
    · rw [List.mem_map] at ha
      rcases ha with ⟨j, _, rfl⟩
      exact hinner j
  dsimp only [Function.comp_def]
  rw [hmap, List.sum_replicate, smul_eq_mul, ← mul_assoc,
    mul_comm ((posIdx (symWord k hk Finset.univ fun j => σ j.1)).card) 2,
    two_mul_card_posIdx_eq hk σ hbal]

theorem symWordPolyFormula_nodeSize_le {F : Type*} [CommSemiring F] {k d : ℕ}
    (hk : 1 ≤ k) (σ : Fin d → Bool)
    (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    formulaNodeSize (symWordPolyFormula F hk σ hbal) ≤ 2 * d * 2 ^ k + d + 1 := by
  change (symWordPolyFormula F hk σ hbal).size + (symWordPolyFormula F hk σ hbal).gateCount ≤ _
  rw [symWordPolyFormula_size hk σ hbal]
  have hgate : (symWordPolyFormula F hk σ hbal).gateCount =
      1 + (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card * (1 + 2 ^ k) := by
    unfold symWordPolyFormula
    rw [AlgFormula.gateCount_prod, List.map_map]
    have hinner : ∀ j : posIdx (symWord k hk Finset.univ fun j => σ j.1),
        (AlgFormula.sum ((List.finRange (2 ^ k)).map fun i =>
          ((1 : F), AlgFormula.prod [((1 : F), .var (i, j.1.1)),
            ((1 : F), .var (i, (posNegEquiv hk σ hbal j).1.1))]))).gateCount = 1 + 2 ^ k := by
      intro j
      rw [AlgFormula.gateCount_sum, List.map_map]
      simp only [Function.comp_def, AlgFormula.gateCount_prod, List.map_cons, List.map_nil,
        AlgFormula.gateCount_var, List.sum_cons, List.sum_nil, add_zero, List.map_const',
        List.length_finRange, List.sum_replicate, smul_eq_mul, mul_one]
    have hmap : (((posIdx (symWord k hk Finset.univ fun j => σ j.1)).attach.toList).map fun j =>
        (AlgFormula.sum ((List.finRange (2 ^ k)).map fun i =>
          ((1 : F), AlgFormula.prod [((1 : F), .var (i, j.1.1)),
            ((1 : F), .var (i, (posNegEquiv hk σ hbal j).1.1))]))).gateCount) =
        List.replicate (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card (1 + 2 ^ k) := by
      rw [List.eq_replicate_iff]
      refine ⟨?_, fun a ha => ?_⟩
      · simp [Finset.length_toList]
      · rw [List.mem_map] at ha
        rcases ha with ⟨j, _, rfl⟩
        exact hinner j
    dsimp only [Function.comp_def]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hgate]
  have hpos := two_mul_card_posIdx_eq hk σ hbal
  have hle1 : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card ≤ d := by omega
  have hle2 : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card * 2 ^ k ≤ d * 2 ^ k :=
    Nat.mul_le_mul_right _ hle1
  rw [Nat.mul_add, Nat.mul_one]
  linarith

end BalancedSymmetricFormula

end Papers.lipics_ccc_2022_38
