module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.UnitaryBasic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Four

/-!
# Propositions 3 and 8 for Unitary Groups over $\mathbb{F}_4$

This module re-exports `Papers.arxiv_2203_10801.UnitaryBasic` and proves Proposition 3
($\varphi(U_n(2))$ for $n \ge 4$) and the unitary cases of Proposition 8 ($n = 1, 2, 3$).

## Main declarations

- `symEmbedBound_unitaryF4_one`, `symEmbedBound_unitaryF4_two`, `symEmbedBound_unitaryF4_three`
- `symEmbedBound_unitaryF4_odd`, `symEmbedBound_unitaryF4_even`
-/

public section

namespace Papers.arxiv_2203_10801

section UnitaryF4

/-- **Proposition 8 (`U_1(2)`)**: $\varphi(U_1(2)) = 1$. -/
theorem symEmbedBound_unitaryF4_one :
    symEmbedBound (LinearMap.stdHermitianFormF4 1).sesqIsometryGroup
      (unitaryTransvectionSet 1) = 1 := by
  refine symEmbedBound_unitaryF4_eq_of_chain_bounds
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ ?_
  rintro c hc; rcases hc.1 0 with ⟨v, hv, hv0, _⟩
  rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_one] at hv
  change σF4 (v 0) * v 0 = 0 at hv; rw [f4_frob_mul_self_eq_zero_iff] at hv
  exact hv0 (by ext i; fin_cases i; exact hv)

/-- **Proposition 8 (`U_2(2)`)**: $\varphi(U_2(2)) = 3$. -/
theorem symEmbedBound_unitaryF4_two :
    symEmbedBound (LinearMap.stdHermitianFormF4 2).sesqIsometryGroup
      (unitaryTransvectionSet 2) = 3 := by
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  obtain ⟨_, _, hα3, _, h1α⟩ := f4_root_props hα
  let u : Fin 2 → (Fin 2 → F4) := ![ ![1, 1], ![1, α] ]
  have hu_iso : ∀ i, HF4 2 (u i) (u i) = 0 := fun i ↦ by
    rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_two]; fin_cases i
    · simp [u, map_one, f4_one_add_one]
    · simp only [u]; change σF4 1 * 1 + σF4 α * α = 0
      rw [map_one, one_mul, f4_frob_apply, ← pow_succ, hα3, f4_one_add_one]
  have h01 : HF4 2 (u 0) (u 1) ≠ 0 := by
    rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_two]; simpa [u, map_one] using h1α
  refine symEmbedBound_unitaryF4_eq_of_chain_bounds
    ⟨_, isTranspositionChain_unitaryF4Vec (by decide) u hu_iso
      (fun i h ↦ by fin_cases i <;> exact one_ne_zero (congrFun h 0)) (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
        · exact absurd rfl hij
        · exact ⟨fun h ↦ absurd h h01, fun h ↦ absurd rfl h.1⟩
        · exact ⟨fun h ↦ absurd ((map_eq_zero σF4).mp
            ((LinearMap.isSymm_stdHermitianFormF4 2).eq (u 0) (u 1) ▸ h)) h01,
            fun h ↦ absurd rfl h.2⟩
        · exact absurd rfl hij)⟩ fun c hc ↦ by
    obtain ⟨v, hv_iso, hv_ne, hv_eq, hv_pair⟩ := unitaryChain_pair hc
    let b := basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_of_isoSesqPair v hv_pair) (by simp)
    have hv2 : v 2 = b.repr (v 2) 0 • v 0 + b.repr (v 2) 1 • v 1 := by
      simpa [b, Fin.sum_univ_two] using (b.sum_repr (v 2)).symm
    have h02 : HF4 2 (v 0) (v 2) = 0 := (hv_pair 0 2 (by decide)).mpr (by decide)
    rw [hv2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv_iso 0, mul_zero,
      zero_add, mul_eq_zero] at h02
    have hc1 : b.repr (v 2) 1 = 0 :=
      h02.resolve_right (fun h ↦ ((hv_pair 0 1 (by decide)).mp h).1 rfl)
    rw [hc1, zero_smul, add_zero] at hv2
    have hc0 : b.repr (v 2) 0 ≠ 0 := fun h0 ↦ hv_ne 2 (by rw [hv2, h0, zero_smul])
    have hsmul_iso : HF4 2 (b.repr (v 2) 0 • v 0) (b.repr (v 2) 0 • v 0) = 0 := by
      rw [← hv2]; exact hv_iso 2
    have heq02 : c 0 = c 2 := by
      rw [show c 0 = unitaryTransvectionElem (v 0) (hv_iso 0) from Subtype.ext (hv_eq 0),
        show c 2 = unitaryTransvectionElem (v 2) (hv_iso 2) from Subtype.ext (hv_eq 2)]
      refine (show unitaryTransvectionElem (v 0) (hv_iso 0) =
          unitaryTransvectionElem (b.repr (v 2) 0 • v 0) hsmul_iso from Subtype.ext (by
        simp only [coe_unitaryTransvectionElem]
        exact (LinearMap.unitaryTransvection_stdHermitianFormF4_smul
          (v := v 0) (hcv := hsmul_iso) (hv_iso 0) hc0).symm)).trans
        (unitaryTransvectionElem_congr hsmul_iso (hv_iso 2) hv2.symm)
    exact absurd (hc.2.1 heq02) (by decide)

/-- Standard adjacent-pair singular vector `e_k + e_{k+1}` in $\mathbb{F}_4^n$. -/
@[expose] noncomputable def stdPairVec (n k : ℕ) : Fin n → F4 :=
  fun q ↦ if q.1 = k ∨ q.1 = k + 1 then 1 else 0

lemma stdPairVec_apply (n k : ℕ) (q : Fin n) :
    stdPairVec n k q = if q.1 = k ∨ q.1 = k + 1 then 1 else 0 := rfl

/-- Prefix vector in $\mathbb{F}_4^n$ equal to `1` on coordinates `< n - 1` and `last` at
`n - 1`. -/
@[expose] noncomputable def stdPrefixVec (n : ℕ) (last : F4) : Fin n → F4 :=
  fun q ↦ if q.1 + 1 < n then 1 else last

lemma stdPrefixVec_apply (n : ℕ) (last : F4) (q : Fin n) :
    stdPrefixVec n last q = if q.1 + 1 < n then 1 else last := rfl

private lemma fin_prefix_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun q : Fin n ↦ q.1 + 1 < n).card = n - 1 := by
  have hbij : (Finset.univ.filter fun q : Fin n ↦ q.1 + 1 < n) =
      Finset.univ.image (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hq ↦ ⟨⟨q.1, by omega⟩, Fin.ext rfl⟩,
      fun ⟨i, hi⟩ ↦ by have hi' := congrArg Fin.val hi; dsimp at hi'; omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)), Finset.card_fin]

private lemma sum_ite_prefix {n : ℕ} (hn : 1 ≤ n) (c : F4) :
    (∑ q : Fin n, if q.1 + 1 < n then c else 0) = ((n - 1 : ℕ) : F4) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fin_prefix_card hn]

private lemma sum_pair_support {n k : ℕ} (hk1 : k + 1 < n) (f : Fin n → F4)
    (hf : ∀ q : Fin n, q.1 ≠ k → q.1 ≠ k + 1 → f q = 0) :
    ∑ q : Fin n, f q = f ⟨k, by omega⟩ + f ⟨k + 1, hk1⟩ := by
  rw [Finset.sum_eq_add ⟨k, by omega⟩ ⟨k + 1, hk1⟩ (by simp [Fin.ext_iff])]
  · intro q _ hq0; exact hf q (fun h ↦ hq0.1 (Fin.ext h)) (fun h ↦ hq0.2 (Fin.ext h))
  all_goals intro h; exact absurd (Finset.mem_univ _) h

lemma hf4_stdPairVec_iso {n k : ℕ} (hk1 : k + 1 < n) :
    HF4 n (stdPairVec n k) (stdPairVec n k) = 0 := by
  rw [LinearMap.stdHermitianFormF4_apply,
    sum_pair_support hk1 _ (fun q hq0 hq1 ↦ by simp [stdPairVec, hq0, hq1])]
  simp [stdPairVec, map_one, f4_one_add_one]

lemma hf4_stdPairVec_apply {n k : ℕ} (hk1 : k + 1 < n) (y : Fin n → F4) :
    HF4 n (stdPairVec n k) y = y ⟨k, by omega⟩ + y ⟨k + 1, hk1⟩ := by
  rw [LinearMap.stdHermitianFormF4_apply,
    sum_pair_support hk1 _ (fun q hq0 hq1 ↦ by simp [stdPairVec, hq0, hq1])]
  simp [stdPairVec, map_one]

private lemma hf4_stdPrefixVec_apply {n : ℕ} (hn : 1 ≤ n) (last : F4) (y : Fin n → F4) :
    HF4 n (stdPrefixVec n last) y =
      (∑ q : Fin n, if q.1 + 1 < n then y q else 0) + σF4 last * y ⟨n - 1, by omega⟩ := by
  rw [LinearMap.stdHermitianFormF4_apply]
  have hterm (q : Fin n) : σF4 (stdPrefixVec n last q) * y q = (if q.1 + 1 < n then y q else 0) +
      (if q = ⟨n - 1, by omega⟩ then σF4 last * y ⟨n - 1, by omega⟩ else 0) := by
    have hqn := q.isLt; by_cases hq : q.1 + 1 < n
    · have hne : q ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [stdPrefixVec, hq, hne, map_one]
    · simp [stdPrefixVec, show q = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show ¬ (n - 1 + 1 < n) by omega]
  change ∑ q : Fin n, σF4 (stdPrefixVec n last q) * y q = _
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma hf4_stdPairVec_stdPairVec {n i j : ℕ} (hij : i < j) (hj1 : j + 1 < n) :
    HF4 n (stdPairVec n i) (stdPairVec n j) = if i + 1 = j then 1 else 0 := by
  rw [hf4_stdPairVec_apply (by omega)]; simp only [stdPairVec]
  split_ifs <;> simp [f4_one_add_one] <;> omega

private lemma hf4_stdPairVec_stdPrefixVec {n k : ℕ} (hk1 : k + 1 < n) (b : F4) :
    HF4 n (stdPairVec n k) (stdPrefixVec n b) = if k + 2 = n then 1 + b else 0 := by
  rw [hf4_stdPairVec_apply hk1]; dsimp only [stdPrefixVec]
  split_ifs <;> first | rfl | exact f4_one_add_one | omega

private lemma hf4_stdPrefixVec_self_pair {n : ℕ} (hn : 1 ≤ n) (a b : F4) :
    HF4 n (stdPrefixVec n a) (stdPrefixVec n b) = ((n - 1 : ℕ) : F4) + σF4 a * b := by
  rw [hf4_stdPrefixVec_apply hn]
  have hcongr : ∑ q : Fin n, (if q.1 + 1 < n then stdPrefixVec n b q else 0) =
      ∑ q : Fin n, if q.1 + 1 < n then (1 : F4) else 0 :=
    Finset.sum_congr rfl fun q _ ↦ by split_ifs with hq <;> simp [stdPrefixVec, hq]
  rw [hcongr, sum_ite_prefix hn, mul_one]; dsimp [stdPrefixVec]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma hf4_pair_of_lt {n m : ℕ} (f : Fin m → (Fin n → F4))
    (hlt : ∀ {i j : Fin m}, i.1 < j.1 → (HF4 n (f i) (f j) = 0 ↔ i.1 + 1 ≠ j.1))
    (a b : Fin m) (hab : a ≠ b) : HF4 n (f a) (f b) = 0 ↔ a.1 + 1 ≠ b.1 ∧ b.1 + 1 ≠ a.1 := by
  rcases lt_trichotomy a.1 b.1 with h1 | h2 | h3
  · rw [hlt h1]; constructor <;> intro <;> omega
  · exact absurd (Fin.ext h2) hab
  · rw [← (LinearMap.isSymm_stdHermitianFormF4 n).eq, map_eq_zero, hlt h3]
    constructor <;> intro <;> omega

/-- Explicit `n`-vector chain in $\mathbb{F}_4^n$ realizing $\varphi(U_n(2)) \ge n + 1$ for odd
`n ≥ 3`. -/
@[expose] noncomputable def unitaryOddChainVec (n : ℕ) (m : Fin n) : Fin n → F4 :=
  if m.1 + 1 < n then stdPairVec n m.1 else stdPrefixVec n 0

lemma unitaryOddChainVec_of_lt {n : ℕ} {m : Fin n} (hm : m.1 + 1 < n) :
    unitaryOddChainVec n m = stdPairVec n m.1 := by
  simp only [unitaryOddChainVec, hm, ite_true]

lemma unitaryOddChainVec_of_not_lt {n : ℕ} {m : Fin n} (hm : ¬ m.1 + 1 < n) :
    unitaryOddChainVec n m = stdPrefixVec n 0 := by
  simp only [unitaryOddChainVec, hm, ite_false]

lemma unitaryOddChainVec_apply (n : ℕ) (m q : Fin n) :
    unitaryOddChainVec n m q =
      if m.1 + 1 < n then stdPairVec n m.1 q else stdPrefixVec n 0 q := by
  dsimp [unitaryOddChainVec]; split_ifs <;> rfl

lemma unitaryOddChainVec_ne_zero {n : ℕ} (hn : 3 ≤ n) (m : Fin n) :
    unitaryOddChainVec n m ≠ 0 := by
  intro h; dsimp [unitaryOddChainVec] at h; split_ifs at h with hm
  · exact (one_ne_zero : (1 : F4) ≠ 0) (by simpa [stdPairVec] using congrFun h ⟨m.1, m.isLt⟩)
  · exact (one_ne_zero : (1 : F4) ≠ 0)
      (by simpa [stdPrefixVec, show 1 < n by omega] using congrFun h ⟨0, by omega⟩)

lemma unitaryOddChainVec_iso {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (m : Fin n) :
    HF4 n (unitaryOddChainVec n m) (unitaryOddChainVec n m) = 0 := by
  dsimp [unitaryOddChainVec]; split_ifs with hm
  · exact hf4_stdPairVec_iso hm
  · rw [hf4_stdPrefixVec_self_pair (by omega), map_zero, zero_mul, add_zero]
    exact f4_natCast_eq_zero_of_even (Nat.Odd.sub_odd hodd odd_one)

lemma unitaryOddChainVec_pair {n : ℕ} (_hn : 3 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    HF4 n (unitaryOddChainVec n a) (unitaryOddChainVec n b) = 0 ↔ a.1 + 1 ≠ b.1 ∧ b.1 + 1 ≠ a.1 :=
  hf4_pair_of_lt (unitaryOddChainVec n) (fun {i j} hij ↦ by
    have hjlt := j.isLt; have hi1 : i.1 + 1 < n := by omega
    simp only [unitaryOddChainVec, hi1, ite_true]; split_ifs with hj1
    · rw [hf4_stdPairVec_stdPairVec hij hj1]; split_ifs <;> simp [one_ne_zero] <;> omega
    · rw [hf4_stdPairVec_stdPrefixVec hi1, add_zero]; split_ifs <;> simp [one_ne_zero] <;> omega)
    a b hab

private lemma unitaryOdd_ortho_prefix {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {w : Fin n → F4} (hw0 : w ≠ 0) (hw_iso : HF4 n w w = 0)
    (hortho : ∀ i : Fin (n - 2), HF4 n w (unitaryOddChainVec n ⟨i.1, by omega⟩) = 0) :
    w ⟨0, by omega⟩ ≠ 0 ∧ w = w ⟨0, by omega⟩ • unitaryOddChainVec n ⟨n - 1, by omega⟩ := by
  have hadj : ∀ k : ℕ, (hk : k + 2 < n) → w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩ := by
    intro k hk; have hk1 : k + 1 < n := by omega
    let idx : Fin (n - 2) := ⟨k, by omega⟩
    have h0 := hortho idx
    rw [← (LinearMap.isSymm_stdHermitianFormF4 n).eq, map_eq_zero] at h0
    simp only [idx, unitaryOddChainVec, hk1, ite_true, hf4_stdPairVec_apply hk1] at h0
    have h0' : σF4 (w ⟨k, by omega⟩) + σF4 (w ⟨k + 1, hk1⟩) = 0 := by rw [← map_add, h0, map_zero]
    exact σF4.injective (by linear_combination h0' - σF4 (w ⟨k + 1, hk1⟩) * f4_two_eq_zero)
  have hconst : ∀ k : ℕ, (hk : k + 1 < n) → w ⟨k, by omega⟩ = w ⟨0, by omega⟩ := by
    intro k; induction k with | zero => intro _; rfl | succ k ih =>
      intro hk; exact (hadj k (by omega)).symm.trans (ih (by omega))
  have hlast_zero : w ⟨n - 1, by omega⟩ = 0 := by
    rw [LinearMap.stdHermitianFormF4_apply] at hw_iso
    have hterm (q : Fin n) : σF4 (w q) * w q =
        (if q.1 + 1 < n then σF4 (w ⟨0, by omega⟩) * w ⟨0, by omega⟩ else 0) +
        (if q = ⟨n - 1, by omega⟩ then
          σF4 (w ⟨n - 1, by omega⟩) * w ⟨n - 1, by omega⟩ else 0) := by
      have hqn := q.isLt; by_cases hq : q.1 + 1 < n
      · have hne : q ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hq, hne, hconst q.1 hq]
      · simp [show q = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          show ¬ (n - 1 + 1 < n) by omega]
    change ∑ q : Fin n, σF4 (w q) * w q = 0 at hw_iso
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_add_distrib,
      sum_ite_prefix (by omega), Finset.sum_ite_eq'] at hw_iso
    simpa [f4_natCast_eq_zero_of_even (Nat.Odd.sub_odd hodd odd_one),
      f4_frob_mul_self_eq_zero_iff] using hw_iso
  refine ⟨fun h0 ↦ hw0 (funext fun q ↦ by
    have hqn := q.isLt; by_cases hq : q.1 + 1 < n
    · exact (hconst q.1 hq).trans h0
    · rw [show q = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hlast_zero),
    funext fun q ↦ by
      have hqn := q.isLt; simp only [Pi.smul_apply, smul_eq_mul, unitaryOddChainVec, stdPrefixVec,
        show ¬ (n - 1 + 1 < n) by omega, ite_false, mul_ite, mul_one, mul_zero]; split_ifs with hq
      · exact hconst q.1 hq
      · rw [show q = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hlast_zero⟩

private lemma unitaryF4_odd_no_succ_chain {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    (c : Fin (n + 1) → U4 n) : ¬ IsTranspositionChain (unitaryTransvectionSet n) c := by
  intro hc; obtain ⟨v, hv_iso, hv_ne, hv_eq, hv_pair⟩ := unitaryChain_pair hc
  let u := unitaryOddChainVec n
  have hn3 : 3 ≤ n := by omega
  have hu_iso := fun i ↦ unitaryOddChainVec_iso hn3 hodd i
  obtain ⟨k, hk_eq⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hv_li : LinearIndependent F4 (fun i : Fin (n - 1) ↦ v ⟨i.1, by omega⟩) := by
    exact (linearIndependent_of_isoSesqPair v hv_pair).comp
      (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩) (fun a b h ↦ Fin.ext (Fin.mk.inj h))
  have hu_li : LinearIndependent F4 (fun i : Fin (n - 1) ↦ u ⟨i.1, by omega⟩) := by
    subst hk_eq; exact linearIndependent_of_isoSesqPair u (unitaryOddChainVec_pair hn3)
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := exists_extend_unitaryF4Chain hv_li hu_li
    (fun i : Fin (n - 1) ↦ hv_iso ⟨i.1, by omega⟩) (fun i ↦ hu_iso ⟨i.1, by omega⟩)
    (fun i ↦ hv_ne ⟨i.1, by omega⟩) (fun i ↦ unitaryOddChainVec_ne_zero hn3 ⟨i.1, by omega⟩)
    (fun i j hij ↦ hv_pair ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h))))
    (fun i j hij ↦ unitaryOddChainVec_pair hn3 ⟨i.1, by omega⟩ ⟨j.1, by
      omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h))))
  let Φg : U4 n := ⟨Φ, hΦ_mem⟩
  have hΦi := u4_conj_chain_eq Φg (fun i : Fin (n - 1) ↦ c ⟨i.1, by
    omega⟩) (fun i ↦ hv_iso ⟨i.1, by omega⟩) (fun i ↦ hu_iso ⟨i.1, by omega⟩)
    (fun i ↦ hv_eq ⟨i.1, by omega⟩) hΦ
  have htail : ∀ m : Fin (n + 1), n - 1 ≤ m.1 →
      Φg * c m * Φg⁻¹ = unitaryTransvectionElem (u ⟨n - 1, by omega⟩) (hu_iso ⟨n - 1, by omega⟩) :=
    fun m hm ↦ by
      let wm : Fin n → F4 := Φ (v m)
      have hwm_iso : HF4 n wm wm = 0 := u4_isometry_iso Φg (hv_iso m)
      have hΦm : Φg * c m * Φg⁻¹ = unitaryTransvectionElem wm hwm_iso := by
        rw [show c m = unitaryTransvectionElem (v m) (hv_iso m) from Subtype.ext (hv_eq m)]
        exact unitaryTransvectionElem_conj Φg (hv_iso m)
      have hortho : ∀ i : Fin (n - 2), HF4 n wm (u ⟨i.1, by omega⟩) = 0 := fun i ↦ by
        have hilt := i.isLt
        rw [← commute_unitaryTransvection_iff hwm_iso (hu_iso ⟨i.1, by omega⟩)]
        have hcomm' := (commute_conj_iff Φg (c m) (c ⟨i.1, by omega⟩)).mpr
          ((hc.2.2 m ⟨i.1, by omega⟩ (by simp only [ne_eq, Fin.ext_iff]; omega)).mpr
            (by dsimp; omega))
        rw [hΦm, hΦi ⟨i.1, by omega⟩] at hcomm'
        exact congrArg Subtype.val hcomm'.eq
      obtain ⟨hc0, hwm_eq⟩ := unitaryOdd_ortho_prefix hn3 hodd
        (fun h0 ↦ hv_ne m (Φ.map_eq_zero_iff.mp h0)) hwm_iso hortho
      have hsmul_iso : HF4 n (wm ⟨0, by omega⟩ • u ⟨n - 1, by omega⟩)
          (wm ⟨0, by omega⟩ • u ⟨n - 1, by omega⟩) = 0 := by rw [← hwm_eq]; exact hwm_iso
      rw [hΦm]
      refine (unitaryTransvectionElem_congr hwm_iso hsmul_iso hwm_eq).trans (Subtype.ext ?_)
      exact LinearMap.unitaryTransvection_stdHermitianFormF4_smul
        (v := u ⟨n - 1, by omega⟩) (hcv := hsmul_iso) (hu_iso ⟨n - 1, by omega⟩) hc0
  have heq_idx : (⟨n - 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
    hc.2.1 (mul_left_cancel (mul_right_cancel
      ((htail ⟨n - 1, by omega⟩ (by dsimp; omega)).trans
        (htail ⟨n, by omega⟩ (by dsimp; omega)).symm)))
  have hbad := congrArg Fin.val heq_idx; dsimp at hbad; omega

/-- **Proposition 8 (`U_3(2)`)**: $\varphi(U_3(2)) = 3$. -/
theorem symEmbedBound_unitaryF4_three :
    symEmbedBound (LinearMap.stdHermitianFormF4 3).sesqIsometryGroup
      (unitaryTransvectionSet 3) = 3 := by
  let u2 : Fin 2 → (Fin 3 → F4) := fun i ↦ unitaryOddChainVec 3 ⟨i.1, by omega⟩
  refine symEmbedBound_unitaryF4_eq_of_chain_bounds
    ⟨_, isTranspositionChain_unitaryF4Vec (by decide) u2
      (fun i ↦ unitaryOddChainVec_iso (n := 3) (by decide) (by decide) ⟨i.1, by omega⟩)
      (fun i ↦ unitaryOddChainVec_ne_zero (n := 3) (by decide) ⟨i.1, by omega⟩)
      (fun i j hij ↦ unitaryOddChainVec_pair (n := 3) (by decide) ⟨i.1, by omega⟩ ⟨j.1, by
        omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h))))⟩ fun c hc ↦ ?_
  obtain ⟨v, hv_iso, hv_ne, hv_eq, hv_pair⟩ := unitaryChain_pair hc; let u3 := unitaryOddChainVec 3
  have hu3_iso := fun i ↦ unitaryOddChainVec_iso (n := 3) (by decide) (by decide) i
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := exists_extend_unitaryF4Chain
    (linearIndependent_of_isoSesqPair v hv_pair)
    (linearIndependent_of_isoSesqPair u3 (unitaryOddChainVec_pair (n := 3) (by decide)))
    (fun i : Fin 2 ↦ hv_iso i.castSucc) (fun i ↦ hu3_iso i.castSucc)
    (fun i ↦ hv_ne i.castSucc) (fun i ↦ unitaryOddChainVec_ne_zero (n := 3) (by decide) i.castSucc)
    (fun i j hij ↦ hv_pair i.castSucc j.castSucc ((Fin.castSucc_injective 2).ne hij))
    (fun i j hij ↦ unitaryOddChainVec_pair (n := 3) (by decide) i.castSucc j.castSucc
      ((Fin.castSucc_injective 2).ne hij))
  let Φg : U4 3 := ⟨Φ, hΦ_mem⟩; let w2 : Fin 3 → F4 := Φ (v 2)
  have hw2_iso : HF4 3 w2 w2 = 0 := u4_isometry_iso Φg (hv_iso 2)
  have hΦi := u4_conj_chain_eq Φg (fun i : Fin 2 ↦ c i.castSucc)
    (fun i ↦ hv_iso i.castSucc) (fun i ↦ hu3_iso i.castSucc) (fun i ↦ hv_eq i.castSucc) hΦ
  have hΦ2 : Φg * c 2 * Φg⁻¹ = unitaryTransvectionElem w2 hw2_iso := by
    rw [show c 2 = unitaryTransvectionElem (v 2) (hv_iso 2) from Subtype.ext (hv_eq 2)]
    exact unitaryTransvectionElem_conj Φg (hv_iso 2)
  have hortho0 : HF4 3 (u3 0) w2 = 0 := by
    have h0 : HF4 3 w2 (u3 0) = 0 := by
      rw [← commute_unitaryTransvection_iff hw2_iso (hu3_iso 0)]
      have hcomm' :=
        (commute_conj_iff Φg (c 2) (c 0)).mpr ((hc.2.2 2 0 (by decide)).mpr (by decide))
      rw [hΦ2, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hΦi 0] at hcomm'
      exact congrArg Subtype.val hcomm'.eq
    exact ((LinearMap.isSymm_stdHermitianFormF4 3).eq w2 (u3 0)).symm.trans (by rw [h0, map_zero])
  have hw01 : w2 0 = w2 1 := by
    have hu3_0 : u3 0 = stdPairVec 3 0 := rfl
    rw [hu3_0, hf4_stdPairVec_apply (by decide : 0 + 1 < 3)] at hortho0
    change w2 0 + w2 1 = 0 at hortho0
    linear_combination hortho0 - w2 1 * f4_two_eq_zero
  have hw2_coord : w2 2 = 0 := by
    have hq := hw2_iso; rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_three, hw01] at hq
    change σF4 (w2 1) * w2 1 + σF4 (w2 1) * w2 1 + σF4 (w2 2) * w2 2 = 0 at hq
    have hq' : σF4 (w2 2) * w2 2 = 0 := by
      linear_combination hq - (σF4 (w2 1) * w2 1) * f4_two_eq_zero
    exact (f4_frob_mul_self_eq_zero_iff _).mp hq'
  have hw2_eq : w2 = w2 0 • u3 0 := funext fun q ↦ by
    fin_cases q <;> simp [u3, unitaryOddChainVec, stdPairVec, hw01, hw2_coord]
  have hw2_c0 : w2 0 ≠ 0 := fun h0 ↦ hv_ne 2 (Φ.map_eq_zero_iff.mp (by
    change w2 = 0; rw [hw2_eq, h0, zero_smul]))
  have ht2 : unitaryTransvectionElem w2 hw2_iso = unitaryTransvectionElem (u3 0) (hu3_iso 0) := by
    have hsmul_iso : HF4 3 (w2 0 • u3 0) (w2 0 • u3 0) = 0 := by rw [← hw2_eq]; exact hw2_iso
    refine (unitaryTransvectionElem_congr hw2_iso hsmul_iso hw2_eq).trans (Subtype.ext ?_)
    exact LinearMap.unitaryTransvection_stdHermitianFormF4_smul
      (v := u3 0) (hcv := hsmul_iso) (hu3_iso 0) hw2_c0
  have heq20 : (2 : Fin 3) = (0 : Fin 2).castSucc :=
    hc.2.1 (mul_left_cancel (mul_right_cancel
      (by rw [hΦ2, ht2, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hΦi 0])))
  exact absurd (congrArg Fin.val heq20) (by decide)

/-- **Proposition 3 (odd $n \ge 5$)**: $\varphi(U_n(2)) = n + 1$. -/
theorem symEmbedBound_unitaryF4_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    symEmbedBound (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup
      (unitaryTransvectionSet n) = n + 1 := symEmbedBound_unitaryF4_eq_of_chain_bounds
    ⟨_, isTranspositionChain_unitaryF4Vec (by omega) (unitaryOddChainVec n)
      (unitaryOddChainVec_iso (by omega) hodd) (unitaryOddChainVec_ne_zero (by omega))
      (unitaryOddChainVec_pair (by omega))⟩ (unitaryF4_odd_no_succ_chain hn hodd)

private noncomputable def unitaryEvenChainVec (n : ℕ) (α : F4) (m : Fin (n + 1)) : Fin n → F4 :=
  if m.1 + 1 < n then stdPairVec n m.1 else if m.1 = n - 1 then stdPrefixVec n α
  else stdPrefixVec n 1

private lemma unitaryEvenChainVec_ne_zero {n : ℕ} (hn : 4 ≤ n) (α : F4) (m : Fin (n + 1)) :
    unitaryEvenChainVec n α m ≠ 0 := by
  intro h; dsimp [unitaryEvenChainVec] at h; split_ifs at h with hm hmn1
  · exact (one_ne_zero : (1 : F4) ≠ 0) (by simpa [stdPairVec] using congrFun h ⟨m.1, by omega⟩)
  · exact (one_ne_zero : (1 : F4) ≠ 0)
      (by simpa [stdPrefixVec, show 1 < n by omega] using congrFun h ⟨0, by omega⟩)
  · exact (one_ne_zero : (1 : F4) ≠ 0)
      (by simpa [stdPrefixVec, show 1 < n by omega] using congrFun h ⟨0, by omega⟩)

private lemma unitaryEvenChainVec_iso {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {α : F4} (hα : α ^ 2 + α + 1 = 0) (m : Fin (n + 1)) :
    HF4 n (unitaryEvenChainVec n α m) (unitaryEvenChainVec n α m) = 0 := by
  obtain ⟨_, _, hα3, _, _⟩ := f4_root_props hα; have hodd_sub : ((n - 1 : ℕ) : F4) = 1 :=
    f4_natCast_eq_one_of_odd (Nat.Even.sub_odd (by omega) heven odd_one)
  dsimp [unitaryEvenChainVec]; split_ifs with hm hmn1
  · exact hf4_stdPairVec_iso hm
  · rw [hf4_stdPrefixVec_self_pair (by omega), hodd_sub, f4_frob_apply, ← pow_succ, hα3]
    exact f4_one_add_one
  · rw [hf4_stdPrefixVec_self_pair (by omega), hodd_sub, map_one, mul_one]; exact f4_one_add_one

private lemma unitaryEvenChainVec_pair {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {α : F4} (hα : α ^ 2 + α + 1 = 0) (a b : Fin (n + 1)) (hab : a ≠ b) :
    HF4 n (unitaryEvenChainVec n α a) (unitaryEvenChainVec n α b) = 0 ↔
      a.1 + 1 ≠ b.1 ∧ b.1 + 1 ≠ a.1 := by
  obtain ⟨_, _, _, hαp1, h1α⟩ := f4_root_props hα; have hodd_sub : ((n - 1 : ℕ) : F4) = 1 :=
    f4_natCast_eq_one_of_odd (Nat.Even.sub_odd (by omega) heven odd_one)
  exact hf4_pair_of_lt (unitaryEvenChainVec n α) (fun {i j} hij ↦ by
    have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.isLt; by_cases hi1 : i.1 + 1 < n
    · simp only [unitaryEvenChainVec, hi1, ite_true]; split_ifs with hj1 hjn1
      · rw [hf4_stdPairVec_stdPairVec hij hj1]; split_ifs <;> simp [one_ne_zero] <;> omega
      · rw [hf4_stdPairVec_stdPrefixVec hi1]; split_ifs <;> simp [h1α] <;> omega
      · rw [hf4_stdPairVec_stdPrefixVec hi1, f4_one_add_one]; split_ifs <;> simp <;> omega
    · simp only [unitaryEvenChainVec, show i.1 = n - 1 by omega, show j.1 = n by
      omega, show ¬ (n - 1 + 1 < n) by omega, show ¬ (n + 1 < n) by omega,
        show n ≠ n - 1 by omega, ite_true, ite_false]
      rw [hf4_stdPrefixVec_self_pair (by omega), hodd_sub, mul_one,
        show 1 + σF4 α = (α + 1) ^ 2 by rw [f4_frob_apply]; linear_combination - α * f4_two_eq_zero]
      simp [pow_ne_zero 2 hαp1]; omega) a b hab

/-- **Proposition 3 (even $n \ge 4$)**: $\varphi(U_n(2)) = n + 2$. -/
theorem symEmbedBound_unitaryF4_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    symEmbedBound (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup
      (unitaryTransvectionSet n) = n + 2 := by
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  exact symEmbedBound_unitaryF4_eq_of_chain_bounds
    ⟨_, isTranspositionChain_unitaryF4Vec (by omega) (unitaryEvenChainVec n α)
      (unitaryEvenChainVec_iso hn heven hα) (unitaryEvenChainVec_ne_zero hn α)
      (unitaryEvenChainVec_pair hn heven hα)⟩
    (not_isTranspositionChain_unitaryF4_of_finrank_lt (m := n + 2) (by omega))

end UnitaryF4

end Papers.arxiv_2203_10801
