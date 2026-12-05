module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_07196.NonSaturatingCyclic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Saturating Sumset Constructions over $\mathbb{Z}$ and Prime Cyclic Groups $\mathbb{Z}_p$

This module formalizes the final lifting and prime-modulus steps of Section 6
(, lines 690–695) of Jacob Fox, Sammy Luo, Huy Tuan Pham, and
Yunkun Zhou, *Small subsets with large sumset: Beyond the Cauchy–Davenport bound*
(`arXiv:2210.07196`), completing Theorem 1.8:

1. `exists_non_saturating_int` (lines 690–693): lifts the composite cyclic-group construction
   `A ⊆ ZMod N` to integer representatives in `Finset.Ico 0 (N : ℤ)` with doubling at most
   `2 * lam` and saturation constant `2 * ν`.
2. `exists_non_saturating_zmod_prime` (line 694): uses Bertrand's postulate to choose a prime
   factor `p_{m-1} ∈ (p / (4 * N'), p / (2 * N')]` so that `N = N' * p_{m-1} ∈ (p / 4, p / 2)`
   for every sufficiently large prime `p`, projecting `Â ⊆ Finset.Ico 0 (N : ℤ)` injectively
   into `ZMod p`.

## Main declarations

* `Papers.arxiv_2210_07196.exists_non_saturating_int`
* `Papers.arxiv_2210_07196.exists_non_saturating_zmod_prime`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 6, lines 690–695):
* Theorem 1.8 / Theorem 6.1 over `ℤ` (lines 134, 610, 690–693): `exists_non_saturating_int`.
* Theorem 1.8 / Theorem 6.1 over prime `ZMod p` (lines 134, 610, 694):
  `exists_non_saturating_zmod_prime`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Prime Sequence and Interval Lifting Helpers -/

section Helpers

private lemma exists_strictMono_primes (B : ℕ) :
    ∀ k : ℕ, ∃ p : Fin k → ℕ, (∀ i, Nat.Prime (p i)) ∧ StrictMono p ∧ ∀ i, B ≤ p i
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | k + 1 => by
    obtain ⟨p, hp, hmono, hB⟩ := exists_strictMono_primes B k
    let bound : ℕ := if hk : k = 0 then B else p ⟨k - 1, by omega⟩ + 1
    obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes bound
    refine ⟨Fin.snoc p r, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hr_prime
      · intro j; simpa using hp j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · exact (lt_irrefl (Fin.last k) hij).elim
      · exact (Nat.not_lt.mpr (Fin.le_last _) hij).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hk0 : k ≠ 0 := by omega
        have hle_last : p i' ≤ p ⟨k - 1, by omega⟩ :=
          hmono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
        have hbound : p ⟨k - 1, by omega⟩ + 1 ≤ r := by simpa [bound, hk0] using hr_ge
        omega
      · simp only [Fin.snoc_castSucc]
        exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        by_cases hk0 : k = 0
        · simpa [bound, hk0] using hr_ge
        · have hB_last : B ≤ p ⟨k - 1, by omega⟩ := hB ⟨k - 1, by omega⟩
          have hbound : p ⟨k - 1, by omega⟩ + 1 ≤ r := by simpa [bound, hk0] using hr_ge
          omega
      · intro j; simpa using hB j

private lemma card_le_two_mul_card_image_intCast (N : ℕ) {X : Finset ℤ}
    (hX : X ⊆ Finset.Ico 0 (2 * (N : ℤ))) :
    #X ≤ 2 * #(X.image (Int.cast : ℤ → ZMod N)) := by
  let Y := X.image (Int.cast : ℤ → ZMod N)
  have hcover : X ⊆ Y.biUnion fun z ↦ {(z.val : ℤ), (z.val : ℤ) + (N : ℤ)} := by
    intro a ha
    obtain ⟨ha0, ha2N⟩ := Finset.mem_Ico.mp (hX ha)
    refine Finset.mem_biUnion.mpr ⟨(a : ZMod N), Finset.mem_image_of_mem _ ha, ?_⟩
    lift a to ℕ using ha0
    have ha2N' : a < 2 * N := by exact_mod_cast ha2N
    rw [Int.cast_natCast, ZMod.val_natCast, Finset.mem_insert, Finset.mem_singleton]
    by_cases haN : a < N
    · left; exact_mod_cast (Nat.mod_eq_of_lt haN).symm
    · right
      have hmod : a % N = a - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact_mod_cast (by omega : a = a % N + N)
  calc #X ≤ #(Y.biUnion fun z ↦ {(z.val : ℤ), (z.val : ℤ) + (N : ℤ)}) :=
        Finset.card_le_card hcover
    _ ≤ ∑ _z ∈ Y, 2 :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_insert_le _ _)
    _ = 2 * #Y := by rw [Finset.sum_const, smul_eq_mul, mul_comm]


end Helpers

private lemma lift_zmod_to_ico {N s : ℕ} [NeZero N] {lam_c ε c₀ ν_c : ℝ} (hν_c : 0 ≤ ν_c)
    {A_mod : Finset (ZMod N)} (hA_ne : A_mod.Nonempty)
    (hA_lb : c₀ * (N : ℝ) ≤ (#A_mod : ℝ))
    (hA_doub : (#(A_mod + A_mod) : ℝ) ≤ lam_c * (#A_mod : ℝ))
    (hA_nonsat : ∀ B' ⊆ A_mod, (1 - ε) * (#A_mod : ℝ) ≤ (#B' : ℝ) →
      ∀ B_s ⊆ A_mod, #B_s ≤ s → (#(B' + B_s) : ℝ) ≤ ν_c * (#(B' + A_mod) : ℝ)) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Ico 0 (N : ℤ) ∧
      A.Nonempty ∧
      c₀ * (N : ℝ) ≤ (#A : ℝ) ∧
      (#(A + A) : ℝ) ≤ (2 * lam_c) * (#A : ℝ) ∧
      ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
        ∀ A_s ⊆ A, #A_s ≤ s →
          (#(A' + A_s) : ℝ) ≤ (2 * ν_c) * (#(A' + A) : ℝ) := by
  let lift : ZMod N ↪ ℤ := ⟨fun x ↦ (x.val : ℤ), fun x y h ↦
    ZMod.val_injective N (Int.ofNat.inj h)⟩
  let A : Finset ℤ := A_mod.map lift
  have hA_Ico : A ⊆ Finset.Ico 0 (N : ℤ) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt x)⟩
  have himg_add : ∀ U V : Finset (ZMod N),
      (U.map lift + V.map lift).image (Int.cast : ℤ → ZMod N) = U + V := by
    intro U V; ext z
    simp only [Finset.mem_image, Finset.mem_add, Finset.mem_map, lift]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, by simp⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x.val : ℤ) + (y.val : ℤ), ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, by simp⟩
  have hsub_sum : ∀ U V : Finset ℤ, U ⊆ A → V ⊆ A → U + V ⊆ Finset.Ico 0 (2 * (N : ℤ)) := by
    intro U V hU hV z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨ha0, haN⟩ := Finset.mem_Ico.mp (hA_Ico (hU ha))
    obtain ⟨hb0, hbN⟩ := Finset.mem_Ico.mp (hA_Ico (hV hb))
    exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
  refine ⟨A, hA_Ico, hA_ne.map, ?_, ?_, ?_⟩
  · rw [Finset.card_map]; exact hA_lb
  · have hcard_le : (#(A + A) : ℝ) ≤ 2 * (#(A_mod + A_mod) : ℝ) := by
      have h1 := card_le_two_mul_card_image_intCast N
        (hsub_sum A A Finset.Subset.rfl Finset.Subset.rfl)
      rw [himg_add A_mod A_mod] at h1
      exact_mod_cast h1
    rw [Finset.card_map]
    calc (#(A + A) : ℝ) ≤ 2 * (#(A_mod + A_mod) : ℝ) := hcard_le
      _ ≤ 2 * (lam_c * (#A_mod : ℝ)) := by gcongr
      _ = (2 * lam_c) * (#A_mod : ℝ) := by ring
  · intro A' hA' hA'_sz A_s hAs hAs_sz
    let B' := A'.image (Int.cast : ℤ → ZMod N)
    let B_s := A_s.image (Int.cast : ℤ → ZMod N)
    have hA'_inj : Set.InjOn (Int.cast : ℤ → ZMod N) ↑A' := by
      intro a ha b hb hab
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hA' ha)
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (hA' hb)
      have hxy : x = y := by simpa [lift] using hab
      rw [hxy]
    have hB'_sub : B' ⊆ A_mod := by
      intro z hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hA' ha); simpa [lift] using hx
    have hBs_sub : B_s ⊆ A_mod := by
      intro z hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hAs ha); simpa [lift] using hx
    have hB'_sz : (1 - ε) * (#A_mod : ℝ) ≤ (#B' : ℝ) := by
      rw [Finset.card_image_of_injOn hA'_inj]; simpa [A, Finset.card_map] using hA'_sz
    have hBs_sz : #B_s ≤ s := (Finset.card_image_le).trans hAs_sz
    have himg1 : (A' + A_s).image (Int.cast : ℤ → ZMod N) = B' + B_s := by
      ext z; simp only [B', B_s, Finset.mem_image, Finset.mem_add]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨(a : ZMod N), ⟨a, ha, rfl⟩, (b : ZMod N), ⟨b, hb, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by simp⟩
    have himg2 : (A' + A).image (Int.cast : ℤ → ZMod N) = B' + A_mod := by
      ext z; simp only [Finset.mem_image, Finset.mem_add, B', A, Finset.mem_map, lift]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(a : ZMod N), ⟨a, ha, rfl⟩, x, hx, by simp⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, x, hx, rfl⟩
        exact ⟨a + (x.val : ℤ), ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩
    have hcard_ub : (#(A' + A_s) : ℝ) ≤ 2 * (#(B' + B_s) : ℝ) := by
      have h1 := card_le_two_mul_card_image_intCast N (hsub_sum A' A_s hA' hAs)
      rw [himg1] at h1; exact_mod_cast h1
    have hcard_lb : (#(B' + A_mod) : ℝ) ≤ (#(A' + A) : ℝ) := by
      rw [← himg2]; exact_mod_cast Finset.card_image_le
    calc (#(A' + A_s) : ℝ) ≤ 2 * (#(B' + B_s) : ℝ) := hcard_ub
      _ ≤ 2 * (ν_c * (#(B' + A_mod) : ℝ)) := by
            gcongr; exact hA_nonsat B' hB'_sub hB'_sz B_s hBs_sub hBs_sz
      _ = (2 * ν_c) * (#(B' + A_mod) : ℝ) := by ring
      _ ≤ (2 * ν_c) * (#(A' + A) : ℝ) := by gcongr

private lemma project_ico_to_zmod_prime {p N s : ℕ} (h2N : 2 * N < p) {lam ε c₀ ν : ℝ}
    {A_int : Finset ℤ} (hA_int_Ico : A_int ⊆ Finset.Ico 0 (N : ℤ))
    (hA_int_ne : A_int.Nonempty) (hA_int_lb : (c₀ / 4) * (p : ℝ) ≤ (#A_int : ℝ))
    (hA_int_doub : (#(A_int + A_int) : ℝ) ≤ lam * (#A_int : ℝ))
    (hA_int_nonsat : ∀ A' ⊆ A_int, (1 - ε) * (#A_int : ℝ) ≤ (#A' : ℝ) →
      ∀ A_s ⊆ A_int, #A_s ≤ s → (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A_int) : ℝ)) :
    ∃ A : Finset (ZMod p),
      A.Nonempty ∧
      (c₀ / 4) * (p : ℝ) ≤ (#A : ℝ) ∧
      (#(A + A) : ℝ) ≤ lam * (#A : ℝ) ∧
      ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
        ∀ A_s ⊆ A, #A_s ≤ s →
          (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A) : ℝ) := by
  have hinj_mod_p : Set.InjOn (Int.cast : ℤ → ZMod p) ↑(Finset.Ico 0 (2 * (N : ℤ))) := by
    intro a ha b hb hab
    obtain ⟨ha0, ha2N⟩ := Finset.mem_Ico.mp ha
    obtain ⟨hb0, hb2N⟩ := Finset.mem_Ico.mp hb
    lift a to ℕ using ha0
    lift b to ℕ using hb0
    have ha2N' : a < 2 * N := by exact_mod_cast ha2N
    have hb2N' : b < 2 * N := by exact_mod_cast hb2N
    have hap : a < p := by omega
    have hbp : b < p := by omega
    have hval := congrArg ZMod.val hab
    simp only [Int.cast_natCast, ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval
    exact_mod_cast hval
  have hsub2 : ∀ U V : Finset ℤ, U ⊆ A_int → V ⊆ A_int → U + V ⊆ Finset.Ico 0 (2 * (N : ℤ)) := by
    intro U V hU hV z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨ha0, haN⟩ := Finset.mem_Ico.mp (hA_int_Ico (hU ha))
    obtain ⟨hb0, hbN⟩ := Finset.mem_Ico.mp (hA_int_Ico (hV hb))
    exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
  have hA_int_sub2 : A_int ⊆ Finset.Ico 0 (2 * (N : ℤ)) := fun a ha ↦ by
    obtain ⟨h0, hN⟩ := Finset.mem_Ico.mp (hA_int_Ico ha)
    exact Finset.mem_Ico.mpr ⟨h0, by linarith⟩
  let A : Finset (ZMod p) := A_int.image (Int.cast : ℤ → ZMod p)
  have hA_card : #A = #A_int := Finset.card_image_of_injOn (hinj_mod_p.mono hA_int_sub2)
  have himg_sum : ∀ U V : Finset ℤ,
      U.image (Int.cast : ℤ → ZMod p) + V.image (Int.cast : ℤ → ZMod p) =
        (U + V).image (Int.cast : ℤ → ZMod p) := by
    intro U V; ext z; simp only [Finset.mem_add, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ZMod p), ⟨a, ha, rfl⟩, (b : ZMod p), ⟨b, hb, rfl⟩, by simp⟩
  have hfib_img : ∀ S : Finset (ZMod p), S ⊆ A →
      (A_int.filter fun a : ℤ ↦ (a : ZMod p) ∈ S).image (Int.cast : ℤ → ZMod p) = S := by
    intro S hS; ext z; simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨a, ⟨_, ha⟩, hza⟩ ↦ hza ▸ ha, fun hz ↦ ?_⟩
    obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp (hS hz)
    exact ⟨a, ⟨ha, hza.symm ▸ hz⟩, hza⟩
  refine ⟨A, hA_int_ne.image _, by rwa [hA_card], ?_, ?_⟩
  · rw [himg_sum, Finset.card_image_of_injOn
      (hinj_mod_p.mono (hsub2 A_int A_int Finset.Subset.rfl Finset.Subset.rfl)), hA_card]
    exact hA_int_doub
  · intro A' hA' hA'_sz A_s hAs hAs_sz
    let A'_int := A_int.filter fun a : ℤ ↦ (a : ZMod p) ∈ A'
    let As_int := A_int.filter fun a : ℤ ↦ (a : ZMod p) ∈ A_s
    have hA'_card : #A'_int = #A' := by
      rw [← hfib_img A' hA', Finset.card_image_of_injOn
        (hinj_mod_p.mono ((Finset.filter_subset _ _).trans hA_int_sub2))]
    have hAs_card : #As_int = #A_s := by
      rw [← hfib_img A_s hAs, Finset.card_image_of_injOn
        (hinj_mod_p.mono ((Finset.filter_subset _ _).trans hA_int_sub2))]
    rw [← hfib_img A' hA', ← hfib_img A_s hAs, himg_sum, himg_sum,
      Finset.card_image_of_injOn (hinj_mod_p.mono
        (hsub2 A'_int As_int (Finset.filter_subset _ _) (Finset.filter_subset _ _))),
      Finset.card_image_of_injOn (hinj_mod_p.mono
        (hsub2 A'_int A_int (Finset.filter_subset _ _) Finset.Subset.rfl))]
    exact hA_int_nonsat A'_int (Finset.filter_subset _ _) (by rwa [hA'_card, ← hA_card])
      As_int (Finset.filter_subset _ _) (by rwa [hAs_card])

/-- **Non-Saturating Sumset Construction in `ℤ`** (Theorem 1.8 / Theorem 6.1 in
`arXiv:2210.07196`, lines 690–693): lifts `A ⊆ ZMod N` to integer representatives in
`Finset.Ico 0 (N : ℤ)` with density `#A ≥ c₀ * N`, doubling `#(A + A) ≤ lam * #A`, and
saturation bound `#(A' + A_s) ≤ ν * #(A' + A)`. -/
theorem exists_non_saturating_int {ν : ℝ} (hν : 0 < ν) :
    ∃ (lam ε c₀ : ℝ), 1 < lam ∧ 0 < ε ∧ 0 < c₀ ∧
      ∀ (s M_bound : ℕ), ∃ (N : ℕ) (A : Finset ℤ),
        M_bound ≤ N ∧
        A ⊆ Finset.Ico 0 (N : ℤ) ∧
        A.Nonempty ∧
        c₀ * (N : ℝ) ≤ (#A : ℝ) ∧
        (#(A + A) : ℝ) ≤ lam * (#A : ℝ) ∧
        ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
          ∀ A_s ⊆ A, #A_s ≤ s →
            (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A) : ℝ) := by
  obtain ⟨q, lam_c, ε, c₀, hq, _, hlam_c, hε, hc₀, hComp⟩ :=
    exists_non_saturating_zmod_composite (show 0 < ν / 2 by positivity)
  refine ⟨2 * lam_c, ε, c₀, by linarith, hε, hc₀, fun s M_bound ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hComp s
  let m : ℕ := max M₀ (M_bound + 1)
  obtain ⟨p, hp, hmono, hpm⟩ := exists_strictMono_primes (max (q + 1) (4 * m + 3)) m
  let N : ℕ := q * ∏ i : Fin m, p i
  have hN_pos : 0 < N := Nat.mul_pos hq.pos (Finset.prod_pos fun i _ ↦ (hp i).pos)
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hN_ge : M_bound ≤ N := by
    have hprod_ge : 2 ^ m ≤ ∏ i : Fin m, p i := by
      calc 2 ^ m = ∏ _i ∈ (Finset.univ : Finset (Fin m)), 2 := by simp
        _ ≤ ∏ i ∈ (Finset.univ : Finset (Fin m)), p i :=
            Finset.prod_le_prod (fun i _ ↦ (hp i).two_le)
    have hm_le : M_bound ≤ 2 ^ m := (by omega : M_bound ≤ m).trans Nat.lt_two_pow_self.le
    calc M_bound ≤ 1 * 2 ^ m := by omega
      _ ≤ q * ∏ i : Fin m, p i := Nat.mul_le_mul hq.pos hprod_ge
  obtain ⟨A_mod, hA_ne, hA_lb, hA_doub, hA_nonsat⟩ :=
    hM₀ m (le_max_left _ _) p hp hmono.injective hpm
  obtain ⟨A, hA_Ico, hA_ne', hA_lb', hA_doub', hA_nonsat'⟩ :=
    lift_zmod_to_ico (by positivity) hA_ne hA_lb hA_doub hA_nonsat
  refine ⟨N, A, hN_ge, hA_Ico, hA_ne', hA_lb', hA_doub', fun A' hA' hA'_sz A_s hAs hAs_sz ↦ ?_⟩
  simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    hA_nonsat' A' hA' hA'_sz A_s hAs hAs_sz

/-- **Non-Saturating Sumset Construction in Prime Cyclic Groups `ZMod p`** (Theorem 1.8 /
Theorem 6.1 in `arXiv:2210.07196`, line 694): for every `ν > 0`, there exist `lam > 1`,
`ε > 0`, and `c₀ > 0` such that for every `s : ℕ`, there exists `P₀ : ℕ` such that for every
prime `p ≥ P₀`, there exists a nonempty subset `A ⊆ ZMod p` of density `#A ≥ c₀ * p` and
doubling `#(A + A) ≤ lam * #A` such that for every `A' ⊆ A` with `#A' ≥ (1 - ε) * #A` and every
`A_s ⊆ A` with `#A_s ≤ s`, `#(A' + A_s) ≤ ν * #(A' + A)`. -/
theorem exists_non_saturating_zmod_prime {ν : ℝ} (hν : 0 < ν) :
    ∃ (lam ε c₀ : ℝ), 1 < lam ∧ 0 < ε ∧ 0 < c₀ ∧
      ∀ (s : ℕ), ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
        ∃ A : Finset (ZMod p),
          A.Nonempty ∧
          c₀ * (p : ℝ) ≤ (#A : ℝ) ∧
          (#(A + A) : ℝ) ≤ lam * (#A : ℝ) ∧
          ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
            ∀ A_s ⊆ A, #A_s ≤ s →
              (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A) : ℝ) := by
  obtain ⟨q, lam_c, ε, c₀_c, hq, _, hlam_c, hε, hc₀_c, hComp⟩ :=
    exists_non_saturating_zmod_composite (show 0 < ν / 2 by positivity)
  refine ⟨2 * lam_c, ε, c₀_c / 4, by linarith, hε, by positivity, fun s ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hComp s
  let m : ℕ := max M₀ 1
  let B : ℕ := max (q + 1) (4 * m + 3)
  obtain ⟨p_init, hp_init, hmono_init, hB_init⟩ := exists_strictMono_primes B (m - 1)
  let N' : ℕ := q * ∏ j : Fin (m - 1), p_init j
  have hN'_pos : 0 < N' := Nat.mul_pos hq.pos (Finset.prod_pos fun j _ ↦ (hp_init j).pos)
  let top_bound : ℕ := if hm1 : m - 1 = 0 then B else p_init ⟨m - 2, by omega⟩ + B
  refine ⟨4 * N' * top_bound + 5, fun p hp_fact hp_ge ↦ ?_⟩
  let k : ℕ := p / (4 * N')
  have hk_ge : top_bound ≤ k :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hk_ne : k ≠ 0 := by
    have : 1 ≤ B := by dsimp [B]; omega
    by_cases hm1 : m - 1 = 0 <;> simp [top_bound, hm1] at hk_ge <;> omega
  obtain ⟨r, hr_prime, hkr, _⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  let p_full : Fin m → ℕ := fun i ↦ if h : (i : ℕ) < m - 1 then p_init ⟨i, h⟩ else r
  have hr_ge_B : B ≤ r := by
    by_cases hm1 : m - 1 = 0
    · simp only [top_bound, hm1, ↓reduceDIte] at hk_ge; omega
    · simp only [top_bound, hm1, ↓reduceDIte] at hk_ge; omega
  have hp_full_prime : ∀ i, Nat.Prime (p_full i) := by
    intro i; dsimp [p_full]; split_ifs with h
    · exact hp_init _
    · exact hr_prime
  have hp_full_mono : StrictMono p_full := by
    intro i j hij
    dsimp [p_full]; split_ifs with hi hj hj
    · exact hmono_init hij
    · have hle : p_init ⟨i, hi⟩ ≤ p_init ⟨m - 2, by omega⟩ :=
        hmono_init.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
      have htb : p_init ⟨m - 2, by omega⟩ + B ≤ top_bound := by
        simp [top_bound, show m - 1 ≠ 0 by omega]
      have hB1 : 1 ≤ B := by dsimp [B]; omega
      omega
    · exfalso; exact hi (lt_trans (Fin.lt_def.mp hij) hj)
    · exfalso; exact Nat.ne_of_lt (Fin.lt_def.mp hij) (by omega)
  have hp_full_B : ∀ i, B ≤ p_full i := by
    intro i; dsimp [p_full]; split_ifs with h
    · exact hB_init _
    · exact hr_ge_B
  let N : ℕ := q * ∏ i : Fin m, p_full i
  have hN_eq : N = N' * r := by
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hsplit : ∏ i : Fin m, p_full i =
        p_full lastIdx * ∏ i ∈ Finset.univ.erase lastIdx, p_full i :=
      (Finset.mul_prod_erase Finset.univ p_full (Finset.mem_univ lastIdx)).symm
    have hlast : p_full lastIdx = r := by dsimp [p_full, lastIdx]; simp
    have herase : ∏ i ∈ Finset.univ.erase lastIdx, p_full i = ∏ j : Fin (m - 1), p_init j := by
      refine (Finset.prod_nbij (s := Finset.univ) (t := Finset.univ.erase lastIdx)
        (fun j : Fin (m - 1) ↦ (⟨j.1, by omega⟩ : Fin m))
        (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [lastIdx] at this; omega, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ by
          have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
          have hlt : (i : ℕ) < m - 1 := by
            have := i.isLt
            have : (i : ℕ) ≠ m - 1 := fun h ↦ hne (Fin.ext h)
            omega
          exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun j _ ↦ by dsimp [p_full]; simp [j.isLt])).symm
    dsimp [N, N']
    rw [hsplit, hlast, herase, mul_left_comm, mul_comm r]
  have h2N_lt_p : 2 * N < p := by
    have h2N_le : 2 * N ≤ p := by
      calc 2 * N = 2 * (N' * r) := by rw [hN_eq]
        _ ≤ 2 * (N' * (2 * k)) := by gcongr
        _ = (4 * N') * (p / (4 * N')) := by ring
        _ ≤ p := Nat.mul_div_le p (4 * N')
    have hp_odd : Odd p := hp_fact.out.odd_of_ne_two (by omega)
    obtain ⟨t, rfl⟩ := hp_odd
    omega
  have hp_lt_4N : (p : ℝ) ≤ 4 * (N : ℝ) := by
    have hnat : p ≤ 4 * N := by
      have hk1 : p < 4 * N' * (k + 1) := by
        have := Nat.lt_mul_div_succ p (by positivity : 0 < 4 * N')
        omega
      calc p ≤ 4 * N' * (k + 1) := hk1.le
        _ ≤ 4 * N' * r := Nat.mul_le_mul_left _ hkr
        _ = 4 * N := by rw [hN_eq]; ring
    exact_mod_cast hnat
  obtain ⟨A_comp, hA_ne, hA_lb, hA_doub, hA_nonsat⟩ :=
    hM₀ m (le_max_left _ _) p_full hp_full_prime hp_full_mono.injective hp_full_B
  have hN_pos : 0 < N := by rw [hN_eq]; exact Nat.mul_pos hN'_pos hr_prime.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  obtain ⟨A_int, hA_int_Ico, hA_int_ne, hA_int_lb, hA_int_doub, hA_int_nonsat⟩ :=
    lift_zmod_to_ico (by positivity) hA_ne hA_lb hA_doub hA_nonsat
  have hA_int_lb' : (c₀_c / 4) * (p : ℝ) ≤ (#A_int : ℝ) := by
    calc (c₀_c / 4) * (p : ℝ) ≤ (c₀_c / 4) * (4 * (N : ℝ)) := by gcongr
      _ = c₀_c * (N : ℝ) := by ring
      _ ≤ (#A_int : ℝ) := hA_int_lb
  exact project_ico_to_zmod_prime h2N_lt_p hA_int_Ico hA_int_ne hA_int_lb' hA_int_doub
    fun A' hA' hA'_sz A_s hAs hAs_sz ↦ by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        hA_int_nonsat A' hA' hA'_sz A_s hAs hAs_sz

end Papers.arxiv_2210_07196
