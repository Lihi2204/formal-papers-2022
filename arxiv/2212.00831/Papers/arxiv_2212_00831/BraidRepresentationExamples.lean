module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, "Quantum computing with
   anyons: an $F$-matrix and braid calculator", arXiv:2212.00831,
   https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00831.BraidRepresentations
public import Papers.arxiv_2212_00831.ExamplesData

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import all Papers.arxiv_2212_00831.ComputationalBasis
import all Papers.arxiv_2212_00831.ExamplesData

/-!
# General Even Braid Generators, Fibonacci `ρ^τ_3`, and Discrepancy Counterexamples

Remaining cases of  (`source/braid_repns.tex` L114--136,
`source/braid_pf.tex` Figs. 12--13), Fibonacci `ρ^τ_3` (`source/numerical_ex.tex` L95--110),
and counterexamples to typographical errors in `source/braid_repns.tex`.
-/

public section
namespace Papers.arxiv_2212_00831
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix
universe u

/-! ### 1. Prefix-tree reduction and inductive peeling to `2 * r` strands -/
section PrefixPeeling
variable {I : Type u} [Fintype I] [DecidableEq I]

private theorem lt_spineLen_of_le_two_mul {r m j : ℕ} (hm : 2 * r ≤ m)
    (hj : j < spineLen (2 * r)) : j < spineLen m := by
  simp only [spineLen_def] at hj ⊢; split_ifs at hj ⊢ <;> omega

/-- Restrict an `m`-strand paired fusion tree (`2 * r ≤ m`, `1 ≤ r`) to its `2 * r`-strand
left prefix tree with root `T.spineVal (r - 1)`. -/
def CompTree.prefixEven {A : AnyonSystem I} {a b : I} (r : ℕ) (hr : 1 ≤ r) {m : ℕ}
    (hm : 2 * r ≤ m) (T : CompTree A a b m) : CompTree A a (T.spineVal (r - 1)) (2 * r) where
  t k := T.t ⟨k.1, by omega⟩; spine j := T.spine ⟨j.1, lt_spineLen_of_le_two_mul hm j.isLt⟩
  t_adm k := T.t_adm ⟨k.1, by omega⟩
  spine_adm j := by
    by_cases hj0 : j.1 = 0 <;>
      simpa [hj0] using T.spine_adm ⟨j.1, lt_spineLen_of_le_two_mul hm j.isLt⟩
  root_adm _ := by
    have := spineLen_two_mul (by omega : 2 ≤ r)
    have hadm : A.AdmissibleTriple (T.spineVal (r - 2)) (T.t ⟨r - 1, by omega⟩)
        (T.spineVal (r - 1)) := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [T.spineVal_even_root hr]; exact T.spineVal_even_root_adm (by omega)
      · have hjm : r - 2 < spineLen m := by rw [spineLen_def]; split_ifs <;> omega
        have hs := T.spineVal_step_adm hjm; rwa [T.t_congr (hi := succ_lt_half_of_lt_spineLen hjm)
          (hj := by omega) (by omega : r - 2 + 1 = r - 1), show r - 2 + 1 = r - 1 by omega] at hs
    simp only [show (2 * r) % 2 = 0 by omega, ↓reduceIte]
    rw [T.t_congr (hi := by omega) (hj := by omega) (show (2 * r) / 2 - 1 = r - 1 by omega)]
    by_cases hs : 0 < spineLen (2 * r)
    · have hlt : r - 3 < spineLen m := lt_spineLen_of_le_two_mul hm (by omega)
      have hsp' : T.spine ⟨spineLen (2 * r) - 1, lt_spineLen_of_le_two_mul hm
          (Nat.sub_lt hs zero_lt_one)⟩ = T.spineVal (r - 2) := by
        rw [T.spine_congr (hj := hlt) (by omega), ← T.spineVal_succ_of_lt hlt]
        exact congrArg T.spineVal (by omega)
      simpa [hs, hsp'] using hadm
    · obtain rfl : r = 2 := (by omega); simpa [hs, T.spineVal_zero (by omega : 2 ≤ m)] using hadm
  two_eq _ := by obtain rfl : r = 1 := (by omega); exact (T.spineVal_zero (by omega)).symm
  one_eq _ := (by omega); zero_eq _ := (by omega)

@[simp] theorem CompTree.prefixEven_t {A : AnyonSystem I} {a b : I} (r : ℕ) (hr : 1 ≤ r) {m : ℕ}
    (hm : 2 * r ≤ m) (T : CompTree A a b m) (k : Fin ((2 * r) / 2)) :
    (T.prefixEven r hr hm).t k = T.t ⟨k.1, by omega⟩ := (rfl)
@[simp] theorem CompTree.prefixEven_spine {A : AnyonSystem I} {a b : I} (r : ℕ) (hr : 1 ≤ r)
    {m : ℕ} (hm : 2 * r ≤ m) (T : CompTree A a b m) (j : Fin (spineLen (2 * r))) :
    (T.prefixEven r hr hm).spine j = T.spine ⟨j.1, by
      have hj := j.isLt; simp only [spineLen_def] at hj ⊢; split_ifs at hj ⊢ <;> omega⟩ := (rfl)
theorem CompTree.prefixEven_spineVal {A : AnyonSystem I} {a b : I} (r : ℕ) (hr : 1 ≤ r) {m : ℕ}
    (hm : 2 * r ≤ m) (T : CompTree A a b m) {k : ℕ} (hk : k < r) :
    (T.prefixEven r hr hm).spineVal k = T.spineVal k := by
  rcases k with _ | k'
  · rw [CompTree.spineVal_zero _ (by omega), CompTree.spineVal_zero _ (by omega)]; rfl
  · rcases eq_or_lt_of_le (by omega : k' + 1 ≤ r - 1) with hkr | hkr
    · rw [hkr, (T.prefixEven r hr hm).spineVal_even_root hr]
    · have h1 : k' < spineLen (2 * r) := by rw [spineLen_two_mul (by omega)]; omega
      rw [CompTree.spineVal_succ_of_lt _ h1,
        CompTree.spineVal_succ_of_lt _ (lt_spineLen_of_le_two_mul hm h1)]; rfl
theorem CompTree.prefixEven_root_eq_of_outer {A : AnyonSystem I} {a b : I} {r m : ℕ} (hr : 2 ≤ r)
    (hm : 2 * r ≤ m) (T₀ T : CompTree A a b m)
    (hspine : ∀ l : Fin (spineLen m), r - 2 ≤ l.1 → T.spine l = T₀.spine l) :
    T.spineVal (r - 1) = T₀.spineVal (r - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [T.spineVal_even_root (by omega), T₀.spineVal_even_root (by omega)]
  · have hl : r - 2 < spineLen m := by rw [spineLen_def]; split_ifs <;> omega
    rw [show r - 1 = (r - 2) + 1 by omega, T.spineVal_succ_of_lt hl, T₀.spineVal_succ_of_lt hl]
    exact hspine ⟨r - 2, hl⟩ le_rfl

private theorem cast_compTree_t {A : AnyonSystem I} {a l₁ l₂ : I} {m : ℕ} (h : l₁ = l₂)
    (T : CompTree A a l₁ m) (k : Fin (m / 2)) : (h ▸ T).t k = T.t k := by subst h; rfl
private theorem cast_compTree_spine {A : AnyonSystem I} {a l₁ l₂ : I} {m : ℕ} (h : l₁ = l₂)
    (T : CompTree A a l₁ m) (j : Fin (spineLen m)) :
    (h ▸ T).spine j = T.spine j := by subst h; rfl
private theorem cast_compTree_spineVal {A : AnyonSystem I} {a l₁ l₂ : I} {m : ℕ} (h : l₁ = l₂)
    (T : CompTree A a l₁ m) (k : ℕ) : (h ▸ T).spineVal k = T.spineVal k := by subst h; rfl
private theorem cast_compTree_heq {A : AnyonSystem I} {a l₁ l₂ : I} {m : ℕ} (h : l₁ = l₂)
    (T : CompTree A a l₁ m) : HEq (h ▸ T) T := by subst h; rfl
private theorem braidHomRep_eq_of_heq {A : AnyonSystem I} {a l₁ l₂ : I} {m : ℕ}
    {hm₁ hm₂ : 1 ≤ m} {g₁ g₂ : TauCeti.BraidGroup m} (hg : g₁ = g₂) {T₀ : CompTree A a l₁ m}
    {T₀' : CompTree A a l₂ m} {T : CompTree A a l₁ m} {T' : CompTree A a l₂ m} (hl : l₁ = l₂)
    (h0 : HEq T₀ T₀') (h1 : HEq T T') :
    (compBasis A a l₁ hm₁).repr (braidHomRep A a l₁ m g₁ (compBasis A a l₁ hm₁ T₀)) T =
      (compBasis A a l₂ hm₂).repr (braidHomRep A a l₂ m g₂ (compBasis A a l₂ hm₂ T₀')) T' := by
  subst hl hg; rw [heq_iff_eq] at h0 h1; subst h0 h1; rfl
private theorem dite_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] {f : P → ℂ} {g : Q → ℂ}
    (hiff : P ↔ Q) (hfg : ∀ hP hQ, f hP = g hQ) :
    (if h : P then f h else 0) = if h : Q then g h else 0 := by
  by_cases hP : P <;> simp [hP, hfg, mt hiff.mpr, hiff.mp]

private abbrev peelTarget (A : AnyonSystem I) (a b : I) {r m : ℕ} (hr : 2 ≤ r) (hm : 2 * r ≤ m)
    {k : ℕ} (hk : k < 2 * r - 1) (T₀ T : CompTree A a b m) : ℂ :=
  if h : (∀ i : Fin (m / 2), r ≤ i.1 → T.t i = T₀.t i) ∧
      (∀ l : Fin (spineLen m), r - 2 ≤ l.1 → T.spine l = T₀.spine l) then
    (compBasis A a (T₀.spineVal (r - 1)) (by omega)).repr (braidHomRep A a (T₀.spineVal (r - 1))
      (2 * r) (TauCeti.BraidGroup.sigma ⟨k, hk⟩) (compBasis A a (T₀.spineVal (r - 1)) (by omega)
        (T₀.prefixEven r (by omega) hm)))
      (CompTree.prefixEven_root_eq_of_outer hr hm T₀ T h.2 ▸ T.prefixEven r (by omega) hm)
  else 0

private theorem peel_step_bridge {A : AnyonSystem I} {a b : I} {r s m k : ℕ} {α : Type u}
    [DecidableEq α] (hr : 2 ≤ r) (hs : 2 * r ≤ 2 * s) (hsm : 2 * s ≤ m) (hk : k < 2 * r - 1)
    (T₀ T : CompTree A a b m) (q : CompTree A a b m → α) (f : α → I)
    (U : ∀ V : CompTree A a b m, CompTree A a (f (q V)) (2 * s)) (hl : ∀ V, f (q V) = V.spineVal
    (s - 1)) (ht : ∀ V i, (U V).t i = V.t ⟨i.1, by omega⟩) (hs' : ∀ V j, (U V).spine j = V.spine
    ⟨j.1, lt_spineLen_of_le_two_mul hsm j.isLt⟩) (hq : q T = q T₀ ↔ (∀ i : Fin (m / 2), s ≤ i.1 →
    T.t i = T₀.t i) ∧ (∀ j : Fin (spineLen m), s - 2 ≤ j.1 → T.spine j = T₀.spine j))
    (ih : ∀ U', (compBasis A a (f (q T₀)) (by omega)).repr (braidHomRep A a (f (q T₀)) (2 * s)
      (TauCeti.BraidGroup.sigma ⟨k, by omega⟩) (compBasis A a (f (q T₀)) (by omega) (U T₀))) U' =
      peelTarget A a (f (q T₀)) hr hs hk (U T₀) U') : (if h : q T = q T₀ then (compBasis A a
      (f (q T₀)) (by omega)).repr (braidHomRep A a (f (q T₀)) (2 * s) (TauCeti.BraidGroup.sigma
      ⟨k, by omega⟩) (compBasis A a (f (q T₀)) (by omega) (U T₀))) ((congrArg f h) ▸ U T) else 0) =
      peelTarget A a b hr (by omega) hk T₀ T := by
  by_cases hℓ : q T = q T₀
  · have hlT := congrArg f hℓ; have htail := hq.mp hℓ; rw [dite_eq_left_of_eq_true (eq_true hℓ), ih]
    refine dite_zero_congr ⟨fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩,
      fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩ fun _ _ ↦ ?_
    · by_cases his : i.1 < s <;>
        [simpa [cast_compTree_t, ht] using hti ⟨i.1, by omega⟩ hi; exact htail.1 i (by omega)]
    · by_cases hjs : j.1 < spineLen (2 * s)
      · simpa [cast_compTree_spine, hs'] using hli ⟨j.1, hjs⟩ hj
      · rw [spineLen_two_mul (by omega : 2 ≤ s)] at hjs; exact htail.2 j (by omega)
    · simpa [cast_compTree_t, ht] using hti ⟨i.1, by omega⟩ hi
    · simpa [cast_compTree_spine, hs'] using hli ⟨j.1, lt_spineLen_of_le_two_mul hsm j.isLt⟩ hj
    · have hsv (V : CompTree A a b m) : (U V).spineVal (r - 1) = V.spineVal (r - 1) := by
        rcases eq_or_lt_of_le (by omega : r ≤ s) with rfl | hrs
        · rw [(U V).spineVal_even_root (by omega), hl]
        · have hj : r - 2 < spineLen (2 * s) := by rw [spineLen_two_mul (by omega)]; omega
          rw [show r - 1 = (r - 2) + 1 by omega, (U V).spineVal_succ_of_lt hj,
            V.spineVal_succ_of_lt (lt_spineLen_of_le_two_mul hsm hj), hs']
      exact braidHomRep_eq_of_heq rfl (hsv T₀) (CompTree.heq_of_eq (hsv T₀)
          (fun i : Fin (2 * r / 2) ↦ ht T₀ ⟨i.1, by omega⟩) fun j ↦ hs' T₀ _)
        ((cast_compTree_heq _ _).trans ((CompTree.heq_of_eq ((cast_compTree_spineVal hlT (U T)
          (r - 1)).trans (hsv T)) (fun i : Fin (2 * r / 2) ↦ (cast_compTree_t hlT (U T) _).trans
          (ht T ⟨i.1, by omega⟩)) fun j ↦ (cast_compTree_spine hlT (U T) _).trans (hs' T _)).trans
          (cast_compTree_heq _ _).symm))
  · rw [dite_eq_right_of_eq_false (eq_false hℓ)]; dsimp only [peelTarget]; split_ifs with houter
    · exact absurd (hq.mpr ⟨fun i hi ↦ houter.1 i (by omega), fun j hj ↦ houter.2 j (by omega)⟩) hℓ
    · rfl

private theorem braidHomRep_peel_two_mul_aux (A : AnyonSystem I) (a : I) {r : ℕ} (hr : 2 ≤ r)
    {k : ℕ} (hk : k < 2 * r - 1) : ∀ (d s : ℕ) (_hs : s = r + d) (b : I)
      (T₀ T : CompTree A a b (2 * s)), (compBasis A a b (by omega)).repr (braidHomRep A a b (2 * s)
        (TauCeti.BraidGroup.sigma ⟨k, by omega⟩) (compBasis A a b (by omega) T₀)) T =
      peelTarget A a b hr (by omega) hk T₀ T
  | 0, _, rfl, b, T₀, T => by
    dsimp only [peelTarget]; split_ifs with houter
    · exact braidHomRep_eq_of_heq (by simp) (T₀.spineVal_even_root (by omega : 1 ≤ r)).symm
        (CompTree.heq_of_eq (T₀.spineVal_even_root (by omega)).symm (fun _ ↦ rfl) fun _ ↦ rfl)
        ((CompTree.heq_of_eq (T.spineVal_even_root (by omega)).symm (fun _ ↦ rfl)
          fun _ ↦ rfl).trans (cast_compTree_heq _ _).symm)
    · exact absurd ⟨fun i _ ↦ absurd i.isLt (by omega), fun l _ ↦ by
        have := lt_of_lt_of_eq l.isLt (spineLen_two_mul hr); omega⟩ houter
  | d + 1, s, hs, b, T₀, T => by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [braidHomRep_peelEven A a b (r := s') (by omega) (k := k) (by omega) T₀ T]; dsimp only
    have hsp_lt : s' - 2 < spineLen (2 * (s' + 1)) := by rw [spineLen_two_mul (by omega)]; omega
    have hrootEq (c : CompTree A a b (2 * (s' + 1))) : c.spineVal (s' - 1) = c.spine ⟨s' - 2,
      hsp_lt⟩ := by rw [show s' - 1 = (s' - 2) + 1 by omega, c.spineVal_succ_of_lt hsp_lt]
    have hs'_lt : s' < 2 * (s' + 1) / 2 := by rw [Nat.mul_div_cancel_left _ (by decide)]; omega
    refine peel_step_bridge hr (by omega) (by omega) hk T₀ T (fun V ↦ (compTreeEvenStepEquiv A a b
      (by omega : 1 ≤ s') V).1.1) Prod.fst (fun V ↦ (compTreeEvenStepEquiv A a b
      (by omega : 1 ≤ s') V).2) (fun V ↦ congrArg Prod.fst (compTreeEvenStepEquiv_apply_fst A a b
      (by omega) V)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ⟨fun hℓ ↦ ⟨fun i _ ↦ by
        have := lt_of_lt_of_eq i.isLt (Nat.mul_div_cancel_left (s' + 1) (by decide))
        rw [show i = ⟨s', hs'_lt⟩ from Fin.ext (by dsimp; omega)]
        simpa using congrArg Prod.snd hℓ, fun l _ ↦ by
          have := lt_of_lt_of_eq l.isLt (spineLen_two_mul (by omega))
          rw [show l = ⟨s' - 2, hsp_lt⟩ from Fin.ext (by dsimp; omega)]
          simpa [hrootEq] using congrArg Prod.fst hℓ⟩, fun ⟨hti, hli⟩ ↦ Prod.ext
        (by simpa [hrootEq] using hli ⟨s' - 2, hsp_lt⟩ (by dsimp; omega))
        (by simpa using hti ⟨s', hs'_lt⟩ (by dsimp; omega))⟩
      (fun U' ↦ braidHomRep_peel_two_mul_aux A a hr hk d s' (by omega) _ _ U')

/-- Inductive peeling of left-prefix braid generators (`k < 2 * r - 1`, `2 ≤ r`, `2 * r ≤ m`)
from `CompTree A a b m` down to the `2 * r`-strand prefix tree `T₀.prefixEven r`. -/
theorem braidHomRep_peel_to_even (A : AnyonSystem I) (a b : I) {r m : ℕ} (hr : 2 ≤ r)
    (hm : 2 * r ≤ m) {k : ℕ} (hk : k < 2 * r - 1) (T₀ T : CompTree A a b m) :
    (compBasis A a b (by omega)).repr (braidHomRep A a b m (TauCeti.BraidGroup.sigma ⟨k, by omega⟩)
        (compBasis A a b (by omega) T₀)) T =
      if houter : (∀ i : Fin (m / 2), r ≤ i.1 → T.t i = T₀.t i) ∧
          (∀ l : Fin (spineLen m), r - 2 ≤ l.1 → T.spine l = T₀.spine l) then
        (compBasis A a (T₀.spineVal (r - 1)) (by omega)).repr (braidHomRep A a (T₀.spineVal (r - 1))
          (2 * r) (TauCeti.BraidGroup.sigma ⟨k, hk⟩) (compBasis A a (T₀.spineVal (r - 1)) (by omega)
            (T₀.prefixEven r (by omega) hm)))
          ((CompTree.prefixEven_root_eq_of_outer hr hm T₀ T houter.2) ▸
            (T.prefixEven r (by omega) hm))
      else 0 := by
  rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
  · exact braidHomRep_peel_two_mul_aux A a hr hk (s - r) s (by omega) b T₀ T
  · rw [braidHomRep_peelOdd A a b (by omega : 1 ≤ s) (k := k) (by omega) T₀ T]; dsimp only
    have hsp_lt : s - 2 < spineLen (2 * s + 1) := by rw [spineLen_two_mul_add_one (by omega)]; omega
    have hrootEq (c : CompTree A a b (2 * s + 1)) : c.spineVal (s - 1) = c.spine ⟨s - 2,
      hsp_lt⟩ := by rw [show s - 1 = (s - 2) + 1 by omega, c.spineVal_succ_of_lt hsp_lt]
    exact peel_step_bridge hr (by omega) (by omega) hk T₀ T
      (fun V ↦ (compTreeOddEquivEven A a b (by omega : 1 ≤ s) V).1.1) id
      (fun V ↦ (compTreeOddEquivEven A a b (by omega : 1 ≤ s) V).2)
      (fun V ↦ compTreeOddEquivEven_apply_fst A a b (by omega) V) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      ⟨fun hℓ ↦ ⟨fun i _ ↦ absurd i.isLt (by omega), fun l _ ↦ by
        have := lt_of_lt_of_eq l.isLt (spineLen_two_mul_add_one (by omega))
        rw [show l = ⟨s - 2, hsp_lt⟩ from Fin.ext (by dsimp; omega)]; simpa [hrootEq] using hℓ⟩,
       fun ⟨_, hli⟩ ↦ by simpa [hrootEq] using hli ⟨s - 2, hsp_lt⟩ (by dsimp; omega)⟩
      (fun U' ↦ braidHomRep_peel_two_mul_aux A a hr hk (s - r) s (by omega) _ _ U')

end PrefixPeeling

/-! ### 2. General even-indexed generators (, Figs. 12--13) -/
section GeneralEvenGenerators
variable {I : Type u} [Fintype I] [DecidableEq I]

private theorem eqToHom_whiskerRight_tensorPowSuccIso_hom (A : AnyonSystem I) (a : I) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) : eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a)) h) ▷ simpleObj A a ≫
      (TauCeti.tensorPowSuccIso (simpleObj A a) n₂).hom = (TauCeti.tensorPowSuccIso
      (simpleObj A a) n₁).hom ≫ eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a))
      (congrArg (· + 1) h)) := by subst h; simp
private theorem pairedPowIso_three_eq (A : AnyonSystem I) (a : I) : (simpleObj A a ◁
    (ρ_ (simpleObj A a)).inv) ▷ simpleObj A a ≫ (TauCeti.tensorPowSuccIso (simpleObj A a) 2).hom =
    eqToHom (pairedPow_three A a).symm ≫ (pairedPowIso A a 3).hom := by
  rw [pairedPowIso_three_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  simp only [TauCeti.tensorPowSuccIso_succ_hom, TauCeti.tensorPowSuccIso_zero_hom]; monoidal
private theorem pairedPowIso_four_eq (A : AnyonSystem I) (a : I) : ((simpleObj A a ◁
    (ρ_ (simpleObj A a)).inv) ⊗ₘ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv)) ≫
    (TauCeti.tensorPowAddIso (simpleObj A a) 2 2).hom = eqToHom (pairedPow_four A a).symm ≫
    (pairedPowIso A a 4).hom := by
  rw [pairedPowIso_four_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  simp only [TauCeti.tensorPowAddIso_succ_hom, TauCeti.tensorPowAddIso_zero, whiskerLeft_comp]
  monoidal
private theorem tensorHom_comp4_whisker {A : AnyonSystem I} {V W X Y Z P Q : AnyonCat A}
    (f₁ : V ⟶ W) (f₂ : W ⟶ X) (f₃ : X ⟶ Y) (f₄ : Y ⟶ Z) (g : P ⟶ Q) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ⊗ₘ g = (f₁ ▷ P) ≫ (f₂ ⊗ₘ g) ≫ (f₃ ▷ Q) ≫ (f₄ ▷ Q) := by
  rw [tensorHom_def, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← whisker_exchange f₄ g, ← whisker_exchange_assoc f₃ g, ← tensorHom_def_assoc]

private theorem conj_paired_block_crossing (A : AnyonSystem I) (a : I) (k n₀ m : ℕ)
    {X P Q : AnyonCat A} (hobj : X = (pairedPowEven A a (k + 1) ⊗ P) ⊗ Q)
    (hPn : pairedPow A a n₀ = P ⊗ Q) (iso : X ≅ TauCeti.tensorPow (simpleObj A a) m)
    (hm : n₀ + 2 * (k + 1) = m) (j₀ : Fin (n₀ - 1)) (j : Fin (m - 1)) (hj : 2 * (k + 1) + j₀.1 =
    j.1) (hhom : iso.hom = eqToHom hobj ≫ (α_ (pairedPowEven A a (k + 1)) P Q).hom ≫
    pairedPowEven A a (k + 1) ◁ (eqToHom hPn.symm ≫ (pairedPowIso A a n₀).hom) ≫
    ((pairedPowEvenIso A a (k + 1)).hom ▷ TauCeti.tensorPow (simpleObj A a) n₀ ≫
    (TauCeti.tensorPowAddIso (simpleObj A a) (2 * (k + 1)) n₀).hom ≫
    eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a)) hm))) : iso.hom ≫
    (tensorPowCrossingIso (β_ (simpleObj A a) (simpleObj A a)) (n := m) j).hom ≫
    iso.inv = eqToHom hobj ≫ ((α_ (pairedPowEven A a (k + 1)) P Q).hom ≫ pairedPowEven A a (k + 1) ◁
    (eqToHom hPn.symm ≫ pairedCrossing A a n₀ j₀ ≫ eqToHom hPn) ≫
    (α_ (pairedPowEven A a (k + 1)) P Q).inv) ≫ eqToHom hobj.symm := by
  let L := pairedPowEven A a (k + 1); let Pn := eqToIso hPn.symm ≪≫ pairedPowIso A a n₀
  let M := whiskerRightIso (pairedPowEvenIso A a (k + 1)) (TauCeti.tensorPow (simpleObj A a) n₀) ≪≫
    TauCeti.tensorPowAddIso (simpleObj A a) (2 * (k + 1)) n₀ ≪≫ eqToIso (congrArg
    (TauCeti.tensorPow (simpleObj A a)) hm)
  have hhom' : iso.hom = eqToHom hobj ≫ (α_ L P Q).hom ≫ L ◁ Pn.hom ≫ M.hom := by
    simpa only [L, Pn, M, Iso.trans_hom, whiskerRightIso_hom, eqToIso.hom] using hhom
  have hM : M.hom ≫ (tensorPowCrossingIso (β_ (simpleObj A a) (simpleObj A a))
      (n := m) j).hom ≫ M.inv = L ◁ (tensorPowCrossingIso (β_ (simpleObj A a)
      (simpleObj A a)) (n := n₀) j₀).hom := by
    simp only [M, L, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      eqToIso.hom, eqToIso.inv, Category.assoc]
    rw [← tensorPowCrossingIso_hom_eqToHom_assoc _ hm ⟨2 * (k + 1) + j₀.1, by omega⟩ j hj,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ←
      whiskerLeft_tensorPowCrossingIso_hom_tensorPowAddIso_hom_assoc _ (2 * (k + 1)) n₀ j₀,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc (pairedPowEvenIso A a (k + 1)).hom,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have hinv : iso.inv = M.inv ≫ L ◁ Pn.inv ≫ (α_ L P Q).inv ≫ eqToHom hobj.symm := by
    apply Iso.inv_ext; rw [hhom']; simp only [Category.assoc]
    rw [M.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Pn.hom_inv_id,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl]
  rw [hhom', hinv]; simp only [Category.assoc]
  rw [reassoc_of% hM, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [L, Pn, pairedCrossing_def, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    Category.assoc]

private theorem pairedCrossing_odd_tail_eq (A : AnyonSystem I) (a : I) (k : ℕ) (hobj : pairedPow A
    a (2 * (k + 2) + 1) = (pairedPowEven A a (k + 1) ⊗ (simpleObj A a ⊗ simpleObj A a)) ⊗
    simpleObj A a) : pairedCrossing A a (2 * (k + 2) + 1) ⟨2 * (k + 2) - 1, by omega⟩ =
    eqToHom hobj ≫ ((α_ (pairedPowEven A a (k + 1)) (simpleObj A a ⊗ simpleObj A a)
    (simpleObj A a)).hom ≫ pairedPowEven A a (k + 1) ◁ (eqToHom (pairedPow_three A a).symm ≫
    pairedCrossing A a 3 ⟨1, by decide⟩ ≫ eqToHom (pairedPow_three A a)) ≫
    (α_ (pairedPowEven A a (k + 1)) (simpleObj A a ⊗ simpleObj A a) (simpleObj A a)).inv) ≫
    eqToHom hobj.symm := by
  rw [pairedCrossing_def]
  refine conj_paired_block_crossing A a k 3 (2 * (k + 2) + 1) hobj (pairedPow_three A a)
    (pairedPowIso A a (2 * (k + 2) + 1)) (by omega) ⟨1, by decide⟩ ⟨2 * (k + 2) - 1, by omega⟩
    (by dsimp; omega) ?_
  have hnat := associator_naturality (pairedPowEvenIso A a (k + 1)).hom
    (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv) (𝟙 (simpleObj A a)); simp only [tensorHom_id] at hnat
  rw [pairedPowIso_two_mul_add_one_hom A a (by omega : 1 ≤ k + 2), pairedPowEvenIso_add_two_hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (eqToHom _), eqToHom_whiskerRight, eqToHom_trans,
    eqToHom_whiskerRight_tensorPowSuccIso_hom A a (by omega : 2 + 2 * (k + 1) = 2 * (k + 2)),
    TauCeti.tensorPowAddIso_hom_whiskerRight_tensorPowSuccIso_hom_assoc _ (2 * (k + 1)) 2,
    eqToHom_trans, reassoc_of% hnat, ← id_tensorHom (X := TauCeti.tensorPow (simpleObj A a)
    (2 * (k + 1))), tensorHom_comp_tensorHom_assoc, Category.comp_id, pairedPowIso_three_eq,
    tensorHom_def']; simp only [Category.assoc]

private theorem pairedCrossingEven_step_eq (A : AnyonSystem I) (a : I) (k : ℕ) (hobj :
    pairedPowEven A a (k + 3) = (pairedPowEven A a (k + 1) ⊗ (simpleObj A a ⊗ simpleObj A a)) ⊗
    (simpleObj A a ⊗ simpleObj A a)) : pairedCrossingEven A a (k + 3) ⟨2 * k + 3, by omega⟩ =
    eqToHom hobj ≫ ((α_ (pairedPowEven A a (k + 1)) (simpleObj A a ⊗ simpleObj A a)
    (simpleObj A a ⊗ simpleObj A a)).hom ≫ pairedPowEven A a (k + 1) ◁
    (eqToHom (pairedPow_four A a).symm ≫ pairedCrossing A a 4 ⟨1, by decide⟩ ≫
    eqToHom (pairedPow_four A a)) ≫ (α_ (pairedPowEven A a (k + 1))
    (simpleObj A a ⊗ simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).inv) ≫ eqToHom hobj.symm := by
  rw [pairedCrossingEven_def]
  refine conj_paired_block_crossing A a k 4 (2 * (k + 3)) hobj (pairedPow_four A a)
    (pairedPowEvenIso A a (k + 3)) (by omega) ⟨1, by decide⟩ ⟨2 * k + 3, by omega⟩
    (by dsimp; omega) ?_
  have hnat := associator_naturality (pairedPowEvenIso A a (k + 1)).hom
    (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv) (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv)
  rw [pairedPowEvenIso_add_two_hom A a (k + 1), pairedPowEvenIso_add_two_hom A a k,
    tensorHom_comp4_whisker, Category.assoc, Category.assoc, eqToHom_whiskerRight,
    ← Category.assoc (eqToHom _), eqToHom_trans]; simp only [Category.assoc]
  have hEq := TauCeti.eqToHom_whiskerRight_tensorPowAddIso_hom (simpleObj A a)
    (by omega : 2 + 2 * (k + 1) = 2 * (k + 2)) 2
  rw [reassoc_of% hEq, reassoc_of% (TauCeti.tensorPowAddIso_assoc (simpleObj A a) (2 * (k + 1))
    2 2), eqToHom_trans_assoc, eqToHom_trans, reassoc_of% hnat, ← id_tensorHom (X :=
    TauCeti.tensorPow (simpleObj A a) (2 * (k + 1))), tensorHom_comp_tensorHom_assoc,
    Category.comp_id, pairedPowIso_four_eq, tensorHom_def']; simp only [Category.assoc]

private theorem eqToHom_conj_mat_rev {A : AnyonSystem I} {X Y : AnyonCat A} (h : X = Y)
    (f : X ⟶ X) (c : I) (q p : Y.Idx c) : (eqToHom h.symm ≫ f ≫ eqToHom h).mat c q p =
      f.mat c (Equiv.cast (congrArg (fun Z : AnyonCat A ↦ Z.Idx c) h.symm) q)
        (Equiv.cast (congrArg (fun Z : AnyonCat A ↦ Z.Idx c) h.symm) p) := by subst h; simp
private theorem cast_tensor_left_idx {A : AnyonSystem I} {X₁ X₂ Y : AnyonCat A} (h : X₁ = X₂)
    {a b r : I} (adm : A.AdmissibleTriple a r b) (x : X₂.Idx a) (y : Y.Idx r) :
    (⟨a, r, adm, Equiv.cast (congrArg (fun W : AnyonCat A ↦ W.Idx a) h.symm) x, y⟩ :
        (X₁ ⊗ Y).Idx b) = Equiv.cast (congrArg (fun W : AnyonCat A ↦ W.Idx b)
      (congrArg (· ⊗ Y) h).symm) (⟨a, r, adm, x, y⟩ : (X₂ ⊗ Y).Idx b) := by subst h; rfl
private theorem cast_cast_eq_cast {α β γ : Type u} (h₁ : α = β) (h₂ : β = γ) (h₃ : α = γ)
    (x : α) : Equiv.cast h₂ (Equiv.cast h₁ x) = Equiv.cast h₃ x := by subst h₁; subst h₂; rfl

private theorem conj_prefixEven_ite {A : AnyonSystem I} {a b : I} {k m : ℕ} (hm : 2 * (k + 2) ≤ m)
    {l l₀ : I} (c : CompTree A a l (2 * (k + 1))) (c₀ : CompTree A a l₀ (2 * (k + 1)))
    (T₀ T : CompTree A a b m) (hl : l = T.spineVal k) (hl₀ : l₀ = T₀.spineVal k)
    (hc : HEq c (T.prefixEven (k + 1) (by omega) (by omega)))
    (hc₀ : HEq c₀ (T₀.prefixEven (k + 1) (by omega) (by omega)))
    {R : Prop} {dP : Decidable (l = l₀)}
    {dQ : ∀ hL : l = l₀, Decidable (hL ▸ (pairedPowEvenIdxEquivCompTree A a l (by omega)).symm c =
      (pairedPowEvenIdxEquivCompTree A a l₀ (by omega)).symm c₀)} {dR : Decidable R}
    (hR : ((∀ i : Fin (m / 2), i.1 < k + 1 → T.t i = T₀.t i) ∧
      (∀ j : Fin (spineLen m), j.1 < k → T.spine j = T₀.spine j)) ↔ R) (f g : ℂ) (hfg : R → f = g) :
    (@dite ℂ (l = l₀) dP (fun hL ↦ @ite ℂ (hL ▸ (pairedPowEvenIdxEquivCompTree A a l
      (by omega)).symm c = (pairedPowEvenIdxEquivCompTree A a l₀ (by omega)).symm c₀)
      (dQ hL) f 0) (fun _ ↦ 0)) = @ite ℂ R dR g 0 := by
  have hmain : (∃ hL : l = l₀, hL ▸ (pairedPowEvenIdxEquivCompTree A a l (by omega)).symm c =
      (pairedPowEvenIdxEquivCompTree A a l₀ (by omega)).symm c₀) ↔ R := by
    refine Iff.trans ?_ hR; subst hl; subst hl₀; constructor
    · rintro ⟨hL, hx⟩
      rw [cast_pairedPowEvenIdx (by omega) hL, (Equiv.symm _).apply_eq_iff_eq, CompTree.heq_eq_iff]
        at hx
      have hpx := (hc.symm.trans hx).trans hc₀; rw [← CompTree.heq_eq_iff hL] at hpx
      refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
      · simpa [cast_compTree_t] using congrArg (fun u : CompTree A a (T₀.spineVal k)
          (2 * (k + 1)) ↦ u.t ⟨i.1, by omega⟩) hpx
      · by_cases hjs : j.1 < spineLen (2 * (k + 1))
        · simpa [cast_compTree_spine] using congrArg (fun u : CompTree A a (T₀.spineVal k)
            (2 * (k + 1)) ↦ u.spine ⟨j.1, hjs⟩) hpx
        · rcases k with _ | k'; · omega
          rw [spineLen_two_mul (by omega)] at hjs
          have hlm : k' < spineLen m := by rw [spineLen_def]; split_ifs <;> omega
          rw [show j = ⟨k', hlm⟩ from Fin.ext (by dsimp; omega), ← T.spineVal_succ_of_lt hlm,
            ← T₀.spineVal_succ_of_lt hlm]; exact hL
    · rintro ⟨hti, hli⟩
      have hL : T.spineVal k = T₀.spineVal k := by
        rcases k with _ | k'
        · rw [T.spineVal_zero (by omega), T₀.spineVal_zero (by omega)]
          exact hti ⟨0, by omega⟩ (by dsimp; omega)
        · have hlt : k' < spineLen m := by rw [spineLen_def]; split_ifs <;> omega
          rw [T.spineVal_succ_of_lt hlt, T₀.spineVal_succ_of_lt hlt]
          exact hli ⟨k', hlt⟩ (by dsimp; omega)
      refine ⟨hL, ?_⟩
      rw [cast_pairedPowEvenIdx (by omega) hL, (Equiv.symm _).apply_eq_iff_eq, CompTree.heq_eq_iff]
      refine (hc.trans (CompTree.heq_of_eq hL (fun i ↦ ?_) fun j ↦ ?_)).trans hc₀.symm
      · have hi := i.isLt; simpa using hti ⟨i.1, by omega⟩ (by dsimp; omega)
      · have hjn : j.1 < k := by
          have := j.isLt; simp only [spineLen_def] at this; split_ifs at this <;> omega
        exact hli ⟨j.1, lt_spineLen_of_le_two_mul (by omega) j.isLt⟩ hjn
  by_cases h : l = l₀ <;> simp only [h, ↓reduceDIte]
  · by_cases hq : h ▸ (pairedPowEvenIdxEquivCompTree A a l (by omega)).symm c =
        (pairedPowEvenIdxEquivCompTree A a l₀ (by omega)).symm c₀ <;> simp only [hq, ↓reduceIte]
    · simp [hmain.mp ⟨h, hq⟩, hfg (hmain.mp ⟨h, hq⟩)]
    · exact (ite_eq_right_iff.mpr fun hr ↦ let ⟨_, h2⟩ := hmain.mpr hr; absurd h2 hq).symm
  · exact (ite_eq_right_iff.mpr fun hr ↦ let ⟨h1, _⟩ := hmain.mpr hr; absurd h1 h).symm

private abbrev oddTailTensorIdx (A : AnyonSystem I) (a b : I) (k : ℕ)
    (T : CompTree A a b (2 * (k + 2) + 1)) :
    ((pairedPowEven A a (k + 1) ⊗ (simpleObj A a ⊗ simpleObj A a)) ⊗ simpleObj A a).Idx b :=
  let s₀ := compTreeOddEquivEven A a b (by omega : 1 ≤ k + 2) T
  let s₁ := compTreeEvenStepEquiv A a s₀.1.1 (by omega : 1 ≤ k + 1) s₀.2
  ⟨s₀.1.1, a, s₀.1.2, ⟨s₁.1.1.1, s₁.1.1.2, s₁.1.2.1, (pairedPowEvenIdxEquivCompTree A a s₁.1.1.1
    (by omega)).symm s₁.2, ⟨a, a, s₁.1.2.2, simpleIdx A a, simpleIdx A a⟩⟩, simpleIdx A a⟩
private theorem pairedPowIdx_symm_odd_tail (A : AnyonSystem I) (a b : I) (k : ℕ)
    (hobj : pairedPow A a (2 * (k + 2) + 1) = (pairedPowEven A a (k + 1) ⊗
      (simpleObj A a ⊗ simpleObj A a)) ⊗ simpleObj A a) (T : CompTree A a b (2 * (k + 2) + 1)) :
    (pairedPowIdxEquivCompTree A a b (by omega)).symm T = Equiv.cast
      (congrArg (fun X : AnyonCat A ↦ X.Idx b) hobj.symm) (oddTailTensorIdx A a b k T) := by
  rw [pairedPowIdxEquivCompTree_symm_two_mul_add_one A a b (by omega)]; dsimp only
  rw [pairedPowEvenIdxEquivCompTree_symm_add_two]; dsimp only
  rw [cast_tensor_left_idx (pairedPowEven_add_two A a k)]; exact cast_cast_eq_cast _ _ _ _

/-- Odd-tail even-generator formula (, Fig. 13): action of
`σ_{2r}` on `CompTree A a b (2 * r + 1)` (`r ≥ 2`). -/
theorem braidHomRep_sigma_odd_tail (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 2 ≤ r)
    (T₀ T : CompTree A a b (2 * r + 1)) :
    (compBasis A a b (by omega)).repr (braidHomRep A a b (2 * r + 1)
        (TauCeti.BraidGroup.sigma ⟨2 * r - 1, by omega⟩) (compBasis A a b (by omega) T₀)) T =
      if (∀ i : Fin ((2 * r + 1) / 2), i.1 ≠ r - 1 → T.t i = T₀.t i) ∧
          (∀ l : Fin (spineLen (2 * r + 1)), l.1 ≠ r - 2 → T.spine l = T₀.spine l) then
        ∑ c : I, A.F (T₀.spineVal (r - 2)) (T₀.t ⟨r - 1, by omega⟩) a b
            (T₀.spine ⟨r - 2, by rw [spineLen_two_mul_add_one (by omega)]; omega⟩) c *
          sig2B3Entry A a c (T₀.t ⟨r - 1, by omega⟩) (T.t ⟨r - 1, by omega⟩) *
          A.fInv (T₀.spineVal (r - 2)) (T.t ⟨r - 1, by omega⟩) a b c
            (T.spine ⟨r - 2, by rw [spineLen_two_mul_add_one (by omega)]; omega⟩)
      else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  have hobj : pairedPow A a (2 * (k + 2) + 1) = (pairedPowEven A a (k + 1) ⊗
      (simpleObj A a ⊗ simpleObj A a)) ⊗ simpleObj A a := by
    rw [pairedPow_two_mul_add_one A a (by omega), pairedPowEven_add_two]
  rw [braidHomRep_sigma_eq_pairedCrossing, show (⟨2 * (k + 2) - 1, by omega⟩ :
      Fin (2 * (k + 2) + 1 - 1)) = ⟨2 * (k + 2) - 1, by omega⟩ from rfl,
    pairedCrossing_odd_tail_eq A a k hobj, pairedPowIdx_symm_odd_tail A a b k hobj T₀,
    pairedPowIdx_symm_odd_tail A a b k hobj T, eqToHom_conj_mat,
    conj_associator_whiskerLeft_mat _ b _ _ (fun c ↦ sig2B3Entry A a c (T₀.t ⟨k + 1, by omega⟩)
      (T.t ⟨k + 1, by omega⟩)) (fun c _ _ ↦ by
        rw [eqToHom_conj_mat_rev (pairedPow_three A a)]; exact pairedCrossing_three_mat_idx ..)]
  have hv (u : CompTree A a b (2 * (k + 2) + 1)) : (compTreeEvenStepEquiv A a _
      (by omega : 1 ≤ k + 1) (compTreeOddEquivEven A a b (by omega) u).2).1.1 =
      (u.spineVal k, u.t ⟨k + 1, by omega⟩) := by
    rw [compTreeEvenStepEquiv_apply_fst]
    exact Prod.ext (compTreeOddEquivEven_apply_snd_spineVal A a b (by omega) u (by omega)) rfl
  refine conj_prefixEven_ite (by omega : 2 * (k + 2) ≤ 2 * (k + 2) + 1) _ _ T₀ T
    (congrArg Prod.fst (hv T)) (congrArg Prod.fst (hv T₀))
    (CompTree.heq_of_eq (congrArg Prod.fst (hv T)) (fun _ ↦ rfl) (fun _ ↦ rfl))
    (CompTree.heq_of_eq (congrArg Prod.fst (hv T₀)) (fun _ ↦ rfl) (fun _ ↦ rfl))
    ⟨fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ hti i (by have := i.isLt; omega), fun l hl ↦
        hli l (by have := lt_of_lt_of_eq l.isLt (spineLen_two_mul_add_one (by omega)); omega)⟩,
      fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ hti i (by omega), fun l hl ↦ hli l (by omega)⟩⟩ _ _ fun _ ↦
    Finset.sum_congr rfl fun c _ ↦ by
      have hlt : k < spineLen (2 * (k + 2) + 1) := by
        rw [spineLen_two_mul_add_one (by omega)]; omega
      have hs (u : CompTree A a b (2 * (k + 2) + 1)) : (compTreeOddEquivEven A a b
          (by omega : 1 ≤ k + 2) u).1.1 = u.spine ⟨k, hlt⟩ :=
        (compTreeOddEquivEven_apply_fst ..).trans (u.spineVal_succ_of_lt hlt)
      dsimp only [oddTailTensorIdx]; simp only [hv T₀, congrArg Prod.snd (hv T), hs T₀, hs T]

/-- Special case `j = 1` (`σ_2`) of  for `4 ≤ m`. -/
theorem braidHomRep_sigma_one_of_four_le (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 4 ≤ m)
    (T₀ T : CompTree A a b m) :
    (compBasis A a b (by omega)).repr (braidHomRep A a b m (TauCeti.BraidGroup.sigma ⟨1, by omega⟩)
        (compBasis A a b (by omega) T₀)) T =
      if (∀ i : Fin (m / 2), 2 ≤ i.1 → T.t i = T₀.t i) ∧
          (∀ l : Fin (spineLen m), T.spine l = T₀.spine l) then
        sig2B4Entry A a (T₀.spineVal 1)
          (T₀.t ⟨0, by omega⟩) (T₀.t ⟨1, by omega⟩) (T.t ⟨0, by omega⟩) (T.t ⟨1, by omega⟩)
      else 0 := by
  rw [braidHomRep_peel_to_even A a b (r := 2) (by decide) hm (k := 1) (by decide) T₀ T]
  have hiff : ((∀ i : Fin (m / 2), 2 ≤ i.1 → T.t i = T₀.t i) ∧
      (∀ l : Fin (spineLen m), 0 ≤ l.1 → T.spine l = T₀.spine l)) ↔ ((∀ i : Fin (m / 2),
      2 ≤ i.1 → T.t i = T₀.t i) ∧ (∀ l : Fin (spineLen m), T.spine l = T₀.spine l)) :=
    and_congr Iff.rfl ⟨fun h l ↦ h l (Nat.zero_le _), fun h l _ ↦ h l⟩
  by_cases h : (∀ i : Fin (m / 2), 2 ≤ i.1 → T.t i = T₀.t i) ∧
      (∀ l : Fin (spineLen m), T.spine l = T₀.spine l)
  · rw [dite_eq_left_of_eq_true (eq_true (hiff.mpr h)),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), braidHomRep_sigma_one_b4]; simp [cast_compTree_t]
  · rw [dite_eq_right_of_eq_false (eq_false (mt hiff.mp h)), ite_eq_right_iff.mpr (fun hn ↦
      absurd hn h)]

private abbrev evenStepTensorIdx (A : AnyonSystem I) (a b : I) (k : ℕ)
    (T : CompTree A a b (2 * (k + 3))) : ((pairedPowEven A a (k + 1) ⊗
      (simpleObj A a ⊗ simpleObj A a)) ⊗ (simpleObj A a ⊗ simpleObj A a)).Idx b :=
  let s₀ := compTreeEvenStepEquiv A a b (by omega : 1 ≤ k + 2) T
  let s₁ := compTreeEvenStepEquiv A a s₀.1.1.1 (by omega : 1 ≤ k + 1) s₀.2
  ⟨s₀.1.1.1, s₀.1.1.2, s₀.1.2.1, ⟨s₁.1.1.1, s₁.1.1.2, s₁.1.2.1, (pairedPowEvenIdxEquivCompTree A a
    s₁.1.1.1 (by omega)).symm s₁.2, ⟨a, a, s₁.1.2.2, simpleIdx A a, simpleIdx A a⟩⟩,
    ⟨a, a, s₀.1.2.2, simpleIdx A a, simpleIdx A a⟩⟩
private theorem pairedPowEvenIdx_symm_step (A : AnyonSystem I) (a b : I) (k : ℕ)
    (hobj : pairedPowEven A a (k + 3) = (pairedPowEven A a (k + 1) ⊗
      (simpleObj A a ⊗ simpleObj A a)) ⊗ (simpleObj A a ⊗ simpleObj A a))
    (T : CompTree A a b (2 * (k + 3))) :
    (pairedPowEvenIdxEquivCompTree A a b (by omega)).symm T = Equiv.cast
      (congrArg (fun X : AnyonCat A ↦ X.Idx b) hobj.symm) (evenStepTensorIdx A a b k T) := by
  rw [pairedPowEvenIdxEquivCompTree_symm_add_two]; dsimp only
  rw [pairedPowEvenIdxEquivCompTree_symm_add_two]; dsimp only
  rw [cast_tensor_left_idx (pairedPowEven_add_two A a k)]; exact cast_cast_eq_cast _ _ _ _

private theorem braidHomRep_sigma_two_mul_step_last (A : AnyonSystem I) (a b' : I) (k : ℕ)
    (U₀ U : CompTree A a b' (2 * (k + 3))) : (compBasis A a b' (by omega)).repr (braidHomRep A a b'
      (2 * (k + 3)) (TauCeti.BraidGroup.sigma ⟨2 * k + 3, by omega⟩) (compBasis A a b' (by omega)
      U₀)) U = if (∀ i : Fin ((2 * (k + 3)) / 2), i.1 ≠ k + 1 ∧ i.1 ≠ k + 2 → U.t i = U₀.t i) ∧
        (∀ l : Fin (spineLen (2 * (k + 3))), l.1 ≠ k → U.spine l = U₀.spine l) then
        ∑ c : I, A.F (U₀.spineVal k) (U₀.t ⟨k + 1, by omega⟩) (U₀.t ⟨k + 2, by omega⟩) b'
            (U₀.spine ⟨k, by rw [spineLen_two_mul (by omega)]; omega⟩) c *
          sig2B4Entry A a c (U₀.t ⟨k + 1, by omega⟩) (U₀.t ⟨k + 2, by omega⟩)
            (U.t ⟨k + 1, by omega⟩) (U.t ⟨k + 2, by omega⟩) *
          A.fInv (U₀.spineVal k) (U.t ⟨k + 1, by omega⟩) (U.t ⟨k + 2, by omega⟩) b' c
            (U.spine ⟨k, by rw [spineLen_two_mul (by omega)]; omega⟩) else 0 := by
  have hobj : pairedPowEven A a (k + 3) = (pairedPowEven A a (k + 1) ⊗
      (simpleObj A a ⊗ simpleObj A a)) ⊗ (simpleObj A a ⊗ simpleObj A a) := by
    rw [pairedPowEven_add_two, pairedPowEven_add_two]
  rw [braidHomRep_sigma_eq_pairedCrossing, pairedCrossing_two_mul,
    pairedPowIdxEquivCompTree_symm_two_mul A a _ (by omega),
    pairedPowIdxEquivCompTree_symm_two_mul A a _ (by omega), eqToHom_conj_mat,
    pairedCrossingEven_step_eq A a k hobj, pairedPowEvenIdx_symm_step A a _ k hobj U₀,
    pairedPowEvenIdx_symm_step A a _ k hobj U, eqToHom_conj_mat,
    conj_associator_whiskerLeft_mat _ b' _ _ (fun c ↦ sig2B4Entry A a c (U₀.t ⟨k + 1, by omega⟩)
      (U₀.t ⟨k + 2, by omega⟩) (U.t ⟨k + 1, by omega⟩) (U.t ⟨k + 2, by omega⟩))
      (fun c _ _ ↦ by rw [eqToHom_conj_mat_rev (pairedPow_four A a),
        pairedCrossing_four_mat_idx]; rfl)]
  have hv (u : CompTree A a b' (2 * (k + 3))) : (compTreeEvenStepEquiv A a _
      (by omega : 1 ≤ k + 1) (compTreeEvenStepEquiv A a b' (by omega) u).2).1.1 =
      (u.spineVal k, u.t ⟨k + 1, by omega⟩) := by
    rw [compTreeEvenStepEquiv_apply_fst]
    exact Prod.ext (compTreeEvenStepEquiv_apply_snd_spineVal A a b' (by omega) u (by omega)) rfl
  refine conj_prefixEven_ite (by omega : 2 * (k + 2) ≤ 2 * (k + 3)) _ _ U₀ U
    (congrArg Prod.fst (hv U)) (congrArg Prod.fst (hv U₀))
    (CompTree.heq_of_eq (congrArg Prod.fst (hv U)) (fun _ ↦ rfl) (fun _ ↦ rfl))
    (CompTree.heq_of_eq (congrArg Prod.fst (hv U₀)) (fun _ ↦ rfl) (fun _ ↦ rfl))
    ⟨fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ hti i (by have := i.isLt; omega), fun l hl ↦
        hli l (by have := lt_of_lt_of_eq l.isLt (spineLen_two_mul (by omega)); omega)⟩,
      fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ hti i (by omega), fun l hl ↦ hli l (by omega)⟩⟩ _ _ fun _ ↦
    Finset.sum_congr rfl fun c _ ↦ by
      have hlt : k < spineLen (2 * (k + 3)) := by rw [spineLen_two_mul (by omega)]; omega
      have hs (u : CompTree A a b' (2 * (k + 3))) : (compTreeEvenStepEquiv A a b'
          (by omega : 1 ≤ k + 2) u).1.1 = (u.spine ⟨k, hlt⟩, u.t ⟨k + 2, by omega⟩) := by
        rw [compTreeEvenStepEquiv_apply_fst]; exact Prod.ext (u.spineVal_succ_of_lt hlt) rfl
      simp only [hv U₀, congrArg Prod.snd (hv U), hs U₀, hs U]

/-- General even-generator formula (, Fig. 12): action of
`σ_{2j}` on `CompTree A a b m` for `2 ≤ j` and `2 * (j + 1) ≤ m`. -/
theorem braidHomRep_sigma_two_mul_sub_one (A : AnyonSystem I) (a b : I) {j m : ℕ}
    (hj : 2 ≤ j) (hm : 2 * (j + 1) ≤ m) (T₀ T : CompTree A a b m) :
    (compBasis A a b (by omega)).repr (braidHomRep A a b m
        (TauCeti.BraidGroup.sigma ⟨2 * j - 1, by omega⟩) (compBasis A a b (by omega) T₀)) T =
      if (∀ i : Fin (m / 2), i.1 ≠ j - 1 ∧ i.1 ≠ j → T.t i = T₀.t i) ∧
          (∀ l : Fin (spineLen m), l.1 ≠ j - 2 → T.spine l = T₀.spine l) then
        ∑ c : I, A.F (T₀.spineVal (j - 2)) (T₀.t ⟨j - 1, by omega⟩) (T₀.t ⟨j, by omega⟩)
            (T₀.spineVal j) (T₀.spine ⟨j - 2, by rw [spineLen_def]; split_ifs <;> omega⟩) c *
          sig2B4Entry A a c (T₀.t ⟨j - 1, by omega⟩) (T₀.t ⟨j, by omega⟩)
            (T.t ⟨j - 1, by omega⟩) (T.t ⟨j, by omega⟩) *
          A.fInv (T₀.spineVal (j - 2)) (T.t ⟨j - 1, by omega⟩) (T.t ⟨j, by omega⟩)
            (T₀.spineVal j) c (T.spine ⟨j - 2, by rw [spineLen_def]; split_ifs <;> omega⟩)
      else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rw [show (⟨2 * (k + 2) - 1, by omega⟩ : Fin (m - 1)) = ⟨2 * k + 3, by omega⟩ from
      Fin.ext (by dsimp; omega),
    braidHomRep_peel_to_even A a b (r := k + 3) (by omega) hm (k := 2 * k + 3) (by omega) T₀ T]
  by_cases houter : (∀ i : Fin (m / 2), k + 3 ≤ i.1 → T.t i = T₀.t i) ∧
      (∀ l : Fin (spineLen m), k + 3 - 2 ≤ l.1 → T.spine l = T₀.spine l)
  · rw [dite_eq_left_of_eq_true (eq_true houter),
      show (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 3) - 1)) = ⟨2 * k + 3, by omega⟩ from rfl,
      braidHomRep_sigma_two_mul_step_last]
    refine ite_congr (propext ⟨fun ⟨hti, hli⟩ ↦ ⟨fun i ⟨hi1, hi2⟩ ↦ ?_, fun l hl ↦ ?_⟩,
      fun ⟨hti, hli⟩ ↦ ⟨fun i hi ↦ ?_, fun l hl ↦ ?_⟩⟩) (fun _ ↦ ?_) (fun _ ↦ rfl)
    · by_cases hik : i.1 < k + 3 <;>
        [simpa [cast_compTree_t] using hti ⟨i.1, by omega⟩ ⟨hi1, hi2⟩; exact houter.1 i (by omega)]
    · by_cases hlk : l.1 < spineLen (2 * (k + 3))
      · simpa [cast_compTree_spine] using hli ⟨l.1, hlk⟩ hl
      · rw [spineLen_two_mul (by omega)] at hlk; exact houter.2 l (by omega)
    · simpa [cast_compTree_t] using hti ⟨i.1, by omega⟩ ⟨hi.1, hi.2⟩
    · simpa [cast_compTree_spine] using hli ⟨l.1, lt_spineLen_of_le_two_mul hm l.isLt⟩ hl
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [show k + 3 - 1 = k + 2 by omega, cast_compTree_t, cast_compTree_spine,
        CompTree.prefixEven_t, CompTree.prefixEven_spine,
        CompTree.prefixEven_spineVal _ _ _ _ (by omega : k < k + 3)]
  · rw [dite_eq_right_of_eq_false (eq_false houter)]; symm; rw [ite_eq_right_iff]
    exact fun h ↦ absurd ⟨fun i hi ↦ h.1 i ⟨by omega, by omega⟩, fun l hl ↦ h.2 l (by omega)⟩ houter

end GeneralEvenGenerators

/-! ### 3. Fibonacci `ρ^τ_3` representation check (`source/numerical_ex.tex` L95--110) -/
section FibonacciRho3

/-- Basis trees in `CompTree fibonacciAnyonSystem true true 3` indexed by `x : Bool`. -/
def fibThreeTree (x : Bool) : CompTree fibonacciAnyonSystem true true 3 :=
  CompTree.ofThree fibonacciAnyonSystem ((fibAdmBool_iff true true x).mpr (by cases x <;> rfl))
    ((fibAdmBool_iff x true true).mpr (by cases x <;> rfl))
@[simp] theorem fibThreeTree_t (x : Bool) (k : Fin 1) : (fibThreeTree x).t k = x := (rfl)

/-- Explicit `2 × 2` matrix `ρ^τ_3(σ_1) = diag(e^{-4πi/5}, e^{3πi/5})` on `Bool`. -/
def fibSig1Mat : Matrix Bool Bool ℂ := Matrix.of fun row col ↦ if row = col then (if row then
    Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5)
    else Complex.exp (-(4 * (Real.pi : ℂ) * Complex.I) / 5)) else 0

/-- Explicit `2 × 2` matrix `ρ^τ_3(σ_2)` on `Bool`:
`[[φ⁻¹ e^{4πi/5}, √φ⁻¹ e^{-3πi/5}], [√φ⁻¹ e^{-3πi/5}, -φ⁻¹]]`. -/
def fibSig2Mat : Matrix Bool Bool ℂ := Matrix.of fun row col ↦ match row, col with
  | false, false => phiC⁻¹ * Complex.exp ((4 : ℂ) * Real.pi * Complex.I / 5)
  | true, true => -phiC⁻¹ | _, _ => sqrtPhiInvC * Complex.exp (-(3 * (Real.pi : ℂ) * Complex.I) / 5)

private lemma phiC_inv_sq : phiC⁻¹ ^ 2 + phiC⁻¹ = 1 := by
  simpa [show sqrtPhiInvC ^ 4 = (sqrtPhiInvC ^ 2) ^ 2 by ring, sqrtPhiInvC_sq] using
    sqrtPhiInvC_pow_four_add_sq
private lemma e_neg4 : Complex.exp (-(4 * (Real.pi : ℂ) * Complex.I) / 5) = -zeta10 := by
  rw [show -(4 * (Real.pi : ℂ) * Complex.I) / 5 = (Real.pi * Complex.I / 5) - Real.pi * Complex.I
    by ring, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  dsimp only [zeta10]; norm_num
private lemma e_3 : Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5) = zeta10 ^ 3 := by
  rw [zeta10, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma e_4 : Complex.exp ((4 : ℂ) * Real.pi * Complex.I / 5) = zeta10 ^ 4 := by
  rw [zeta10, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma e_neg3 : Complex.exp (-(3 * (Real.pi : ℂ) * Complex.I) / 5) = -(zeta10 ^ 2) := by
  rw [show -(3 * (Real.pi : ℂ) * Complex.I) / 5 = ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 5) -
    Real.pi * Complex.I by push_cast; ring, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
    Complex.exp_pi_mul_I, Complex.exp_nat_mul]; dsimp only [zeta10]; norm_num
private lemma zeta10_star : starRingEnd ℂ zeta10 = -(zeta10 ^ 4) := by
  rw [← inv_eq_of_mul_eq_one_right (by linear_combination -zeta10_pow_five :
      zeta10 * -(zeta10 ^ 4) = 1), zeta10, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
    show (starRingEnd ℂ) (5 : ℂ) = 5 from map_ofNat _ 5]; ring
private lemma zeta10_conj_mul : zeta10 * starRingEnd ℂ zeta10 = 1 := by
  rw [zeta10_star]; linear_combination -zeta10_pow_five
private lemma star_zeta10_sq : starRingEnd ℂ zeta10 ^ 2 = -(zeta10 ^ 3) := by
  rw [zeta10_star]; linear_combination zeta10 ^ 3 * zeta10_pow_five
private lemma star_zeta10_four : starRingEnd ℂ zeta10 ^ 4 = -zeta10 := by
  rw [zeta10_star]; linear_combination (zeta10 ^ 11 - zeta10 ^ 6 + zeta10) * zeta10_pow_five
private lemma fib_fInv_eq (a b c d f e : Bool) :
    fibonacciAnyonSystem.fInv a b c d f e = fibonacciAnyonSystem.F a b c d e f := (rfl)
private lemma fib_F_eq (a b c d e f : Bool) :
    fibonacciAnyonSystem.F a b c d e f = if fibSexBool a b c d e f then
      if a && b && c && d then
        match e, f with
        | false, false => phiC⁻¹
        | false, true | true, false => sqrtPhiInvC | true, true => -phiC⁻¹
      else 1 else 0 := by
  change (if AdmissibleSextuple fibonacciFusionRing a b c d e f then
    if a && b && c && d then
      match e, f with
      | false, false => phiC⁻¹
      | false, true | true, false => sqrtPhiInvC | true, true => -phiC⁻¹
    else 1 else 0) = _
  simp only [admissibleSextuple_iff, fibAdmBool_iff, fibSexBool, Bool.and_eq_true, and_assoc]
private lemma fib_rSym_val (c : Bool) :
    fibonacciAnyonSystem.rSym true true c = if c then zeta10 ^ 3 else -zeta10 := by
  cases c
  · change Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) = -zeta10
    rw [show -(4 : ℂ) * Real.pi * Complex.I / 5 = -(4 * (Real.pi : ℂ) * Complex.I) / 5 by ring,
      e_neg4]
  · exact e_3

/-- Matrix entries of `braidHomRep fibonacciAnyonSystem true true 3 (sigma ⟨0, _⟩)` match
`fibSig1Mat`. -/
theorem fibSig1Mat_eq_braidHomRep (y x : Bool) :
    (compBasis fibonacciAnyonSystem true true (by decide)).repr
        (braidHomRep fibonacciAnyonSystem true true 3 (TauCeti.BraidGroup.sigma ⟨0, by decide⟩)
          (compBasis fibonacciAnyonSystem true true (by decide) (fibThreeTree y)))
        (fibThreeTree x) = fibSig1Mat y x := by
  change (compBasis _ _ _ _).repr
    (braidHomRep _ _ _ 3 (TauCeti.BraidGroup.sigma ⟨2 * (0 : Fin (3 / 2)).1, by decide⟩) _) _ = _
  have heq : fibThreeTree x = fibThreeTree y ↔ x = y :=
    ⟨fun h' ↦ congrArg (fun c ↦ c.t 0) h', fun h' ↦ by subst h'; rfl⟩
  rw [braidHomRep_sigma_two_mul fibonacciAnyonSystem true true (by decide) 0]
  simp only [heq, fibThreeTree_t]
  cases y <;> cases x <;> simp [fibSig1Mat, fib_rSym_val, e_neg4, e_3]

/-- Matrix entries of `braidHomRep fibonacciAnyonSystem true true 3 (sigma ⟨1, _⟩)` match
`fibSig2Mat`. -/
theorem fibSig2Mat_eq_braidHomRep (y x : Bool) :
    (compBasis fibonacciAnyonSystem true true (by decide)).repr
        (braidHomRep fibonacciAnyonSystem true true 3 (TauCeti.BraidGroup.sigma ⟨1, by decide⟩)
          (compBasis fibonacciAnyonSystem true true (by decide) (fibThreeTree y)))
        (fibThreeTree x) = fibSig2Mat y x := by
  rw [braidHomRep_sigma_one_b3, sig2B3Entry_def, Fintype.sum_bool, fibThreeTree_t, fibThreeTree_t]
  cases y <;> cases x <;> simp only [fib_F_eq, fibSexBool, fibAdmBool, Bool.and_self, ↓reduceIte,
    fib_rSym_val, fib_fInv_eq, Bool.false_eq_true, mul_neg, neg_mul, neg_neg, fibSig2Mat, e_4,
    e_neg3, Matrix.of_apply]
  · linear_combination zeta10 ^ 3 * sqrtPhiInvC_sq - phiC⁻¹ * zeta10 * phiC_inv_eq_zeta10
  case false.true | true.false =>
    linear_combination (-sqrtPhiInvC * zeta10 ^ 3 - sqrtPhiInvC * zeta10) * phiC_inv_eq_zeta10 +
      sqrtPhiInvC * zeta10 ^ 2 * zeta10_cyclotomic
  · linear_combination -zeta10 * sqrtPhiInvC_sq + (phiC⁻¹ * zeta10 ^ 3 - zeta10 ^ 6 + zeta10 ^ 5 -
      zeta10 + 1) * phiC_inv_eq_zeta10 +
      (zeta10 ^ 5 - zeta10 ^ 4 - zeta10 ^ 3 + zeta10 ^ 2) * zeta10_cyclotomic

/-- Unitarity `fibSig1Mat * fibSig1Matᴴ = 1`. -/
theorem fibSig1Mat_unitary : fibSig1Mat * fibSig1Matᴴ = 1 := by
  ext y x; rw [Matrix.mul_apply, Fintype.sum_bool]
  cases y <;> cases x <;> simp only [fibSig1Mat, e_3, e_neg4, Matrix.of_apply,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.conjTranspose_apply, star_zero,
    mul_zero, star_neg, star_pow, RCLike.star_def, mul_neg, neg_mul, neg_neg, neg_zero, zero_mul,
    zero_add, add_zero, ne_eq, not_false_eq_true, Matrix.one_apply_eq, Matrix.one_apply_ne]
  exacts [zeta10_conj_mul, by rw [← mul_pow, zeta10_conj_mul, one_pow]]

/-- Unitarity `fibSig2Mat * fibSig2Matᴴ = 1`. -/
theorem fibSig2Mat_unitary : fibSig2Mat * fibSig2Matᴴ = 1 := by
  have hp : starRingEnd ℂ phiC = phiC := Complex.conj_ofReal phi
  have hs : starRingEnd ℂ sqrtPhiInvC = sqrtPhiInvC := Complex.conj_ofReal _
  ext y x; rw [Matrix.mul_apply, Fintype.sum_bool]
  cases y <;> cases x <;> simp only [fibSig2Mat, e_4, e_neg3, mul_neg, Matrix.of_apply,
    Matrix.conjTranspose_apply, star_neg, star_inv₀, star_mul', RCLike.star_def, hp, hs, star_pow,
    star_zeta10_sq, star_zeta10_four, neg_neg, neg_mul, ne_eq, Bool.false_eq_true,
    Bool.true_eq_false, not_false_eq_true, Matrix.one_apply_eq, Matrix.one_apply_ne]
  · linear_combination
      phiC_inv_sq + sqrtPhiInvC_sq - (phiC⁻¹ ^ 2 + sqrtPhiInvC ^ 2) * zeta10_pow_five
  · linear_combination phiC⁻¹ * sqrtPhiInvC * zeta10 ^ 2 * zeta10_pow_five
  · ring
  · rw [show phiC⁻¹ * phiC⁻¹ + -(sqrtPhiInvC * zeta10 ^ 2 * (sqrtPhiInvC * zeta10 ^ 3)) =
        phiC⁻¹ ^ 2 - sqrtPhiInvC ^ 2 * zeta10 ^ 5 by ring, zeta10_pow_five, sqrtPhiInvC_sq]
    linear_combination phiC_inv_sq

/-- Artin braid relation for `ρ^τ_3` (`source/numerical_ex.tex` L95--110):
`fibSig1Mat * fibSig2Mat * fibSig1Mat = fibSig2Mat * fibSig1Mat * fibSig2Mat`. -/
theorem fib_braid_relation :
    fibSig1Mat * fibSig2Mat * fibSig1Mat = fibSig2Mat * fibSig1Mat * fibSig2Mat := by
  ext y x; simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases y <;> cases x <;> simp only [fibSig1Mat, fibSig2Mat, e_3, e_neg4, e_4, e_neg3,
    Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_neg, neg_mul, neg_neg,
    zero_mul, neg_zero, mul_zero, zero_add, add_zero]
  · linear_combination -zeta10 ^ 7 * sqrtPhiInvC_sq + (phiC⁻¹ * zeta10 ^ 9 - zeta10 ^ 12 +
      zeta10 ^ 11 - zeta10 ^ 7 + zeta10 ^ 6) * phiC_inv_eq_zeta10 +
      (zeta10 ^ 11 - zeta10 ^ 10 - zeta10 ^ 9 + zeta10 ^ 8) * zeta10_cyclotomic
  case false.true | true.false =>
    linear_combination (-sqrtPhiInvC * zeta10 ^ 7 - sqrtPhiInvC * zeta10 ^ 5) *
      phiC_inv_eq_zeta10 + sqrtPhiInvC * zeta10 ^ 6 * zeta10_cyclotomic
  · linear_combination zeta10 ^ 5 * sqrtPhiInvC_sq - phiC⁻¹ * zeta10 ^ 3 * phiC_inv_eq_zeta10

end FibonacciRho3

/-! ### 4. Compiling counterexamples to typographical errors in `source/braid_repns.tex` -/
section SourceDiscrepancyCounterexamples

private lemma phiC_inv_ofReal : phiC⁻¹ = ((phi⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv phi).symm
private lemma im_ofReal_mul_zeta10_cube_add_ne_zero {r s : ℝ} (hr : 0 < r) :
    ((r : ℂ) * zeta10 ^ 3 + (s : ℂ)).im ≠ 0 := by
  have hz : (zeta10 ^ 3).im = Real.sin (3 * Real.pi / 5) := by
    rw [← e_3, show (3 : ℂ) * Real.pi * Complex.I / 5 = (((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, hz]
  exact (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))).ne'

private def fibSpineTrueTree (b : Bool) (m : ℕ) (hm : 5 ≤ m) (t : Fin (m / 2) → Bool)
    (ht0 : fibAdmBool (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) true = true)
    (htn : ∀ j : Fin (spineLen m), j.1 ≠ 0 →
      fibAdmBool true (t ⟨j.1 + 1, succ_lt_half_of_lt_spineLen j.isLt⟩) true = true)
    (hr : fibAdmBool true (if m % 2 = 0 then t ⟨m / 2 - 1, by omega⟩ else true) b = true) :
    CompTree fibonacciAnyonSystem true b m where
  t := t; spine _ := true
  t_adm k := (fibAdmBool_iff true true (t k)).mpr (by cases t k <;> rfl)
  spine_adm j := (fibAdmBool_iff _ _ _).mpr
    (by by_cases hj : j.1 = 0 <;> [simpa [hj] using ht0; simpa [hj] using htn j hj])
  root_adm _ := by
    have hs : 0 < spineLen m := by simp only [spineLen_def]; split_ifs <;> omega
    change fibonacciFusionRing.AdmissibleTriple _ _ _; rw [fibAdmBool_iff]; simpa [hs] using hr
  two_eq _ := (by omega); one_eq _ := (by omega); zero_eq _ := (by omega)

/-- Refutation of `source/braid_repns.tex` line 88: the printed formula
`∑ z, [F^{aaa}_{b; zy}]⁻¹ R^{aa}_y F^{aaa}_{b; yx}` disagrees with the `(false, true)` entry
of `braidHomRep fibonacciAnyonSystem true true 3 (sigma ⟨1, by decide⟩)`. -/
theorem sig2_b3_source_formula_refuted :
    (∑ z : Bool, fibonacciAnyonSystem.fInv true true true true z false *
        fibonacciAnyonSystem.rSym true true false *
        fibonacciAnyonSystem.F true true true true false true) ≠
      (compBasis fibonacciAnyonSystem true true (by decide)).repr
        (braidHomRep fibonacciAnyonSystem true true 3 (TauCeti.BraidGroup.sigma ⟨1, by decide⟩)
          (compBasis fibonacciAnyonSystem true true (by decide) (fibThreeTree false)))
        (fibThreeTree true) := by
  intro hEq; rw [fibSig2Mat_eq_braidHomRep false true, Fintype.sum_bool] at hEq
  have h1 := congrArg (· * zeta10 ^ 4) hEq
  simp only [fib_fInv_eq, fib_F_eq, fibSexBool, fibAdmBool, fib_rSym_val, Bool.false_eq_true,
    ↓reduceIte, Bool.and_true, fibSig2Mat, Matrix.of_apply, e_neg3] at h1
  have hzero : ((phi⁻¹ + phi⁻¹ * Real.sqrt phi⁻¹ : ℝ) : ℂ) - sqrtPhiInvC * zeta10 = 0 := by
    simp only [← phiC_inv_ofReal, ← show (sqrtPhiInvC : ℂ) = Real.sqrt phi⁻¹ from rfl,
      Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination h1 + (sqrtPhiInvC ^ 2 + phiC⁻¹ * sqrtPhiInvC) * zeta10_pow_five -
      sqrtPhiInvC * zeta10 * zeta10_pow_five - sqrtPhiInvC_sq
  have him := congrArg Complex.im hzero
  have hzIm : zeta10.im = Real.sin (Real.pi / 5) := by
    rw [show zeta10 = Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) by
      dsimp only [zeta10]; congr 1; push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have hsq : sqrtPhiInvC.re = Real.sqrt phi⁻¹ ∧ sqrtPhiInvC.im = 0 := ⟨rfl, rfl⟩
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.mul_im, hsq.1,
    hsq.2, zero_mul, add_zero, hzIm, Complex.zero_im] at him
  exact (mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr phi_pos))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))).ne' him

/-- Refutation of the swapped `ℓ_{r-1}`/`ℓ_{r-2}` indices in `source/braid_repns.tex` lines
119--121 at `m = 5` (`r = 2`, `a = τ`, `b = τ`) on `t = [false, true]`, `spine = [true]`, under
both interpretations of the trailing index `f ∈ {ℓ₁, ℓ₀}`. -/
theorem general_odd_source_typo_refuted :
    ∃ T₀ : CompTree fibonacciAnyonSystem true true 5,
      ∀ f : Bool,
        (∑ c : Bool,
          fibonacciAnyonSystem.F (T₀.spine ⟨0, by decide⟩) (T₀.t ⟨1, by decide⟩) true true
              (T₀.spineVal 0) c *
            sig2B3Entry fibonacciAnyonSystem true c (T₀.t ⟨1, by decide⟩) (T₀.t ⟨1, by decide⟩) *
            fibonacciAnyonSystem.fInv (T₀.spine ⟨0, by decide⟩) (T₀.t ⟨1, by decide⟩) true true
              c f) ≠
          (compBasis fibonacciAnyonSystem true true (by decide)).repr
            (braidHomRep fibonacciAnyonSystem true true 5 (TauCeti.BraidGroup.sigma ⟨3, by decide⟩)
              (compBasis fibonacciAnyonSystem true true (by decide) T₀)) T₀ := by
  let T₀ := fibSpineTrueTree true 5 (by decide) (fun k ↦ if k.1 = 0 then false else true) rfl
    (fun j hj ↦ absurd (by fin_cases j; rfl) hj) rfl
  have hs0 : sig2B3Entry fibonacciAnyonSystem true false true true = zeta10 ^ 3 := by
    rw [sig2B3Entry_def, Fintype.sum_bool]
    simp [fib_fInv_eq, fib_F_eq, fibSexBool, fibAdmBool, fib_rSym_val]
  have hs1 : sig2B3Entry fibonacciAnyonSystem true true true true = -phiC⁻¹ := by
    have h := fibSig2Mat_eq_braidHomRep true true
    rwa [braidHomRep_sigma_one_b3, fibThreeTree_t] at h
  have ht1 : ∀ p, T₀.t ⟨1, p⟩ = true := fun _ ↦ rfl
  have hsp : ∀ p, T₀.spine ⟨0, p⟩ = true := fun _ ↦ rfl
  have hsp0 : T₀.spineVal 0 = false := T₀.spineVal_zero (by decide)
  refine ⟨T₀, fun f hEq ↦ ?_⟩
  rw [braidHomRep_sigma_odd_tail fibonacciAnyonSystem true true (r := 2) (by decide) T₀ T₀,
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ hn)] at hEq
  simp only [Nat.sub_self] at hEq
  rw [ht1, hsp, hsp0, Fintype.sum_bool, Fintype.sum_bool] at hEq
  cases f
  · have hEq' : -(sqrtPhiInvC * phiC⁻¹ * sqrtPhiInvC) + phiC⁻¹ * zeta10 ^ 3 * phiC⁻¹ = -phiC⁻¹ := by
      simpa [fib_F_eq, fib_fInv_eq, fibSexBool, fibAdmBool, hs0, hs1] using hEq
    have hzero : ((phi⁻¹ ^ 2 : ℝ) : ℂ) * zeta10 ^ 3 + ((phi⁻¹ - phi⁻¹ ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [← phiC_inv_ofReal, Complex.ofReal_sub, Complex.ofReal_pow]
      linear_combination hEq' + phiC⁻¹ * sqrtPhiInvC_sq
    exact im_ofReal_mul_zeta10_cube_add_ne_zero (sq_pos_of_pos (inv_pos.mpr phi_pos))
      (congrArg Complex.im hzero)
  · have hEq' : sqrtPhiInvC * phiC⁻¹ * phiC⁻¹ + phiC⁻¹ * zeta10 ^ 3 * sqrtPhiInvC = -phiC⁻¹ := by
      simpa [fib_F_eq, fib_fInv_eq, fibSexBool, fibAdmBool, hs0, hs1] using hEq
    have hzero : ((Real.sqrt phi⁻¹ * phi⁻¹ : ℝ) : ℂ) * zeta10 ^ 3 +
        ((Real.sqrt phi⁻¹ * phi⁻¹ ^ 2 + phi⁻¹ : ℝ) : ℂ) = 0 := by
      simp only [← phiC_inv_ofReal, ← show (sqrtPhiInvC : ℂ) = Real.sqrt phi⁻¹ from rfl,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]; linear_combination hEq'
    exact im_ofReal_mul_zeta10_cube_add_ne_zero
      (mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr phi_pos)) (inv_pos.mpr phi_pos))
      (congrArg Complex.im hzero)

/-- Refutation of `source/braid_repns.tex` lines 130 and 132:
(1) dropping primes on `t_j, t_{j+1}` in line 130 fails at `m = 6, j = 2` (`σ_4`);
(2) `b* = b if j = r - 2` in line 132 is off-by-one at `m = 8, r = 4, j = 2`
(`T₈.spineVal 2 ≠ false`) and fails the `σ_4` formula when `b = false, ℓ₂ = true`. -/
theorem general_even_source_typo_refuted :
    (∃ T₀ T : CompTree fibonacciAnyonSystem true true 6,
      (∑ c : Bool,
        fibonacciAnyonSystem.F (T₀.spineVal 0) (T₀.t ⟨1, by decide⟩) (T₀.t ⟨2, by decide⟩)
            (T₀.spineVal 2) (T₀.spine ⟨0, by decide⟩) c *
          sig2B4Entry fibonacciAnyonSystem true c (T₀.t ⟨1, by decide⟩) (T₀.t ⟨2, by decide⟩)
            (T.t ⟨1, by decide⟩) (T.t ⟨2, by decide⟩) *
          fibonacciAnyonSystem.fInv (T₀.spineVal 0) (T₀.t ⟨1, by decide⟩) (T₀.t ⟨2, by decide⟩)
            (T₀.spineVal 2) c (T.spine ⟨0, by decide⟩)) ≠
        (compBasis fibonacciAnyonSystem true true (by decide)).repr
          (braidHomRep fibonacciAnyonSystem true true 6 (TauCeti.BraidGroup.sigma ⟨3, by decide⟩)
            (compBasis fibonacciAnyonSystem true true (by decide) T₀)) T) ∧
    (∃ T₈ : CompTree fibonacciAnyonSystem true false 8, T₈.spineVal 2 ≠ false ∧
      (∑ c : Bool,
        fibonacciAnyonSystem.F (T₈.spineVal 0) (T₈.t ⟨1, by decide⟩) (T₈.t ⟨2, by decide⟩) false
            (T₈.spine ⟨0, by decide⟩) c *
          sig2B4Entry fibonacciAnyonSystem true c (T₈.t ⟨1, by decide⟩) (T₈.t ⟨2, by decide⟩)
            (T₈.t ⟨1, by decide⟩) (T₈.t ⟨2, by decide⟩) *
          fibonacciAnyonSystem.fInv (T₈.spineVal 0) (T₈.t ⟨1, by decide⟩) (T₈.t ⟨2, by decide⟩)
            false c (T₈.spine ⟨0, by decide⟩)) ≠
        (compBasis fibonacciAnyonSystem true false (by decide)).repr
          (braidHomRep fibonacciAnyonSystem true false 8 (TauCeti.BraidGroup.sigma ⟨3, by decide⟩)
            (compBasis fibonacciAnyonSystem true false (by decide) T₈)) T₈) := by
  let T₀ := fibSpineTrueTree true 6 (by decide) (fun k ↦ if k.1 = 1 then false else true) rfl
    (fun j hj ↦ absurd (by fin_cases j; rfl) hj) rfl
  let T := fibSpineTrueTree true 6 (by decide) (fun _ ↦ true) rfl
    (fun j hj ↦ absurd (by fin_cases j; rfl) hj) rfl
  let T₈ := fibSpineTrueTree false 8 (by decide) (fun _ ↦ true) rfl (fun _ _ ↦ rfl) rfl
  have hsB4_fttt : sig2B4Entry fibonacciAnyonSystem true true false true true true =
      phiC⁻¹ * sqrtPhiInvC * zeta10 ^ 2 := by
    rw [sig2B4Entry_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [fib_F_eq, fibSexBool, fibAdmBool, Bool.and_self, ↓reduceIte, fib_fInv_eq, mul_neg,
      fib_rSym_val, neg_mul, neg_neg, Bool.false_eq_true, Bool.and_false, mul_one, Bool.and_true,
      mul_zero, zero_mul, neg_zero, add_zero]
    linear_combination (phiC⁻¹ * sqrtPhiInvC * zeta10) * sqrtPhiInvC_sq + (-phiC⁻¹ * sqrtPhiInvC *
      zeta10 ^ 3 + sqrtPhiInvC * zeta10 ^ 3 + sqrtPhiInvC * zeta10) * phiC_inv_sq +
      (-sqrtPhiInvC * zeta10 ^ 3 - sqrtPhiInvC * zeta10 ^ 2 - sqrtPhiInvC * zeta10) *
      phiC_inv_eq_zeta10 + sqrtPhiInvC * (zeta10 ^ 2 + zeta10) * zeta10_cyclotomic
  have h8sp2 : T₈.spineVal 2 = true := T₈.spineVal_succ_of_lt (j := 1) (by decide)
  refine ⟨⟨T₀, T, fun hEq ↦ ?_⟩, ⟨T₈, by simp [h8sp2], fun hEq ↦ ?_⟩⟩
  · rw [braidHomRep_sigma_two_mul_sub_one fibonacciAnyonSystem true true (j := 2) (by decide)
      (by decide) T₀ T, ite_eq_left_iff.mpr (fun hn ↦ absurd
        ⟨fun i hi ↦ by fin_cases i <;> [rfl; exact absurd rfl hi.1; exact absurd rfl hi.2],
         fun l hl ↦ by fin_cases l; exact absurd rfl hl⟩ hn)] at hEq
    have hv : T₀.spineVal 0 = true ∧ T₀.spineVal 2 = true ∧ (∀ p, T₀.t ⟨1, p⟩ = false) ∧
        (∀ p, T₀.t ⟨2, p⟩ = true) ∧ (∀ p, T.t ⟨1, p⟩ = true) ∧ (∀ p, T.t ⟨2, p⟩ = true) ∧
        (∀ p, T₀.spine ⟨0, p⟩ = true) ∧ (∀ p, T.spine ⟨0, p⟩ = true) :=
      ⟨T₀.spineVal_zero (by decide), T₀.spineVal_even_root (r := 3) (by decide),
        fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    simp only [Nat.sub_self] at hEq
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2, Fintype.sum_bool, Fintype.sum_bool] at hEq
    have hEq' : phiC⁻¹ * sqrtPhiInvC * zeta10 ^ 2 =
        -(phiC⁻¹ * sqrtPhiInvC * zeta10 ^ 2 * phiC⁻¹) := by
      simpa [fib_F_eq, fib_fInv_eq, fibSexBool, fibAdmBool, hsB4_fttt] using hEq
    have hzero : phiC⁻¹ * sqrtPhiInvC * zeta10 ^ 2 * (1 + phiC⁻¹) = 0 := by linear_combination hEq'
    have hne : phiC⁻¹ * sqrtPhiInvC * zeta10 ^ 2 ≠ 0 := mul_ne_zero
      (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr phi_pos.ne'))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (inv_pos.mpr phi_pos)).ne'))
      (pow_ne_zero 2 (Complex.exp_ne_zero _))
    have hre := congrArg Complex.re ((mul_eq_zero.mp hzero).resolve_left hne)
    simp only [phiC_inv_ofReal, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.zero_re] at hre; exact (by positivity : 0 < 1 + phi⁻¹).ne' hre
  · have hsB4_tttt : sig2B4Entry fibonacciAnyonSystem true true true true true true =
        phiC⁻¹ * zeta10 ^ 3 - phiC⁻¹ ^ 3 := by
      rw [sig2B4Entry_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [fib_F_eq, fibSexBool, fibAdmBool, Bool.and_self, ↓reduceIte, fib_fInv_eq, mul_neg,
        neg_mul, neg_neg, fib_rSym_val, Bool.false_eq_true, Bool.and_false, mul_one, Bool.and_true,
        mul_zero, zero_mul, neg_zero, add_zero, inv_pow]
      linear_combination (-phiC⁻¹ ^ 2 * zeta10 + zeta10 ^ 3) * sqrtPhiInvC_sq + (phiC⁻¹ ^ 2 *
        zeta10 ^ 3 + phiC⁻¹ * (-zeta10 ^ 3 - zeta10 + 1) + 2 * zeta10 ^ 3 + zeta10 - 1) *
        phiC_inv_sq + (-3 * zeta10 ^ 3 - 2 * zeta10 + 2) * phiC_inv_eq_zeta10 +
        (3 * zeta10 ^ 2 - 1) * zeta10_cyclotomic
    have hsB4_f : sig2B4Entry fibonacciAnyonSystem true false true true true true = -phiC⁻¹ := by
      rw [sig2B4Entry_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [fib_F_eq, fibSexBool, fibAdmBool, Bool.and_self, ↓reduceIte, Bool.and_false,
        Bool.false_eq_true, fib_fInv_eq, mul_neg, one_mul, fib_rSym_val, neg_mul, neg_neg, mul_one,
        zero_mul, mul_zero, Bool.and_true, neg_zero, add_zero]
      linear_combination -zeta10 * sqrtPhiInvC_sq + zeta10 ^ 3 * phiC_inv_sq +
        (-zeta10 ^ 3 - zeta10 + 1) * phiC_inv_eq_zeta10 + zeta10 ^ 2 * zeta10_cyclotomic
    rw [braidHomRep_sigma_two_mul_sub_one fibonacciAnyonSystem true false (j := 2) (by decide)
      (by decide) T₈ T₈, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ hn)]
      at hEq
    have hv8 : T₈.spineVal 0 = true ∧ (∀ p, T₈.t ⟨1, p⟩ = true) ∧ (∀ p, T₈.t ⟨2, p⟩ = true) ∧
        (∀ p, T₈.spine ⟨0, p⟩ = true) :=
      ⟨T₈.spineVal_zero (by decide), fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    simp only [Nat.sub_self] at hEq
    rw [hv8.1, h8sp2, hv8.2.1, hv8.2.2.1, hv8.2.2.2, Fintype.sum_bool, Fintype.sum_bool] at hEq
    have hEq' : phiC⁻¹ * zeta10 ^ 3 - phiC⁻¹ ^ 3 = phiC⁻¹ * (phiC⁻¹ * zeta10 ^ 3 - phiC⁻¹ ^ 3) *
        phiC⁻¹ + -(sqrtPhiInvC * phiC⁻¹ * sqrtPhiInvC) := by
      simpa [fib_F_eq, fib_fInv_eq, fibSexBool, fibAdmBool, hsB4_tttt, hsB4_f, inv_pow] using hEq
    have hzero : ((phi⁻¹ * (1 - phi⁻¹ ^ 2) : ℝ) : ℂ) * zeta10 ^ 3 +
        ((phi⁻¹ ^ 2 + phi⁻¹ ^ 5 - phi⁻¹ ^ 3 : ℝ) : ℂ) = 0 := by
      simp only [← phiC_inv_ofReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_one]; linear_combination hEq' - phiC⁻¹ * sqrtPhiInvC_sq
    have h1m : 0 < 1 - phi⁻¹ ^ 2 := by
      have hsq : phi⁻¹ ^ 2 + phi⁻¹ = 1 :=
        Complex.ofReal_injective (by simpa [phiC_inv_ofReal] using phiC_inv_sq)
      linarith [inv_pos.mpr phi_pos]
    exact im_ofReal_mul_zeta10_cube_add_ne_zero (mul_pos (inv_pos.mpr phi_pos) h1m)
      (congrArg Complex.im hzero)

end SourceDiscrepancyCounterexamples

/-- Non-vacuity witness instantiating `braidHomRep_sigma_one_b4` and
`braidHomRep_sigma_one_of_four_le` on the non-abelian Fibonacci anyon system (`m = 4`, `a = τ`,
`b = τ`) with a concrete admissible `CompTree fibonacciAnyonSystem true true 4`. -/
theorem nonvacuity_braidHomRep_four_strands :
    ∃ T₀ : CompTree fibonacciAnyonSystem true true 4,
      (compBasis fibonacciAnyonSystem true true (by decide)).repr
          (braidHomRep fibonacciAnyonSystem true true 4 (TauCeti.BraidGroup.sigma ⟨1, by decide⟩)
            (compBasis fibonacciAnyonSystem true true (by decide) T₀)) T₀ =
        sig2B4Entry fibonacciAnyonSystem true true true true true true := by
  let T₀ : CompTree fibonacciAnyonSystem true true 4 :=
    { t := fun _ ↦ true
      spine := fun j ↦ j.elim0
      t_adm := fun _ ↦ (fibAdmBool_iff true true true).mpr rfl
      spine_adm := fun j ↦ j.elim0
      root_adm := fun _ ↦ (fibAdmBool_iff true true true).mpr rfl
      two_eq := fun h ↦ absurd h (by decide)
      one_eq := fun h ↦ absurd h (by decide)
      zero_eq := fun h ↦ absurd h (by decide) }
  refine ⟨T₀, ?_⟩
  rw [braidHomRep_sigma_one_of_four_le fibonacciAnyonSystem true true (by decide) T₀ T₀]
  have hsp : T₀.spineVal 1 = true :=
    (T₀ : CompTree fibonacciAnyonSystem true true (2 * 2)).spineVal_even_root (r := 2) (by decide)
  simp [T₀, hsp]

end
end Papers.arxiv_2212_00831
