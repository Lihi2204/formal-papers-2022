module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2203_06535.Automaton
public import Papers.arxiv_2203_06535.Defs

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Forall2
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.TFAE
import Papers.arxiv_2203_06535.Factorization

/-!
# Proposition `p:bucher`, Theorem `th:OKautomat`, and Decidability (`cor:decidability`)

This module proves Proposition `p:bucher` (`main.tex:309-316`, originally due to Bucher,
Ehrenfeucht, and Haussler) unconditionally under standard Lean axioms, and combines it with the
automaton construction (`Automaton.lean`) to derive the unnamed lemma (`main.tex:486-492`),
Theorem `th:OKautomat` (`main.tex:537-543`), and Corollary `cor:decidability` (`main.tex:548-553`).

## Main results

* `exists_full_period_match_of_unavoidable_oneSidedLang`: periodic word contraction lemma.
* `leSigma_mul_idempotent_mul`: idempotent sandwich lemma (`u ≤_σ u v u` whenever `σ u = σ v` is
  idempotent and `oneSidedLang σ` is unavoidable).
* `bucher_tfae`: Proposition `p:bucher` — equivalence of (1) `WellQuasiOrdered (leSigma σ)`,
  (2) `IsUnavoidable (twoSidedLang σ)`, and (3) `IsUnavoidable (oneSidedLang σ)` (with the
  repaired nonempty suffix `w ∈ A^+`, matching `main.tex:573`).
* `wellQuasiOrdered_leSigma_iff_finite_avoiding`: unnamed lemma (`main.tex:486-492`).
* `wellQuasiOrdered_leSigma_iff_not_hasInfinitePath`: Theorem `th:OKautomat`.
* `decidable_wellQuasiOrdered_leSigma`: Corollary `cor:decidability`.
-/

public section

namespace Papers.arxiv_2203_06535

/-! ### Periodic Word Segments and the Contraction Lemma -/

section PeriodicContraction

variable {A S : Type*} [Semigroup S]

/-- Nonempty factor of `periodicOmega u` from position `i` to `i + k` inclusive (length `k + 1`). -/
def periodicSeg (u : FreeSemigroup A) (i k : ℕ) : FreeSemigroup A :=
  ofList ((periodicOmega u).extract i (i + k + 1)) (by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [Cslib.ωSequence.extract_eq_drop_take] at hlen
    omega)

theorem toList_periodicSeg (u : FreeSemigroup A) (i k : ℕ) :
    toList (periodicSeg u i k) = (periodicOmega u).extract i (i + k + 1) := by
  simp [periodicSeg]

theorem length_periodicSeg (u : FreeSemigroup A) (i k : ℕ) :
    (periodicSeg u i k).length = k + 1 := by
  rw [← length_toList, toList_periodicSeg]
  simp [Cslib.ωSequence.extract_eq_drop_take]
  omega

private theorem omega_drop_apply' (v : Cslib.ωSequence A) (m k : ℕ) :
    (v.drop m) k = v (m + k) := by
  change v (k + m) = v (m + k)
  rw [Nat.add_comm]

private theorem extract_getElem (v : Cslib.ωSequence A) (m len t : ℕ)
    (ht : t < (v.extract m (m + len)).length) :
    (v.extract m (m + len))[t] = v (m + t) := by
  have ht' : t < len := by simpa [Cslib.ωSequence.extract_eq_drop_take] using ht
  have hq : (v.extract m (m + len))[t]? = some (v (m + t)) := by
    simp only [Cslib.ωSequence.extract_eq_drop_take, Nat.add_sub_cancel_left]
    rw [Cslib.ωSequence.getElem?_take (k := t) ht', omega_drop_apply']
  rw [List.getElem?_eq_getElem ht, Option.some.injEq] at hq
  exact hq

theorem getElem_toList_periodicSeg (u : FreeSemigroup A) (i k t : ℕ)
    (ht : t < (toList (periodicSeg u i k)).length) :
    (toList (periodicSeg u i k))[t] = periodicOmega u (i + t) := by
  have ht' : t < k + 1 := by rwa [length_toList, length_periodicSeg] at ht
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem ht, toList_periodicSeg]
  have hlen : t < ((periodicOmega u).extract i (i + (k + 1))).length := by
    simp [Cslib.ωSequence.extract_eq_drop_take, ht']
  have hadd : i + k + 1 = i + (k + 1) := by omega
  rw [hadd, List.getElem?_eq_getElem hlen, extract_getElem]

theorem firstLetter_periodicSeg (u : FreeSemigroup A) (i k : ℕ) :
    firstLetter (periodicSeg u i k) = periodicOmega u i := by
  have h0 : (toList (periodicSeg u i k))[0]'(by rw [length_toList, length_periodicSeg]; omega) =
      firstLetter (periodicSeg u i k) := rfl
  rw [← h0, getElem_toList_periodicSeg, Nat.add_zero]

theorem lastLetter_periodicSeg (u : FreeSemigroup A) (i k : ℕ) :
    lastLetter (periodicSeg u i k) = periodicOmega u (i + k) := by
  simp only [lastLetter_eq_getLast, List.getLast_eq_getElem]
  have hidx : (toList (periodicSeg u i k)).length - 1 = k := by
    rw [length_toList, length_periodicSeg]
    omega
  have hget := getElem_toList_periodicSeg u i k ((toList (periodicSeg u i k)).length - 1)
    (by rw [length_toList, length_periodicSeg]; omega)
  rw [hget, hidx]

theorem periodicSeg_mod (u : FreeSemigroup A) (i k : ℕ) :
    periodicSeg u (i % u.length) k = periodicSeg u i k := by
  apply toList_injective
  apply List.ext_getElem
  · simp [length_periodicSeg]
  · intro t ht₁ ht₂
    rw [getElem_toList_periodicSeg, getElem_toList_periodicSeg]
    simp only [periodicOmega_apply]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem periodicSeg_add_mul_length (u : FreeSemigroup A) (i d k : ℕ) :
    periodicSeg u (i + d * u.length) k = periodicSeg u i k := by
  apply toList_injective
  apply List.ext_getElem
  · simp [length_periodicSeg]
  · intro t ht₁ ht₂
    rw [getElem_toList_periodicSeg, getElem_toList_periodicSeg]
    have : i + d * u.length + t = (i + t) + d * u.length := by omega
    rw [this, periodicOmega_add_mul_length]

private theorem extract_append_extract (v : Cslib.ωSequence A) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    v.extract a b ++ v.extract b c = v.extract a c := by
  apply List.ext_getElem
  · simp [Cslib.ωSequence.extract_eq_drop_take]; omega
  · intro t ht₁ ht₂
    have hlen_ab : (v.extract a b).length = b - a := by simp [Cslib.ωSequence.extract_eq_drop_take]
    have hlen_ac : (v.extract a c).length = c - a := by simp [Cslib.ωSequence.extract_eq_drop_take]
    have hget_ac : (v.extract a c)[t] = v (a + t) := by
      have h1 : a + (c - a) = c := by omega
      have hq : (v.extract a c)[t]? = some (v (a + t)) := by
        rw [← h1]
        have hlen' : t < (v.extract a (a + (c - a))).length := by rwa [h1]
        rw [List.getElem?_eq_getElem hlen', extract_getElem]
      rw [List.getElem?_eq_getElem ht₂, Option.some.injEq] at hq
      exact hq
    rw [hget_ac]
    by_cases hlt : t < b - a
    · rw [List.getElem_append_left (by omega)]
      have h1 : a + (b - a) = b := by omega
      have hq : (v.extract a b)[t]? = some (v (a + t)) := by
        rw [← h1]
        have hlen' : t < (v.extract a (a + (b - a))).length := by
          simp [Cslib.ωSequence.extract_eq_drop_take, hlt]
        rw [List.getElem?_eq_getElem hlen', extract_getElem]
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hq
      exact hq
    · rw [List.getElem_append_right (by omega)]
      have h1 : b + (c - b) = c := by omega
      have hq : (v.extract b c)[t - (v.extract a b).length]? = some (v (b + (t - (b - a)))) := by
        rw [hlen_ab, ← h1]
        have hlen' : t - (b - a) < (v.extract b (b + (c - b))).length := by
          simp [Cslib.ωSequence.extract_eq_drop_take]; omega
        rw [List.getElem?_eq_getElem hlen', extract_getElem]
      rw [List.getElem?_eq_getElem (by simp [Cslib.ωSequence.extract_eq_drop_take]; omega),
        Option.some.injEq] at hq
      rw [hq]
      congr 1
      omega

/-- **Periodic Word Contraction Lemma**: If `oneSidedLang σ` is unavoidable, then every nonempty
word `u ∈ A^+` admits a starting index `i` and positive period multiple `p ≥ 1` such that
`σ(u^∞[i]) ≤ σ(u^∞[i .. i + p|u|])`. -/
theorem exists_full_period_match_of_unavoidable_oneSidedLang [PartialOrder S]
    [MulLeftMono S] [MulRightMono S]
    (σ : FreeSemigroup A →ₙ* S) (hunav : IsUnavoidable (oneSidedLang σ))
    (u : FreeSemigroup A) :
    ∃ (i p : ℕ), 1 ≤ p ∧
      σ (FreeSemigroup.of (periodicOmega u i)) ≤ σ (periodicSeg u i (p * u.length)) := by
  induction hm : u.length using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    have hm_pos : 0 < m := by
      rw [← hm]
      exact Nat.succ_pos _
    obtain ⟨z, hz_mem, hz_fac⟩ := (isUnavoidable_iff _).mp hunav (periodicOmega u)
    obtain ⟨w, hw_len, rfl, hw_le⟩ := (mem_oneSidedLang_iff (σ := σ)).mp hz_mem
    obtain ⟨i₀, hi₀⟩ := (isFactorOfOmega_iff (toList w) (periodicOmega u)).mp hz_fac
    set k := w.length - 1
    have hk_pos : 1 ≤ k := by omega
    have hw_eq_seg : w = periodicSeg u i₀ k := by
      apply toList_injective
      rw [toList_periodicSeg]
      have hlen : i₀ + k + 1 = i₀ + (toList w).length := by rw [length_toList]; omega
      rw [hlen, hi₀]
    rw [hw_eq_seg, firstLetter_periodicSeg] at hw_le
    set q := k / m
    set r := k % m
    have hk_div : k = q * m + r := by
      have := (Nat.div_add_mod k m).symm
      rw [Nat.mul_comm] at this
      exact this
    have hr_lt : r < m := Nat.mod_lt k hm_pos
    by_cases hr0 : r = 0
    · have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq' : q = 0 := Nat.eq_zero_of_not_pos (fun h ↦ hq0 h)
        rw [hq', hr0, zero_mul, Nat.add_zero] at hk_div
        omega
      refine ⟨i₀, q, hq_pos, ?_⟩
      have hkm : k = q * m := by omega
      rwa [← hkm]
    · have hr_pos : 1 ≤ r := by omega
      set m' := m - r
      have hm'_pos : 1 ≤ m' := by omega
      have hm'_lt : m' < m := by omega
      -- Build contracted word `u'` of length `m'`
      let u'List : List A :=
        (List.finRange m').map fun t ↦
          if t.val = 0 then periodicOmega u i₀ else periodicOmega u (i₀ + r + t.val)
      have hu'List_ne : u'List ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [u'List, List.length_map, List.length_finRange, List.length_nil] at hlen
        omega
      let u' : FreeSemigroup A := ofList u'List hu'List_ne
      have hu'_len : u'.length = m' := by
        rw [← length_toList, toList_ofList]
        simp [u'List]
      have hu'_apply : ∀ t : ℕ,
          periodicOmega u' t =
            if t % m' = 0 then periodicOmega u i₀
            else periodicOmega u (i₀ + r + t % m') := by
        intro t
        have hmod : t % m' < u'List.length := by
          simp only [u'List, List.length_map, List.length_finRange]
          exact Nat.mod_lt t (by omega)
        have h1 : (toList u')[t % u'.length]? = some (periodicOmega u' t) := by
          rw [periodicOmega_apply,
            List.getElem?_eq_getElem (by rw [length_toList]; exact Nat.mod_lt t (Nat.succ_pos _))]
          rfl
        have htl : toList u' = u'List := toList_ofList u'List hu'List_ne
        rw [htl, hu'_len, List.getElem?_eq_getElem hmod] at h1
        have h2 : u'List[t % m']'hmod =
            if t % m' = 0 then periodicOmega u i₀
            else periodicOmega u (i₀ + r + t % m') := by
          simp [u'List]
        rw [h2, Option.some.injEq] at h1
        exact h1.symm
      -- Position map `pos` embedding `u'^∞` into `u^∞`
      let pos : ℕ → ℕ := fun t ↦
        if t % m' = 0 then i₀ + (t / m') * ((q + 1) * m)
        else i₀ + (t / m') * ((q + 1) * m) + (q * m + r + t % m')
      have hpos_period : ∀ t p' : ℕ,
          pos (t + p' * m') = pos t + p' * ((q + 1) * m) := by
        intro t p'
        have hmod : (t + p' * m') % m' = t % m' := Nat.add_mul_mod_self_right t p' m'
        have hdiv : (t + p' * m') / m' = t / m' + p' := Nat.add_mul_div_right t p' (by omega)
        simp only [pos, hmod, hdiv]
        split_ifs <;>
        · rw [Nat.add_mul]
          omega
      have hpos_letter : ∀ t : ℕ, periodicOmega u (pos t) = periodicOmega u' t := by
        intro t
        rw [hu'_apply t]
        simp only [pos]
        split_ifs with h0
        · have : i₀ + t / m' * ((q + 1) * m) = i₀ + (t / m' * (q + 1)) * u.length := by
            rw [hm, Nat.mul_assoc]
          rw [this, periodicOmega_add_mul_length]
        · have : i₀ + t / m' * ((q + 1) * m) + (q * m + r + t % m') =
              (i₀ + r + t % m') + (t / m' * (q + 1) + q) * u.length := by
            rw [hm, Nat.add_mul (t / m' * (q + 1)) q m, Nat.mul_assoc]
            omega
          rw [this, periodicOmega_add_mul_length]
      -- Step-by-step substitution `h t`
      have hpos_step : ∀ t : ℕ,
          pos t < pos (t + 1) ∧
          leSigma σ [periodicOmega u' t] ((periodicOmega u).extract (pos t) (pos (t + 1))) := by
        intro t
        set d := t / m'
        set rem := t % m'
        have hrem_lt : rem < m' := Nat.mod_lt t (by omega)
        have ht_eq : t = d * m' + rem := by
          have := (Nat.div_add_mod t m').symm
          rw [Nat.mul_comm] at this
          exact this
        by_cases hrem0 : rem = 0
        · have hpos_t : pos t = i₀ + d * ((q + 1) * m) := by simp [pos, rem, hrem0, d]
          have hpos_t1 : pos (t + 1) = pos t + (k + 1) := by
            by_cases hm'1 : m' = 1
            · have hmod1 : (t + 1) % m' = 0 := by rw [hm'1]; exact Nat.mod_one _
              have hdiv1 : (t + 1) / m' = d + 1 := by
                have ht1 : t + 1 = (d + 1) * 1 := by rw [ht_eq, hrem0, hm'1]; omega
                rw [hm'1, Nat.div_one, ht1, Nat.mul_one]
              have hpos' : pos (t + 1) = i₀ + (d + 1) * ((q + 1) * m) := by
                simp [pos, hmod1, hdiv1]
              rw [hpos', hpos_t, Nat.add_mul, one_mul, hk_div]
              have : r + 1 = m := by omega
              rw [Nat.add_mul, one_mul]
              omega
            · have hlt1 : 1 < m' := by omega
              have ht1 : t + 1 = d * m' + 1 := by omega
              have hmod1 : (t + 1) % m' = 1 := by
                rw [ht1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
              have hdiv1 : (t + 1) / m' = d := by
                rw [ht1, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt1,
                  Nat.add_zero]
              have hpos' : pos (t + 1) =
                  i₀ + d * ((q + 1) * m) + (q * m + r + 1) := by
                simp [pos, hdiv1, hmod1]
              rw [hpos', hpos_t, hk_div]
          refine ⟨by omega, ?_⟩
          have hseg_eq : (periodicOmega u).extract (pos t) (pos (t + 1)) =
              toList (periodicSeg u i₀ k) := by
            have hadd : pos t + (k + 1) = pos t + k + 1 := by omega
            rw [hpos_t1, hadd, ← toList_periodicSeg]
            have hshift : pos t = i₀ + (d * (q + 1)) * u.length := by
              rw [hpos_t, hm, Nat.mul_assoc]
            rw [hshift, periodicSeg_add_mul_length]
          rw [hseg_eq, leSigma_singleton_toList, hu'_apply t]
          simp only [rem, hrem0, ↓reduceIte]
          exact hw_le
        · have hpos_t : pos t = i₀ + d * ((q + 1) * m) + (q * m + r + rem) := by
            simp [pos, rem, hrem0, d]
          have hpos_t1 : pos (t + 1) = pos t + 1 := by
            by_cases hwrap : rem + 1 = m'
            · have ht1 : t + 1 = (d + 1) * m' := by rw [ht_eq, Nat.add_mul, one_mul]; omega
              have hmod1 : (t + 1) % m' = 0 := by rw [ht1, Nat.mul_mod_left]
              have hdiv1 : (t + 1) / m' = d + 1 := by rw [ht1, Nat.mul_div_left _ (by omega)]
              have hpos' : pos (t + 1) = i₀ + (d + 1) * ((q + 1) * m) := by
                simp [pos, hmod1, hdiv1]
              rw [hpos', hpos_t, Nat.add_mul, one_mul]
              have hrm : r + rem + 1 = m := by omega
              rw [Nat.add_mul, one_mul]
              omega
            · have hlt' : rem + 1 < m' := by omega
              have ht1 : t + 1 = d * m' + (rem + 1) := by omega
              have hmod1 : (t + 1) % m' = rem + 1 := by
                rw [ht1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
              have hdiv1 : (t + 1) / m' = d := by
                rw [ht1, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt',
                  Nat.add_zero]
              have hpos' : pos (t + 1) = i₀ + d * ((q + 1) * m) + (q * m + r + (rem + 1)) := by
                simp [pos, hdiv1, hmod1]
              rw [hpos', hpos_t]
              omega
          refine ⟨by omega, ?_⟩
          have hex1 : (periodicOmega u).extract (pos t) (pos (t + 1)) = [periodicOmega u' t] := by
            rw [hpos_t1]
            apply List.ext_getElem
            · simp [Cslib.ωSequence.extract_eq_drop_take]
            · intro idx h1 h2
              have hidx0 : idx = 0 := by simp at h2; omega
              subst hidx0
              rw [extract_getElem, Nat.add_zero, hpos_letter t]
              rfl
          rw [hex1]
          exact leSigma_refl σ [periodicOmega u' t]
      -- Multi-step `leSigma` from `u'^∞` to `u^∞`
      have hpos_mono : ∀ a b : ℕ, a ≤ b → pos a ≤ pos b := by
        intro a b hab
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction s with
        | zero => exact le_rfl
        | succ s ihs =>
          exact le_trans ihs (le_of_lt (hpos_step (a + s)).1)
      have hle_range : ∀ j L : ℕ,
          leSigma σ ((periodicOmega u').extract j (j + L))
            ((periodicOmega u).extract (pos j) (pos (j + L))) := by
        intro j L
        induction L with
        | zero =>
          simp [leSigma.nil]
        | succ L ihL =>
          have h1 : (periodicOmega u').extract j (j + (L + 1)) =
              (periodicOmega u').extract j (j + L) ++ [periodicOmega u' (j + L)] := by
            have hadd : j + (L + 1) = j + L + 1 := by omega
            have hsp := extract_append_extract (periodicOmega u') (a := j) (b := j + L)
              (c := j + L + 1) (by omega) (by omega)
            rw [hadd, ← hsp]
            congr 1
            apply List.ext_getElem
            · simp [Cslib.ωSequence.extract_eq_drop_take]
            · intro idx h1 h2
              have hidx0 : idx = 0 := by simp at h2; omega
              subst hidx0
              rw [extract_getElem, Nat.add_zero]
              rfl
          have h2 : (periodicOmega u).extract (pos j) (pos (j + (L + 1))) =
              (periodicOmega u).extract (pos j) (pos (j + L)) ++
                (periodicOmega u).extract (pos (j + L)) (pos (j + L + 1)) :=
            (extract_append_extract (periodicOmega u)
              (hpos_mono j (j + L) (by omega))
              (le_of_lt (hpos_step (j + L)).1)).symm
          rw [h1, h2]
          exact leSigma_append ihL (hpos_step (j + L)).2
      -- Apply IH to `u'`
      obtain ⟨j, p', hp'_pos, hmatch'⟩ := ih m' hm'_lt u' hu'_len
      set L := p' * m'
      have hle_full : leSigma σ (toList (periodicSeg u' j L))
          (toList (periodicSeg u (pos j) (p' * (q + 1) * m))) := by
        rw [toList_periodicSeg, toList_periodicSeg]
        have hpos_end : pos (j + L) = pos j + p' * (q + 1) * m := by
          rw [hpos_period j p', Nat.mul_assoc]
        have hL1 : (periodicOmega u').extract j (j + L + 1) =
            (periodicOmega u').extract j (j + L) ++ [periodicOmega u' (j + L)] := by
          rw [← extract_append_extract (periodicOmega u') (a := j) (b := j + L) (c := j + L + 1)
            (by omega) (by omega)]
          congr 1
          apply List.ext_getElem
          · simp [Cslib.ωSequence.extract_eq_drop_take]
          · intro idx h1 h2
            have hidx0 : idx = 0 := by simp at h2; omega
            subst hidx0
            rw [extract_getElem, Nat.add_zero]
            rfl
        have hR1 : (periodicOmega u).extract (pos j) (pos j + p' * (q + 1) * m + 1) =
            (periodicOmega u).extract (pos j) (pos (j + L)) ++ [periodicOmega u (pos (j + L))] := by
          rw [← hpos_end, ← extract_append_extract (periodicOmega u)
            (hpos_mono j (j + L) (by omega)) (by omega)]
          congr 1
          apply List.ext_getElem
          · simp [Cslib.ωSequence.extract_eq_drop_take]
          · intro idx h1 h2
            have hidx0 : idx = 0 := by simp at h2; omega
            subst hidx0
            rw [extract_getElem, Nat.add_zero]
            rfl
        rw [hL1, hR1, hpos_letter (j + L)]
        exact leSigma_append (hle_range j L) (leSigma_refl σ [periodicOmega u' (j + L)])
      refine ⟨pos j, p' * (q + 1), Nat.mul_pos hp'_pos (Nat.succ_pos q), ?_⟩
      rw [hpos_letter j]
      exact le_trans hmatch' (leSigma_map_le hle_full)

/-- Direction `(3') ⟹ (2)` of Proposition `p:bucher`: unavoidability of `oneSidedLang σ` implies
unavoidability of `twoSidedLang σ`. -/
theorem isUnavoidable_twoSidedLang_of_oneSidedLang [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) (h1 : IsUnavoidable (oneSidedLang σ)) :
    IsUnavoidable (twoSidedLang σ) := by
  by_contra hnot
  obtain ⟨u, hu⟩ := (exists_avoiding_twoSidedLang_iff_periodic σ).mp hnot
  obtain ⟨i, p, hp, hle⟩ := exists_full_period_match_of_unavoidable_oneSidedLang σ h1 u
  let w := periodicSeg u i (p * u.length)
  have hw_len : 2 ≤ w.length := by
    rw [length_periodicSeg]
    have hu1 : 1 ≤ u.length := Nat.succ_le_succ (Nat.zero_le _)
    have : 1 ≤ p * u.length := Nat.mul_pos hp hu1
    omega
  have hw_fl : firstLetter w = lastLetter w := by
    rw [firstLetter_periodicSeg, lastLetter_periodicSeg, periodicOmega_add_mul_length]
  have hw_mem : toList w ∈ twoSidedLang σ := by
    rw [mem_twoSidedLang_iff]
    exact ⟨w, hw_len, rfl, hw_fl, by rwa [firstLetter_periodicSeg]⟩
  have hw_fac : IsFactorOfOmega (toList w) (periodicOmega u) := by
    rw [isFactorOfOmega_iff]
    refine ⟨i, ?_⟩
    have hlen_w : (toList w).length = p * u.length + 1 := by
      rw [length_toList, length_periodicSeg]
    rw [hlen_w, toList_periodicSeg, Nat.add_assoc]
  exact hu (toList w) hw_mem hw_fac

/-! ### The Idempotent Sandwich Lemma -/

private theorem list_rotate_pow_split {α : Type*} (a : α) (pre suf : List α) (m : ℕ) :
    [a] ++ List.flatten (List.replicate (m + 1) (suf ++ pre ++ [a])) =
      ([a] ++ suf) ++ List.flatten (List.replicate m (pre ++ [a] ++ suf)) ++ (pre ++ [a]) := by
  induction m with
  | zero => simp [List.append_assoc]
  | succ m ih =>
    rw [List.replicate_succ' (n := m + 1), List.flatten_append, List.flatten_singleton,
      ← List.append_assoc, ih, List.replicate_succ' (n := m), List.flatten_append,
      List.flatten_singleton]
    simp only [List.append_assoc]

/-- **Idempotent Sandwich Lemma**: If `oneSidedLang σ` is unavoidable, then for any words
`u, v ∈ A^+` such that `σ u` is idempotent and `σ v = σ u`, we have `u ≤_σ u * v * u`. -/
theorem leSigma_mul_idempotent_mul [PartialOrder S] [MulLeftMono S] [MulRightMono S]
    (σ : FreeSemigroup A →ₙ* S) (hunav : IsUnavoidable (oneSidedLang σ))
    {u v : FreeSemigroup A} (he : IsIdempotentElem (σ u)) (hv : σ v = σ u) :
    leSigma σ (toList u) (toList (u * v * u)) := by
  obtain ⟨i, p, hp, hle⟩ := exists_full_period_match_of_unavoidable_oneSidedLang σ hunav u
  have hu_pos : 0 < u.length := Nat.succ_pos _
  set j := i % u.length
  have hj_lt : j < u.length := Nat.mod_lt i hu_pos
  have hle' : σ (FreeSemigroup.of (periodicOmega u j)) ≤ σ (periodicSeg u j (p * u.length)) := by
    rw [periodicSeg_mod]
    have hper : periodicOmega u j = periodicOmega u i := by
      simp [periodicOmega_apply, j]
      rfl
    rwa [hper]
  set a := (toList u)[j]'(by rw [length_toList]; exact hj_lt)
  have ha_eq : periodicOmega u j = a := by
    simp [periodicOmega_apply, a, Nat.mod_eq_of_lt hj_lt]
  rw [ha_eq] at hle'
  let pre := (toList u).take j
  let suf := (toList u).drop (j + 1)
  have hu_split : toList u = pre ++ [a] ++ suf := by
    have h1 := List.take_append_drop j (toList u)
    have hdrop : (toList u).drop j = a :: suf :=
      List.drop_eq_getElem_cons (by rw [length_toList]; exact hj_lt)
    rw [hdrop] at h1
    simpa [pre, List.append_assoc] using h1.symm
  have hpre_len : pre.length = j := by
    simp only [pre, List.length_take, length_toList]
    omega
  have hsuf_len : suf.length = u.length - (j + 1) := by
    simp only [suf, List.length_drop, length_toList]
  have hrot_ne : suf ++ pre ++ [a] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])
  let rot : FreeSemigroup A := ofList (suf ++ pre ++ [a]) hrot_ne
  have hrot_len : rot.length = u.length := by
    rw [← length_toList, toList_ofList]
    simp only [List.length_append, List.length_singleton, hsuf_len, hpre_len]
    omega
  have hseg_eq : periodicSeg u j (p * u.length) = FreeSemigroup.of a * powSucc rot (p - 1) := by
    apply toList_injective
    rw [toList_mul, toList_of, toList_powSucc]
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1]
    have hlen_rep : (List.flatten (List.replicate p (toList rot))).length = p * u.length := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, Nat.nsmul_eq_mul,
        length_toList, hrot_len]
    apply List.ext_getElem
    · simp [length_periodicSeg, hlen_rep]
    · intro t ht₁ ht₂
      rw [getElem_toList_periodicSeg]
      cases t with
      | zero =>
        simp [ha_eq]
      | succ t =>
        have ht_lt : t < p * u.length := by
          rw [length_toList, length_periodicSeg] at ht₁
          omega
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_singleton, Nat.add_sub_cancel]
        have hrot_get : ∀ r (hr : r < u.length),
            (toList rot)[r]'(by rw [length_toList, hrot_len]; exact hr) =
              periodicOmega u (j + 1 + r) := by
          intro r hr
          have hrot_eq : toList rot = suf ++ pre ++ [a] := toList_ofList _ hrot_ne
          have hget_rot : (toList rot)[r]'(by rw [length_toList, hrot_len]; exact hr) =
              (suf ++ pre ++ [a])[r]'(by simp [hsuf_len, hpre_len]; omega) := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hrot_eq]
          rw [hget_rot]
          by_cases h1 : r < suf.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
            simp only [suf, List.getElem_drop, periodicOmega_apply]
            congr 1
            exact (Nat.mod_eq_of_lt (by omega)).symm
          · by_cases h2 : r < suf.length + pre.length
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
              simp only [pre, List.getElem_take, periodicOmega_apply]
              congr 1
              have hmod : (j + 1 + r) % u.length = r - suf.length := by
                have hsum : j + 1 + r = (r - suf.length) + 1 * u.length := by omega
                rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              exact hmod.symm
            · have hr_end : r = suf.length + pre.length := by omega
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, hr_end, Nat.sub_self, List.getElem_singleton,
                periodicOmega_apply, a]
              congr 1
              have hsum : j + 1 + (suf.length + pre.length) = j + 1 * u.length := by omega
              rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
        have hflat_get : ∀ (n idx : ℕ) (hidx : idx < n * u.length),
            (List.flatten (List.replicate n (toList rot)))[idx]'(by
              rw [List.length_flatten, List.map_replicate, List.sum_replicate, Nat.nsmul_eq_mul,
                length_toList, hrot_len]; exact hidx) =
            (toList rot)[idx % u.length]'(by
              rw [length_toList, hrot_len]; exact Nat.mod_lt idx hu_pos) := by
          intro n
          induction n with
          | zero => intro idx hidx; simp at hidx
          | succ n ihn =>
            intro idx hidx
            have hlen_n : (List.flatten (List.replicate n (toList rot))).length = n * u.length := by
              rw [List.length_flatten, List.map_replicate, List.sum_replicate, Nat.nsmul_eq_mul,
                length_toList, hrot_len]
            have hrep_eq : List.flatten (List.replicate (n + 1) (toList rot)) =
                List.flatten (List.replicate n (toList rot)) ++ toList rot := by
              rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hrep_eq]
            by_cases hlt : idx < n * u.length
            · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
                ihn idx hlt, List.getElem?_eq_getElem]
            · rw [List.getElem?_append_right (by omega), hlen_n]
              have hsub_lt : idx - n * u.length < u.length := by
                rw [Nat.add_mul, one_mul] at hidx; omega
              rw [List.getElem?_eq_getElem (by rw [length_toList, hrot_len]; exact hsub_lt),
                List.getElem?_eq_getElem
                  (by rw [length_toList, hrot_len]; exact Nat.mod_lt idx hu_pos)]
              congr 1
              have hmod : idx % u.length = idx - n * u.length := by
                have hadd : idx = (idx - n * u.length) + n * u.length := by omega
                conv_lhs => rw [hadd]
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
              congr 1
              exact hmod.symm
        rw [hflat_get p t ht_lt, hrot_get (t % u.length) (Nat.mod_lt t hu_pos)]
        simp only [periodicOmega_apply]
        congr 1
        have : j + (t + 1) = j + 1 + t := by omega
        rw [this, Nat.add_mod (j + 1) (t % u.length), Nat.mod_mod, ← Nat.add_mod]
  rw [hseg_eq, map_mul] at hle'
  -- Iterate `σ a ≤ σ a * σ (rot^p)` once to get `σ a ≤ σ a * σ (rot^(2p))`
  have hle_dbl : σ (FreeSemigroup.of a) ≤ σ (FreeSemigroup.of a * powSucc rot (2 * p - 1)) := by
    have hpow2 : powSucc rot (2 * p - 1) = powSucc rot (p - 1) * powSucc rot (p - 1) := by
      rw [powSucc_mul_powSucc]
      congr 1
      omega
    rw [hpow2, map_mul, map_mul, ← mul_assoc]
    exact le_trans hle' (mul_le_mul' hle' le_rfl)
  -- Rewrite `of a * rot^(2p)` as `([a] ++ suf) * u^(2p - 1) * (pre ++ [a])`
  have hL_ne : [a] ++ suf ≠ [] := List.cons_ne_nil a suf
  have hR_ne : pre ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil a [])
  let wL : FreeSemigroup A := ofList ([a] ++ suf) hL_ne
  let wR : FreeSemigroup A := ofList (pre ++ [a]) hR_ne
  have h2p_eq : FreeSemigroup.of a * powSucc rot (2 * p - 1) =
      wL * powSucc u (2 * p - 2) * wR := by
    apply toList_injective
    rw [toList_mul, toList_of, toList_powSucc, toList_mul, toList_mul, toList_powSucc]
    have h1 : 2 * p - 1 + 1 = (2 * p - 1) + 1 := by omega
    have h2 : 2 * p - 2 + 1 = 2 * p - 1 := by omega
    rw [h1, h2]
    simp only [rot, wL, wR, toList_ofList, hu_split]
    exact list_rotate_pow_split a pre suf (2 * p - 1)
  have hmid_eval : σ (powSucc u (2 * p - 2)) = σ v := by
    rw [map_powSucc, powSucc_eq_of_isIdempotentElem he, hv]
  have hle_sand : σ (FreeSemigroup.of a) ≤ σ (wL * v * wR) := by
    rw [h2p_eq, map_mul, map_mul, hmid_eval, ← map_mul, ← map_mul] at hle_dbl
    exact hle_dbl
  have hle_a : leSigma σ [a] (toList (wL * v * wR)) :=
    (leSigma_singleton_toList (σ := σ)).mpr hle_sand
  have hfinal := leSigma_append (leSigma_append (leSigma_refl σ pre) hle_a) (leSigma_refl σ suf)
  have htarget : pre ++ toList (wL * v * wR) ++ suf = toList (u * v * u) := by
    simp only [wL, wR, toList_mul, toList_ofList, hu_split, List.append_assoc]
  rw [← hu_split, htarget] at hfinal
  exact hfinal

end PeriodicContraction

/-! ### Proposition `p:bucher`, Theorem `th:OKautomat`, and Corollary `cor:decidability` -/

section BucherMain

variable {A S : Type*} [Semigroup S] [PartialOrder S]

/-- Direction `(1) ⟹ (3')` of Proposition `p:bucher`: if `≤_σ` is a WQO on `A^*`, then
`oneSidedLang σ` is unavoidable over `A`. -/
theorem isUnavoidable_oneSidedLang_of_wellQuasiOrdered (σ : FreeSemigroup A →ₙ* S)
    (hwqo : WellQuasiOrdered (leSigma σ)) : IsUnavoidable (oneSidedLang σ) := by
  classical
  rw [isUnavoidable_iff]
  intro v
  obtain ⟨m, n, hmn, hle⟩ := hwqo (fun k ↦ v.take (k + 1))
  obtain ⟨vs, hvs_len, hflat, hfor⟩ := leSigma_iff_exists_factors.mp hle
  have hlen_m : vs.length = m + 1 := by simpa using hvs_len
  have hlen_flat : (vs.map toList).flatten.length = n + 1 := by
    rw [← hflat, Cslib.ωSequence.length_take]
  have hex_ge2 : ∃ k : ℕ, ∃ hk : k < vs.length, 2 ≤ vs[k].length := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ w ∈ vs, (toList w).length = 1 := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hlt2 := hall k hk
      have hge1 : 1 ≤ vs[k].length := Nat.succ_le_succ (Nat.zero_le _)
      rw [length_toList]
      omega
    have hsum1 : (vs.map toList).flatten.length = vs.length := by
      clear hall hflat hfor hlen_m hlen_flat hle hvs_len
      induction vs with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        rw [hall1 w List.mem_cons_self, ih (fun x hx ↦ hall1 x (List.mem_cons_of_mem w hx))]
        omega
    omega
  set k := Nat.find hex_ge2
  obtain ⟨hk_lt, hk_ge2⟩ : ∃ hk : k < vs.length, 2 ≤ vs[k].length := Nat.find_spec hex_ge2
  have hprev1 : ∀ j < k, ∀ hj : j < vs.length, (toList vs[j]).length = 1 := by
    intro j hjk hj
    have hnot := Nat.find_min hex_ge2 hjk
    push Not at hnot
    have hlt2 := hnot hj
    have hge1 : 1 ≤ vs[j].length := Nat.succ_le_succ (Nat.zero_le _)
    rw [length_toList]
    omega
  have htake_len : ((vs.take k).map toList).flatten.length = k := by
    have h1 : ∀ l : List (FreeSemigroup A), (∀ w ∈ l, (toList w).length = 1) →
        (l.map toList).flatten.length = l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        rw [hl w List.mem_cons_self, ih (fun x hx ↦ hl x (List.mem_cons_of_mem w hx))]
        omega
    rw [h1 (vs.take k)]
    · simp only [List.length_take]; omega
    · intro w hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hjk : j < k := by simp only [List.length_take] at hj; omega
      have hj_vs : j < vs.length := by omega
      rw [List.getElem_take]
      exact hprev1 j hjk hj_vs
  have hsplit_vs : vs = vs.take k ++ vs[k] :: vs.drop (k + 1) := by
    have h1 := List.take_append_drop k vs
    have h2 : vs.drop k = vs[k] :: vs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [h2] at h1
    exact h1.symm
  have hv_split : v.take (n + 1) =
      ((vs.take k).map toList).flatten ++ toList vs[k] ++
        ((vs.drop (k + 1)).map toList).flatten := by
    rw [hflat]
    conv_lhs => rw [hsplit_vs]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]
  have hk_bound : k + (toList vs[k]).length ≤ n + 1 := by
    have hlen := congrArg List.length hv_split
    simp only [Cslib.ωSequence.length_take, List.length_append, htake_len] at hlen
    omega
  have hlen_vk : (toList vs[k]).length = vs[k].length := length_toList _
  have hextract : v.extract k (k + (toList vs[k]).length) = toList vs[k] := by
    apply List.ext_getElem
    · simp [Cslib.ωSequence.extract_eq_drop_take]
    · intro t ht₁ ht₂
      rw [extract_getElem]
      have hget_take : (v.take (n + 1))[k + t]'(by simp; omega) = v (k + t) := by
        have hq := Cslib.ωSequence.getElem?_take (s := v) (n := n + 1) (k := k + t) (by omega)
        rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hq
        exact hq
      rw [← hget_take]
      have hlt_l : k + t < (((vs.take k).map toList).flatten ++ toList vs[k]).length := by
        rw [List.length_append, htake_len]; omega
      have hlt_all : k + t < (((vs.take k).map toList).flatten ++ toList vs[k] ++
          ((vs.drop (k + 1)).map toList).flatten).length := by
        rw [List.length_append]; omega
      have hget_rhs : (((vs.take k).map toList).flatten ++ toList vs[k] ++
          ((vs.drop (k + 1)).map toList).flatten)[k + t]'hlt_all =
          (toList vs[k])[t] := by
        rw [List.getElem_append_left hlt_l,
          List.getElem_append_right (by rw [htake_len]; omega)]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, htake_len,
          Nat.add_sub_cancel_left]
      rw [← hget_rhs]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hv_split]
  have hfirst_eq : firstLetter vs[k] = v k := by
    have h0 : (toList vs[k])[0]'(by omega) = firstLetter vs[k] := rfl
    rw [← h0]
    have h0' : (v.extract k (k + (toList vs[k]).length))[0]'(by
        simp [Cslib.ωSequence.extract_eq_drop_take]; omega) = v k := by
      rw [extract_getElem, Nat.add_zero]
    rw [← h0']
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hextract]
  have hrel_k : σ (FreeSemigroup.of (v k)) ≤ σ vs[k] := by
    have hfor_get : ∀ {l₁ : List A} {l₂ : List (FreeSemigroup A)},
        List.Forall₂ (fun a w ↦ σ (FreeSemigroup.of a) ≤ σ w) l₁ l₂ →
        ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
          σ (FreeSemigroup.of l₁[i]) ≤ σ l₂[i] := by
      intro l₁ l₂ h
      induction h with
      | nil => intro _ h₁; simp at h₁
      | cons hxy _ ihf =>
        intro i h₁ h₂
        cases i with
        | zero => exact hxy
        | succ i => exact ihf i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
    have hk_m : k < (v.take (m + 1)).length := by simp; omega
    have hrel := hfor_get hfor k hk_m hk_lt
    have hget_m : (v.take (m + 1))[k] = v k := by
      have hq := Cslib.ωSequence.getElem?_take (s := v) (n := m + 1) (k := k) (by omega)
      rw [List.getElem?_eq_getElem hk_m, Option.some.injEq] at hq
      exact hq
    rwa [hget_m] at hrel
  refine ⟨toList vs[k], ?_, (isFactorOfOmega_iff _ _).mpr ⟨k, hextract⟩⟩
  rw [mem_oneSidedLang_iff]
  exact ⟨vs[k], hk_ge2, rfl, by rwa [hfirst_eq]⟩

/-- Lifting `StutLE (leSigma σ)` on lists of words evaluating to an idempotent `e` to `leSigma σ`
on their concatenations via the Idempotent Sandwich Lemma. -/
private theorem leSigma_flatten_of_stutLE_idem [MulLeftMono S] [MulRightMono S]
    (σ : FreeSemigroup A →ₙ* S) (hunav : IsUnavoidable (oneSidedLang σ))
    {e : S} (he : IsIdempotentElem e) {ls₁ ls₂ : List (List A)}
    (hls₁ : ∀ l ∈ ls₁, ∃ w : FreeSemigroup A, l = toList w ∧ σ w = e)
    (hls₂ : ∀ l ∈ ls₂, ∃ w : FreeSemigroup A, l = toList w ∧ σ w = e)
    (hstut : StutLE (leSigma σ) ls₁ ls₂) :
    leSigma σ ls₁.flatten ls₂.flatten := by
  induction hstut with
  | nil => exact leSigma.nil
  | @single x y xs ys hxy _ ih =>
    simp only [List.flatten_cons]
    exact leSigma_append hxy
      (ih (fun l hl ↦ hls₁ l (List.mem_cons_of_mem x hl))
        (fun l hl ↦ hls₂ l (List.mem_cons_of_mem y hl)))
  | @sandwich x y₁ y₂ m xs ys h₁ h₂ hm _ ih =>
    obtain ⟨u, rfl, hu_e⟩ := hls₁ x List.mem_cons_self
    have hm_eval : ∀ l ∈ m, ∃ w : FreeSemigroup A, l = toList w ∧ σ w = e := fun l hl ↦
      hls₂ l (List.mem_cons_of_mem y₁ (List.mem_append_left _ hl))
    have hm_flat_ex : ∃ v : FreeSemigroup A, m.flatten = toList v ∧ σ v = e := by
      clear ih h₁ h₂ hls₁ hls₂
      induction m with
      | nil => exact absurd rfl hm
      | cons l ls ihm =>
        obtain ⟨w, rfl, hw_e⟩ := hm_eval l List.mem_cons_self
        cases ls with
        | nil => exact ⟨w, by simp, hw_e⟩
        | cons l' ls' =>
          obtain ⟨v', hv'_flat, hv'_e⟩ := ihm (List.cons_ne_nil l' ls')
            (fun z hz ↦ hm_eval z (List.mem_cons_of_mem (toList w) hz))
          exact ⟨w * v', by simp [hv'_flat], by rw [map_mul, hw_e, hv'_e, he.eq]⟩
    obtain ⟨v, hv_flat, hv_e⟩ := hm_flat_ex
    have hsand : leSigma σ (toList u) (toList (u * v * u)) :=
      leSigma_mul_idempotent_mul σ hunav (hu_e.symm ▸ he) (hv_e.trans hu_e.symm)
    have hstep1 : leSigma σ (toList (u * v * u)) (y₁ ++ m.flatten ++ y₂) := by
      simp only [toList_mul, ← hv_flat]
      exact leSigma_append (leSigma_append h₁ (leSigma_refl σ m.flatten)) h₂
    have hhead : leSigma σ (toList u) (y₁ ++ m.flatten ++ y₂) := leSigma_trans hsand hstep1
    have htail : leSigma σ xs.flatten ys.flatten :=
      ih (fun l hl ↦ hls₁ l (List.mem_cons_of_mem (toList u) hl))
        (fun l hl ↦ hls₂ l (List.mem_cons_of_mem y₁ (List.mem_append_right m
          (List.mem_cons_of_mem y₂ hl))))
    simp only [List.flatten_cons, List.flatten_append]
    have hhead' : leSigma σ (toList u) (y₁ ++ (m.flatten ++ y₂)) := by
      simpa [List.append_assoc] using hhead
    simpa [List.append_assoc] using leSigma_append hhead' htail

/-- Direction `(2) ⟹ (1)` of Proposition `p:bucher`: unavoidability of `twoSidedLang σ` (in fact
even `oneSidedLang σ`) implies `≤_σ` is a WQO on `A^*`. -/
theorem wellQuasiOrdered_leSigma_of_isUnavoidable_oneSidedLang
    [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) (hunav : IsUnavoidable (oneSidedLang σ)) :
    WellQuasiOrdered (leSigma σ) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hpre : IsPreorder (List A) (leSigma σ) := leSigma_isPreorder σ
  let T : ℕ → Set (List A) := fun h ↦
    { l : List A | ∃ w : FreeSemigroup A, l = toList w ∧ FactTree σ h w }
  have hleaf_pwo : ((fun a : A ↦ [a]) '' (Set.univ : Set A)).PartiallyWellOrderedOn (leSigma σ) :=
    (Set.finite_univ.image _).partiallyWellOrderedOn
  have hT_pwo : ∀ h : ℕ, (T h).PartiallyWellOrderedOn (leSigma σ) := by
    intro h
    induction h with
    | zero =>
      refine hleaf_pwo.mono ?_
      rintro l ⟨w, rfl, ht⟩
      cases ht with
      | leaf _ a => exact ⟨a, Set.mem_univ a, rfl⟩
    | succ h ih =>
      have hbin_pwo :
          ((fun p : List A × List A ↦ p.1 ++ p.2) '' (T h ×ˢ T h)).PartiallyWellOrderedOn
            (leSigma σ) :=
        (ih.prod ih).image_of_monotone_on (fun _ _ _ _ ⟨h1, h2⟩ ↦ leSigma_append h1 h2)
      let idemSet : S → Set (List A) := fun e ↦
        { l : List A | ∃ (he : IsIdempotentElem e) (ws : List (FreeSemigroup A)) (hne : ws ≠ []),
            l = toList (prodWords ws hne) ∧ (∀ w ∈ ws, σ w = e) ∧ (∀ w ∈ ws, FactTree σ h w) }
      have hidem_each : ∀ e : S, (idemSet e).PartiallyWellOrderedOn (leSigma σ) := by
        intro e
        by_cases he : IsIdempotentElem e
        · let s_e : Set (List A) :=
            { l : List A | l ∈ T h ∧ ∃ w : FreeSemigroup A, l = toList w ∧ σ w = e }
          have hs_e_pwo : s_e.PartiallyWellOrderedOn (leSigma σ) := ih.mono (fun _ hx ↦ hx.1)
          have hstut_pwo := partiallyWellOrderedOn_stutLE (leSigma σ) hs_e_pwo
          have himg := hstut_pwo.image_of_monotone_on (f := List.flatten) (r' := leSigma σ)
            (fun ls₁ hls₁ ls₂ hls₂ hst ↦
              leSigma_flatten_of_stutLE_idem σ hunav he
                (fun l hl ↦ (hls₁ l hl).2) (fun l hl ↦ (hls₂ l hl).2) hst)
          refine himg.mono ?_
          rintro l ⟨_, ws, hne, rfl, heval, htree⟩
          refine ⟨ws.map toList, ?_, (toList_prodWords ws hne).symm⟩
          intro x hx
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          exact ⟨⟨w, rfl, htree w hw⟩, ⟨w, rfl, heval w hw⟩⟩
        · have hempty : idemSet e = ∅ := by
            ext l
            simp only [idemSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
            intro he'
            exact absurd he' he
          rw [hempty]
          exact Set.partiallyWellOrderedOn_empty _
      have hidem_all : (⋃ e ∈ (Finset.univ : Finset S), idemSet e).PartiallyWellOrderedOn
          (leSigma σ) :=
        (Finset.partiallyWellOrderedOn_bUnion (Finset.univ : Finset S)).mpr (fun e _ ↦ hidem_each e)
      refine (hleaf_pwo.union (hbin_pwo.union hidem_all)).mono ?_
      rintro l ⟨w, rfl, ht⟩
      cases ht with
      | leaf _ a => exact Or.inl ⟨a, Set.mem_univ a, rfl⟩
      | @bin _ u v hu hv =>
        exact Or.inr (Or.inl ⟨(toList u, toList v), ⟨⟨u, rfl, hu⟩, ⟨v, rfl, hv⟩⟩, rfl⟩)
      | @idem _ e he ws hne heval htree =>
        exact Or.inr (Or.inr (Set.mem_biUnion (Finset.mem_univ e)
          ⟨he, ws, hne, rfl, heval, htree⟩))
  have huniv_pwo : (Set.univ : Set (List A)).PartiallyWellOrderedOn (leSigma σ) := by
    have hins :
        (insert ([] : List A) (T (factForestHeight (Fintype.card S)))).PartiallyWellOrderedOn
          (leSigma σ) :=
      Set.partiallyWellOrderedOn_insert.mpr (hT_pwo (factForestHeight (Fintype.card S)))
    refine hins.mono ?_
    intro l _
    cases l with
    | nil => exact Or.inl rfl
    | cons a tl =>
      refine Or.inr ⟨ofList (a :: tl) (List.cons_ne_nil a tl), by simp, ?_⟩
      exact exists_factTree_of_finite σ _
  exact Set.partiallyWellOrderedOn_univ_iff.mp huniv_pwo

/-- **Proposition `p:bucher`** (`main.tex:309-316`): For any homomorphism `σ : A^+ → S` from a
finite alphabet `A` into a finite ordered semigroup `S`, the following are equivalent:
1. `≤_σ` is a well quasi-order on `A^*`;
2. `L_σ = { a w a | a ∈ A, w ∈ A^*, a ≤_σ a w a }` is unavoidable;
3. `{ a w | a ∈ A, w ∈ A^+, a ≤_σ a w }` is unavoidable (repaired condition (3), `main.tex:573`). -/
theorem bucher_tfae [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) :
    List.TFAE
      [WellQuasiOrdered (leSigma σ),
       IsUnavoidable (twoSidedLang σ),
       IsUnavoidable (oneSidedLang σ)] := by
  tfae_have 1 → 3 := isUnavoidable_oneSidedLang_of_wellQuasiOrdered σ
  tfae_have 3 → 2 := isUnavoidable_twoSidedLang_of_oneSidedLang σ
  tfae_have 2 → 1 := fun h2 ↦
    wellQuasiOrdered_leSigma_of_isUnavoidable_oneSidedLang σ
      (isUnavoidable_mono (twoSidedLang_subset_oneSidedLang σ) h2)
  tfae_finish

/-- Equivalence `(1) ↔ (2)` of Proposition `p:bucher`. -/
theorem wellQuasiOrdered_leSigma_iff_isUnavoidable_twoSidedLang
    [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S] (σ : FreeSemigroup A →ₙ* S) :
    WellQuasiOrdered (leSigma σ) ↔ IsUnavoidable (twoSidedLang σ) :=
  (bucher_tfae σ).out 1 2

/-- Equivalence `(1) ↔ (3')` of Proposition `p:bucher`. -/
theorem wellQuasiOrdered_leSigma_iff_isUnavoidable_oneSidedLang
    [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S] (σ : FreeSemigroup A →ₙ* S) :
    WellQuasiOrdered (leSigma σ) ↔ IsUnavoidable (oneSidedLang σ) :=
  (bucher_tfae σ).out 1 3

/-- **Unnamed Lemma** (`main.tex:486-492`): For a homomorphism `σ : A^+ → S` into a finite
ordered semigroup `S`, `≤_σ` is a WQO iff `{ w ∈ A^+ \ A | Fac_σ(w) ∩ F = ∅ }` is finite. -/
theorem wellQuasiOrdered_leSigma_iff_finite_avoiding
    [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S] (σ : FreeSemigroup A →ₙ* S) :
    WellQuasiOrdered (leSigma σ) ↔
      { w : FreeSemigroup A | 2 ≤ w.length ∧ Disjoint (facSigma σ w) (badTriples σ) }.Finite :=
  (wellQuasiOrdered_leSigma_iff_isUnavoidable_twoSidedLang σ).trans
    (isUnavoidable_twoSidedLang_iff_finite_avoiding σ)

/-- **Theorem `th:OKautomat`** (`main.tex:537-543`): For a homomorphism `σ : A^+ → S` into a
finite ordered semigroup `S`, `≤_σ` is a WQO iff the automaton `𝒜_σ` contains no infinite path
starting in the initial state `ι`. -/
theorem wellQuasiOrdered_leSigma_iff_not_hasInfinitePath
    [MulLeftMono S] [MulRightMono S] [Finite A] [Finite S] (σ : FreeSemigroup A →ₙ* S) :
    WellQuasiOrdered (leSigma σ) ↔ ¬HasInfinitePath σ :=
  (wellQuasiOrdered_leSigma_iff_isUnavoidable_twoSidedLang σ).trans
    (isUnavoidable_twoSidedLang_iff_not_hasInfinitePath σ)

/-- **Corollary `cor:decidability`** (`main.tex:548-553`): Given a homomorphism `σ : A^+ → S`
into a finite ordered semigroup `S`, it is decidable whether `≤_σ` is a well quasi-order. -/
@[expose] def decidable_wellQuasiOrdered_leSigma
    [MulLeftMono S] [MulRightMono S]
    [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] [DecidableLE S]
    (σ : FreeSemigroup A →ₙ* S) : Decidable (WellQuasiOrdered (leSigma σ)) :=
  have : Decidable (HasInfinitePath σ) := decidable_hasInfinitePath σ
  decidable_of_iff (¬HasInfinitePath σ)
    (wellQuasiOrdered_leSigma_iff_not_hasInfinitePath σ).symm

end BucherMain

end Papers.arxiv_2203_06535
