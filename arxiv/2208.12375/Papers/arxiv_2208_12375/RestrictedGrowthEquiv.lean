module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Papers.arxiv_2208_12375.BasisChangeFormulas
public import Papers.arxiv_2208_12375.RestrictedGrowth

/-!
# Coincidence for Weakly Increasing Sequences and Galvin--Pacurar Negative-Entry Theorem

This module proves the coincidence between `IsRestrictedGrowth` and `IsWeaklyRestrictedGrowth`
for monotone `a`, works out the paper's examples and non-monotone sharpness counterexamples, and
gives a direct subset-product proof of item 2 of the Galvin--Pacurar theorem.

## Main declarations

- `Papers.arxiv_2208_12375.isRestrictedGrowth_iff_isWeaklyRestrictedGrowth`: coincidence for
  `Monotone a`.
- `Papers.arxiv_2208_12375.resGrowthList_goodExample`,
  `Papers.arxiv_2208_12375.isRestrictedGrowth_goodExample`,
  `Papers.arxiv_2208_12375.resGrowthReport_badExample`,
  `Papers.arxiv_2208_12375.not_isRestrictedGrowth_badExample`,
  `Papers.arxiv_2208_12375.isWeaklyRestrictedGrowth_and_not_isRestrictedGrowth_example`,
  `Papers.arxiv_2208_12375.isRestrictedGrowth_and_not_isWeaklyRestrictedGrowth_example`:
  worked examples and non-monotone separation witnesses.
- `Papers.arxiv_2208_12375.basisChangeMatrix_lt_zero_of_first_violation`,
  `Papers.arxiv_2208_12375.exists_neg_entry_of_not_isWeaklyRestrictedGrowth`,
  `Papers.arxiv_2208_12375.not_isTotallyNonneg_basisChangeMatrix_of_not_isWeaklyRestrictedGrowth`,
  `Papers.arxiv_2208_12375.exists_neg_entry_of_not_isRestrictedGrowth`,
  `Papers.arxiv_2208_12375.not_isTotallyNonneg_basisChangeMatrix_of_not_isRestrictedGrowth`:
  Galvin--Pacurar negative-entry theorem (`\label{thm-mainGP}` item 2).
- `Papers.arxiv_2208_12375.nonneg_entries_and_not_isTotallyNonneg_badExample`,
  `Papers.arxiv_2208_12375.restrictedGrowth_joint_nonvacuity`:
  non-monotone `2 × 2` minor witness and joint non-vacuity.

## Source correspondence

Source file: `main.tex`, Section 1:
- `\label{thm-mainGP}` item `\label{mainthmGP-item2}` (`main.tex:125-131`):
  `basisChangeMatrix_lt_zero_of_first_violation`,
  `exists_neg_entry_of_not_isWeaklyRestrictedGrowth`,
  `not_isTotallyNonneg_basisChangeMatrix_of_not_isWeaklyRestrictedGrowth`.
- `\label{ex-good-quick-alg}`, `\label{ex-mainGZ-bad}`
  (`main.tex:152-174, 200-215`): `resGrowthList_goodExample`, `resGrowthReport_badExample`,
  `isRestrictedGrowth_iff_isWeaklyRestrictedGrowth`,
  `nonneg_entries_and_not_isTotallyNonneg_badExample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset

section Coincidence

variable {R : Type*} [LinearOrder R]

/-- Shift invariance of `resGrowthState`: when step `1` on `a, e : Fin (n + 1) → R` produces
`(List.ofFn e', none)`, subsequent steps match `resGrowthState (a ∘ Fin.succ) e'` with halt
indices shifted by `+ 1`. -/
theorem resGrowthState_succ_of_one_eq {n : ℕ} (a e : Fin (n + 1) → R) (e' : Fin n → R)
    (h1 : resGrowthState a e 1 = (List.ofFn e', none)) (k : ℕ) :
    resGrowthState a e (k + 1) =
      ((resGrowthState (a ∘ Fin.succ) e' k).1,
        (resGrowthState (a ∘ Fin.succ) e' k).2.map (· + 1)) := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    cases hs : (resGrowthState (a ∘ Fin.succ) e' k).2 with
    | some r =>
      have hs1 : (resGrowthState a e (k + 1)).2 = some (r + 1) := by simp [ih, hs]
      rw [resGrowthState_succ_of_some hs1, resGrowthState_succ_of_some hs, ih]
    | none =>
      have hs1 : (resGrowthState a e (k + 1)).2 = none := by simp [ih, hs]
      have hl1 : resGrowthList a e (k + 1) = resGrowthList (a ∘ Fin.succ) e' k := by
        simp [resGrowthList_def, ih]
      by_cases hk : k < n
      · have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
        rw [resGrowthState_succ_of_none_of_lt hs1 hk1, resGrowthState_succ_of_none_of_lt hs hk, hl1]
        dsimp only [Function.comp_apply, Fin.succ]
        cases removeFirstGE (a ⟨k + 1, hk1⟩) (resGrowthList (a ∘ Fin.succ) e' k) with
        | none => rfl
        | some p => rcases p with ⟨x, rest⟩; by_cases hx : x = a ⟨k + 1, hk1⟩ <;> simp [hx]
      · have hk_ge : n ≤ k := Nat.le_of_not_lt hk
        rw [resGrowthState_succ_of_ge a e (Nat.succ_le_succ hk_ge),
          resGrowthState_succ_of_ge _ e' hk_ge, ih]

omit [LinearOrder R] in
private lemma list_ofFn_eq_append_cons_iff_succAbove {n : ℕ} (e : Fin (n + 1) → R)
    (pref suff : List R) (x : R) (h : List.ofFn e = pref ++ x :: suff) :
    ∃ j₀ : Fin (n + 1),
      j₀.1 = pref.length ∧ e j₀ = x ∧ (∀ i : Fin (n + 1), i < j₀ → e i ∈ pref) ∧
      pref ++ suff = List.ofFn (e ∘ j₀.succAbove) := by
  have hlen_tot : pref.length + 1 + suff.length = n + 1 := by
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (congrArg List.length h).symm
  let j₀ : Fin (n + 1) := ⟨pref.length, by omega⟩
  have he_get : ∀ i : Fin (n + 1), (pref ++ x :: suff)[i.1]'(by simp; omega) = e i := fun i ↦ by
    have hi := congrArg (fun l : List R ↦ l[i.1]?) h
    rw [List.getElem?_ofFn, dite_eq_left i.2, List.getElem?_eq_getElem (by simp; omega)] at hi
    exact Option.some.inj hi.symm
  have he_j₀ : e j₀ = x := by
    have := he_get j₀
    rw [List.getElem_append_right (le_rfl : pref.length ≤ j₀.1)] at this
    simpa [j₀] using this.symm
  refine ⟨j₀, rfl, he_j₀, fun i hij ↦ ?_, List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_⟩
  · have hi_lt : i.1 < pref.length := hij
    have hget := he_get i
    rw [List.getElem_append_left hi_lt] at hget
    exact hget ▸ List.getElem_mem hi_lt
  · rw [List.getElem_ofFn]
    have hm_lt_n : m < n := by simpa using hm2
    by_cases hm_pref : m < pref.length
    · rw [List.getElem_append_left hm_pref, Function.comp_apply,
        Fin.succAbove_of_castSucc_lt j₀ ⟨m, hm_lt_n⟩ hm_pref]
      have hget := he_get ⟨m, Nat.lt_succ_of_lt hm_lt_n⟩
      rwa [List.getElem_append_left hm_pref] at hget
    · have hm_ge : pref.length ≤ m := Nat.le_of_not_lt hm_pref
      rw [List.getElem_append_right hm_ge, Function.comp_apply,
        Fin.succAbove_of_le_castSucc j₀ ⟨m, hm_lt_n⟩ hm_ge]
      have hget := he_get ⟨m + 1, Nat.succ_lt_succ hm_lt_n⟩
      dsimp only at hget
      rw [List.getElem_append_right (by omega : pref.length ≤ m + 1)] at hget
      have hidx : m + 1 - pref.length = (m - pref.length) + 1 := by omega
      simpa [hidx] using hget

private lemma weaklyRestrictedCapIdx_eq_zero_of_forall_lt {n : ℕ} {a e : Fin (n + 1) → R}
    {m : ℕ} (hm : m ≤ n + 1)
    (hlt : ∀ i : ℕ, ∀ hi : i < m, e ⟨i, lt_of_lt_of_le hi hm⟩ < a 0) :
    ∀ k ≤ m, weaklyRestrictedCapIdx a e k = 0 := by
  intro k hk
  induction k with
  | zero => exact weaklyRestrictedCapIdx_zero a e
  | succ k ih =>
    have hk_lt_n1 : k < n + 1 := lt_of_lt_of_le hk hm
    have ihk := ih (Nat.le_of_lt hk)
    rw [weaklyRestrictedCapIdx_succ_of_lt a e hk_lt_n1]
    have hcap0 : (⟨weaklyRestrictedCapIdx a e k,
        lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e k) hk_lt_n1⟩ : Fin (n + 1)) = 0 :=
      Fin.ext ihk
    rw [hcap0, ite_eq_right (ne_of_lt (hlt k hk)), ihk]

private lemma isWeaklyRestrictedGrowth_succAbove_iff {n : ℕ} {a : Fin (n + 1) → R}
    (ha : Monotone a) {e : Fin (n + 1) → R} {j₀ : Fin (n + 1)}
    (hbefore : ∀ i : Fin (n + 1), i < j₀ → e i < a 0) (hat : e j₀ = a 0) :
    IsWeaklyRestrictedGrowth a e ↔
      IsWeaklyRestrictedGrowth (a ∘ Fin.succ) (e ∘ j₀.succAbove) := by
  set a' : Fin n → R := a ∘ Fin.succ
  set e' : Fin n → R := e ∘ j₀.succAbove
  have hj₀_le_n : j₀.1 ≤ n := Nat.le_of_lt_succ j₀.2
  have hc_before : ∀ k ≤ j₀.1, weaklyRestrictedCapIdx a e k = 0 :=
    weaklyRestrictedCapIdx_eq_zero_of_forall_lt j₀.2.le fun i hi ↦
      hbefore ⟨i, lt_trans hi j₀.2⟩ hi
  have hc_jump : weaklyRestrictedCapIdx a e (j₀.1 + 1) = 1 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a e j₀.2]
    have h0 : (⟨weaklyRestrictedCapIdx a e j₀.1,
        lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e j₀.1) j₀.2⟩ : Fin (n + 1)) = 0 :=
      Fin.ext (hc_before j₀.1 le_rfl)
    rw [h0, show (⟨j₀.1, j₀.2⟩ : Fin (n + 1)) = j₀ from Fin.ext rfl, ite_eq_left hat,
      hc_before j₀.1 le_rfl]
  have he'_lt_before : ∀ m : ℕ, ∀ hm : m < j₀.1, ∀ q : Fin n,
      e' ⟨m, lt_of_lt_of_le hm hj₀_le_n⟩ < a' q := fun m hm q ↦ by
    have hcast : (⟨m, lt_of_lt_of_le hm hj₀_le_n⟩ : Fin n).castSucc < j₀ := hm
    have he'_eq : e' ⟨m, lt_of_lt_of_le hm hj₀_le_n⟩ = e ⟨m, lt_trans hm j₀.2⟩ := by
      simp [e', Fin.succAbove_of_castSucc_lt j₀ _ hcast]
    exact he'_eq ▸ lt_of_lt_of_le (hbefore ⟨m, lt_trans hm j₀.2⟩ hm) (ha (Fin.zero_le q.succ))
  have hc'_before : ∀ k ≤ j₀.1, weaklyRestrictedCapIdx a' e' k = 0 := by
    intro k hk
    induction k with
    | zero => exact weaklyRestrictedCapIdx_zero a' e'
    | succ k ih =>
      have hk_lt_n : k < n := lt_of_lt_of_le hk hj₀_le_n
      rw [weaklyRestrictedCapIdx_succ_of_lt a' e' hk_lt_n,
        ite_eq_right (ne_of_lt (he'_lt_before k hk _)), ih (Nat.le_of_lt hk)]
  have he_shift : ∀ d : ℕ, ∀ hd' : j₀.1 + d < n,
      e ⟨j₀.1 + 1 + d, by omega⟩ = e' ⟨j₀.1 + d, hd'⟩ := fun d hd' ↦ by
    have hcast : j₀ ≤ (⟨j₀.1 + d, hd'⟩ : Fin n).castSucc := by simp [Fin.le_def]
    simp only [e', Function.comp_apply, Fin.succAbove_of_le_castSucc j₀ _ hcast]
    exact congrArg e (Fin.ext (by dsimp only [Fin.val_succ]; omega))
  have hc_after : ∀ d : ℕ, j₀.1 + d ≤ n →
      weaklyRestrictedCapIdx a e (j₀.1 + 1 + d) =
        weaklyRestrictedCapIdx a' e' (j₀.1 + d) + 1 := by
    intro d
    induction d with
    | zero => intro _; simp [hc_jump, hc'_before j₀.1 le_rfl]
    | succ d ih =>
      intro hd
      have hd' : j₀.1 + d < n := by omega
      have hd1 : j₀.1 + 1 + d < n + 1 := by omega
      have hih := ih (Nat.le_of_lt hd')
      rw [show j₀.1 + 1 + (d + 1) = (j₀.1 + 1 + d) + 1 by omega,
        show j₀.1 + (d + 1) = (j₀.1 + d) + 1 by omega,
        weaklyRestrictedCapIdx_succ_of_lt a e hd1,
        weaklyRestrictedCapIdx_succ_of_lt a' e' hd', he_shift d hd',
        congrArg a (Fin.ext hih : (⟨weaklyRestrictedCapIdx a e (j₀.1 + 1 + d), _⟩ : Fin (n + 1)) =
          (⟨weaklyRestrictedCapIdx a' e' (j₀.1 + d), _⟩ : Fin n).succ)]
      change (if e' ⟨j₀.1 + d, hd'⟩ = a' ⟨weaklyRestrictedCapIdx a' e' (j₀.1 + d),
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a' e' _) hd'⟩ then
          weaklyRestrictedCapIdx a e (j₀.1 + 1 + d) + 1
        else weaklyRestrictedCapIdx a e (j₀.1 + 1 + d)) = _
      rw [hih]; split_ifs <;> omega
  constructor
  · intro h m
    by_cases hm : m.1 < j₀.1
    · exact le_of_lt (he'_lt_before m.1 hm _)
    · let d := m.1 - j₀.1
      have hd_eq : j₀.1 + d = m.1 := by omega
      have hm_eq : (⟨j₀.1 + d, by omega⟩ : Fin n) = m := Fin.ext hd_eq
      have hcap := hc_after d (by omega)
      have he_m := h ⟨j₀.1 + 1 + d, by omega⟩
      rw [he_shift d (by omega), hm_eq, congrArg a (Fin.ext (hd_eq ▸ hcap) :
        (⟨weaklyRestrictedCapIdx a e (j₀.1 + 1 + d), _⟩ : Fin (n + 1)) =
          (⟨weaklyRestrictedCapIdx a' e' m.1, _⟩ : Fin n).succ)] at he_m
      exact he_m
  · intro h' i
    rcases lt_trichotomy i.1 j₀.1 with hlt | heq | hgt
    · have hc0 : (⟨weaklyRestrictedCapIdx a e i.1,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (hc_before i.1 (Nat.le_of_lt hlt))
      rw [hc0]; exact le_of_lt (hbefore i hlt)
    · rw [Fin.ext heq]
      have hc0 : (⟨weaklyRestrictedCapIdx a e j₀.1,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e j₀.1) j₀.2⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (hc_before j₀.1 le_rfl)
      rw [hc0, hat]
    · let d := i.1 - (j₀.1 + 1)
      have hi_val : i.1 = j₀.1 + 1 + d := by omega
      have hm_lt : j₀.1 + d < n := by omega
      have hi_eq : i = ⟨j₀.1 + 1 + d, by omega⟩ := Fin.ext hi_val
      have hcap := hc_after d (Nat.le_of_lt hm_lt)
      have ha_eq : a ⟨weaklyRestrictedCapIdx a e i.1,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩ =
          a' ⟨weaklyRestrictedCapIdx a' e' (j₀.1 + d),
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a' e' (j₀.1 + d)) hm_lt⟩ := by
        refine congrArg a (Fin.ext ?_)
        dsimp only [Fin.val_succ]
        rw [hi_val, hcap]
      rw [congrArg e hi_eq, he_shift d hm_lt, ha_eq]
      exact h' ⟨j₀.1 + d, hm_lt⟩

/-- Coincidence theorem: when `a` is weakly increasing (`Monotone a`), `IsRestrictedGrowth a e`
agrees with `IsWeaklyRestrictedGrowth a e`. -/
theorem isRestrictedGrowth_iff_isWeaklyRestrictedGrowth {n : ℕ} {a : Fin n → R}
    (ha : Monotone a) (e : Fin n → R) :
    IsRestrictedGrowth a e ↔ IsWeaklyRestrictedGrowth a e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0_lt : 0 < n + 1 := Nat.succ_pos n
    cases hrem : removeFirstGE (a 0) (List.ofFn e) with
    | none =>
      have hall_lt : ∀ i : Fin (n + 1), e i < a 0 := fun i ↦
        (removeFirstGE_none_iff (a 0) (List.ofFn e)).mp hrem (e i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hw : IsWeaklyRestrictedGrowth a e := fun i ↦ by
        have hc0 := weaklyRestrictedCapIdx_eq_zero_of_forall_lt (le_rfl : n + 1 ≤ n + 1)
          (fun k hk ↦ hall_lt ⟨k, hk⟩) i.1 (Nat.le_of_lt i.2)
        have hcap : (⟨weaklyRestrictedCapIdx a e i.1,
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩ : Fin (n + 1)) = 0 :=
          Fin.ext hc0
        rw [hcap]; exact le_of_lt (hall_lt i)
      have hr : IsRestrictedGrowth a e := by
        rw [isRestrictedGrowth_iff_snd_eq_none]
        have hinv : ∀ k ≤ n + 1,
            (resGrowthState a e k).2 = none ∧ ∀ z ∈ resGrowthList a e k, z < a 0 := by
          intro k hk; induction k with
          | zero =>
            refine ⟨rfl, fun z hz ↦ ?_⟩; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact hall_lt i
          | succ k ihk =>
            obtain ⟨hnone_k, hlt_k⟩ := ihk (Nat.le_of_lt hk)
            have hrem_k : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) = none :=
              (removeFirstGE_none_iff _ _).mpr fun z hz ↦
                lt_of_lt_of_le (hlt_k z hz) (ha (Fin.zero_le ⟨k, hk⟩))
            refine ⟨congrArg Prod.snd (resGrowthState_succ_of_removeFirstGE_none hnone_k hk hrem_k),
              fun z hz ↦ ?_⟩
            rw [resGrowthList_succ_of_removeFirstGE_none hnone_k hk hrem_k] at hz
            exact hlt_k z ((List.dropLast_sublist _).subset hz)
        exact (hinv (n + 1) le_rfl).1
      exact iff_of_true hr hw
    | some p =>
      rcases p with ⟨e_val, rest⟩
      obtain ⟨pref, suff, hofFn, hpref, hle_a0, hrest⟩ :=
        (removeFirstGE_eq_some_iff (a 0) (List.ofFn e) e_val rest).mp hrem
      obtain ⟨j₀, _, hj₀_val, hj₀_before, hrest_ofFn⟩ :=
        list_ofFn_eq_append_cons_iff_succAbove e pref suff e_val hofFn
      by_cases heq : e_val = a 0
      · subst heq
        have h1 : resGrowthState a e 1 = (List.ofFn (e ∘ j₀.succAbove), none) := by
          have hs := resGrowthState_succ_of_removeFirstGE_some_eq (k := 0)
            (rfl : (resGrowthState a e 0).2 = none) h0_lt (by simpa using hrem) rfl
          rwa [hrest, hrest_ofFn] at hs
        have hshift := resGrowthState_succ_of_one_eq a e (e ∘ j₀.succAbove) h1 n
        have hr_iff : IsRestrictedGrowth a e ↔
            IsRestrictedGrowth (a ∘ Fin.succ) (e ∘ j₀.succAbove) := by
          rw [isRestrictedGrowth_iff_snd_eq_none, isRestrictedGrowth_iff_snd_eq_none,
            congrArg Prod.snd hshift, Option.map_eq_none_iff]
        have hw_iff := isWeaklyRestrictedGrowth_succAbove_iff ha
          (fun i hi ↦ hpref (e i) (hj₀_before i hi)) hj₀_val
        exact hr_iff.trans ((ih (ha.comp Fin.strictMono_succ.monotone) _).trans hw_iff.symm)
      · have hlt : a 0 < e_val := lt_of_le_of_ne hle_a0 (Ne.symm heq)
        have hnr : ¬ IsRestrictedGrowth a e := by
          rw [isRestrictedGrowth_iff_snd_eq_none]
          have h1 := resGrowthState_succ_of_removeFirstGE_some_lt (k := 0) rfl h0_lt
            (by simpa using hrem) hlt
          have hn1 := resGrowthState_of_le_of_some (by omega : 1 ≤ n + 1) (congrArg Prod.snd h1)
          rw [congrArg Prod.snd hn1, congrArg Prod.snd h1]; simp
        have hnw : ¬ IsWeaklyRestrictedGrowth a e := fun hw ↦ by
          have hc0 := weaklyRestrictedCapIdx_eq_zero_of_forall_lt j₀.2.le
            (fun i hi ↦ hpref (e ⟨i, lt_trans hi j₀.2⟩) (hj₀_before ⟨i, lt_trans hi j₀.2⟩ hi))
            j₀.1 le_rfl
          have hcap : (⟨weaklyRestrictedCapIdx a e j₀.1,
              lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e j₀.1) j₀.2⟩ : Fin (n + 1)) = 0 :=
            Fin.ext hc0
          have hj₀_le := hw j₀; rw [hcap, hj₀_val] at hj₀_le; exact not_lt_of_ge hj₀_le hlt
        exact iff_of_false hnr hnw

end Coincidence

/-! ### Worked examples and non-monotone sharpness witnesses -/

section ExamplesAndSharpness

/-- Step-by-step trace of the working list on `a = ![3, 8, 7, 5, 2, 7]` and
`e = ![2, 1, 3, 7, 3, 4]` over any strict ordered ring. -/
theorem resGrowthList_goodExample {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    let a : Fin 6 → R := ![3, 8, 7, 5, 2, 7]
    let e : Fin 6 → R := ![2, 1, 3, 7, 3, 4]
    resGrowthList a e 0 = [2, 1, 3, 7, 3, 4] ∧ resGrowthList a e 1 = [2, 1, 7, 3, 4] ∧
      resGrowthList a e 2 = [2, 1, 7, 3] ∧ resGrowthList a e 3 = [2, 1, 3] ∧
      resGrowthList a e 4 = [2, 1] ∧ resGrowthList a e 5 = [1] ∧ resGrowthList a e 6 = [] ∧
      resGrowthReport a e = 7 ∧ IsRestrictedGrowth a e := by
  dsimp only; set a : Fin 6 → R := ![3, 8, 7, 5, 2, 7]; set e : Fin 6 → R := ![2, 1, 3, 7, 3, 4]
  have hs0 : resGrowthState a e 0 = ([2, 1, 3, 7, 3, 4], none) := by simp [e, List.ofFn_succ]
  have hs1 : resGrowthState a e 1 = ([2, 1, 7, 3, 4], none) := by
    rw [resGrowthState_succ, hs0]; norm_num [a]
  have hs2 : resGrowthState a e 2 = ([2, 1, 7, 3], none) := by
    rw [resGrowthState_succ, hs1]; norm_num [a]
  have hs3 : resGrowthState a e 3 = ([2, 1, 3], none) := by
    rw [resGrowthState_succ, hs2]; norm_num [a]
  have hs4 : resGrowthState a e 4 = ([2, 1], none) := by
    rw [resGrowthState_succ, hs3]; norm_num [a]
  have hs5 : resGrowthState a e 5 = ([1], none) := by
    rw [resGrowthState_succ, hs4]; norm_num [a]
  have hs6 : resGrowthState a e 6 = ([], none) := by
    rw [resGrowthState_succ, hs5]; norm_num [a]
  have hrep : resGrowthReport a e = 7 := by simp [resGrowthReport_def, hs6]
  exact ⟨congrArg Prod.fst hs0, congrArg Prod.fst hs1, congrArg Prod.fst hs2,
    congrArg Prod.fst hs3, congrArg Prod.fst hs4, congrArg Prod.fst hs5,
    congrArg Prod.fst hs6, hrep, hrep⟩

/-- `e = ![2, 1, 3, 7, 3, 4]` is restricted growth relative to `a = ![3, 8, 7, 5, 2, 7]`. -/
theorem isRestrictedGrowth_goodExample {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    IsRestrictedGrowth (![3, 8, 7, 5, 2, 7] : Fin 6 → R) ![2, 1, 3, 7, 3, 4] :=
  resGrowthList_goodExample.2.2.2.2.2.2.2.2

/-- Trace on `a = ![11, 8, 3, 1]` and `e = ![10, 9, 2, 1]`: halts at step `2` with report `2`. -/
theorem resGrowthReport_badExample {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    let a : Fin 4 → R := ![11, 8, 3, 1]
    let e : Fin 4 → R := ![10, 9, 2, 1]
    resGrowthList a e 0 = [10, 9, 2, 1] ∧ resGrowthList a e 1 = [10, 9, 2] ∧
      resGrowthState a e 2 = ([10, 9, 2], some 2) ∧ resGrowthReport a e = 2 ∧
      ¬ IsRestrictedGrowth a e := by
  dsimp only; set a : Fin 4 → R := ![11, 8, 3, 1]; set e : Fin 4 → R := ![10, 9, 2, 1]
  have hs0 : resGrowthState a e 0 = ([10, 9, 2, 1], none) := by simp [e, List.ofFn_succ]
  have hs1 : resGrowthState a e 1 = ([10, 9, 2], none) := by
    rw [resGrowthState_succ, hs0]; norm_num [a]
  have hs2 : resGrowthState a e 2 = ([10, 9, 2], some 2) := by
    rw [resGrowthState_succ, hs1]; norm_num [a]
  have hs4 := (resGrowthState_of_le_of_some (by decide : 2 ≤ 4) (congrArg Prod.snd hs2)).trans hs2
  have hrep : resGrowthReport a e = 2 := by simp [resGrowthReport_def, hs4]
  exact ⟨congrArg Prod.fst hs0, congrArg Prod.fst hs1, hs2, hrep,
    by rw [isRestrictedGrowth_def, hrep]; decide⟩

/-- `e = ![10, 9, 2, 1]` is not restricted growth relative to `a = ![11, 8, 3, 1]`. -/
theorem not_isRestrictedGrowth_badExample {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ IsRestrictedGrowth (![11, 8, 3, 1] : Fin 4 → R) ![10, 9, 2, 1] :=
  resGrowthReport_badExample.2.2.2.2

/-- Non-monotone sharpness (1): `IsWeaklyRestrictedGrowth` without `IsRestrictedGrowth`. -/
theorem isWeaklyRestrictedGrowth_and_not_isRestrictedGrowth_example {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    IsWeaklyRestrictedGrowth (![11, 8, 3, 1] : Fin 4 → R) ![10, 9, 2, 1] ∧
      ¬ IsRestrictedGrowth (![11, 8, 3, 1] : Fin 4 → R) ![10, 9, 2, 1] := by
  refine ⟨?_, not_isRestrictedGrowth_badExample⟩
  set a : Fin 4 → R := ![11, 8, 3, 1]; set e : Fin 4 → R := ![10, 9, 2, 1]
  have hc0 : weaklyRestrictedCapIdx a e 0 = 0 := rfl
  have hc1 : weaklyRestrictedCapIdx a e 1 = 0 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a e (by decide)]; norm_num [a, e, hc0]
  have hc2 : weaklyRestrictedCapIdx a e 2 = 0 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a e (by decide)]; simp only [hc1]; norm_num [a, e]
  have hc3 : weaklyRestrictedCapIdx a e 3 = 0 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a e (by decide)]; simp only [hc2]; norm_num [a, e]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; norm_num [a, e, hc0]
  · simp only [Fin.mk_one, Fin.isValue, hc1]; norm_num [a, e]
  · simp only [Fin.reduceFinMk, Fin.isValue, hc2]; norm_num [a, e]
  · simp only [Fin.reduceFinMk, Fin.isValue, hc3]; norm_num [a, e]

/-- Non-monotone sharpness (2): `IsRestrictedGrowth` without `IsWeaklyRestrictedGrowth`. -/
theorem isRestrictedGrowth_and_not_isWeaklyRestrictedGrowth_example {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    IsRestrictedGrowth (![5, 2, 6] : Fin 3 → R) ![2, 5, 6] ∧
      ¬ IsWeaklyRestrictedGrowth (![5, 2, 6] : Fin 3 → R) ![2, 5, 6] := by
  set a : Fin 3 → R := ![5, 2, 6]; set e : Fin 3 → R := ![2, 5, 6]
  refine ⟨?_, fun hw ↦ ?_⟩
  · have hs0 : resGrowthState a e 0 = ([2, 5, 6], none) := by simp [e, List.ofFn_succ]
    have hs1 : resGrowthState a e 1 = ([2, 6], none) := by
      rw [resGrowthState_succ, hs0]; norm_num [a]
    have hs2 : resGrowthState a e 2 = ([6], none) := by
      rw [resGrowthState_succ, hs1]; norm_num [a]
    have hs3 : resGrowthState a e 3 = ([], none) := by
      rw [resGrowthState_succ, hs2]; norm_num [a]
    rw [isRestrictedGrowth_iff_snd_eq_none, hs3]
  · have hc0 : weaklyRestrictedCapIdx a e 0 = 0 := rfl
    have hc1 : weaklyRestrictedCapIdx a e 1 = 0 := by
      rw [weaklyRestrictedCapIdx_succ_of_lt a e (by decide)]; norm_num [a, e, hc0]
    have hc2 : weaklyRestrictedCapIdx a e 2 = 1 := by
      rw [weaklyRestrictedCapIdx_succ_of_lt a e (by decide)]; simp only [hc1]; norm_num [a, e]
    have h2 := hw 2; simp only [Fin.isValue, Fin.val_two, hc2] at h2; norm_num [a, e] at h2

end ExamplesAndSharpness

/-! ### Galvin--Pacurar negative-entry witness for monotone `a` -/

section NegativeEntryWitness

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma card_filter_lt_notMem_orderEmbOfFin {N r : ℕ} {S : Finset (Fin N)}
    (hS : S.card = r) (i : Fin r) :
    (Finset.univ.filter fun u : Fin N ↦ u.1 < (S.orderEmbOfFin hS i).1 ∧ u ∉ S).card =
      (S.orderEmbOfFin hS i).1 - i.1 := by
  set x := S.orderEmbOfFin hS i
  have hpart : Finset.Iio x = (Finset.Iio x ∩ S) ∪
      (Finset.univ.filter fun u : Fin N ↦ u.1 < x.1 ∧ u ∉ S) := by
    ext u
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.lt_def]
    tauto
  have hdisj : Disjoint (Finset.Iio x ∩ S)
      (Finset.univ.filter fun u : Fin N ↦ u.1 < x.1 ∧ u ∉ S) := by
    rw [Finset.disjoint_iff_ne]
    rintro u hu v hv rfl
    exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_inter.mp hu).2
  have hcard_in : (Finset.Iio x ∩ S).card = i.1 := by
    have heq : Finset.Iio x ∩ S = (Finset.Iio i).map (S.orderEmbOfFin hS).toEmbedding := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_Iio, Finset.mem_map]
      constructor
      · rintro ⟨hux, huS⟩
        have hu_range : u ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact huS
        obtain ⟨j, rfl⟩ := hu_range
        exact ⟨j, (S.orderEmbOfFin hS).lt_iff_lt.mp hux, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨(S.orderEmbOfFin hS).strictMono hji, Finset.orderEmbOfFin_mem S hS j⟩
    rw [heq, Finset.card_map, Fin.card_Iio]
  have htot := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, Fin.card_Iio, hcard_in] at htot
  omega

private lemma card_filter_lt_notMem_succ {N : ℕ} (S : Finset (Fin N)) {x : ℕ} (hx : x < N) :
    (Finset.univ.filter fun u : Fin N ↦ u.1 < x + 1 ∧ u ∉ S).card =
      if (⟨x, hx⟩ : Fin N) ∈ S then
        (Finset.univ.filter fun u : Fin N ↦ u.1 < x ∧ u ∉ S).card
      else (Finset.univ.filter fun u : Fin N ↦ u.1 < x ∧ u ∉ S).card + 1 := by
  by_cases hmem : (⟨x, hx⟩ : Fin N) ∈ S
  · rw [ite_eq_left hmem]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hu1, huS⟩ ↦ ⟨?_, huS⟩, fun ⟨hu1, huS⟩ ↦ ⟨Nat.lt_succ_of_lt hu1, huS⟩⟩
    by_contra hge
    exact huS ((Fin.ext (by dsimp only; omega) : u = ⟨x, hx⟩) ▸ hmem)
  · rw [ite_eq_right hmem]
    have hins : (Finset.univ.filter fun u : Fin N ↦ u.1 < x + 1 ∧ u ∉ S) =
        insert ⟨x, hx⟩ (Finset.univ.filter fun u : Fin N ↦ u.1 < x ∧ u ∉ S) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hu1, huS⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (Nat.lt_succ_iff_lt_or_eq.mp hu1).elim (fun hlt ↦ Or.inr ⟨hlt, huS⟩)
          (fun heq ↦ Or.inl (Fin.ext heq))
      · exact h.elim (fun hu ↦ hu ▸ ⟨Nat.lt_succ_self x, hmem⟩)
          (fun ⟨hlt, huS⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, huS⟩)
    rw [hins, Finset.card_insert_of_notMem (by simp)]

/-- Explicit negative-entry theorem at the first cap-violation index: if `a : Fin n → R` is
monotone, `m₀ : Fin n` violates its cap (`a_{f(m₀)} < e_{m₀}`), and all earlier indices `j < m₀`
respect their caps, then `basisChangeMatrix R a e m₀.succ ⟨f(m₀), …⟩ < 0`. -/
theorem basisChangeMatrix_lt_zero_of_first_violation {a : Fin n → R} (ha : Monotone a)
    {e : Fin n → R} {m₀ : Fin n}
    (hviol : a ⟨weaklyRestrictedCapIdx a e m₀.1,
      lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e m₀.1) m₀.2⟩ < e m₀)
    (hmin : ∀ j : Fin n, j < m₀ →
      e j ≤ a ⟨weaklyRestrictedCapIdx a e j.1,
        lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e j.1) j.2⟩) :
    basisChangeMatrix R a e m₀.succ
      ⟨weaklyRestrictedCapIdx a e m₀.1,
        lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e m₀.1) (Nat.lt_succ_of_lt m₀.2)⟩ < 0 := by
  set k₀ := weaklyRestrictedCapIdx a e m₀.1
  have hk₀_le : k₀ ≤ m₀.1 := weaklyRestrictedCapIdx_le a e m₀.1
  have hk₀_lt_n : k₀ < n := lt_of_le_of_lt hk₀_le m₀.2
  let k : Fin (n + 1) := ⟨k₀, Nat.lt_succ_of_lt hk₀_lt_n⟩
  have hkm : k ≤ m₀.succ := Fin.le_def.mpr (by dsimp only [Fin.val_succ, k]; omega)
  rw [basisChangeMatrix_eq_sum_powersetCard a e hkm]
  set N := m₀.succ.1
  have hN : N = m₀.1 + 1 := rfl
  set r := m₀.succ.1 - k.1
  have hr_eq : r = m₀.1 + 1 - k₀ := rfl
  have hr_pos : 0 < r := by omega
  let ilast : Fin r := ⟨r - 1, by omega⟩
  let tCount (S : Finset (Fin N)) (x : ℕ) : ℕ :=
    (Finset.univ.filter fun u : Fin N ↦ u.1 < x ∧ u ∉ S).card
  have ht_step : ∀ (S : Finset (Fin N)) {x : ℕ} (hx : x < N),
      tCount S (x + 1) = if (⟨x, hx⟩ : Fin N) ∈ S then tCount S x else tCount S x + 1 :=
    fun S {_} hx ↦ card_filter_lt_notMem_succ S hx
  have ht_compl : ∀ S : Finset (Fin N), tCount S N = N - S.card := fun S ↦ by
    have heq : (Finset.univ.filter fun u : Fin N ↦ u.1 < N ∧ u ∉ S) = Sᶜ := by ext u; simp
    change (Finset.univ.filter fun u : Fin N ↦ u.1 < N ∧ u ∉ S).card = N - S.card
    rw [heq, Finset.card_compl, Fintype.card_fin]
  let factor (S : {S : Finset (Fin N) // S.card = r}) (i : Fin r) : R :=
    a ⟨((S.1.orderEmbOfFin S.2) i).1 - i.1,
        lt_of_le_of_lt (orderEmbOfFin_sub_le S.2 i) (by have := i.2; have := m₀.succ.2; omega)⟩ -
      e ⟨((S.1.orderEmbOfFin S.2) i).1,
        lt_of_lt_of_le ((S.1.orderEmbOfFin S.2) i).2 (Nat.le_of_lt_succ m₀.succ.2)⟩
  have hlast_factor : ∀ (S : {S : Finset (Fin N) // S.card = r}),
      Fin.last m₀.1 ∈ S.1 → S.1.orderEmbOfFin S.2 ilast = Fin.last m₀.1 ∧ factor S ilast < 0 := by
    intro S hmem
    have hmax : S.1.max' ⟨Fin.last m₀.1, hmem⟩ = Fin.last m₀.1 :=
      le_antisymm (Finset.max'_le _ _ _ fun u _ ↦ Fin.le_last u) (Finset.le_max' _ _ hmem)
    have hord : S.1.orderEmbOfFin S.2 ilast = Fin.last m₀.1 :=
      hmax ▸ Finset.orderEmbOfFin_last S.2 hr_pos
    refine ⟨hord, ?_⟩
    have hval : ((S.1.orderEmbOfFin S.2) ilast).1 = m₀.1 := by rw [hord]; rfl
    have hsub : ((S.1.orderEmbOfFin S.2) ilast).1 - ilast.1 = k₀ := by
      simp only [hval, ilast]; omega
    dsimp only [factor]
    rw [congrArg a (Fin.ext hsub : _ = ⟨k₀, hk₀_lt_n⟩), congrArg e (Fin.ext hval : _ = m₀)]
    exact sub_lt_zero.mpr hviol
  have hterm_nonpos : ∀ S : {S : Finset (Fin N) // S.card = r}, (∏ i : Fin r, factor S i) ≤ 0 := by
    intro S
    by_cases hall : ∀ x ≤ m₀.1, weaklyRestrictedCapIdx a e x ≤ tCount S.1 x
    · have hlast_mem : Fin.last m₀.1 ∈ S.1 := by
        by_contra hnot
        have hs := ht_step S.1 (Nat.lt_succ_self m₀.1)
        rw [show (⟨m₀.1, Nat.lt_succ_self m₀.1⟩ : Fin N) = Fin.last m₀.1 from Fin.ext rfl,
          ite_eq_right hnot, ← hN, ht_compl S.1, S.2] at hs
        have := hall m₀.1 le_rfl
        omega
      obtain ⟨hord_last, hlast_neg⟩ := hlast_factor S hlast_mem
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast)]
      refine mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlast_neg) (Finset.prod_nonneg fun i hi ↦ ?_)
      have hi_lt : i < ilast := lt_of_le_of_ne (Fin.le_def.mpr (by simp [ilast]; omega))
        (Finset.mem_erase.mp hi).1
      have hu_lt : (S.1.orderEmbOfFin S.2 i).1 < m₀.1 := by
        have := (S.1.orderEmbOfFin S.2).strictMono hi_lt; rwa [hord_last] at this
      have hc_le : weaklyRestrictedCapIdx a e (S.1.orderEmbOfFin S.2 i).1 ≤
          (S.1.orderEmbOfFin S.2 i).1 - i.1 := by
        rw [← card_filter_lt_notMem_orderEmbOfFin S.2 i]; exact hall _ (Nat.le_of_lt hu_lt)
      exact sub_nonneg.mpr ((hmin ⟨(S.1.orderEmbOfFin S.2 i).1, lt_trans hu_lt m₀.2⟩ hu_lt).trans
        (ha hc_le))
    · push Not at hall
      set x₀ := Nat.find hall
      have hx₀_spec : x₀ ≤ m₀.1 ∧ tCount S.1 x₀ < weaklyRestrictedCapIdx a e x₀ :=
        Nat.find_spec hall
      have hx₀_pos : 0 < x₀ := by
        by_contra h0
        have hs := hx₀_spec.2
        rw [Nat.eq_zero_of_not_pos h0, weaklyRestrictedCapIdx_zero] at hs
        exact Nat.not_lt_zero _ hs
      let y := x₀ - 1
      have hx₀_eq : x₀ = y + 1 := by omega
      have hy_lt_m₀ : y < m₀.1 := by omega
      have hy_lt_N : y < N := by omega
      have hy_lt_n : y < n := lt_trans hy_lt_m₀ m₀.2
      have hy_ge : weaklyRestrictedCapIdx a e y ≤ tCount S.1 y := by
        by_contra hlt
        exact absurd (Nat.find_min' hall ⟨by omega, lt_of_not_ge hlt⟩) (by omega)
      have hts := ht_step S.1 hy_lt_N
      have hcs := weaklyRestrictedCapIdx_succ_of_lt a e hy_lt_n
      have hx₀_lt : tCount S.1 (y + 1) < weaklyRestrictedCapIdx a e (y + 1) :=
        hx₀_eq ▸ hx₀_spec.2
      have hy_mem_S : (⟨y, hy_lt_N⟩ : Fin N) ∈ S.1 := by
        by_contra hnot
        rw [ite_eq_right hnot] at hts
        have := weaklyRestrictedCapIdx_succ_le_succ a e y; omega
      rw [ite_eq_left hy_mem_S] at hts
      have hey_eq : e ⟨y, hy_lt_n⟩ = a ⟨weaklyRestrictedCapIdx a e y,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e y) hy_lt_n⟩ := by
        by_contra hne; rw [ite_eq_right hne] at hcs; omega
      rw [ite_eq_left hey_eq] at hcs
      have hty_eq_cy : tCount S.1 y = weaklyRestrictedCapIdx a e y := by omega
      have hy_range : (⟨y, hy_lt_N⟩ : Fin N) ∈ Set.range (S.1.orderEmbOfFin S.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hy_mem_S
      obtain ⟨i₀, hi₀⟩ := hy_range
      have hval_i₀ : ((S.1.orderEmbOfFin S.2) i₀).1 = y := by simpa using congrArg Fin.val hi₀
      have hsub_i₀ : ((S.1.orderEmbOfFin S.2) i₀).1 - i₀.1 = weaklyRestrictedCapIdx a e y := by
        rw [← card_filter_lt_notMem_orderEmbOfFin S.2 i₀, hval_i₀]; exact hty_eq_cy
      have hzero : factor S i₀ = 0 := by
        dsimp only [factor]
        rw [congrArg a (Fin.ext hsub_i₀ : _ = ⟨weaklyRestrictedCapIdx a e y,
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e y) hy_lt_n⟩),
          congrArg e (Fin.ext hval_i₀ : _ = ⟨y, hy_lt_n⟩), hey_eq, sub_self]
      exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i₀) hzero)
  let S₀_set : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N ↦
      if hu : u.1 < m₀.1 then
        e ⟨u.1, lt_trans hu m₀.2⟩ ≠
          a ⟨weaklyRestrictedCapIdx a e u.1,
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e u.1) (lt_trans hu m₀.2)⟩
      else True
  have ht_S₀ : ∀ x ≤ m₀.1, tCount S₀_set x = weaklyRestrictedCapIdx a e x := by
    intro x hx
    induction x with
    | zero => simp [tCount]
    | succ x ih =>
      have hx_lt_m₀ : x < m₀.1 := hx
      have hx_lt_N : x < N := Nat.lt_succ_of_lt hx_lt_m₀
      have hx_lt_n : x < n := lt_trans hx_lt_m₀ m₀.2
      rw [ht_step S₀_set hx_lt_N, ih (Nat.le_of_lt hx_lt_m₀),
        weaklyRestrictedCapIdx_succ_of_lt a e hx_lt_n]
      by_cases heq : e ⟨x, hx_lt_n⟩ =
          a ⟨weaklyRestrictedCapIdx a e x,
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e x) hx_lt_n⟩
      · have hnot : (⟨x, hx_lt_N⟩ : Fin N) ∉ S₀_set := by simp [S₀_set, hx_lt_m₀, heq]
        rw [ite_eq_right hnot, ite_eq_left heq]
      · have hmem : (⟨x, hx_lt_N⟩ : Fin N) ∈ S₀_set := by simp [S₀_set, hx_lt_m₀, heq]
        rw [ite_eq_left hmem, ite_eq_right heq]
  have hlast_S₀ : Fin.last m₀.1 ∈ S₀_set := by simp [S₀_set]
  have hS₀_card : S₀_set.card = r := by
    have hs := ht_step S₀_set (Nat.lt_succ_self m₀.1)
    rw [show (⟨m₀.1, Nat.lt_succ_self m₀.1⟩ : Fin N) = Fin.last m₀.1 from Fin.ext rfl,
      ite_eq_left hlast_S₀, ht_S₀ m₀.1 le_rfl, ← hN, ht_compl S₀_set] at hs
    have hle : S₀_set.card ≤ N := (Finset.card_le_univ S₀_set).trans_eq (Fintype.card_fin N)
    omega
  let S₀ : {S : Finset (Fin N) // S.card = r} := ⟨S₀_set, hS₀_card⟩
  have hterm_S₀_neg : (∏ i : Fin r, factor S₀ i) < 0 := by
    obtain ⟨hord_last, hlast_neg⟩ := hlast_factor S₀ hlast_S₀
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast)]
    refine mul_neg_of_neg_of_pos hlast_neg (Finset.prod_pos fun i hi ↦ ?_)
    have hi_lt : i < ilast := lt_of_le_of_ne (Fin.le_def.mpr (by simp [ilast]; omega))
      (Finset.mem_erase.mp hi).1
    let u := S₀.1.orderEmbOfFin S₀.2 i
    have hu_lt : u.1 < m₀.1 := by
      have := (S₀.1.orderEmbOfFin S₀.2).strictMono hi_lt; rwa [hord_last] at this
    have hu_mem : u ∈ S₀_set := Finset.orderEmbOfFin_mem S₀.1 S₀.2 i
    have hu_ne : e ⟨u.1, lt_trans hu_lt m₀.2⟩ ≠
        a ⟨weaklyRestrictedCapIdx a e u.1,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e u.1) (lt_trans hu_lt m₀.2)⟩ := by
      simp only [S₀_set, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hu_lt] at hu_mem
      exact hu_mem
    have hu_strict := lt_of_le_of_ne (hmin ⟨u.1, lt_trans hu_lt m₀.2⟩ hu_lt) hu_ne
    have hsub_eq : ((S₀.1.orderEmbOfFin S₀.2) i).1 - i.1 = weaklyRestrictedCapIdx a e u.1 := by
      rw [← card_filter_lt_notMem_orderEmbOfFin S₀.2 i]
      exact ht_S₀ u.1 (Nat.le_of_lt hu_lt)
    dsimp only [factor]
    rw [congrArg a (Fin.ext hsub_eq : _ = ⟨weaklyRestrictedCapIdx a e u.1,
      lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e u.1) (lt_trans hu_lt m₀.2)⟩)]
    exact sub_pos.mpr hu_strict
  change (∑ S : {S : Finset (Fin N) // S.card = r}, ∏ i : Fin r, factor S i) < 0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S₀)]
  exact add_lt_of_lt_of_nonpos hterm_S₀_neg (Finset.sum_nonpos fun S _ ↦ hterm_nonpos S)

/-- When `a : Fin n → R` is monotone and `¬ IsWeaklyRestrictedGrowth a e`, there exists `m₀ : Fin n`
such that the `(m₀.succ, f(m₀))` entry of `basisChangeMatrix R a e` is strictly negative. -/
theorem exists_basisChangeMatrix_lt_zero_of_not_isWeaklyRestrictedGrowth {a : Fin n → R}
    (ha : Monotone a) {e : Fin n → R} (hnot : ¬ IsWeaklyRestrictedGrowth a e) :
    ∃ m₀ : Fin n,
      basisChangeMatrix R a e m₀.succ
        ⟨weaklyRestrictedCapIdx a e m₀.1,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e m₀.1) (Nat.lt_succ_of_lt m₀.2)⟩ < 0 := by
  classical
  rw [isWeaklyRestrictedGrowth_def] at hnot; push Not at hnot
  let bad : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    a ⟨weaklyRestrictedCapIdx a e i.1, lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩ < e i
  obtain ⟨i₀, hi₀⟩ := hnot
  have hbad : bad.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let m₀ := bad.min' hbad
  have hviol := (Finset.mem_filter.mp (bad.min'_mem hbad)).2
  refine ⟨m₀, basisChangeMatrix_lt_zero_of_first_violation ha hviol fun j hj ↦ ?_⟩
  by_contra hgt
  exact not_le_of_gt hj
    (bad.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩))

/-- When `a` is monotone and `¬ IsWeaklyRestrictedGrowth a e`, `basisChangeMatrix R a e` has a
strictly negative entry. -/
theorem exists_neg_entry_of_not_isWeaklyRestrictedGrowth {a : Fin n → R} (ha : Monotone a)
    {e : Fin n → R} (hnot : ¬ IsWeaklyRestrictedGrowth a e) :
    ∃ m k : Fin (n + 1), basisChangeMatrix R a e m k < 0 :=
  let ⟨m₀, hm₀⟩ := exists_basisChangeMatrix_lt_zero_of_not_isWeaklyRestrictedGrowth ha hnot
  ⟨m₀.succ, _, hm₀⟩

/-- When `a` is monotone and `¬ IsWeaklyRestrictedGrowth a e`, `basisChangeMatrix R a e` is not
totally nonnegative. -/
theorem not_isTotallyNonneg_basisChangeMatrix_of_not_isWeaklyRestrictedGrowth {a : Fin n → R}
    (ha : Monotone a) {e : Fin n → R} (hnot : ¬ IsWeaklyRestrictedGrowth a e) :
    ¬ (basisChangeMatrix R a e).IsTotallyNonneg := fun htnn ↦
  let ⟨m, k, hneg⟩ := exists_neg_entry_of_not_isWeaklyRestrictedGrowth ha hnot
  not_le_of_gt hneg (htnn.nonneg m k)

/-- Algorithmic form of the Galvin--Pacurar negative-entry theorem: when `a` is monotone and
`¬ IsRestrictedGrowth a e`, `basisChangeMatrix R a e` has a strictly negative entry. -/
theorem exists_neg_entry_of_not_isRestrictedGrowth {a : Fin n → R} (ha : Monotone a)
    {e : Fin n → R} (hnot : ¬ IsRestrictedGrowth a e) :
    ∃ m k : Fin (n + 1), basisChangeMatrix R a e m k < 0 :=
  exists_neg_entry_of_not_isWeaklyRestrictedGrowth ha
    ((isRestrictedGrowth_iff_isWeaklyRestrictedGrowth ha e).not.mp hnot)

/-- When `a` is monotone and `¬ IsRestrictedGrowth a e`, `basisChangeMatrix R a e` is not totally
nonnegative. -/
theorem not_isTotallyNonneg_basisChangeMatrix_of_not_isRestrictedGrowth {a : Fin n → R}
    (ha : Monotone a) {e : Fin n → R} (hnot : ¬ IsRestrictedGrowth a e) :
    ¬ (basisChangeMatrix R a e).IsTotallyNonneg :=
  not_isTotallyNonneg_basisChangeMatrix_of_not_isWeaklyRestrictedGrowth ha
    ((isRestrictedGrowth_iff_isWeaklyRestrictedGrowth ha e).not.mp hnot)

/-- Sharpness of monotonicity in the negative-entry theorem: for `a = ![11, 8, 3, 1]` and
`e = ![10, 9, 2, 1]`, every entry of `basisChangeMatrix R a e` is nonnegative, yet its minor on
rows `![1, 2]` and columns `![0, 1]` equals `-2 < 0`, refuting `IsTotallyNonneg`. -/
theorem nonneg_entries_and_not_isTotallyNonneg_badExample :
    let a : Fin 4 → R := ![11, 8, 3, 1]; let e : Fin 4 → R := ![10, 9, 2, 1]
    (∀ m k : Fin 5, 0 ≤ basisChangeMatrix R a e m k) ∧
      ((basisChangeMatrix R a e).submatrix ![1, 2] ![0, 1]).det = -2 ∧
      ¬ (basisChangeMatrix R a e).IsTotallyNonneg := by
  dsimp only; set a : Fin 4 → R := ![11, 8, 3, 1]; set e : Fin 4 → R := ![10, 9, 2, 1]
  have h10 : basisChangeMatrix R a e 1 0 = 1 := by
    have := basisChangeMatrix_succ_zero a e 0
    change basisChangeMatrix R a e 1 0 = (a 0 - e 0) * basisChangeMatrix R a e 0 0 at this
    rw [this, basisChangeMatrix_zero_zero]; norm_num [a, e]
  have h20 : basisChangeMatrix R a e 2 0 = 2 := by
    have := basisChangeMatrix_succ_zero a e 1
    change basisChangeMatrix R a e 2 0 = (a 0 - e 1) * basisChangeMatrix R a e 1 0 at this
    rw [this, h10]; norm_num [a, e]
  have h30 : basisChangeMatrix R a e 3 0 = 18 := by
    have := basisChangeMatrix_succ_zero a e 2
    change basisChangeMatrix R a e 3 0 = (a 0 - e 2) * basisChangeMatrix R a e 2 0 at this
    rw [this, h20]; norm_num [a, e]
  have h21 : basisChangeMatrix R a e 2 1 = 0 := by
    have := basisChangeMatrix_succ_succ_of_lt a e 1 0 (by decide)
    change basisChangeMatrix R a e 2 1 =
      basisChangeMatrix R a e 1 0 + (a 1 - e 1) * basisChangeMatrix R a e 1 1 at this
    rw [this, h10, basisChangeMatrix_diag]; norm_num [a, e]
  have h31 : basisChangeMatrix R a e 3 1 = 2 := by
    have := basisChangeMatrix_succ_succ_of_lt a e 2 0 (by decide)
    change basisChangeMatrix R a e 3 1 =
      basisChangeMatrix R a e 2 0 + (a 1 - e 2) * basisChangeMatrix R a e 2 1 at this
    rw [this, h20, h21]; norm_num [a, e]
  have h32 : basisChangeMatrix R a e 3 2 = 1 := by
    have := basisChangeMatrix_succ_succ_of_lt a e 2 1 (by decide)
    change basisChangeMatrix R a e 3 2 =
      basisChangeMatrix R a e 2 1 + (a 2 - e 2) * basisChangeMatrix R a e 2 2 at this
    rw [this, h21, basisChangeMatrix_diag]; norm_num [a, e]
  have hdet : ((basisChangeMatrix R a e).submatrix ![1, 2] ![0, 1]).det = -2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      h10, basisChangeMatrix_diag, h20, h21]; norm_num
  refine ⟨?_, hdet, fun htnn ↦ ?_⟩
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      basisChangeMatrix_zero_zero, basisChangeMatrix_succ_zero, basisChangeMatrix_succ_succ]
    norm_num [a, e, basisChangeMatrix_eq_zero_of_lt, h10, h20, h30, h21, h31, h32]
  · have hr : StrictMono (![1, 2] : Fin 2 → Fin 5) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hc : StrictMono (![0, 1] : Fin 2 → Fin 5) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hnonneg := htnn hr hc; rw [hdet] at hnonneg; norm_num at hnonneg

/-- Joint intended-domain non-vacuity witness on `a = ![1, 3, 3, 6]` with nontrivial cap jumps,
exhibiting both positive and negative restricted growth witnesses and refuting `IsTotallyNonneg`. -/
theorem restrictedGrowth_joint_nonvacuity :
    let a : Fin 4 → R := ![1, 3, 3, 6]
    let ePos : Fin 4 → R := ![0, 1, 2, 3]
    let eNeg : Fin 4 → R := ![0, 1, 3, 4]
    Monotone a ∧ IsRestrictedGrowth a ePos ∧ IsWeaklyRestrictedGrowth a ePos ∧
      ¬ IsRestrictedGrowth a eNeg ∧ ¬ IsWeaklyRestrictedGrowth a eNeg ∧
      basisChangeMatrix R a eNeg 4 2 < 0 ∧ ¬ (basisChangeMatrix R a eNeg).IsTotallyNonneg := by
  dsimp only
  set a : Fin 4 → R := ![1, 3, 3, 6]; set ePos : Fin 4 → R := ![0, 1, 2, 3]
  set eNeg : Fin 4 → R := ![0, 1, 3, 4]
  have ha : Monotone a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.le_def, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.reduceFinMk] at hij <;> try omega
    all_goals norm_num [a]
  have hs0 : resGrowthState a ePos 0 = ([0, 1, 2, 3], none) := by simp [ePos, List.ofFn_succ]
  have hs1 : resGrowthState a ePos 1 = ([0, 2, 3], none) := by
    rw [resGrowthState_succ, hs0]; norm_num [a]
  have hs2 : resGrowthState a ePos 2 = ([0, 2], none) := by
    rw [resGrowthState_succ, hs1]; norm_num [a]
  have hs3 : resGrowthState a ePos 3 = ([0], none) := by
    rw [resGrowthState_succ, hs2]; norm_num [a]
  have hs4 : resGrowthState a ePos 4 = ([], none) := by
    rw [resGrowthState_succ, hs3]; norm_num [a]
  have hrPos := (isRestrictedGrowth_iff_snd_eq_none a ePos).mpr (congrArg Prod.snd hs4)
  have hwPos := (isRestrictedGrowth_iff_isWeaklyRestrictedGrowth ha ePos).mp hrPos
  have hc0 : weaklyRestrictedCapIdx a eNeg 0 = 0 := rfl
  have hc1 : weaklyRestrictedCapIdx a eNeg 1 = 0 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a eNeg (by decide)]; norm_num [a, eNeg, hc0]
  have hc2 : weaklyRestrictedCapIdx a eNeg 2 = 1 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a eNeg (by decide)]; simp only [hc1]; norm_num [a, eNeg]
  have hc3 : weaklyRestrictedCapIdx a eNeg 3 = 2 := by
    rw [weaklyRestrictedCapIdx_succ_of_lt a eNeg (by decide)]; simp only [hc2]; norm_num [a, eNeg]
  have hviol : a ⟨weaklyRestrictedCapIdx a eNeg 3,
      lt_of_le_of_lt (weaklyRestrictedCapIdx_le a eNeg 3) (by decide)⟩ < eNeg 3 := by
    simp only [hc3]; norm_num [a, eNeg]
  have hmin : ∀ j : Fin 4, j < 3 → eNeg j ≤ a ⟨weaklyRestrictedCapIdx a eNeg j.1,
      lt_of_le_of_lt (weaklyRestrictedCapIdx_le a eNeg j.1) j.2⟩ := fun j hj ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; norm_num [a, eNeg, hc0]
    · simp only [Fin.mk_one, Fin.isValue, hc1]; norm_num [a, eNeg]
    · simp only [Fin.reduceFinMk, Fin.isValue, hc2]; norm_num [a, eNeg]
    · exact absurd hj (by decide)
  have hneg42 : basisChangeMatrix R a eNeg 4 2 < 0 := by
    simpa [hc3] using basisChangeMatrix_lt_zero_of_first_violation ha (m₀ := 3) hviol hmin
  have hnwNeg : ¬ IsWeaklyRestrictedGrowth a eNeg := fun hw ↦ not_lt_of_ge (hw 3) hviol
  exact ⟨ha, hrPos, hwPos, (isRestrictedGrowth_iff_isWeaklyRestrictedGrowth ha eNeg).not.mpr hnwNeg,
    hnwNeg, hneg42, not_isTotallyNonneg_basisChangeMatrix_of_not_isWeaklyRestrictedGrowth ha hnwNeg⟩

end NegativeEntryWitness

end Papers.arxiv_2208_12375
