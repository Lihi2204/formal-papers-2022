module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T-Singularity Minimal Resolutions, Length Encodings, and Palindromic Splits

Formalizes Section 6 (`\label{tsingsection}`, lines 1577–1736) of Markus Perling, *Unfocused notes
on the Markoff equation and T-Singularities* (`arXiv:2210.12982v1`), under standard Lean axioms:
- Minimal-resolution plumbings (lines 1586–1596): `IsTSingHJ`, `tSingResolutionPlumbing`,
  `isNegativeDefinite_tSingResolutionPlumbing`.
- Length encodings and symmetry:
  `leToHJ`, `isTSingHJ_leToHJ`, `IsLengthEncoding`, `isLengthEncoding_nil`,
  `isLengthEncoding_singleton`, `isLengthEncoding_append_singleton`, `isLengthEncoding_symm_sub`.
- Continued fractions and palindromic splits: `leToCF`,
  `div_eq_continuant_leToCF_of_isLengthEncoding`,
  `isLengthEncoding_of_div_eq_continuant_leToCF`, `contfracevenodd`, `paliEven`, `paliOdd`,
  `palisplit`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2210_12982
open GenContFract (continuant continuantMatrix)
open TauCeti (minusContinuant hjMatrix hjFraction)

/-! ### 1. T-Singularity Hirzebruch–Jung Chains and Minimal-Resolution Plumbings -/
/-- Inductive characterization of Kollár–Shepherd-Barron T-singularity Hirzebruch–Jung chains. -/
inductive IsTSingHJ : List ℤ → Prop
  | base : IsTSingHJ [4]
  | stepLeft {a : ℤ} {rest : List ℤ} : IsTSingHJ (a :: rest) → IsTSingHJ ((a + 1) :: rest ++ [2])
  | stepRight {rest : List ℤ} {a : ℤ} : IsTSingHJ (rest ++ [a]) → IsTSingHJ (2 :: rest ++ [a + 1])
/-- Reversal preserves Kollár–Shepherd-Barron T-singularity Hirzebruch–Jung chains. -/
theorem isTSingHJ_reverse {l : List ℤ} (h : IsTSingHJ l) : IsTSingHJ l.reverse := by
  induction h with
  | base => exact .base
  | @stepLeft _ _ _ ih =>
    rw [List.reverse_cons] at ih; simpa [List.reverse_cons] using .stepRight ih
  | @stepRight _ _ _ ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at ih
    simpa [List.reverse_cons, List.reverse_append] using IsTSingHJ.stepLeft ih
/-- Reversal invariance of Kollár–Shepherd-Barron T-singularity Hirzebruch–Jung chains. -/
@[simp] theorem isTSingHJ_reverse_iff (l : List ℤ) : IsTSingHJ l.reverse ↔ IsTSingHJ l :=
  ⟨fun h ↦ List.reverse_reverse l ▸ isTSingHJ_reverse h, isTSingHJ_reverse⟩
/-- Every entry of a T-singularity Hirzebruch–Jung chain is at least `2`. -/
theorem two_le_of_isTSingHJ {l : List ℤ} (h : IsTSingHJ l) : ∀ a ∈ l, 2 ≤ a := by
  induction h with
  | base => simp
  | @stepLeft a _ _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · linarith [ih a List.mem_cons_self]
    · exact (List.mem_append.mp hx).elim (fun h ↦ ih x (List.mem_cons_of_mem a h))
        (fun h ↦ by rw [List.mem_singleton.mp h])
  | @stepRight _ a _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.mem_append.mp hx).elim (fun h ↦ ih x (List.mem_append_left _ h)) (fun h ↦ by
        rw [List.mem_singleton.mp h]; linarith [ih a (List.mem_append_right _ List.mem_cons_self)])
/-- Every T-singularity Hirzebruch–Jung chain is nonempty. -/
theorem isTSingHJ_ne_nil {l : List ℤ} (h : IsTSingHJ l) : l ≠ [] := by cases h <;> simp
/-- Minimal-resolution linear plumbing graph on `Fin l.length` with vertex framings `-l[i]`. -/
def tSingResolutionPlumbing (l : List ℤ) : TauCeti.PlumbingGraph (Fin l.length) :=
  TauCeti.linearPlumbing (fun i ↦ -l[i])
/-- Framing weight at vertex `i` of `tSingResolutionPlumbing l` is `-l[i]`. -/
@[simp, grind =] theorem tSingResolutionPlumbing_weight (l : List ℤ) (i : Fin l.length) :
    (tSingResolutionPlumbing l).weight i = -l[i] := by simp [tSingResolutionPlumbing]
/-- Minimal-resolution plumbing graph of any T-singularity chain is negative definite. -/
theorem isNegativeDefinite_tSingResolutionPlumbing {l : List ℤ} (hl : IsTSingHJ l) :
    (tSingResolutionPlumbing l).IsNegativeDefinite := by
  let P := TauCeti.linearPlumbing (fun i : Fin l.length ↦ -l[i])
  refine P.isNegativeDefinite_of_isAcyclic_of_degree_le_neg_weight
    (TauCeti.linearPlumbing_isAcyclic _) (fun i ↦ ?_) (fun i ↦ ?_)
  · have := TauCeti.linearPlumbing_degree_le_two (fun j : Fin l.length ↦ -l[j]) i
    have := two_le_of_isTSingHJ hl l[i] (List.getElem_mem _)
    simp only [P, TauCeti.linearPlumbing_weight]; omega
  · have := two_le_of_isTSingHJ hl l[i] (List.getElem_mem _)
    simp only [P, TauCeti.linearPlumbing_weight]; omega
/-! ### 2. Length Encodings and Reversal Symmetry -/

private lemma getLast!_append_singleton {α : Type*} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a]).getLast! = a := by
  induction l with | nil => rfl | cons _ xs _ => cases xs <;> simp [List.getLast!]
private lemma eq_dropLast_append_getLast! {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.dropLast ++ [l.getLast!] = l := by
  induction l with | nil => exact absurd rfl hl | cons x xs ih =>
    cases xs with | nil => rfl | cons _ _ =>
      simpa [List.dropLast_cons_of_ne_nil, List.getLast!] using congrArg (x :: ·) (ih (by simp))
private lemma reverse_eq_getLast!_cons {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.reverse = l.getLast! :: l.dropLast.reverse := by
  conv_lhs => rw [← eq_dropLast_append_getLast! hl]
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
/-- Single length-encoding step on a Hirzebruch–Jung chain `l` for step count `c`. -/
def leToHJStep (l : List ℤ) (c : ℕ) : List ℤ :=
  if l.head! ≠ 2 then List.replicate c 2 ++ (l.dropLast ++ [l.getLast! + (c : ℤ)])
  else (l.head! + (c : ℤ)) :: l.tail ++ List.replicate c 2
/-- Iterative fold helper for `leToHJ`. -/
def leToHJAux : List ℤ → List ℕ → List ℤ
  | l, [] => l | l, c :: cs => leToHJAux (leToHJStep l c) cs
/-- Length encoding to Hirzebruch–Jung continued fraction list. -/
def leToHJ : List ℕ → List ℤ
  | [] => [4] | c :: cs => leToHJAux ((c + 4 : ℤ) :: List.replicate c 2) cs
/-- Empty length encoding maps to `[4]`. -/
@[simp] theorem leToHJ_nil : leToHJ [] = [4] := rfl
/-- Singleton length encoding `[c₁]` maps to `(c₁ + 4) :: replicate c₁ 2`. -/
@[simp] theorem leToHJ_singleton (c₁ : ℕ) :
    leToHJ [c₁] = (c₁ + 4 : ℤ) :: List.replicate c₁ 2 := rfl
/-- Recursive append formula for `leToHJ` on nonempty lists `c`. -/
theorem leToHJ_append_singleton {c : List ℕ} (hc : c ≠ []) (d : ℕ) :
    leToHJ (c ++ [d]) = leToHJStep (leToHJ c) d := by
  have haux : ∀ (l : List ℤ) (cs : List ℕ),
      leToHJAux l (cs ++ [d]) = leToHJStep (leToHJAux l cs) d := fun l cs ↦ by
    induction cs generalizing l with
    | nil => rfl | cons a cs ih => simpa [leToHJAux] using ih (leToHJStep l a)
  cases c with | nil => exact absurd rfl hc | cons _ cs => exact haux _ cs
private lemma leToHJStep_isTSingHJ {l : List ℤ} (hl : IsTSingHJ l) (c : ℕ) :
    IsTSingHJ (leToHJStep l c) := by
  have hne := isTSingHJ_ne_nil hl; rw [leToHJStep]; split_ifs
  · induction c with
    | zero =>
      rw [List.replicate_zero, List.nil_append, Int.ofNat_zero, add_zero,
        eq_dropLast_append_getLast! hne]; exact hl
    | succ c ih =>
      rw [show List.replicate c 2 ++ (l.dropLast ++ [l.getLast! + (c : ℤ)]) =
          (List.replicate c 2 ++ l.dropLast) ++ [l.getLast! + (c : ℤ)] by simp] at ih
      simpa [List.replicate_succ, List.append_assoc, add_assoc] using IsTSingHJ.stepRight ih
  · induction c with
    | zero => cases l with | nil => exact absurd rfl hne | cons _ _ => simpa using hl
    | succ c ih =>
      rw [show (l.head! + (c + 1 : ℕ)) :: l.tail ++ List.replicate (c + 1) 2 =
          ((l.head! + (c : ℤ)) + 1) :: (l.tail ++ List.replicate c 2) ++ [2] by
        simp [List.replicate_succ', List.append_assoc, add_assoc]]
      exact IsTSingHJ.stepLeft ih
/-- Every list produced by `leToHJ` is a Kollár–Shepherd-Barron T-singularity chain. -/
theorem isTSingHJ_leToHJ (c : List ℕ) : IsTSingHJ (leToHJ c) := by
  cases c with | nil => exact .base | cons c₁ cs =>
    have h0 : IsTSingHJ ((c₁ + 4 : ℤ) :: List.replicate c₁ 2) := by
      induction c₁ with | zero => exact .base | succ _ ih =>
        simpa [List.replicate_succ', add_assoc, add_comm, add_left_comm] using IsTSingHJ.stepLeft ih
    suffices ∀ (l : List ℤ) (xs : List ℕ), IsTSingHJ l → IsTSingHJ (leToHJAux l xs) from
      this _ cs h0
    intro l xs hl; induction xs generalizing l with
    | nil => exact hl | cons x xs ih => exact ih _ (leToHJStep_isTSingHJ hl x)
/-- Every entry of `leToHJ c` is at least `2`. -/
theorem two_le_of_mem_leToHJ (c : List ℕ) : ∀ a ∈ leToHJ c, 2 ≤ a :=
  two_le_of_isTSingHJ (isTSingHJ_leToHJ c)
/-- Every `leToHJ c` is nonempty. -/
theorem leToHJ_ne_nil (c : List ℕ) : leToHJ c ≠ [] := isTSingHJ_ne_nil (isTSingHJ_leToHJ c)
/-- For any nonempty positive list `c`, `leToHJ c` has length at least `2`. -/
theorem two_le_length_leToHJ {c : List ℕ} (hne : c ≠ []) (hc : ∀ x ∈ c, 0 < x) :
    2 ≤ (leToHJ c).length := by
  induction c using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton l d ih =>
    have hd := hc d (List.mem_append_right _ List.mem_cons_self)
    cases l with | nil => simp; omega | cons a cs =>
      have := ih (List.cons_ne_nil a cs) (fun x hx ↦ hc x (List.mem_append_left _ hx))
      rw [leToHJ_append_singleton (List.cons_ne_nil a cs), leToHJStep]; split_ifs <;> simp <;> omega
private lemma leToHJ_ends {c : List ℕ} (hne : c ≠ []) (hc : ∀ x ∈ c, 0 < x) :
    ((leToHJ c).head! ≠ 2 ∧ (leToHJ c).getLast! = 2) ∨
      ((leToHJ c).head! = 2 ∧ (leToHJ c).getLast! ≠ 2) := by
  induction c using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton c d ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (hc d (List.mem_append_right _ List.mem_cons_self)).ne'
    cases c with
    | nil =>
      left; refine ⟨by simp; omega, ?_⟩; simp only [List.nil_append, leToHJ_singleton]
      rw [List.replicate_succ', ← List.cons_append]; exact getLast!_append_singleton _ (2 : ℤ)
    | cons c₀ cs =>
      have hne' := List.cons_ne_nil c₀ cs; rw [leToHJ_append_singleton hne', leToHJStep]
      rcases ih hne' (fun x hx ↦ hc x (List.mem_append_left _ hx)) with ⟨hh, hl⟩ | ⟨hh, _⟩
      · right; rw [ite_eq_left hh]; exact ⟨by simp [List.replicate_succ],
          by rw [← List.append_assoc, getLast!_append_singleton, hl]; omega⟩
      · left; rw [ite_eq_right (not_not.mpr hh)]; refine ⟨by rw [hh]; simp; omega, ?_⟩
        simp only [List.replicate_succ', ← List.append_assoc]
        exact getLast!_append_singleton _ 2
/-- A positive list `c` is a length encoding of `(n, k)` if `leToHJ c` or its reversal evaluates
under `hjFraction` to `n² / (nk - 1)`. -/
def IsLengthEncoding (c : List ℕ) (n k : ℕ) : Prop :=
  (∀ x ∈ c, 0 < x) ∧ (hjFraction (leToHJ c) = (n : ℚ) ^ 2 / (n * k - 1) ∨
    hjFraction (leToHJ c).reverse = (n : ℚ) ^ 2 / (n * k - 1))
/-- Defining equation for `IsLengthEncoding`. -/
theorem isLengthEncoding_def (c : List ℕ) (n k : ℕ) : IsLengthEncoding c n k = ((∀ x ∈ c, 0 < x) ∧
    (hjFraction (leToHJ c) = (n : ℚ) ^ 2 / (n * k - 1) ∨
      hjFraction (leToHJ c).reverse = (n : ℚ) ^ 2 / (n * k - 1))) := rfl
/-- Unfolding characterization of `IsLengthEncoding`. -/
theorem isLengthEncoding_iff {c : List ℕ} {n k : ℕ} : IsLengthEncoding c n k ↔ (∀ x ∈ c, 0 < x) ∧
    (hjFraction (leToHJ c) = (n : ℚ) ^ 2 / (n * k - 1) ∨
      hjFraction (leToHJ c).reverse = (n : ℚ) ^ 2 / (n * k - 1)) := Iff.rfl
/-- Every entry of a length encoding `c` is strictly positive. -/
theorem pos_of_isLengthEncoding {c : List ℕ} {n k : ℕ} (h : IsLengthEncoding c n k) :
    ∀ x ∈ c, 0 < x := h.1
/-- The empty list `[]` is the length encoding of `(2, 1)`. -/
@[simp] theorem isLengthEncoding_nil : IsLengthEncoding [] 2 1 := ⟨by simp, Or.inl (by norm_num)⟩
/-- Any positive integer `c` as a singleton `[c]` is the length encoding of `(c + 2, 1)`. -/
theorem isLengthEncoding_singleton {c : ℕ} (hc : 0 < c) : IsLengthEncoding [c] (c + 2) 1 := by
  refine ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hc, Or.inl ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [leToHJ_singleton, TauCeti.hjFraction_def, List.tail_cons, List.replicate_succ,
    TauCeti.minusContinuant_cons_cons, ← List.replicate_succ, TauCeti.minusContinuant_replicate_two,
    TauCeti.minusContinuant_replicate_two]; push_cast; ring
private lemma eq_of_sq_dvd_mul_sub_one {A B X Y : ℤ} (hX0 : 0 < X) (hXA : X < A ^ 2)
    (hY0 : 0 < Y) (hYA : Y < A ^ 2) (hdiv : A ^ 2 ∣ (X - Y) * (A * B - 1)) : X = Y := by
  have hcop : IsCoprime (A ^ 2) (A * B - 1) := ⟨1 - B * (A - B), A * (A - B) - 1, by ring⟩
  obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_right hdiv; have hA2 : 0 < A ^ 2 := by linarith
  have hq0 : q = 0 := by
    have : -(A ^ 2) < A ^ 2 * q ∧ A ^ 2 * q < A ^ 2 := by rw [← hq]; omega
    nlinarith
  rw [hq0, mul_zero] at hq; omega
private lemma hjMatrix_entries_of_sq {l : List ℤ} (hne : l ≠ []) (hl : ∀ x ∈ l, 2 ≤ x)
    {A B : ℕ} (hA : 2 ≤ A) (hB : 0 < B) (hBA : B < A) (hK : minusContinuant l = (A : ℤ) ^ 2)
    (hKtail : minusContinuant l.tail = (A : ℤ) * B - 1) :
    minusContinuant l.dropLast = (A : ℤ) * (A - B : ℤ) - 1 ∧
      hjMatrix l 0 1 = -((A : ℤ) * (A - B : ℤ) - 1) ∧
      hjMatrix l 1 1 = 1 - (B : ℤ) * (A - B : ℤ) := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne; simp only [List.tail_cons] at hKtail
  have happ := eq_dropLast_append_getLast! (List.cons_ne_nil a rest)
  have h01 : hjMatrix (a :: rest) 0 1 = -minusContinuant (a :: rest).dropLast := by
    conv_lhs => rw [← happ]; exact TauCeti.hjMatrix_append_singleton_zero_one _ _
  have hdet := TauCeti.det_hjMatrix (a :: rest)
  rw [Matrix.det_fin_two, TauCeti.hjMatrix_zero_zero, TauCeti.hjMatrix_cons_one_zero, h01,
    hK, hKtail] at hdet
  have hmem : (a :: rest).getLast! ∈ (a :: rest).dropLast ++ [(a :: rest).getLast!] :=
    List.mem_append_right _ List.mem_cons_self
  have hlt_d : minusContinuant (a :: rest).dropLast < (A : ℤ) ^ 2 := by
    have h := TauCeti.minusContinuant_lt_cons (hl _ (by rwa [happ] at hmem))
      (fun x hx ↦ hl x (List.dropLast_subset _ (List.mem_reverse.mp hx)))
    rwa [← reverse_eq_getLast!_cons (List.cons_ne_nil a rest), TauCeti.minusContinuant_reverse,
      TauCeti.minusContinuant_reverse, hK] at h
  have h1 : (2 : ℤ) ≤ A ∧ (1 : ℤ) ≤ A - B ∧ (1 : ℤ) ≤ B := by omega
  have hdrop := eq_of_sq_dvd_mul_sub_one (B := B) (Y := (A : ℤ) * (A - B : ℤ) - 1)
    (TauCeti.minusContinuant_pos fun x hx ↦ hl x (List.dropLast_subset _ hx)) hlt_d
    (by nlinarith) (by nlinarith) ⟨1 - B * (A - B : ℤ) - hjMatrix (a :: rest) 1 1, by linarith⟩
  rw [hdrop] at hdet h01
  exact ⟨hdrop, h01, mul_left_cancel₀ (by positivity : (A : ℤ) ^ 2 ≠ 0) (by linarith)⟩
private lemma hjMatrix_replicate_two_one_zero : ∀ r : ℕ, hjMatrix (List.replicate r 2) 1 0 = r
  | 0 => by simp | r + 1 => by simp [List.replicate_succ]
private lemma hjMatrix_head_add_step (a r : ℤ) (rest : List ℤ) (j : Fin 2) :
    hjMatrix ((a + r) :: rest) 0 j = hjMatrix (a :: rest) 0 j + r * hjMatrix (a :: rest) 1 j ∧
      hjMatrix ((a + r) :: rest) 1 j = hjMatrix (a :: rest) 1 j := by
  simp only [TauCeti.hjMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
    TauCeti.hjStepMatrix_zero_zero, TauCeti.hjStepMatrix_zero_one,
    TauCeti.hjStepMatrix_one_zero, TauCeti.hjStepMatrix_one_one]; exact ⟨by ring, trivial⟩
private lemma coprime_sq_mul_sub_one {n k : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    Nat.Coprime (n ^ 2) (n * k - 1) := by
  refine Nat.Coprime.pow_left 2 (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_))
  have hg := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n (n * k - 1)) k)
    (Nat.gcd_dvd_right n (n * k - 1))
  rwa [show n * k - (n * k - 1) = 1 from by have := Nat.mul_pos (by omega : 0 < n) hk; omega] at hg
private lemma hjFraction_eq_pair {l : List ℤ} (hne : l ≠ []) (hl : ∀ x ∈ l, 2 ≤ x) {n k : ℕ}
    (hk : 0 < k) (hkn : k < n) (hfrac : hjFraction l = (n : ℚ) ^ 2 / (n * k - 1)) :
    minusContinuant l = (n : ℤ) ^ 2 ∧ minusContinuant l.tail = (n : ℤ) * k - 1 := by
  have hn2 : 2 ≤ n := by omega
  have h2 : 2 ≤ n * k := by nlinarith
  have hden_pos : 0 < n * k - 1 := by omega
  have hden_lt : n * k - 1 < n ^ 2 := by have := Nat.mul_le_mul_left n hkn.le; rw [sq]; omega
  have hcop := coprime_sq_mul_sub_one hk hn2
  have hq : ((n ^ 2 : ℕ) : ℚ) / ((n * k - 1 : ℕ) : ℚ) = (n : ℚ) ^ 2 / (n * k - 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [TauCeti.hjFraction_injOn ⟨hne, hl⟩ ⟨TauCeti.hjExpand_ne_nil hden_pos hden_lt hcop,
      fun x hx ↦ TauCeti.two_le_of_mem_hjExpand hden_pos hden_lt hcop hx⟩
    (hfrac.trans (hq.symm.trans (TauCeti.hjFraction_hjExpand hden_pos hden_lt hcop).symm))]
  refine ⟨by exact_mod_cast TauCeti.minusContinuant_hjExpand hden_pos hden_lt hcop, ?_⟩
  rw [TauCeti.minusContinuant_tail_hjExpand hden_pos hden_lt hcop, Nat.cast_sub (by omega)]
  push_cast; rfl
/-- Reversing an admissible Hirzebruch–Jung chain evaluating to `n² / (nk - 1)` (`0 < k < n`)
evaluates to `n² / (n(n - k) - 1)`. -/
theorem hjFraction_reverse_of_eq_sq_div {l : List ℤ} (hne : l ≠ []) (hl : ∀ x ∈ l, 2 ≤ x)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) (hfrac : hjFraction l = (n : ℚ) ^ 2 / (n * k - 1)) :
    hjFraction l.reverse = (n : ℚ) ^ 2 / (n * (n - k : ℕ) - 1) := by
  obtain ⟨hK, hKt⟩ := hjFraction_eq_pair hne hl hk hkn hfrac
  have hd := (hjMatrix_entries_of_sq hne hl (by omega) hk hkn hK hKt).1
  rw [show (n : ℤ) - k = ((n - k : ℕ) : ℤ) from (Nat.cast_sub hkn.le).symm] at hd
  rw [TauCeti.hjFraction_def, TauCeti.minusContinuant_reverse,
    show l.reverse.tail = l.dropLast.reverse by rw [reverse_eq_getLast!_cons hne]; rfl,
    TauCeti.minusContinuant_reverse, hK, hd]; push_cast; rfl
/-- Length encodings are invariant under replacing `(n, k)` by `(n, n - k)` for `0 < k < n`. -/
theorem isLengthEncoding_symm_sub {c : List ℕ} {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    IsLengthEncoding c n k ↔ IsLengthEncoding c n (n - k) := by
  have imp : ∀ {b : ℕ}, 0 < b → b < n → IsLengthEncoding c n b →
      IsLengthEncoding c n (n - b) := fun {b} hb hbn hle ↦ ⟨hle.1, by
    have hne := leToHJ_ne_nil c; have hl2 := two_le_of_mem_leToHJ c
    rcases hle.2 with hdir | hrev
    · exact Or.inr (hjFraction_reverse_of_eq_sq_div hne hl2 hb hbn hdir)
    · have hrr := hjFraction_reverse_of_eq_sq_div (by simp [hne])
        (fun x hx ↦ hl2 x (List.mem_reverse.mp hx)) hb hbn hrev
      rw [List.reverse_reverse] at hrr; exact Or.inl hrr⟩
  exact ⟨imp hk hkn, fun h ↦ Nat.sub_sub_self hkn.le ▸ imp (by omega) (by omega) h⟩
private lemma two_lt_rat_sq_div {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) :
    (2 : ℚ) < (n : ℚ) ^ 2 / (n * k - 1) := by
  have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have h3 : (3 : ℚ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  rw [lt_div_iff₀ (by nlinarith : (0 : ℚ) < (n : ℚ) * k - 1)]
  have : (2 : ℚ) * k + 1 ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n; nlinarith
private lemma head_ne_two_of_hjFraction_gt_two {l : List ℤ} (hne : l ≠ [])
    (hl : ∀ x ∈ l, 2 ≤ x) (hgt : 2 < hjFraction l) : l.head! ≠ 2 := by
  intro hhead; cases l with | nil => exact absurd rfl hne | cons a rest =>
    simp only [List.head!_cons] at hhead; subst hhead
    cases rest with | nil => simp at hgt | cons b r =>
      have hbr : ∀ x ∈ b :: r, 2 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem 2 hx)
      rw [TauCeti.hjFraction_cons_cons 2 b r hbr] at hgt
      linarith [inv_pos.mpr (lt_trans zero_lt_one (TauCeti.one_lt_hjFraction hbr))]
/-- Extending a nonempty length encoding `c` of `(n, k)` (`0 < k < n - k`) by `c_last > 0`
yields a length encoding of `(n + c_last * (n - k), n - k)`. -/
theorem isLengthEncoding_append_singleton {c : List ℕ} {c_last n k : ℕ}
    (hne : c ≠ []) (hc : ∀ x ∈ c, 0 < x) (hclast : 0 < c_last)
    (hle : IsLengthEncoding c n k) (hk : 0 < k) (hkn : k < n - k) :
    IsLengthEncoding (c ++ [c_last]) (n + c_last * (n - k)) (n - k) := by
  refine ⟨fun x hx ↦ (List.mem_append.mp hx).elim (hc x)
    (fun h ↦ by rw [List.mem_singleton.mp h]; exact hclast), ?_⟩
  have hne_l := leToHJ_ne_nil c; have hl2 := two_le_of_mem_leToHJ c
  have h2lt := two_lt_rat_sq_div hk hkn
  have hrev_head : (leToHJ c).reverse.head! = (leToHJ c).getLast! := by
    rw [reverse_eq_getLast!_cons hne_l]; rfl
  set B := n - k; set N := n + c_last * B
  have hstep : ∀ m : List ℤ, m ≠ [] → (∀ x ∈ m, 2 ≤ x) →
      hjFraction m.reverse = (n : ℚ) ^ 2 / (n * k - 1) →
      hjFraction ((m.head! + (c_last : ℤ)) :: m.tail ++ List.replicate c_last 2) =
        (N : ℚ) ^ 2 / (N * B - 1) := fun m hm_ne hm2 hm_frac ↦ by
    have hm_dir := hjFraction_reverse_of_eq_sq_div (by simp [hm_ne])
      (fun x hx ↦ hm2 x (List.mem_reverse.mp hx)) hk (by omega) hm_frac
    rw [List.reverse_reverse] at hm_dir
    obtain ⟨hKm, hKt⟩ := hjFraction_eq_pair hm_ne hm2 (by omega) (by omega) hm_dir
    obtain ⟨_, h01, h11⟩ := hjMatrix_entries_of_sq hm_ne hm2 (by omega) (by omega) (by omega)
      hKm hKt
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hm_ne
    simp only [List.head!_cons, List.tail_cons] at hKt ⊢
    have hs0 := hjMatrix_head_add_step a c_last rest 0
    have hs1 := hjMatrix_head_add_step a c_last rest 1
    have hK' : minusContinuant ((a + c_last) :: rest ++ List.replicate c_last 2) = (N : ℤ) ^ 2 := by
      rw [← TauCeti.hjMatrix_zero_zero, TauCeti.hjMatrix_append]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hs0.1, hs1.1, TauCeti.hjMatrix_zero_zero,
        TauCeti.hjMatrix_cons_one_zero, hKm, hKt, h01, h11, TauCeti.minusContinuant_replicate_two,
        hjMatrix_replicate_two_one_zero]; push_cast [N]; ring
    have hKt' : minusContinuant (rest ++ List.replicate c_last 2) = (N : ℤ) * B - 1 := by
      rw [← TauCeti.hjMatrix_cons_one_zero (a + c_last), ← List.cons_append,
        TauCeti.hjMatrix_append]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hs0.2, hs1.2, TauCeti.hjMatrix_zero_zero,
        TauCeti.hjMatrix_cons_one_zero, hKt, h11, TauCeti.minusContinuant_replicate_two,
        hjMatrix_replicate_two_one_zero]; push_cast [N]; ring
    rw [TauCeti.hjFraction_def, hK', List.cons_append, List.tail_cons, hKt']; push_cast; rfl
  rcases hle.2 with hdir | hrev
  · have hhead_ne := head_ne_two_of_hjFraction_gt_two hne_l hl2 (hdir ▸ h2lt)
    right; rw [show (leToHJ (c ++ [c_last])).reverse =
        ((leToHJ c).reverse.head! + (c_last : ℤ)) :: (leToHJ c).reverse.tail ++
          List.replicate c_last 2 by
      rw [leToHJ_append_singleton hne, leToHJStep, ite_eq_left hhead_ne, hrev_head,
        show (leToHJ c).reverse.tail = (leToHJ c).dropLast.reverse from by
          rw [reverse_eq_getLast!_cons hne_l]; rfl]; simp [List.reverse_append]]
    exact hstep (leToHJ c).reverse (by simp [hne_l])
      (fun x hx ↦ hl2 x (List.mem_reverse.mp hx)) (by simpa using hdir)
  · have hrev_head_ne := head_ne_two_of_hjFraction_gt_two (by simp [hne_l])
      (fun x hx ↦ hl2 x (List.mem_reverse.mp hx)) (hrev ▸ h2lt)
    have hhead_eq : (leToHJ c).head! = 2 := (leToHJ_ends hne hc).elim
      (fun ⟨_, hl⟩ ↦ absurd hl (by rwa [← hrev_head])) And.left
    left; rw [leToHJ_append_singleton hne, leToHJStep, ite_eq_right (not_not.mpr hhead_eq)]
    exact hstep (leToHJ c) hne_l hl2 hrev

/-! ### 3. Ordinary Continued Fractions of Length Encodings -/

/-- Ordinary continued fraction `[c_m + 1, c_{m-1}, ..., c_2, c_1 + 1]` (or `[c_1 + 2]` when
`m = 1`) associated to `c = [c_1, ..., c_m]`. -/
def leToCF : List ℕ → List ℕ
  | [] => [] | [c₁] => [c₁ + 2]
  | c₁ :: rest => (rest.getLast! + 1) :: rest.dropLast.reverse ++ [c₁ + 1]
/-- Empty list maps to empty continued fraction. -/
@[simp] theorem leToCF_nil : leToCF [] = [] := rfl
/-- Singleton `[c₁]` maps to `[c₁ + 2]`. -/
@[simp] theorem leToCF_singleton (c₁ : ℕ) : leToCF [c₁] = [c₁ + 2] := rfl
/-- Pair `[c₁, c₂]` maps to `[c₂ + 1, c₁ + 1]`. -/
@[simp] theorem leToCF_pair (c₁ c₂ : ℕ) : leToCF [c₁, c₂] = [c₂ + 1, c₁ + 1] := rfl
/-- Explicit formula for `leToCF (c₁ :: r)` when `r` is nonempty. -/
theorem leToCF_cons_ne_nil (c₁ : ℕ) {r : List ℕ} (hr : r ≠ []) :
    leToCF (c₁ :: r) = (r.getLast! + 1) :: r.dropLast.reverse ++ [c₁ + 1] := by
  cases r with | nil => exact absurd rfl hr | cons _ _ => rfl
private lemma cast_continuant_nat {R : Type*} [CommSemiring R] (l : List ℕ) :
    ((continuant l : ℕ) : R) = continuant (l.map (Nat.cast : ℕ → R)) := by
  simpa [Function.comp_def] using GenContFract.map_continuant (Nat.castRingHom R) l
private lemma list_coe_nat_rat (l : List ℕ) :
    (do let a ← l; pure (a : ℚ)) = l.map (Nat.cast : ℕ → ℚ) := by
  induction l with
  | nil => rfl | cons a r ih => change (a : ℚ) :: (do let x ← r; pure (x : ℚ)) = _; rw [ih]; rfl
private lemma continuant_coe_rat (l : List ℕ) : (continuant l : ℚ) = ((continuant l : ℕ) : ℚ) := by
  change continuant (do let a ← l; pure (a : ℚ)) = _; rw [list_coe_nat_rat, cast_continuant_nat]
private lemma nat_pair_eq_of_div {A B P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hB : 0 < B)
    (hcop1 : Nat.Coprime A B) (hcop2 : Nat.Coprime P Q) (hdiv : (A : ℚ) / B = (P : ℚ) / Q) :
    A = P ∧ B = Q := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr hQ.ne')] at hdiv
  have hmul : A * Q = P * B := by exact_mod_cast hdiv
  have hA : A = P := Nat.dvd_antisymm
    (hcop1.dvd_of_dvd_mul_right ⟨Q, hmul.symm⟩) (hcop2.dvd_of_dvd_mul_right ⟨B, hmul⟩)
  rw [hA] at hmul; exact ⟨hA, (mul_left_cancel₀ hP.ne' hmul).symm⟩
private lemma continuant_leToCF_rec {c : List ℕ} (hc : c ≠ []) (d : ℕ) :
    continuant (leToCF (c ++ [d])) = continuant (leToCF c) +
        d * (continuant (leToCF c) - continuant (leToCF c).tail) ∧
      continuant (leToCF (c ++ [d])).tail =
        continuant (leToCF c) - continuant (leToCF c).tail := by
  obtain ⟨c₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hc
  rcases rest.eq_nil_or_concat with rfl | ⟨r', x, hr_eq⟩
  · simp only [List.cons_append, List.nil_append, leToCF_pair, leToCF_singleton, List.tail_cons,
      GenContFract.continuant_pair, GenContFract.continuant_singleton,
      GenContFract.continuant_nil, show c₁ + 2 - 1 = c₁ + 1 by omega]; exact ⟨by ring, trivial⟩
  · rw [List.concat_eq_append] at hr_eq; subst hr_eq
    obtain ⟨b, ws, hw⟩ := List.exists_cons_of_ne_nil (by simp : r'.reverse ++ [c₁ + 1] ≠ [])
    have h2 : leToCF (c₁ :: (r' ++ [x])) = (x + 1) :: b :: ws := by
      rw [leToCF_cons_ne_nil c₁ (by simp), getLast!_append_singleton, List.dropLast_concat,
        List.cons_append, hw]
    have h1 : leToCF ((c₁ :: (r' ++ [x])) ++ [d]) = (d + 1) :: x :: b :: ws := by
      change leToCF (c₁ :: (r' ++ [x] ++ [d])) = _
      rw [leToCF_cons_ne_nil c₁ (by simp), getLast!_append_singleton, List.dropLast_concat]
      simp [List.cons_append, hw]
    have hsub : (x + 1) * continuant (b :: ws) + continuant ws - continuant (b :: ws) =
        x * continuant (b :: ws) + continuant ws := by
      rw [add_one_mul, add_right_comm, Nat.add_sub_cancel]
    rw [h1, h2]; simp only [List.tail_cons, GenContFract.continuant_cons_cons, hsub]
    exact ⟨by ring, trivial⟩
private lemma coprime_continuant_nat : ∀ l : List ℕ, Nat.Coprime (continuant l) (continuant l.tail)
  | [] => by simp
  | a :: r => by
    obtain ⟨u, v, huv⟩ := GenContFract.isCoprime_continuant_cons (a : ℤ) (r.map (Nat.cast : ℕ → ℤ))
    rw [← List.map_cons, ← cast_continuant_nat, ← cast_continuant_nat] at huv
    have h1 : (Nat.gcd (continuant (a :: r)) (continuant r) : ℤ) ∣ ↑(continuant (a :: r)) := by
      exact_mod_cast Nat.gcd_dvd_left _ _
    have h2 : (Nat.gcd (continuant (a :: r)) (continuant r) : ℤ) ∣ ↑(continuant r) := by
      exact_mod_cast Nat.gcd_dvd_right _ _
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp (by
      exact_mod_cast (huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))))
/-- Positivity, dominance, coprimality, and length-encoding property for `leToCF c` (`c ≠ []`). -/
theorem leToCF_bounds_and_le {c : List ℕ} (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x) :
    0 < continuant (leToCF c).tail ∧
      continuant (leToCF c).tail < continuant (leToCF c) - continuant (leToCF c).tail ∧
      Nat.Coprime (continuant (leToCF c)) (continuant (leToCF c).tail) ∧
      IsLengthEncoding c (continuant (leToCF c)) (continuant (leToCF c).tail) := by
  induction c using List.reverseRecOn with | nil => exact absurd rfl hc | append_singleton c d ih =>
    have hd : 0 < d := hpos d (List.mem_append_right _ List.mem_cons_self)
    cases c with
    | nil =>
      simp only [List.nil_append, leToCF_singleton, List.tail_cons,
        GenContFract.continuant_singleton, GenContFract.continuant_nil]
      exact ⟨zero_lt_one, by omega, Nat.coprime_one_right _, isLengthEncoding_singleton hd⟩
    | cons a cs =>
      have hne' := List.cons_ne_nil a cs
      obtain ⟨hk, hkn, _, hle⟩ := ih hne' (fun x hx ↦ hpos x (List.mem_append_left _ hx))
      obtain ⟨hP, hQ⟩ := continuant_leToCF_rec hne' d
      have hle' := isLengthEncoding_append_singleton hne'
        (fun x hx ↦ hpos x (List.mem_append_left _ hx)) hd hle hk hkn
      rw [← hP, ← hQ] at hle'
      refine ⟨by rw [hQ]; omega, ?_, coprime_continuant_nat _, hle'⟩
      rw [hP, hQ]
      have := Nat.le_mul_of_pos_left (continuant (leToCF (a :: cs)) -
        continuant (leToCF (a :: cs)).tail) hd; omega
/-- Uniqueness of the pair `(n, k)` with `0 < k < n - k` encoded by a nonempty positive list `c`. -/
theorem eq_of_isLengthEncoding_both {c : List ℕ} (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x)
    {n₁ k₁ n₂ k₂ : ℕ} (hle₁ : IsLengthEncoding c n₁ k₁) (hle₂ : IsLengthEncoding c n₂ k₂)
    (hk₁ : 0 < k₁) (hkn₁ : k₁ < n₁ - k₁) (hk₂ : 0 < k₂) (hkn₂ : k₂ < n₂ - k₂) :
    n₁ = n₂ ∧ k₁ = k₂ := by
  have hrat_inj : (n₁ : ℚ) ^ 2 / (n₁ * k₁ - 1) = (n₂ : ℚ) ^ 2 / (n₂ * k₂ - 1) →
      n₁ = n₂ ∧ k₁ = k₂ := fun heq ↦ by
    have hn : 3 ≤ n₁ ∧ 3 ≤ n₂ := by omega
    have h12 : 3 ≤ n₁ * k₁ ∧ 3 ≤ n₂ * k₂ := ⟨by nlinarith, by nlinarith⟩
    have hq : ((n₁ ^ 2 : ℕ) : ℚ) / ((n₁ * k₁ - 1 : ℕ) : ℚ) =
        ((n₂ ^ 2 : ℕ) : ℚ) / ((n₂ * k₂ - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; exact heq
    obtain ⟨hsq, _⟩ := nat_pair_eq_of_div (by nlinarith) (by omega) (by omega)
      (coprime_sq_mul_sub_one hk₁ (by omega)) (coprime_sq_mul_sub_one hk₂ (by omega)) hq
    have hn_eq : n₁ = n₂ := by nlinarith
    subst hn_eq; exact ⟨rfl, mul_left_cancel₀ (by omega) (by omega : n₁ * k₁ = n₁ * k₂)⟩
  have hne_l := leToHJ_ne_nil c; have hl2 := two_le_of_mem_leToHJ c
  have hcontra : ∀ {a b c' d : ℕ}, 0 < b → b < a - b → 0 < d → d < c' - d →
      hjFraction (leToHJ c) = (a : ℚ) ^ 2 / (a * b - 1) →
      hjFraction (leToHJ c).reverse = (c' : ℚ) ^ 2 / (c' * d - 1) → False :=
    fun hb hba hd hdc hdir hrev ↦ by
      have h1 := head_ne_two_of_hjFraction_gt_two hne_l hl2 (hdir ▸ two_lt_rat_sq_div hb hba)
      have h2 := head_ne_two_of_hjFraction_gt_two (by simp [hne_l])
        (fun x hx ↦ hl2 x (List.mem_reverse.mp hx)) (hrev ▸ two_lt_rat_sq_div hd hdc)
      rw [show (leToHJ c).reverse.head! = (leToHJ c).getLast! from by
        rw [reverse_eq_getLast!_cons hne_l]; rfl] at h2
      exact (leToHJ_ends hc hpos).elim (fun ⟨_, hl⟩ ↦ h2 hl) (fun ⟨hh, _⟩ ↦ h1 hh)
  exact hle₁.2.elim
    (fun h₁ ↦ hle₂.2.elim (fun h₂ ↦ hrat_inj (h₁.symm.trans h₂))
      (False.elim ∘ hcontra hk₁ hkn₁ hk₂ hkn₂ h₁))
    (fun h₁ ↦ hle₂.2.elim (fun h₂ ↦ (hcontra hk₂ hkn₂ hk₁ hkn₁ h₂ h₁).elim)
      fun h₂ ↦ hrat_inj (h₁.symm.trans h₂))
/-- Any pair `(n, k)` with `0 < k < n - k` admitting a nonempty length encoding `c` is coprime. -/
theorem coprime_of_isLengthEncoding {c : List ℕ} {n k : ℕ}
    (hc : c ≠ []) (hle : IsLengthEncoding c n k) (hk : 0 < k) (hkn : k < n - k) :
    Nat.Coprime n k := by
  obtain ⟨hk₀, hkn₀, hcop₀, hle₀⟩ := leToCF_bounds_and_le hc hle.1
  obtain ⟨rfl, rfl⟩ := eq_of_isLengthEncoding_both hc hle.1 hle hle₀ hk hkn hk₀ hkn₀; exact hcop₀
/-- For any nonempty length encoding `c` of `(n, k)` (`0 < k < n - k`), `n / k` equals the ratio
of continuants of `leToCF c` and `(leToCF c).tail`. -/
theorem div_eq_continuant_leToCF_of_isLengthEncoding_ne_nil {c : List ℕ} {n k : ℕ}
    (hc : c ≠ []) (hle : IsLengthEncoding c n k) (hk : 0 < k) (hkn : k < n - k) :
    (n : ℚ) / k = (continuant (leToCF c) : ℚ) / (continuant (leToCF c).tail : ℚ) := by
  obtain ⟨hk₀, hkn₀, _, hle₀⟩ := leToCF_bounds_and_le hc hle.1
  obtain ⟨rfl, rfl⟩ := eq_of_isLengthEncoding_both hc hle.1 hle hle₀ hk hkn hk₀ hkn₀
  rw [continuant_coe_rat (leToCF c), continuant_coe_rat (leToCF c).tail]
/-- Ordinary continued fraction formula for `n / k` when `c` (`2 ≤ c.length`) encodes `(n, k)`. -/
theorem div_eq_continuant_leToCF_of_isLengthEncoding {c : List ℕ} {n k : ℕ}
    (hm : 2 ≤ c.length) (hle : IsLengthEncoding c n k) (hk : 0 < k) (hkn : k < n - k) :
    (n : ℚ) / k = (continuant (leToCF c) : ℚ) / (continuant (leToCF c).tail : ℚ) :=
  div_eq_continuant_leToCF_of_isLengthEncoding_ne_nil (by intro h; simp [h] at hm) hle hk hkn
/-- Converse length-encoding criterion for coprime `(n, k)` via `leToCF c`. -/
theorem isLengthEncoding_of_div_eq_continuant_leToCF {c : List ℕ} {n k : ℕ}
    (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x) (hcop : Nat.Coprime n k)
    (hdiv : (n : ℚ) / k = (continuant (leToCF c) : ℚ) / (continuant (leToCF c).tail : ℚ)) :
    IsLengthEncoding c n k := by
  obtain ⟨hk₀, _, hcop₀, hle₀⟩ := leToCF_bounds_and_le hc hpos
  rw [continuant_coe_rat (leToCF c), continuant_coe_rat (leToCF c).tail] at hdiv
  have hPpos : 0 < continuant (leToCF c) := by omega
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : (0 : ℚ) < (continuant (leToCF c) : ℕ) / (continuant (leToCF c).tail : ℕ) := by positivity
    rw [h0, Nat.cast_zero, div_zero] at hdiv; linarith
  obtain ⟨rfl, rfl⟩ := nat_pair_eq_of_div hPpos hk₀ hk_pos hcop hcop₀ hdiv; exact hle₀
/-! ### 4. Even-Length Expansions and Splits -/
private lemma continuant_eq_pair_of_div {l : List ℕ} (hne : l ≠ []) (hl : ∀ x ∈ l, 0 < x)
    {A B : ℕ} (hB : 0 < B) (hcop : Nat.Coprime A B)
    (hdiv : (A : ℚ) / B = (continuant l : ℚ) / (continuant l.tail : ℚ)) :
    continuant l = A ∧ continuant l.tail = B := by
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [continuant_coe_rat (a :: r), continuant_coe_rat (a :: r).tail] at hdiv
  obtain ⟨h1, h2⟩ := nat_pair_eq_of_div (GenContFract.continuant_pos hl)
    (GenContFract.continuant_pos fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) hB hcop
    (coprime_continuant_nat (a :: r)) hdiv
  exact ⟨h1.symm, h2.symm⟩
private lemma exists_cfList_eq : ∀ q p : ℕ, 0 < q → q < p → Nat.Coprime p q →
    ∃ a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, 0 < x) ∧ 2 ≤ a.getLast! ∧
      continuant a = p ∧ continuant a.tail = q := by
  intro q; induction q using Nat.strongRecOn with | ind q ih =>
    intro p hq hqp hcop; set d := p / q; set r := p % q
    have hd : 1 ≤ d := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hdiv : d * q + r = p := by rw [mul_comm]; exact Nat.div_add_mod p q
    by_cases hr0 : r = 0
    · have hq1 := Nat.eq_one_of_dvd_coprimes hcop (Nat.dvd_of_mod_eq_zero hr0) (dvd_refl q)
      subst hq1; exact ⟨[p], by simp, fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega,
        by simp; omega, by simp, by simp⟩
    · have hrlt : r < q := Nat.mod_lt p hq; have hg1 := Nat.gcd_dvd_left q r
      have hcop' : Nat.Coprime q r := Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_coprimes
        hcop.symm hg1 (hdiv ▸ dvd_add (dvd_mul_of_dvd_right hg1 d) (Nat.gcd_dvd_right q r)))
      obtain ⟨rest, hne, hpos, hlast, hK, hKt⟩ := ih r hrlt q (Nat.pos_of_ne_zero hr0) hrlt hcop'
      obtain ⟨b, s, rfl⟩ := List.exists_cons_of_ne_nil hne; simp only [List.tail_cons] at hKt
      exact ⟨d :: b :: s, List.cons_ne_nil _ _, fun x hx ↦ (List.mem_cons.mp hx).elim
        (by rintro rfl; omega) (hpos x), by simpa [List.getLast!] using hlast,
        by rw [GenContFract.continuant_cons_cons, hK, hKt, hdiv], hK⟩
private lemma cf_even_length_and_reverse_of_sq {a : List ℕ} (hne : a ≠ [])
    (ha : ∀ x ∈ a, 0 < x) (hlast : 2 ≤ a.getLast!) {n k : ℕ} (hk : 0 < k) (hkn : k < n - k)
    (hK : continuant a = n ^ 2) (hKt : continuant a.tail = n * k - 1) :
    Even a.length ∧ continuant a.reverse.tail = n * k + 1 := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨a₀, t, ha_cons⟩ := List.exists_cons_of_ne_nil hne
  have hrev_app := reverse_eq_getLast!_cons hne; set X := continuant a.dropLast
  have hXpos : 0 < X := GenContFract.continuant_pos fun z hz ↦ ha z (List.dropLast_subset _ hz)
  have hX_rev : continuant a.reverse.tail = X := by
    rw [hrev_app, List.tail_cons, GenContFract.continuant_reverse]
  have hX2 : 2 * X < n ^ 2 := by
    have hKr : continuant a.reverse = n ^ 2 := by rw [GenContFract.continuant_reverse, hK]
    rcases hds : a.dropLast.reverse with _ | ⟨d₀, ds⟩
    · have : X = 1 := (GenContFract.continuant_reverse a.dropLast).symm.trans (by simp [hds])
      nlinarith
    · rw [hrev_app, hds, GenContFract.continuant_cons_cons, ← hds,
        GenContFract.continuant_reverse] at hKr
      have : 0 < continuant ds := GenContFract.continuant_pos fun z hz ↦
        ha z (List.dropLast_subset _ (List.mem_reverse.mp (hds ▸ List.mem_cons_of_mem d₀ hz)))
      nlinarith
  have hdet : ((n : ℤ) ^ 2) * (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))) 1 1 -
      ((n : ℤ) * k - 1) * X = (-1 : ℤ) ^ a.length := by
    have hm := GenContFract.det_continuantMatrix (a.map (Nat.cast : ℕ → ℤ))
    rw [Matrix.det_fin_two, List.length_map, GenContFract.continuantMatrix_zero_zero,
      ← cast_continuant_nat, hK] at hm
    have h10 : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 0 = (n : ℤ) * k - 1 := by
      rw [ha_cons, List.map_cons, GenContFract.continuantMatrix_one_zero, ← cast_continuant_nat,
        show continuant t = n * k - 1 from by rw [ha_cons] at hKt; exact hKt,
        Nat.cast_sub (Nat.mul_pos (by omega) hk)]; push_cast; rfl
    have h01 : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 0 1 = (X : ℤ) := by
      conv_lhs => rw [← eq_dropLast_append_getLast! hne, List.map_append, List.map_singleton]
      rw [GenContFract.continuantMatrix_zero_one, ← cast_continuant_nat]
    rw [h10, h01] at hm; push_cast at hm ⊢; linarith
  have hX_lt : (X : ℤ) < (n : ℤ) ^ 2 := by exact_mod_cast (by omega : X < n ^ 2)
  rcases Nat.even_or_odd a.length with hev | hodd
  · refine ⟨hev, ?_⟩; rw [hev.neg_one_pow] at hdet
    have h1 : (2 : ℤ) * k + 1 ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
    rw [hX_rev]; exact_mod_cast eq_of_sq_dvd_mul_sub_one (B := k) (Y := (n : ℤ) * k + 1)
      (by exact_mod_cast hXpos) hX_lt (by positivity) (by nlinarith)
      ⟨continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 1 - (k : ℤ) ^ 2, by linear_combination -hdet⟩
  · exfalso; rw [hodd.neg_one_pow] at hdet
    have hbnd : (3 : ℤ) ≤ n ∧ (1 : ℤ) ≤ (n - k : ℕ) ∧ (1 : ℤ) ≤ k ∧ ((n - k : ℕ) : ℤ) < n := by
      omega
    have hX_eq := eq_of_sq_dvd_mul_sub_one (B := k) (Y := (n : ℤ) * (n - k : ℕ) - 1)
      (by exact_mod_cast hXpos) hX_lt (by nlinarith) (by nlinarith)
      ⟨continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 1 + (1 - (k : ℤ) * (n - k : ℕ)),
        by rw [show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega] at *; linear_combination -hdet⟩
    have hX_nat : X = n * (n - k) - 1 := by zify [show 1 ≤ n * (n - k) by nlinarith]; exact hX_eq
    have h2nk : 2 * (n * (n - k)) - 2 < n * n := by
      have : 2 * (n * (n - k) - 1) = 2 * (n * (n - k)) - 2 := by omega
      rw [← sq]; linarith [hX_nat ▸ hX2]
    have : n + 1 ≤ 2 * (n - k) := by omega
    nlinarith
private lemma continuant_one_sub_div {b : List ℕ} (hlen : 2 ≤ b.length) (hhead : 2 ≤ b.head!) :
    (continuant (1 :: (b.head! - 1) :: b.tail) : ℚ) /
        (continuant ((b.head! - 1) :: b.tail) : ℚ) =
      ((continuant b : ℕ) : ℚ) / ((continuant b - continuant b.tail : ℕ) : ℚ) := by
  cases b with | nil => simp at hlen | cons x t => cases t with | nil => simp at hlen | cons y s =>
    simp only [List.head!_cons, List.tail_cons] at hhead ⊢
    have hx : 1 ≤ x := by omega
    have hle : continuant (y :: s) ≤ x * continuant (y :: s) + continuant s :=
      (Nat.le_mul_of_pos_left _ hx).trans (Nat.le_add_right _ _)
    change continuant ((1 : ℚ) :: ((x : ℚ) - 1) :: (do let a ← y :: s; pure (a : ℚ))) /
      continuant (((x : ℚ) - 1) :: (do let a ← y :: s; pure (a : ℚ))) = _
    rw [← Nat.cast_one, ← Nat.cast_sub hx, list_coe_nat_rat, ← List.map_cons, ← List.map_cons,
      ← cast_continuant_nat, ← cast_continuant_nat]
    congr 1 <;> congr 1 <;> simp only [GenContFract.continuant_cons_cons]
    · zify [hx]; ring
    · zify [hx, hle]; ring
private lemma contfracevenodd_pair_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) {a : List ℕ}
    (hne : a ≠ []) (hpos : ∀ x ∈ a, 0 < x) (hlast : 2 ≤ a.getLast!)
    (hdiv : (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ)) :
    continuant a = n ^ 2 ∧ continuant a.tail = n * k - 1 ∧
      Even a.length ∧ continuant a.reverse.tail = n * k + 1 := by
  have hn3 : 3 ≤ n := by omega
  have h3 : 3 ≤ n * k := by nlinarith
  have hq : (n : ℚ) ^ 2 / (n * k - 1) = ((n ^ 2 : ℕ) : ℚ) / ((n * k - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  obtain ⟨hK, hKt⟩ := continuant_eq_pair_of_div hne hpos (by omega : 0 < n * k - 1)
    (coprime_sq_mul_sub_one hk (by omega)) (hq.symm.trans hdiv)
  obtain ⟨hev, hrev⟩ := cf_even_length_and_reverse_of_sq hne hpos hlast hk hkn hK hKt
  exact ⟨hK, hKt, hev, hrev⟩
/-- For `0 < k < n - k`, `n² / (nk - 1)` admits an even-length regular continued fraction
`[a_1, ..., a_{2s}]` (`s ≥ 1`, positive entries, `a_1, a_{2s} ≥ 2`). -/
theorem contfracevenodd_i {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) :
    ∃ (s : ℕ) (a : List ℕ), 1 ≤ s ∧ a.length = 2 * s ∧ (∀ x ∈ a, 0 < x) ∧
      2 ≤ a.head! ∧ 2 ≤ a.getLast! ∧
      (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ) := by
  have hn3 : 3 ≤ n := by omega
  have h3 : 3 ≤ n * k := by nlinarith
  have hden_lt : n * k - 1 < n ^ 2 := by
    have := Nat.mul_le_mul_left n (by omega : k ≤ n); rw [sq]; omega
  obtain ⟨a, hne, hpos, hlast, hK, hKt⟩ :=
    exists_cfList_eq (n * k - 1) (n ^ 2) (by omega) hden_lt (coprime_sq_mul_sub_one hk (by omega))
  obtain ⟨⟨s, hs⟩, _⟩ := cf_even_length_and_reverse_of_sq hne hpos hlast hk hkn hK hKt
  have hs1 : 1 ≤ s := by
    by_contra hlt; rw [show s = 0 by omega] at hs; exact hne (List.eq_nil_of_length_eq_zero hs)
  have hhead : 2 ≤ a.head! := by
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hne; simp only [List.head!_cons]
    by_contra hlt; replace hlt : x = 1 := by have := hpos x List.mem_cons_self; omega
    subst hlt; simp only [List.tail_cons] at hKt
    have h2k : 2 * k + 1 ≤ n := by omega
    have h2nk0 : 2 * (n * k) < n ^ 2 := by nlinarith
    cases r with
    | nil => simp only [GenContFract.continuant_singleton] at hK; nlinarith
    | cons y s' =>
      have hy : 1 ≤ y := hpos y (List.mem_cons_of_mem 1 List.mem_cons_self)
      have hle : continuant s' ≤ continuant (y :: s') := by
        cases s' with
        | nil => simpa using hy
        | cons _ _ =>
          rw [GenContFract.continuant_cons_cons]
          exact (Nat.le_mul_of_pos_left _ hy).trans (Nat.le_add_right _ _)
      rw [GenContFract.continuant_cons_cons, one_mul, hKt] at hK; omega
  refine ⟨s, a, hs1, hs ▸ by ring, hpos, hhead, hlast, ?_⟩
  rw [continuant_coe_rat a, continuant_coe_rat a.tail, hK, hKt, Nat.cast_sub (by omega)]
  push_cast; rfl
/-- If `[a_1, ..., a_{2s}]` represents `n² / (nk - 1)` (`0 < k < n - k`, `a_{2s} ≥ 2`), then its
reversal represents `n² / (nk + 1)`. -/
theorem contfracevenodd_ii {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) {a : List ℕ}
    (hne : a ≠ []) (hpos : ∀ x ∈ a, 0 < x) (hlast : 2 ≤ a.getLast!)
    (hdiv : (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ)) :
    (n : ℚ) ^ 2 / (n * k + 1) = (continuant a.reverse : ℚ) / (continuant a.reverse.tail : ℚ) := by
  obtain ⟨hK, _, _, hrevt⟩ := contfracevenodd_pair_eq hk hkn hne hpos hlast hdiv
  rw [continuant_coe_rat a.reverse, continuant_coe_rat a.reverse.tail,
    GenContFract.continuant_reverse, hK, hrevt]; push_cast; rfl
/-- If `[a_1, ..., a_{2s}]` represents `n² / (nk - 1)` (`0 < k < n - k`, `a_1, a_{2s} ≥ 2`), then
`[1, a_1 - 1, a_2, ..., a_{2s}]` represents `n² / (n(n - k) + 1)`. -/
theorem contfracevenodd_iii {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) {a : List ℕ}
    (hne : a ≠ []) (hpos : ∀ x ∈ a, 0 < x) (hhead : 2 ≤ a.head!) (hlast : 2 ≤ a.getLast!)
    (hdiv : (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ)) :
    (n : ℚ) ^ 2 / (n * (n - k) + 1) = (continuant (1 :: (a.head! - 1) :: a.tail) : ℚ) /
      (continuant ((a.head! - 1) :: a.tail) : ℚ) := by
  obtain ⟨hK, hKt, ⟨s, hs⟩, _⟩ := contfracevenodd_pair_eq hk hkn hne hpos hlast hdiv
  have hlen : 2 ≤ a.length := by have := List.length_pos_of_ne_nil hne; omega
  have hle : n * k - 1 ≤ n ^ 2 := by
    have := Nat.mul_le_mul_left n (by omega : k ≤ n); rw [sq]; omega
  rw [continuant_one_sub_div hlen hhead, hK, hKt, Nat.cast_sub hle,
    Nat.cast_sub (Nat.mul_pos (by omega) hk)]; push_cast; ring_nf
/-- If `[a_1, ..., a_{2s}]` represents `n² / (nk - 1)` (`0 < k < n - k`, `a_{2s} ≥ 2`), then
`[1, a_{2s} - 1, a_{2s - 1}, ..., a_1]` represents `n² / (n(n - k) - 1)`. -/
theorem contfracevenodd_iv {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) {a : List ℕ}
    (hne : a ≠ []) (hpos : ∀ x ∈ a, 0 < x) (hlast : 2 ≤ a.getLast!)
    (hdiv : (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ)) :
    (n : ℚ) ^ 2 / (n * (n - k) - 1) = (continuant (1 :: (a.getLast! - 1) :: a.reverse.tail) : ℚ) /
      (continuant ((a.getLast! - 1) :: a.reverse.tail) : ℚ) := by
  obtain ⟨hK, _, ⟨s, hs⟩, hKt_rev⟩ := contfracevenodd_pair_eq hk hkn hne hpos hlast hdiv
  have hlen : 2 ≤ a.reverse.length := by
    rw [List.length_reverse]; have := List.length_pos_of_ne_nil hne; omega
  have hrh : a.reverse.head! = a.getLast! := by rw [reverse_eq_getLast!_cons hne]; rfl
  have h2k : 2 * k + 1 ≤ n := by omega
  rw [← hrh, continuant_one_sub_div hlen (hrh ▸ hlast), GenContFract.continuant_reverse, hK,
    hKt_rev, Nat.cast_sub (by rw [sq]; nlinarith : n * k + 1 ≤ n ^ 2)]; push_cast; ring_nf
/-- Combined existence and all four continued fraction representations of `n² / (nk ± 1)` and
`n² / (n(n - k) ± 1)` for `0 < k < n - k`. -/
theorem contfracevenodd {n k : ℕ} (hk : 0 < k) (hkn : k < n - k) :
    ∃ (s : ℕ) (a : List ℕ), 1 ≤ s ∧ a.length = 2 * s ∧ (∀ x ∈ a, 0 < x) ∧
      2 ≤ a.head! ∧ 2 ≤ a.getLast! ∧
      (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ) ∧
      (n : ℚ) ^ 2 / (n * k + 1) = (continuant a.reverse : ℚ) / (continuant a.reverse.tail : ℚ) ∧
      (n : ℚ) ^ 2 / (n * (n - k) + 1) = (continuant (1 :: (a.head! - 1) :: a.tail) : ℚ) /
        (continuant ((a.head! - 1) :: a.tail) : ℚ) ∧
      (n : ℚ) ^ 2 / (n * (n - k) - 1) = (continuant (1 :: (a.getLast! - 1) :: a.reverse.tail) : ℚ) /
        (continuant ((a.getLast! - 1) :: a.reverse.tail) : ℚ) := by
  obtain ⟨s, a, hs, hlen, hpos, hhead, hlast, hi⟩ := contfracevenodd_i hk hkn
  have hne : a ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen; omega
  exact ⟨s, a, hs, hlen, hpos, hhead, hlast, hi, contfracevenodd_ii hk hkn hne hpos hlast hi,
    contfracevenodd_iii hk hkn hne hpos hhead hlast hi,
    contfracevenodd_iv hk hkn hne hpos hlast hi⟩
/-- Almost-palindromic split of `c` in the even-length case. -/
def paliEven (c : List ℕ) : List ℕ :=
  c.dropLast ++ [c.getLast! - 1, c.getLast! + 1] ++ c.dropLast.reverse
/-- Definitional equation for `paliEven`. -/
theorem paliEven_def (c : List ℕ) :
    paliEven c = c.dropLast ++ [c.getLast! - 1, c.getLast! + 1] ++ c.dropLast.reverse := rfl
/-- Almost-palindromic split of `c` in the odd-length case. -/
def paliOdd (c : List ℕ) : List ℕ :=
  c.dropLast ++ [c.getLast! + 1, c.getLast! - 1] ++ c.dropLast.reverse
/-- Definitional equation for `paliOdd`. -/
theorem paliOdd_def (c : List ℕ) :
    paliOdd c = c.dropLast ++ [c.getLast! + 1, c.getLast! - 1] ++ c.dropLast.reverse := rfl
/-- If `n / k = K(c) / K(c.tail)` for coprime `(n, k)` (`0 < k`, positive `c`, `2 ≤ c.getLast!`),
then `n² / (nk - 1)` is represented by `paliEven c` (even length) or `paliOdd c` (odd length). -/
theorem palisplit {n k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime n k)
    {c : List ℕ} (hne : c ≠ []) (hpos : ∀ x ∈ c, 0 < x) (hlast : 2 ≤ c.getLast!)
    (hdiv : (n : ℚ) / k = (continuant c : ℚ) / (continuant c.tail : ℚ)) :
    (Even c.length → (n : ℚ) ^ 2 / (n * k - 1) =
      (continuant (paliEven c) : ℚ) / (continuant (paliEven c).tail : ℚ)) ∧
    (Odd c.length → (n : ℚ) ^ 2 / (n * k - 1) =
      (continuant (paliOdd c) : ℚ) / (continuant (paliOdd c).tail : ℚ)) := by
  obtain ⟨hK, hKt⟩ := continuant_eq_pair_of_div hne hpos hk hcop hdiv
  have hsub : ((c.getLast! - 1 : ℕ) : ℤ) = (c.getLast! : ℤ) - 1 := by omega
  set rZ := c.dropLast.map (Nat.cast : ℕ → ℤ); set xZ := (c.getLast! : ℤ)
  set A := continuantMatrix rZ
  have hcZ : c.map (Nat.cast : ℕ → ℤ) = rZ ++ [xZ] := by
    conv_lhs => rw [← eq_dropLast_append_getLast! hne, List.map_append, List.map_singleton]
  have hcol : ∀ i : Fin 2, continuantMatrix (c.map (Nat.cast : ℕ → ℤ)) i 0 =
      A i 0 * xZ + A i 1 := fun i ↦ by
    rw [hcZ, GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton,
      Matrix.mul_apply, Fin.sum_univ_two]; simp [A]
  have hnA : (n : ℤ) = A 0 0 * xZ + A 0 1 := by simpa [← cast_continuant_nat, hK] using hcol 0
  have hkA : (k : ℤ) = A 1 0 * xZ + A 1 1 := by
    obtain ⟨c₀, rest, hc_eq⟩ := List.exists_cons_of_ne_nil hne
    simpa [hc_eq, List.map_cons, GenContFract.continuantMatrix_one_zero, ← cast_continuant_nat,
      show continuant rest = k by rw [hc_eq] at hKt; exact hKt] using hcol 1
  have hfinish : ∀ (p : List ℕ) (ε : ℤ), ε = (-1 : ℤ) ^ c.length →
      p.map (Nat.cast : ℕ → ℤ) = rZ ++ [xZ - ε, xZ + ε] ++ rZ.reverse →
      (n : ℚ) ^ 2 / (n * k - 1) = (continuant p : ℚ) / (continuant p.tail : ℚ) := by
    intro p ε hε hmap; set pZ := rZ ++ [xZ - ε, xZ + ε] ++ rZ.reverse
    have hε2 : ε ^ 2 = 1 := by rw [hε, ← pow_mul, mul_comm, pow_mul]; simp
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = -ε := by
      have hm := GenContFract.det_continuantMatrix rZ
      have := congrArg List.length hcZ; simp at this
      rw [Matrix.det_fin_two] at hm; rw [hm, hε, show c.length = rZ.length + 1 by omega, pow_succ]
      ring
    obtain ⟨u, us, hp⟩ := List.exists_cons_of_ne_nil (by simp [pZ] : pZ ≠ [])
    have hM : continuantMatrix pZ =
        A * (GenContFract.simpStepMatrix (xZ - ε) * GenContFract.simpStepMatrix (xZ + ε)) *
          A.transpose := by simp [pZ, A, GenContFract.transpose_continuantMatrix, Matrix.mul_assoc]
    have hcore : continuant pZ = (n : ℤ) ^ 2 ∧ continuant pZ.tail = (n : ℤ) * k - 1 := by
      rw [← GenContFract.continuantMatrix_zero_zero pZ,
        show continuant pZ.tail = continuantMatrix pZ 1 0 by
          rw [hp, List.tail_cons, GenContFract.continuantMatrix_one_zero], hM]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
        GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one]
      exact ⟨by rw [hnA]; linear_combination -(A 0 0 ^ 2) * hε2,
        by rw [hnA, hkA]; linear_combination ε * hdet - (A 0 0 * A 1 0 + 1) * hε2⟩
    rw [continuant_coe_rat p, continuant_coe_rat p.tail, ← Int.cast_natCast (continuant p),
      ← Int.cast_natCast (continuant p.tail), cast_continuant_nat (R := ℤ) p,
      cast_continuant_nat (R := ℤ) p.tail, List.map_tail, hmap, hcore.1, hcore.2]
    push_cast; rfl
  exact ⟨fun hev ↦ hfinish (paliEven c) 1 hev.neg_one_pow.symm (by
      simp only [paliEven, List.map_append, List.map_cons, List.map_nil, List.map_reverse]
      rw [hsub]; simp [rZ, xZ]),
    fun hodd ↦ hfinish (paliOdd c) (-1) hodd.neg_one_pow.symm (by
      simp only [paliOdd, List.map_append, List.map_cons, List.map_nil, List.map_reverse]
      rw [hsub]; simp [rZ, xZ, sub_neg_eq_add, ← sub_eq_add_neg])⟩

end Papers.arxiv_2210_12982
