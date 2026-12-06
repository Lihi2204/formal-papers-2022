module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Papers.arxiv_2209_04932.PolyDecoupling

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Exponent-Profile Decomposition and Essential Rank of Polynomial Parts (§5 Preliminaries)

Decomposes multivariate polynomials into exponent-profile parts $P_s$ (`main.tex`, equation (803)),
constructs the stabilizer-symmetric multilinear form $m_s$ representing $P_s$ (`main.tex`,
equation (813)), defines polynomial-part essential rank $\mathrm{erk}\,P_s$ (`main.tex`, Definition
line 805), and proves $\mathrm{erk}\,P_s \le \mathrm{epr}\,m_s$ together with a `< D`-variable
factor decomposition (`main.tex`, Lemma line 819).

## Main declarations

- `IsExpProfile`, `MatchesProfile`, `expProfilesEq`, `expProfilesLe`
- `polyProfilePart`, `eq_sum_polyProfilePart`, `hasAtMostVars_sub_sum_polyProfilePart`
- `profileStabCard`, `profileStabCard_dvd_factorial`, `profileStabCard_cast_ne_zero`
- `profileTensor`, `profileMultilinear`, `profileMultilinear_comp_perm`,
  `tensorPowPoly`, `tensorPowPoly_profileTensor_eq`, `eval_polyProfilePart_eq_profileMultilinear`
- `IsDiagProfilePoly`, `partEssentialRank`,
  `exists_diag_and_factors_of_essentialPartitionRank_le`,
  `partEssentialRank_le_essentialPartitionRank`

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 5,
lines 801–835):
- Equation `\label{decomposition of a polynomial}` (line 803): `polyProfilePart`,
  `eq_sum_polyProfilePart`.
- Definition `\label{Essential rank definition}` (line 805): `IsDiagProfilePoly`,
  `partEssentialRank`.
- Equation `\label{Existence of an underlying multilinear form with symmetries}` (line 813):
  `profileTensor`, `profileMultilinear`, `eval_polyProfilePart_eq_profileMultilinear`.
- Lemma `\label{Erk is at most epr}` (line 819): `partEssentialRank_le_essentialPartitionRank`,
  `exists_diag_and_factors_of_essentialPartitionRank_le`.

## Formalization notes

In `main.tex` lines 813–819, constructing $m_s$ by averaging over profile-preserving permutations
requires $|\mathrm{Stab}(s)|$ invertible in $\mathbb{F}_p$ (ensured when $D < p$ since
$|\mathrm{Stab}(s)| \mid D!$), and Lemma `\label{Erk is at most epr}` requires $D \ge 2$ (where
tensor partition rank and essential partition rank are defined in Definitions 1.7 and 1.9).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_04932

/-! ### Sorted exponent profiles and monomial matching -/

section Profiles

private lemma finsupp_sum_apply_aux {ι α : Type*} (A : Finset ι) (g : ι → α →₀ ℕ) (v : α) :
    (∑ i ∈ A, g i) v = ∑ i ∈ A, g i v := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- A nonincreasing tuple `s : Fin D → ℕ` of positive exponents `s 0 ≥ s 1 ≥ ⋯ ≥ 1`. -/
def IsExpProfile {D : ℕ} (s : Fin D → ℕ) : Prop :=
  (∀ j : Fin D, 1 ≤ s j) ∧ Antitone s

lemma isExpProfile_iff {D : ℕ} {s : Fin D → ℕ} :
    IsExpProfile s ↔ (∀ j : Fin D, 1 ≤ s j) ∧ Antitone s := Iff.rfl

/-- Multi-index `u : Fin n →₀ ℕ` has exponent profile `s : Fin D → ℕ` if `u` is a sum of `D`
distinct variables with exponents `s 0, ..., s (D - 1)`. -/
def MatchesProfile {n D : ℕ} (s : Fin D → ℕ) (u : Fin n →₀ ℕ) : Prop :=
  ∃ g : Fin D → Fin n, Function.Injective g ∧ u = ∑ j : Fin D, Finsupp.single (g j) (s j)

lemma matchesProfile_iff {n D : ℕ} {s : Fin D → ℕ} {u : Fin n →₀ ℕ} :
    MatchesProfile s u ↔
      ∃ g : Fin D → Fin n, Function.Injective g ∧ u = ∑ j : Fin D, Finsupp.single (g j) (s j) :=
  Iff.rfl

private lemma apply_sum_single_of_injective {n D : ℕ} {g : Fin D → Fin n}
    (hg : Function.Injective g) (s : Fin D → ℕ) (j : Fin D) :
    (∑ r : Fin D, Finsupp.single (g r) (s r)) (g j) = s j := by
  rw [finsupp_sum_apply_aux, Finset.sum_eq_single j]
  · simp
  · intro r _ hrj; exact Finsupp.single_eq_of_ne (fun h ↦ hrj (hg h.symm))
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

private lemma support_sum_single_of_pos {n D : ℕ} {g : Fin D → Fin n}
    (hg : Function.Injective g) {s : Fin D → ℕ} (hs : ∀ j, 1 ≤ s j) :
    (∑ r : Fin D, Finsupp.single (g r) (s r)).support = Finset.univ.image g := by
  ext v
  rw [Finsupp.mem_support_iff, finsupp_sum_apply_aux, Finset.mem_image]
  constructor
  · intro hne
    obtain ⟨r, _, hvr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨r, Finset.mem_univ r, ?_⟩
    by_contra hgv
    exact hvr (Finsupp.single_eq_of_ne (Ne.symm hgv))
  · rintro ⟨r, _, rfl⟩
    rw [← finsupp_sum_apply_aux, apply_sum_single_of_injective hg s r]
    have := hs r; omega

lemma card_support_of_matchesProfile {n D : ℕ} {s : Fin D → ℕ} (hs : ∀ j, 1 ≤ s j)
    {u : Fin n →₀ ℕ} (hu : MatchesProfile s u) : u.support.card = D := by
  obtain ⟨g, hg, rfl⟩ := matchesProfile_iff.mp hu
  rw [support_sum_single_of_pos hg hs, Finset.card_image_of_injective _ hg, Finset.card_univ,
    Fintype.card_fin]

lemma sum_of_matchesProfile {n D : ℕ} {s : Fin D → ℕ} {u : Fin n →₀ ℕ}
    (hu : MatchesProfile s u) : (u.sum fun _ e ↦ e) = ∑ j : Fin D, s j := by
  obtain ⟨g, hg, rfl⟩ := matchesProfile_iff.mp hu
  have haux : ∀ A : Finset (Fin D),
      ((∑ j ∈ A, Finsupp.single (g j) (s j)).sum fun _ e ↦ e) = ∑ j ∈ A, s j := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih, Finset.sum_insert hj]
  exact haux Finset.univ

private lemma antitone_le_of_comp_perm {D : ℕ} {s₁ s₂ : Fin D → ℕ}
    (h₁ : Antitone s₁) (h₂ : Antitone s₂) (σ : Equiv.Perm (Fin D)) (h : s₁ = s₂ ∘ σ)
    (k : Fin D) : s₁ k ≤ s₂ k := by
  let A := Finset.univ.filter (fun j : Fin D ↦ s₁ k ≤ s₁ j)
  let B := Finset.univ.filter (fun j : Fin D ↦ s₁ k ≤ s₂ j)
  have hsubA : Finset.Iic k ⊆ A := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁ (Finset.mem_Iic.mp hj)⟩
  have hcardAB : A.card = B.card := by
    rw [show A = B.map σ.symm.toEmbedding by ext j; simp [A, B, h]]
    exact Finset.card_map _
  have hIic : Finset.Iic k = insert k (Finset.Iio k) := by
    ext j; simp [le_iff_eq_or_lt]
  have hnot_sub : ¬ B ⊆ Finset.Iio k := fun hsub ↦ by
    have hc1 := Finset.card_le_card hsubA
    have hc2 := Finset.card_le_card hsub
    rw [hIic, Finset.card_insert_of_notMem (by simp), hcardAB] at hc1
    omega
  obtain ⟨j, hjB, hjnot⟩ := Finset.not_subset.mp hnot_sub
  have hkj : k ≤ j := not_lt.mp (Finset.mem_Iio.not.mp hjnot)
  exact ((Finset.mem_filter.mp hjB).2).trans (h₂ hkj)

lemma antitone_eq_of_comp_perm {D : ℕ} {s₁ s₂ : Fin D → ℕ}
    (h₁ : Antitone s₁) (h₂ : Antitone s₂) (σ : Equiv.Perm (Fin D)) (h : s₁ = s₂ ∘ σ) :
    s₁ = s₂ := by
  have hsym : s₂ = s₁ ∘ σ.symm := funext fun j ↦ by simp [h]
  exact funext fun k ↦ le_antisymm
    (antitone_le_of_comp_perm h₁ h₂ σ h k)
    (antitone_le_of_comp_perm h₂ h₁ σ.symm hsym k)

/-- Every monomial `u` matches at most one sorted profile `s : Fin D → ℕ`. -/
theorem matchesProfile_unique {n D : ℕ} {s₁ s₂ : Fin D → ℕ}
    (h₁ : IsExpProfile s₁) (h₂ : IsExpProfile s₂) {u : Fin n →₀ ℕ}
    (hu₁ : MatchesProfile s₁ u) (hu₂ : MatchesProfile s₂ u) : s₁ = s₂ := by
  obtain ⟨g₁, hg₁, heq₁⟩ := matchesProfile_iff.mp hu₁
  obtain ⟨g₂, hg₂, heq₂⟩ := matchesProfile_iff.mp hu₂
  have himg : Finset.univ.image g₁ = Finset.univ.image g₂ := by
    rw [← support_sum_single_of_pos hg₁ h₁.1, ← heq₁, heq₂, support_sum_single_of_pos hg₂ h₂.1]
  have hex : ∀ j : Fin D, ∃ r : Fin D, g₂ r = g₁ j := fun j ↦ by
    have hm : g₁ j ∈ Finset.univ.image g₂ := himg ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ j)
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    exact ⟨r, hr⟩
  choose f hf using hex
  have hfinj : Function.Injective f := fun j₁ j₂ hfj ↦
    hg₁ ((hf j₁).symm.trans ((congrArg g₂ hfj).trans (hf j₂)))
  let σ : Equiv.Perm (Fin D) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hs_comp : s₁ = s₂ ∘ σ := funext fun j ↦ by
    have hv1 := apply_sum_single_of_injective hg₁ s₁ j
    have hv2 := apply_sum_single_of_injective hg₂ s₂ (σ j)
    have hgj : g₂ (σ j) = g₁ j := hf j
    rw [← hv1, ← heq₁, heq₂, ← hgj, hv2]; rfl
  exact antitone_eq_of_comp_perm h₁.2 h₂.2 σ hs_comp

/-- Every multi-index `u : Fin n →₀ ℕ` of support size `D` admits a unique sorted profile
`s : Fin D → ℕ` with `IsExpProfile s` and `MatchesProfile s u`. -/
theorem exists_isExpProfile_matchesProfile {n : ℕ} :
    ∀ (D : ℕ) (u : Fin n →₀ ℕ), u.support.card = D →
      ∃ s : Fin D → ℕ, IsExpProfile s ∧ MatchesProfile s u
  | 0, u, hD => by
    have hu0 : u = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hD)
    subst hu0
    exact ⟨Fin.elim0, ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩, Fin.elim0, fun j ↦ j.elim0, by simp⟩
  | D + 1, u, hD => by
    have hne : u.support.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := u.support.exists_max_image (fun i ↦ u i) hne
    let u' : Fin n →₀ ℕ := u.erase i₀
    have hcard' : u'.support.card = D := by
      rw [Finsupp.support_erase, Finset.card_erase_of_mem hi₀]; omega
    obtain ⟨s', hs', g', hg', hu'⟩ := exists_isExpProfile_matchesProfile D u' hcard'
    have hg'_mem : ∀ j : Fin D, g' j ∈ u'.support := fun j ↦ by
      rw [hu', support_sum_single_of_pos hg' hs'.1]
      exact Finset.mem_image_of_mem g' (Finset.mem_univ j)
    have hg'_ne : ∀ j : Fin D, g' j ≠ i₀ := fun j ↦
      Finset.ne_of_mem_erase (Finsupp.support_erase (a := i₀) (f := u) ▸ hg'_mem j)
    have hs'_le : ∀ j : Fin D, s' j ≤ u i₀ := fun j ↦ by
      have hm : g' j ∈ u.support :=
        Finset.mem_of_mem_erase (Finsupp.support_erase (a := i₀) (f := u) ▸ hg'_mem j)
      have hval : s' j = u (g' j) := by
        rw [← apply_sum_single_of_injective hg' s' j, ← hu', Finsupp.erase_ne (hg'_ne j)]
      rw [hval]; exact hmax (g' j) hm
    let s : Fin (D + 1) → ℕ := Fin.cons (u i₀) s'
    let g : Fin (D + 1) → Fin n := Fin.cons i₀ g'
    refine ⟨s, ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩, g, fun j₁ j₂ hgj ↦ ?_, ?_⟩
    · cases j using Fin.cases with
      | zero => exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀)
      | succ r => exact hs'.1 r
    · cases j₁ using Fin.cases with
      | zero =>
        cases j₂ using Fin.cases with
        | zero => exact le_rfl
        | succ r₂ => exact hs'_le r₂
      | succ r₁ =>
        cases j₂ using Fin.cases with
        | zero => exact absurd hj (not_le_of_gt r₁.succ_pos)
        | succ r₂ => exact hs'.2 (Fin.succ_le_succ_iff.mp hj)
    · cases j₁ using Fin.cases with
      | zero =>
        cases j₂ using Fin.cases with
        | zero => rfl
        | succ r₂ =>
          dsimp only [g] at hgj
          rw [Fin.cons_zero, Fin.cons_succ] at hgj
          exact (hg'_ne r₂ hgj.symm).elim
      | succ r₁ =>
        cases j₂ using Fin.cases with
        | zero =>
          dsimp only [g] at hgj
          rw [Fin.cons_succ, Fin.cons_zero] at hgj
          exact (hg'_ne r₁ hgj).elim
        | succ r₂ =>
          dsimp only [g] at hgj
          rw [Fin.cons_succ, Fin.cons_succ] at hgj
          exact congrArg Fin.succ (hg' hgj)
    · rw [Fin.sum_univ_succ]
      dsimp only [g, s]
      rw [Fin.cons_zero, Fin.cons_zero]
      have htail : (∑ j : Fin D, Finsupp.single (g' j) (s' j)) = u' := hu'.symm
      simpa only [Fin.cons_succ, htail] using (Finsupp.single_add_erase i₀ u).symm

/-- Finite set $S(D, t)$ of sorted profiles `s : Fin D → ℕ` with `s j ≥ 1` and `∑ j, s j = t`
(`main.tex`, line 803). -/
def expProfilesEq (D t : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc 1 t).filter
    (fun s ↦ Antitone s ∧ ∑ j : Fin D, s j = t)

lemma mem_expProfilesEq_iff {D t : ℕ} {s : Fin D → ℕ} :
    s ∈ expProfilesEq D t ↔ IsExpProfile s ∧ ∑ j : Fin D, s j = t := by
  simp only [expProfilesEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    isExpProfile_iff]
  refine ⟨fun ⟨h1, hant, hsum⟩ ↦ ⟨⟨fun j ↦ (h1 j).1, hant⟩, hsum⟩,
    fun ⟨⟨h1, hant⟩, hsum⟩ ↦ ⟨fun j ↦ ⟨h1 j, ?_⟩, hant, hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Finite set of sorted profiles `s : Fin D → ℕ` with `1 ≤ s j ≤ k`. -/
def expProfilesLe (D k : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc 1 k).filter Antitone

lemma mem_expProfilesLe_iff {D k : ℕ} {s : Fin D → ℕ} :
    s ∈ expProfilesLe D k ↔ IsExpProfile s ∧ ∀ j : Fin D, s j ≤ k := by
  simp only [expProfilesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    isExpProfile_iff]
  exact ⟨fun ⟨h, hant⟩ ↦ ⟨⟨fun j ↦ (h j).1, hant⟩, fun j ↦ (h j).2⟩,
    fun ⟨⟨h1, hant⟩, hk⟩ ↦ ⟨fun j ↦ ⟨h1 j, hk j⟩, hant⟩⟩

end Profiles

/-! ### Polynomial profile parts $P_s$ and Equation (803) -/

section ProfileParts

/-- The part $P_s$ of a polynomial `P` consisting of monomials matching exponent profile `s`
(`main.tex`, line 803). -/
noncomputable def polyProfilePart {F : Type*} [CommSemiring F] {n D : ℕ}
    (s : Fin D → ℕ) (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  let _ := Classical.propDecidable
  ∑ u ∈ P.support.filter (fun u ↦ MatchesProfile s u),
    MvPolynomial.monomial u (P.coeff u)

lemma coeff_polyProfilePart {F : Type*} [CommSemiring F] {n D : ℕ}
    (s : Fin D → ℕ) (P : MvPolynomial (Fin n) F) (u : Fin n →₀ ℕ) [Decidable (MatchesProfile s u)] :
    (polyProfilePart s P).coeff u = if MatchesProfile s u then P.coeff u else 0 := by
  classical
  unfold polyProfilePart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
    MvPolynomial.mem_support_iff]
  by_cases hm : MatchesProfile s u <;> by_cases hc : P.coeff u = 0 <;> simp [hm, hc]

lemma mem_support_polyProfilePart_iff {F : Type*} [CommSemiring F] {n D : ℕ}
    (s : Fin D → ℕ) (P : MvPolynomial (Fin n) F) (u : Fin n →₀ ℕ) :
    u ∈ (polyProfilePart s P).support ↔ u ∈ P.support ∧ MatchesProfile s u := by
  classical
  rw [MvPolynomial.mem_support_iff, coeff_polyProfilePart, MvPolynomial.mem_support_iff]
  split_ifs with hm <;> simp [hm]

lemma support_polyProfilePart_subset {F : Type*} [CommSemiring F] {n D : ℕ}
    (s : Fin D → ℕ) (P : MvPolynomial (Fin n) F) :
    (polyProfilePart s P).support ⊆ P.support :=
  fun u hu ↦ ((mem_support_polyProfilePart_iff s P u).mp hu).1

lemma totalDegree_polyProfilePart_le {F : Type*} [CommSemiring F] {n D : ℕ}
    (s : Fin D → ℕ) (P : MvPolynomial (Fin n) F) :
    (polyProfilePart s P).totalDegree ≤ ∑ j : Fin D, s j :=
  Finset.sup_le fun u hu ↦
    (sum_of_matchesProfile ((mem_support_polyProfilePart_iff s P u).mp hu).2).le

lemma totalDegree_polyProfilePart_eq_of_ne_zero {F : Type*} [CommSemiring F] {n D : ℕ}
    {s : Fin D → ℕ} {P : MvPolynomial (Fin n) F} (hne : polyProfilePart s P ≠ 0) :
    (polyProfilePart s P).totalDegree = ∑ j : Fin D, s j := by
  refine le_antisymm (totalDegree_polyProfilePart_le s P) ?_
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
  rw [← sum_of_matchesProfile ((mem_support_polyProfilePart_iff s P u).mp hu).2]
  exact MvPolynomial.le_totalDegree hu

/-- **Polynomial profile decomposition** (`main.tex`, equation (803)): every polynomial `P` of
total degree at most `d` decomposes into the sum of `polyProfilePart s P` over `0 ≤ D ≤ d`,
`D ≤ t ≤ d`, and `s ∈ expProfilesEq D t`. -/
theorem eq_sum_polyProfilePart {F : Type*} [CommSemiring F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    P = ∑ D ∈ Finset.range (d + 1), ∑ t ∈ Finset.Icc D d,
      ∑ s ∈ expProfilesEq D t, polyProfilePart s P := by
  classical
  ext u
  simp_rw [MvPolynomial.coeff_sum, coeff_polyProfilePart]
  by_cases hu : u ∈ P.support
  · let D₀ := u.support.card
    let t₀ := u.sum fun _ e ↦ e
    have ht₀_le : t₀ ≤ d := (MvPolynomial.le_totalDegree hu).trans hP
    have hD₀_le : D₀ ≤ t₀ := by
      dsimp only [D₀, t₀]; rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    obtain ⟨s₀, hs₀_prof, hs₀_match⟩ := exists_isExpProfile_matchesProfile D₀ u rfl
    have hs₀_sum : ∑ j : Fin D₀, s₀ j = t₀ := (sum_of_matchesProfile hs₀_match).symm
    rw [Finset.sum_eq_single D₀, Finset.sum_eq_single t₀, Finset.sum_eq_single s₀]
    · simp [hs₀_match]
    · intro s hs hne
      rw [ite_eq_right_iff]; intro hm
      exact (hne (matchesProfile_unique (mem_expProfilesEq_iff.mp hs).1 hs₀_prof hm hs₀_match)).elim
    · intro hnot
      exact (hnot (mem_expProfilesEq_iff.mpr ⟨hs₀_prof, hs₀_sum⟩)).elim
    · intro t _ hne
      refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun hm ↦ ?_
      have hts : t = t₀ :=
        (mem_expProfilesEq_iff.mp hs).2.symm.trans (sum_of_matchesProfile hm).symm
      exact (hne hts).elim
    · intro hnot
      exact (hnot (Finset.mem_Icc.mpr ⟨hD₀_le, ht₀_le⟩)).elim
    · intro D _ hne
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s hs ↦
        ite_eq_right_iff.mpr fun hm ↦ ?_
      have hDs : D = D₀ :=
        (card_support_of_matchesProfile (mem_expProfilesEq_iff.mp hs).1.1 hm).symm
      exact (hne hDs).elim
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · have hc0 : P.coeff u = 0 := MvPolynomial.notMem_support_iff.mp hu
    simp [hc0]

/-- Subtracting all `D`-variable profile parts (`1 ≤ D`) from a polynomial `P` with
`P.totalDegree ≤ d` and `HasAtMostVars D P` leaves a polynomial involving at most `D - 1` distinct
variables per monomial. -/
theorem hasAtMostVars_sub_sum_polyProfilePart {F : Type*} [CommRing F] {n d D : ℕ}
    (hD : 1 ≤ D) {P : MvPolynomial (Fin n) F} (hdeg : P.totalDegree ≤ d)
    (hvars : HasAtMostVars D P) :
    HasAtMostVars (D - 1)
      (P - ∑ t ∈ Finset.Icc D d, ∑ s ∈ expProfilesEq D t, polyProfilePart s P) := by
  classical
  rw [hasAtMostVars_iff]
  intro u hu
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hu
  simp_rw [MvPolynomial.coeff_sum, coeff_polyProfilePart] at hu
  by_cases hcard_lt : u.support.card < D
  · omega
  · exfalso; apply hu
    by_cases huP : u ∈ P.support
    · have hcard_eq : u.support.card = D :=
        le_antisymm (hasAtMostVars_iff.mp hvars u huP) (by omega)
      let t₀ := u.sum fun _ e ↦ e
      have ht₀_le : t₀ ≤ d := (MvPolynomial.le_totalDegree huP).trans hdeg
      have hD_le_t₀ : D ≤ t₀ := by
        rw [← hcard_eq, Finset.card_eq_sum_ones]; dsimp only [t₀]; rw [Finsupp.sum]
        exact Finset.sum_le_sum fun i hi ↦
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      obtain ⟨s₀, hs₀_prof, hs₀_match⟩ := exists_isExpProfile_matchesProfile D u hcard_eq
      have hs₀_sum : ∑ j : Fin D, s₀ j = t₀ := (sum_of_matchesProfile hs₀_match).symm
      rw [Finset.sum_eq_single t₀, Finset.sum_eq_single s₀]
      · simp [hs₀_match]
      · intro s hs hne
        rw [ite_eq_right_iff]; intro hm
        exact (hne (matchesProfile_unique (mem_expProfilesEq_iff.mp hs).1 hs₀_prof
          hm hs₀_match)).elim
      · intro hnot; exact (hnot (mem_expProfilesEq_iff.mpr ⟨hs₀_prof, hs₀_sum⟩)).elim
      · intro t _ hne
        refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun hm ↦ ?_
        exact (hne ((mem_expProfilesEq_iff.mp hs).2.symm.trans
          (sum_of_matchesProfile hm).symm)).elim
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hD_le_t₀, ht₀_le⟩)).elim
    · have hc0 : P.coeff u = 0 := MvPolynomial.notMem_support_iff.mp huP
      simp [hc0]

end ProfileParts

/-! ### Stabilizer subgroup, profile tensor, and symmetric multilinear form -/

section ProfileTensor

/-- Cardinality of the permutation stabilizer `{τ ∈ S_D | s ∘ τ = s}` of an exponent profile `s`. -/
def profileStabCard {D : ℕ} (s : Fin D → ℕ) : ℕ :=
  (Finset.univ.filter (fun τ : Equiv.Perm (Fin D) ↦ s ∘ τ = s)).card

private def profileStabSubgroup {D : ℕ} (s : Fin D → ℕ) : Subgroup (Equiv.Perm (Fin D)) where
  carrier := {τ | s ∘ τ = s}
  mul_mem' {τ₁ τ₂} h₁ h₂ := by
    change s ∘ (τ₁ * τ₂) = s
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h₁, h₂]
  one_mem' := rfl
  inv_mem' {τ} h := by
    change s ∘ τ.symm = s
    funext j
    have hj := congrFun h (τ.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj.symm

/-- By Lagrange's theorem, `profileStabCard s` divides `D!`. -/
theorem profileStabCard_dvd_factorial {D : ℕ} (s : Fin D → ℕ) :
    profileStabCard s ∣ D.factorial := by
  classical
  have hcard : profileStabCard s = Fintype.card (profileStabSubgroup s) := by
    rw [profileStabCard]
    exact (Fintype.card_of_subtype
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin D) ↦ s ∘ τ = s))
      (fun τ ↦ by change _ ↔ s ∘ τ = s; simp)).symm
  have hperm : Fintype.card (Equiv.Perm (Fin D)) = D.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard, ← hperm]
  simpa only [Nat.card_eq_fintype_card] using
    Subgroup.card_subgroup_dvd_card (profileStabSubgroup s)

/-- When `p` is prime and `D < p`, `(profileStabCard s : ZMod p) ≠ 0`. -/
theorem profileStabCard_cast_ne_zero {p D : ℕ} [Fact p.Prime] (hDp : D < p) (s : Fin D → ℕ) :
    (profileStabCard s : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ profileStabCard s := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hfac : p ∣ D.factorial := dvd_trans hdvd (profileStabCard_dvd_factorial s)
  have hle : p ≤ D := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hfac
  omega

/-- Order-`D` tensor underlying `polyProfilePart s P`, invariant under `Stab(s)` (`main.tex`,
lines 811–813). -/
noncomputable def profileTensor {F : Type*} [Field F] {n D : ℕ} (s : Fin D → ℕ)
    (P : MvPolynomial (Fin n) F) : (Fin D → Fin n) → F := fun idx ↦
  if Function.Injective idx then
    (profileStabCard s : F)⁻¹ * P.coeff (∑ j : Fin D, Finsupp.single (idx j) (s j))
  else 0

lemma profileTensor_def {F : Type*} [Field F] {n D : ℕ} (s : Fin D → ℕ)
    (P : MvPolynomial (Fin n) F) (idx : Fin D → Fin n) :
    profileTensor s P idx =
      if Function.Injective idx then
        (profileStabCard s : F)⁻¹ * P.coeff (∑ j : Fin D, Finsupp.single (idx j) (s j))
      else 0 := by rfl

lemma profileTensor_comp_perm {F : Type*} [Field F] {n D : ℕ} (s : Fin D → ℕ)
    (P : MvPolynomial (Fin n) F) {τ : Equiv.Perm (Fin D)} (hτ : s ∘ τ = s)
    (idx : Fin D → Fin n) :
    profileTensor s P (idx ∘ τ) = profileTensor s P idx := by
  have hinj : Function.Injective (idx ∘ τ) ↔ Function.Injective idx :=
    ⟨fun h a b hab ↦ τ.symm.injective (h (by simpa using hab)), fun h ↦ h.comp τ.injective⟩
  have hsum : (∑ j : Fin D, Finsupp.single (idx (τ j)) (s j)) =
      ∑ j : Fin D, Finsupp.single (idx j) (s j) := by
    conv_lhs => arg 2; ext j; rw [← congrFun hτ j]
    exact Equiv.sum_comp τ (fun j ↦ Finsupp.single (idx j) (s j))
  simp [profileTensor_def, hinj, Function.comp_apply, hsum]

/-- Order-`D` multilinear form $m_s$ associated with `profileTensor s P` (`main.tex`, line 813). -/
noncomputable def profileMultilinear {F : Type*} [Field F] {n D : ℕ} (s : Fin D → ℕ)
    (P : MvPolynomial (Fin n) F) : MultilinearMap (RingHom.id F) (fun _ : Fin D ↦ Fin n → F) F :=
  TensorRank.toMultilinearMap (profileTensor s P)

lemma profileMultilinear_def {F : Type*} [Field F] {n D : ℕ} (s : Fin D → ℕ)
    (P : MvPolynomial (Fin n) F) :
    profileMultilinear s P = TensorRank.toMultilinearMap (profileTensor s P) := by rfl

/-- `profileMultilinear s P` is symmetric under every permutation `τ` satisfying `s ∘ τ = s`. -/
theorem profileMultilinear_comp_perm {F : Type*} [Field F] {n D : ℕ} (s : Fin D → ℕ)
    (P : MvPolynomial (Fin n) F) {τ : Equiv.Perm (Fin D)} (hτ : s ∘ τ = s)
    (z : Fin D → Fin n → F) :
    profileMultilinear s P (z ∘ τ) = profileMultilinear s P z := by
  rw [profileMultilinear_def, TensorRank.toMultilinearMap_apply, TensorRank.toMultilinearMap_apply]
  let e : (Fin D → Fin n) ≃ (Fin D → Fin n) :=
    ⟨(· ∘ τ), (· ∘ τ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun idx _ ↦ congrArg₂ (· * ·)
    (profileTensor_comp_perm s P hτ idx)
    (Equiv.prod_comp τ (fun j ↦ z j (idx j)))

/-- Polynomial obtained from an order-`D` tensor `T` by substituting `(X^{s_1}, ..., X^{s_D})`. -/
noncomputable def tensorPowPoly {F : Type*} [CommSemiring F] {n D : ℕ} (s : Fin D → ℕ)
    (T : (Fin D → Fin n) → F) : MvPolynomial (Fin n) F :=
  ∑ idx : Fin D → Fin n,
    MvPolynomial.C (T idx) * ∏ j : Fin D, (MvPolynomial.X (idx j) : MvPolynomial (Fin n) F) ^ (s j)

lemma tensorPowPoly_def {F : Type*} [CommSemiring F] {n D : ℕ} (s : Fin D → ℕ)
    (T : (Fin D → Fin n) → F) :
    tensorPowPoly s T = ∑ idx : Fin D → Fin n,
      MvPolynomial.C (T idx) *
        ∏ j : Fin D, (MvPolynomial.X (idx j) : MvPolynomial (Fin n) F) ^ (s j) := by rfl

@[simp] lemma eval_tensorPowPoly {F : Type*} [CommSemiring F] {n D : ℕ} (s : Fin D → ℕ)
    (T : (Fin D → Fin n) → F) (y : Fin n → F) :
    MvPolynomial.eval y (tensorPowPoly s T) =
      TensorRank.toMultilinearMap T (fun j i ↦ (y i) ^ (s j)) := by
  simp [tensorPowPoly_def, TensorRank.toMultilinearMap_apply]

lemma tensorPowPoly_add {F : Type*} [CommSemiring F] {n D : ℕ} (s : Fin D → ℕ)
    (T₁ T₂ : (Fin D → Fin n) → F) :
    tensorPowPoly s (T₁ + T₂) = tensorPowPoly s T₁ + tensorPowPoly s T₂ := by
  simp only [tensorPowPoly_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma tensorPowPoly_neg {F : Type*} [CommRing F] {n D : ℕ} (s : Fin D → ℕ)
    (T : (Fin D → Fin n) → F) :
    tensorPowPoly s (-T) = -tensorPowPoly s T := by
  simp only [tensorPowPoly_def, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

private lemma C_mul_prod_X_pow_eq_monomial {F : Type*} [CommSemiring F] {n : ℕ} {ι : Type*}
    [Fintype ι] (c : F) (g : ι → Fin n) (e : ι → ℕ) :
    MvPolynomial.C c * ∏ j : ι, (MvPolynomial.X (g j) : MvPolynomial (Fin n) F) ^ (e j) =
      MvPolynomial.monomial (∑ j : ι, Finsupp.single (g j) (e j)) c := by
  classical
  have hprod : ∀ A : Finset ι,
      ∏ j ∈ A, (MvPolynomial.X (g j) : MvPolynomial (Fin n) F) ^ (e j) =
        MvPolynomial.monomial (∑ j ∈ A, Finsupp.single (g j) (e j)) 1 := fun A ↦
    Finset.induction_on A (by simp) fun j A hj ih ↦ by
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

/-- Exact polynomial identity reconstructing `polyProfilePart s P` from `profileTensor s P`. -/
theorem tensorPowPoly_profileTensor_eq {F : Type*} [Field F] {n D : ℕ} {s : Fin D → ℕ}
    (hs : IsExpProfile s) (hstab : (profileStabCard s : F) ≠ 0) (P : MvPolynomial (Fin n) F) :
    tensorPowPoly s (profileTensor s P) = polyProfilePart s P := by
  classical
  let Φ : (Fin D → Fin n) → (Fin n →₀ ℕ) := fun idx ↦ ∑ j : Fin D, Finsupp.single (idx j) (s j)
  ext u
  rw [coeff_polyProfilePart, tensorPowPoly_def]
  simp_rw [C_mul_prod_X_pow_eq_monomial]
  rw [MvPolynomial.coeff_sum]
  have hsum : (∑ idx : Fin D → Fin n,
        (MvPolynomial.monomial (Φ idx) (profileTensor s P idx)).coeff u) =
      ∑ idx ∈ Finset.univ.filter (fun idx ↦ Function.Injective idx ∧ Φ idx = u),
        (profileStabCard s : F)⁻¹ * P.coeff u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, profileTensor_def]
    by_cases h1 : Φ idx = u <;> by_cases h2 : Function.Injective idx <;> simp [Φ, h1, h2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  by_cases hm : MatchesProfile s u
  · obtain ⟨g₀, hg₀, rfl⟩ := matchesProfile_iff.mp hm
    have hcard : (Finset.univ.filter (fun idx ↦ Function.Injective idx ∧ Φ idx = Φ g₀)).card =
        profileStabCard s := by
      rw [profileStabCard]
      refine (Finset.card_bij (fun (τ : Equiv.Perm (Fin D)) _ ↦ g₀ ∘ τ) ?_ ?_ ?_).symm
      · intro τ hτ
        have hsτ : s ∘ τ = s := (Finset.mem_filter.mp hτ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀.comp τ.injective, ?_⟩
        dsimp only [Φ, Function.comp_apply]
        conv_lhs => arg 2; ext j; rw [← congrFun hsτ j]
        exact Equiv.sum_comp τ (fun j ↦ Finsupp.single (g₀ j) (s j))
      · intro τ₁ _ τ₂ _ heq
        exact Equiv.ext fun j ↦ hg₀ (congrFun heq j)
      · intro idx hidx
        obtain ⟨hinj, heq⟩ := (Finset.mem_filter.mp hidx).2
        have himg : Finset.univ.image idx = Finset.univ.image g₀ := by
          rw [← support_sum_single_of_pos hinj hs.1, ← support_sum_single_of_pos hg₀ hs.1]
          exact congrArg Finsupp.support heq
        have hex : ∀ j : Fin D, ∃ r : Fin D, g₀ r = idx j := fun j ↦ by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp
            (himg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ j))
          exact ⟨r, hr⟩
        choose f hf using hex
        have hfinj : Function.Injective f := fun j₁ j₂ hfj ↦
          hinj ((hf j₁).symm.trans ((congrArg g₀ hfj).trans (hf j₂)))
        let τ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
        have hsτ : s ∘ τ = s := funext fun j ↦ by
          have hv1 := apply_sum_single_of_injective hinj s j
          have hv2 := apply_sum_single_of_injective hg₀ s (τ j)
          have hgj : g₀ (τ j) = idx j := hf j
          have hΦ : Φ idx (idx j) = Φ g₀ (idx j) := congrArg (· (idx j)) heq
          dsimp only [Φ] at hΦ
          change s (τ j) = s j
          rw [← hv2, hgj, ← hΦ, hv1]
        exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsτ⟩, funext fun j ↦ hf j⟩
    rw [ite_eq_left hm, hcard, ← mul_assoc, mul_inv_cancel₀ hstab, one_mul]
  · rw [ite_eq_right hm]
    have hempty : Finset.univ.filter (fun idx ↦ Function.Injective idx ∧ Φ idx = u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun idx _ ⟨hinj, heq⟩ ↦ hm ⟨idx, hinj, heq.symm⟩
    simp [hempty]

/-- **Symmetric multilinear representation of $P_s$** (`main.tex`, equation (813)). -/
theorem eval_polyProfilePart_eq_profileMultilinear {F : Type*} [Field F] {n D : ℕ}
    {s : Fin D → ℕ} (hs : IsExpProfile s) (hstab : (profileStabCard s : F) ≠ 0)
    (P : MvPolynomial (Fin n) F) (y : Fin n → F) :
    MvPolynomial.eval y (polyProfilePart s P) =
      profileMultilinear s P (fun j i ↦ (y i) ^ (s j)) := by
  rw [← tensorPowPoly_profileTensor_eq hs hstab P, eval_tensorPowPoly, profileMultilinear_def]

end ProfileTensor

/-! ### Diagonal profile polynomials, essential rank, and Lemma 5.2 (`Erk ≤ epr`) -/

section EssentialRank

/-- `V` is a linear combination of monomials `∏_{j=1}^D x_{idx j}^{s_j}` with `idx` non-injective
(`main.tex`, Definition line 805). -/
def IsDiagProfilePoly {F : Type*} [CommSemiring F] {n D : ℕ} (s : Fin D → ℕ)
    (V : MvPolynomial (Fin n) F) : Prop :=
  ∀ u ∈ V.support, ∃ idx : Fin D → Fin n,
    ¬ Function.Injective idx ∧ u = ∑ j : Fin D, Finsupp.single (idx j) (s j)

lemma isDiagProfilePoly_iff {F : Type*} [CommSemiring F] {n D : ℕ} {s : Fin D → ℕ}
    {V : MvPolynomial (Fin n) F} :
    IsDiagProfilePoly s V ↔ ∀ u ∈ V.support, ∃ idx : Fin D → Fin n,
      ¬ Function.Injective idx ∧ u = ∑ j : Fin D, Finsupp.single (idx j) (s j) := Iff.rfl

@[simp] lemma isDiagProfilePoly_zero {F : Type*} [CommSemiring F] {n D : ℕ} (s : Fin D → ℕ) :
    IsDiagProfilePoly s (0 : MvPolynomial (Fin n) F) := fun _ hu ↦ by simp at hu

private lemma sum_single_le_sum {n : ℕ} {ι : Type*} (A : Finset ι) (g : ι → Fin n) (e : ι → ℕ) :
    ((∑ j ∈ A, Finsupp.single (g j) (e j)).sum fun _ v ↦ v) ≤ ∑ j ∈ A, e j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).le.trans ?_
    exact Nat.add_le_add (Finsupp.sum_single_index rfl).le ih

private lemma support_sum_single_subset_image {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Fin n) (e : ι → ℕ) :
    (∑ j : ι, Finsupp.single (g j) (e j)).support ⊆ Finset.univ.image g := by
  intro v hv
  rw [Finsupp.mem_support_iff, finsupp_sum_apply_aux] at hv
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
  by_contra hne; exact hj (Finsupp.single_eq_of_ne (Ne.symm hne))

lemma totalDegree_le_of_isDiagProfilePoly {F : Type*} [CommSemiring F] {n D : ℕ}
    {s : Fin D → ℕ} {V : MvPolynomial (Fin n) F} (hV : IsDiagProfilePoly s V) :
    V.totalDegree ≤ ∑ j : Fin D, s j :=
  Finset.sup_le fun u hu ↦ by
    obtain ⟨idx, _, rfl⟩ := hV u hu
    exact sum_single_le_sum Finset.univ idx s

lemma hasAtMostVars_of_isDiagProfilePoly {F : Type*} [CommSemiring F] {n D : ℕ} (hD : 1 ≤ D)
    {s : Fin D → ℕ} {V : MvPolynomial (Fin n) F} (hV : IsDiagProfilePoly s V) :
    HasAtMostVars (D - 1) V := by
  rw [hasAtMostVars_iff]
  intro u hu
  obtain ⟨idx, hnot_inj, rfl⟩ := hV u hu
  have hsub := support_sum_single_subset_image idx s
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨j₁, j₂, heq_idx, hne_j⟩ := hnot_inj
  have himg_sub : Finset.univ.image idx ⊆ (Finset.univ.erase j₁).image idx := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    by_cases hj : j = j₁
    · subst hj
      exact Finset.mem_image.mpr
        ⟨j₂, Finset.mem_erase.mpr ⟨Ne.symm hne_j, Finset.mem_univ j₂⟩, heq_idx.symm⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
  have hcard_le := (Finset.card_le_card (hsub.trans himg_sub)).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin] at hcard_le
  have := hD
  exact hcard_le

lemma isDiagProfilePoly_tensorPowPoly {F : Type*} [CommRing F] {n D : ℕ} (s : Fin D → ℕ)
    {W : (Fin D → Fin n) → F} (hW : TensorRank.IsDiagSupported W) :
    IsDiagProfilePoly s (tensorPowPoly s W) := by
  intro u hu
  rw [tensorPowPoly_def] at hu
  simp_rw [C_mul_prod_X_pow_eq_monomial] at hu
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hu) with ⟨idx, _, hmem⟩
  have hne : W idx ≠ 0 := fun h0 ↦ by simp [h0] at hmem
  have hnot_inj : ¬ Function.Injective idx := fun hinj ↦
    hne ((TensorRank.isDiagSupported_iff.mp hW) idx hinj)
  have heq : u = ∑ j : Fin D, Finsupp.single (idx j) (s j) := by
    by_contra hne_u
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ (hne_u h.symm).elim] at hmem
    exact hmem rfl
  exact ⟨idx, hnot_inj, heq⟩

/-- **Essential rank of a profile part** (`main.tex`, Definition line 805): minimum of
`polyRank (P_s - V)` over diagonal profile polynomials `V` satisfying `IsDiagProfilePoly s V`. -/
noncomputable def partEssentialRank {F : Type*} [CommRing F] {n D : ℕ} (s : Fin D → ℕ)
    (P_s : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k | ∃ V : MvPolynomial (Fin n) F, IsDiagProfilePoly s V ∧ polyRank (P_s - V) = k}

lemma partEssentialRank_def {F : Type*} [CommRing F] {n D : ℕ} (s : Fin D → ℕ)
    (P_s : MvPolynomial (Fin n) F) :
    partEssentialRank s P_s =
      sInf {k | ∃ V : MvPolynomial (Fin n) F, IsDiagProfilePoly s V ∧ polyRank (P_s - V) = k} := by
  rfl

private lemma tensorPowPoly_of_isPartitionRankOne {F : Type*} [CommSemiring F] {n D : ℕ}
    (hD : 2 ≤ D) {s : Fin D → ℕ} (hs : ∀ j, 1 ≤ s j) {R : (Fin D → Fin n) → F}
    (hR : PaperLib.Function.IsPartitionRankOne R) :
    ∃ Q R' : MvPolynomial (Fin n) F,
      tensorPowPoly s R = Q * R' ∧
        Q.totalDegree < ∑ j : Fin D, s j ∧ R'.totalDegree < ∑ j : Fin D, s j ∧
        Q.totalDegree + R'.totalDegree ≤ ∑ j : Fin D, s j ∧
        HasAtMostVars (D - 1) Q ∧ HasAtMostVars (D - 1) R' := by
  classical
  obtain ⟨I, hI_ne, hI_proper, a, b, hfac⟩ := TensorRank.isPartitionRankOne_fin_iff.mp hR
  have hIc_ne : Iᶜ.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at he
    exact hI_proper he
  let Q : MvPolynomial (Fin n) F := ∑ u : ∀ j : I, Fin n,
    MvPolynomial.C (a u) * ∏ j : I, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F) ^ (s j.1)
  let R' : MvPolynomial (Fin n) F := ∑ v : ∀ j : ↥Iᶜ, Fin n,
    MvPolynomial.C (b v) * ∏ j : ↥Iᶜ, (MvPolynomial.X (v j) : MvPolynomial (Fin n) F) ^ (s j.1)
  have hQ_deg : Q.totalDegree ≤ ∑ j ∈ I, s j := by
    dsimp only [Q]; simp_rw [C_mul_prod_X_pow_eq_monomial]
    refine MvPolynomial.totalDegree_finsetSum_le fun u _ ↦ Finset.sup_le fun w hw ↦ ?_
    have hw_eq : w = ∑ j : I, Finsupp.single (u j) (s j.1) := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hw
      exact hw rfl
    rw [hw_eq]
    exact (sum_single_le_sum Finset.univ u (fun j : I ↦ s j.1)).trans_eq (Finset.sum_coe_sort I s)
  have hR'_deg : R'.totalDegree ≤ ∑ j ∈ Iᶜ, s j := by
    dsimp only [R']; simp_rw [C_mul_prod_X_pow_eq_monomial]
    refine MvPolynomial.totalDegree_finsetSum_le fun v _ ↦ Finset.sup_le fun w hw ↦ ?_
    have hw_eq : w = ∑ j : ↥Iᶜ, Finsupp.single (v j) (s j.1) := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hw
      exact hw rfl
    rw [hw_eq]
    exact (sum_single_le_sum Finset.univ v (fun j : ↥Iᶜ ↦ s j.1)).trans_eq
      (Finset.sum_coe_sort Iᶜ s)
  have hsum_split : (∑ j ∈ I, s j) + (∑ j ∈ Iᶜ, s j) = ∑ j : Fin D, s j :=
    Finset.sum_add_sum_compl I s
  have hI_pos : 0 < ∑ j ∈ I, s j := by
    obtain ⟨j₀, hj₀⟩ := hI_ne
    exact lt_of_lt_of_le (hs j₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)
  have hIc_pos : 0 < ∑ j ∈ Iᶜ, s j := by
    obtain ⟨j₁, hj₁⟩ := hIc_ne
    exact lt_of_lt_of_le (hs j₁) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₁)
  have hI_card : I.card ≤ D - 1 := by
    have hc := Finset.card_add_card_compl I
    have hpos := hIc_ne.card_pos
    rw [Fintype.card_fin] at hc; omega
  have hIc_card : Iᶜ.card ≤ D - 1 := by
    have hc := Finset.card_add_card_compl I
    have hpos := hI_ne.card_pos
    rw [Fintype.card_fin] at hc; omega
  have hQ_vars : HasAtMostVars (D - 1) Q := by
    rw [hasAtMostVars_iff]; intro w hw
    dsimp only [Q] at hw; simp_rw [C_mul_prod_X_pow_eq_monomial] at hw
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hw) with ⟨u, _, hwu⟩
    have hw_eq : w = ∑ j : I, Finsupp.single (u j) (s j.1) := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hwu
      exact hwu rfl
    rw [hw_eq]
    exact (Finset.card_le_card (support_sum_single_subset_image u (fun j : I ↦ s j.1))).trans
      (Finset.card_image_le.trans (by simpa using hI_card))
  have hR'_vars : HasAtMostVars (D - 1) R' := by
    rw [hasAtMostVars_iff]; intro w hw
    dsimp only [R'] at hw; simp_rw [C_mul_prod_X_pow_eq_monomial] at hw
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hw) with ⟨v, _, hwv⟩
    have hw_eq : w = ∑ j : ↥Iᶜ, Finsupp.single (v j) (s j.1) := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hwv
      exact hwv rfl
    rw [hw_eq]
    exact (Finset.card_le_card (support_sum_single_subset_image v (fun j : ↥Iᶜ ↦ s j.1))).trans
      (Finset.card_image_le.trans (by simpa using hIc_card))
  have hmul_eq : tensorPowPoly s R = Q * R' := by
    let split : (Fin D → Fin n) ≃ (∀ _ : I, Fin n) × (∀ _ : ↥Iᶜ, Fin n) :=
      { toFun := fun idx ↦ (fun j ↦ idx j.1, fun j ↦ idx j.1)
        invFun := fun p j ↦ if hj : j ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
        left_inv := fun idx ↦ funext fun j ↦ by by_cases hj : j ∈ I <;> simp [hj]
        right_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.2])
          (funext fun j ↦ by simp [Finset.mem_compl.mp j.2]) }
    rw [tensorPowPoly_def, ← split.symm.sum_comp, Fintype.sum_prod_type]
    dsimp only [Q, R']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hRuv : R (split.symm (u, v)) = a u * b v := by
      have hf := hfac (split.symm (u, v))
      have h1 : (fun j : I ↦ split.symm (u, v) j.1) = u :=
        congrArg Prod.fst (split.right_inv (u, v))
      have h2 : (fun j : ↥Iᶜ ↦ split.symm (u, v) j.1) = v :=
        congrArg Prod.snd (split.right_inv (u, v))
      simpa only [h1, h2] using hf
    have hprod_uv : (∏ j : Fin D,
          (MvPolynomial.X (split.symm (u, v) j) : MvPolynomial (Fin n) F) ^ (s j)) =
        (∏ j : I, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F) ^ (s j.1)) *
          (∏ j : ↥Iᶜ, (MvPolynomial.X (v j) : MvPolynomial (Fin n) F) ^ (s j.1)) := by
      rw [← Finset.prod_mul_prod_compl I]
      congr 1
      · rw [← Finset.prod_coe_sort I]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [split, j.2]
      · rw [← Finset.prod_coe_sort Iᶜ]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [split, Finset.mem_compl.mp j.2]
    rw [hRuv, map_mul, hprod_uv]
    ring
  refine ⟨Q, R', hmul_eq, by omega, by omega, by omega, hQ_vars, hR'_vars⟩

/-- **`< D`-variable factor decomposition from essential partition rank** (`main.tex`, proof of
Lemma line 819 and Case 1 lines 865–876): if `essentialPartitionRank (profileTensor s P) ≤ κ`
(`2 ≤ D`), then `polyProfilePart s P = V + ∑ i : Fin κ, Q i * R i` where `V`, `Q i`, and `R i` all
involve at most `D - 1` distinct variables per monomial and `deg Q_i, deg R_i < ∑ j, s j`. -/
theorem exists_diag_and_factors_of_essentialPartitionRank_le {F : Type*} [Field F] {n D : ℕ}
    (hD : 2 ≤ D) {s : Fin D → ℕ} (hs : IsExpProfile s)
    (hstab : (profileStabCard s : F) ≠ 0) (P : MvPolynomial (Fin n) F) {κ : ℕ}
    (hepr : TensorRank.essentialPartitionRank (profileTensor s P) ≤ κ) :
    ∃ (V : MvPolynomial (Fin n) F) (Q R : Fin κ → MvPolynomial (Fin n) F),
      polyProfilePart s P = V + ∑ i : Fin κ, Q i * R i ∧
        IsDiagProfilePoly s V ∧ V.totalDegree ≤ ∑ j : Fin D, s j ∧
        HasAtMostVars (D - 1) V ∧
        (∀ i : Fin κ, (Q i).totalDegree < ∑ j : Fin D, s j) ∧
        (∀ i : Fin κ, (R i).totalDegree < ∑ j : Fin D, s j) ∧
        (∀ i : Fin κ, (Q i).totalDegree + (R i).totalDegree ≤ ∑ j : Fin D, s j) ∧
        (∀ i : Fin κ, HasAtMostVars (D - 1) (Q i)) ∧
        (∀ i : Fin κ, HasAtMostVars (D - 1) (R i)) := by
  obtain ⟨W, hW_diag, hpr⟩ := TensorRank.essentialPartitionRank_le_iff.mp hepr
  have hcard : 2 ≤ Fintype.card (Fin D) := by simpa using hD
  obtain ⟨f, hf_one, hsum_T⟩ :=
    (TensorRank.hasPartitionRankLe_fin_iff hD).mp
      ((PaperLib.Function.partitionRank_le_iff hcard).mp hpr)
  choose Q R hQR using fun i : Fin κ ↦ tensorPowPoly_of_isPartitionRankOne hD hs.1 (hf_one i)
  let V : MvPolynomial (Fin n) F := tensorPowPoly s (-W)
  have hW_neg : TensorRank.IsDiagSupported (-W) :=
    TensorRank.isDiagSupported_iff.mpr fun idx hinj ↦ by
      simp [(TensorRank.isDiagSupported_iff.mp hW_diag) idx hinj]
  have hV_diag : IsDiagProfilePoly s V := isDiagProfilePoly_tensorPowPoly s hW_neg
  have hsum_poly : tensorPowPoly s (profileTensor s P + W) = ∑ i : Fin κ, Q i * R i := by
    rw [hsum_T]
    have haux : ∀ A : Finset (Fin κ),
        tensorPowPoly s (∑ i ∈ A, f i) = ∑ i ∈ A, tensorPowPoly s (f i) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [tensorPowPoly_def]
      | insert i A hi ih => rw [Finset.sum_insert hi, tensorPowPoly_add, ih, Finset.sum_insert hi]
    rw [haux Finset.univ]
    exact Finset.sum_congr rfl fun i _ ↦ (hQR i).1
  have hPs_eq : polyProfilePart s P = V + ∑ i : Fin κ, Q i * R i := by
    rw [← tensorPowPoly_profileTensor_eq hs hstab P, ← hsum_poly]
    dsimp only [V]
    rw [tensorPowPoly_add, tensorPowPoly_neg]
    ring
  exact ⟨V, Q, R, hPs_eq, hV_diag, totalDegree_le_of_isDiagProfilePoly hV_diag,
    hasAtMostVars_of_isDiagProfilePoly (by omega) hV_diag,
    fun i ↦ (hQR i).2.1, fun i ↦ (hQR i).2.2.1, fun i ↦ (hQR i).2.2.2.1,
    fun i ↦ (hQR i).2.2.2.2.1, fun i ↦ (hQR i).2.2.2.2.2⟩

/-- **Lemma (`Erk is at most epr`, `main.tex`, line 819)**: for `2 ≤ D`, sorted profile `s`,
invertible `profileStabCard s`, and `polyProfilePart s P ≠ 0`,
`partEssentialRank s (polyProfilePart s P) ≤ essentialPartitionRank (profileTensor s P)`. -/
theorem partEssentialRank_le_essentialPartitionRank {F : Type*} [Field F] {n D : ℕ}
    (hD : 2 ≤ D) {s : Fin D → ℕ} (hs : IsExpProfile s)
    (hstab : (profileStabCard s : F) ≠ 0) {P : MvPolynomial (Fin n) F}
    (hne : polyProfilePart s P ≠ 0) :
    partEssentialRank s (polyProfilePart s P) ≤
      TensorRank.essentialPartitionRank (profileTensor s P) := by
  let κ := TensorRank.essentialPartitionRank (profileTensor s P)
  obtain ⟨V, Q, R, hEq, hV_diag, hV_deg, hV_vars, hQ_lt, hR_lt, hQR_le, _, _⟩ :=
    exists_diag_and_factors_of_essentialPartitionRank_le hD hs hstab P (le_refl κ)
  set t := ∑ j : Fin D, s j
  have ht2 : 2 ≤ t := by
    have hcard : D ≤ t := by
      dsimp only [t]
      calc D = ∑ _j : Fin D, 1 := by simp
        _ ≤ ∑ j : Fin D, s j := Finset.sum_le_sum fun j _ ↦ hs.1 j
    omega
  have hsub_eq : polyProfilePart s P - V = ∑ i : Fin κ, Q i * R i := by
    rw [hEq, add_sub_cancel_left]
  have hdeg_eq : (polyProfilePart s P - V).totalDegree = t := by
    refine le_antisymm ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le (totalDegree_polyProfilePart_le s P) hV_deg)) ?_
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
    have hu_match := ((mem_support_polyProfilePart_iff s P u).mp hu).2
    have hu_card : u.support.card = D := card_support_of_matchesProfile hs.1 hu_match
    have hu_notV : u ∉ V.support := fun huV ↦ by
      have hle := hasAtMostVars_iff.mp hV_vars u huV
      omega
    have hu_sub : u ∈ (polyProfilePart s P - V).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
        MvPolynomial.notMem_support_iff.mp hu_notV, sub_zero]
      exact MvPolynomial.mem_support_iff.mp hu
    dsimp only [t]
    rw [← sum_of_matchesProfile hu_match]
    exact MvPolynomial.le_totalDegree hu_sub
  have hrk_le : polyRank (polyProfilePart s P - V) ≤ κ := by
    rw [polyRank_def, hdeg_eq, polyRankDeg_le_iff (hdeg_eq ▸ le_rfl),
      hasPolyRankDegLe_iff_of_two_le ht2]
    exact ⟨Q, R, hQ_lt, hR_lt, hQR_le, hsub_eq⟩
  rw [partEssentialRank_def]
  exact (Nat.sInf_le (s := {k | ∃ V : MvPolynomial (Fin n) F,
    IsDiagProfilePoly s V ∧ polyRank (polyProfilePart s P - V) = k}) ⟨V, hV_diag, rfl⟩).trans hrk_le

end EssentialRank

end Papers.arxiv_2209_04932
