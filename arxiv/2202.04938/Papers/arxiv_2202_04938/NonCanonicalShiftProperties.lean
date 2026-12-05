module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Papers.arxiv_2202_04938.CounterExamples
public import Papers.arxiv_2202_04938.NonCanonicalShift

/-!
# Properties of the Non-Canonical $\beta$-Shift: SFT, Codedness, Entropy, and Word Counts

Formalizes the structural properties of $S_\beta'$ in the second half of Section 6
(`\label{Sec : NonCanonicalShift}`) of Charlier–Cisternino–Stipulanti:
- Failure of finite-type and codedness for $S_\varphi'$ with minimal forbidden factors $110^*1$
  (Example 6, `paper.tex:655-663`).
- Topological entropy $\log \beta$ for $S_\beta'$ and $S_\beta$
  (`\label{pro : SimpleParryDominantRoot}`).
- Word-count relation $U'(i + n) = U(i + n) + U'(i)$ for simple Parry bases (`paper.tex:693-704`).

## Main declarations

- `IsCodedSubshift`, `oneOneZerosOne_notMem_prefixLanguage`,
  `proper_infix_oneOneZerosOne_mem_prefixLanguage`, `not_nonCanonicalPhi_isOfFiniteType`,
  `not_exists_finset_forbiddenFactors_nonCanonicalPhi`, `not_nonCanonicalPhi_isCodedSubshift`:
  minimal forbidden factors $110^*1$ and failure of SFT and codedness for $S_\varphi'$.
- `ncard_oneSidedWordSet_nonCanonicalBetaShift`, `pro_nonCanonicalBetaShift_entropy`,
  `pro_nonCanonicalBetaShift_coverEntropy`, `pro_canonicalBetaShift_coverEntropy`: entropy
  $\log \beta$ (`\label{pro : SimpleParryDominantRoot}`).
- `simpleParry_bertrandSeq_add_eq`: $U'(i + n) = U(i + n) + U'(i)$ for simple Parry numbers.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 6
(lines 655–704).

-/

public section

namespace Papers.arxiv_2202_04938

section CodedSubshiftAndPhiExample

open SymbolicDynamics.FullShift
open scoped Computability

/-- A one-sided configuration set `S ⊆ ℕ → A` is **coded** if there exists a prefix-free code
`Y : Language A` such that `prefixLanguage S` equals `{u | ∃ w ∈ Y∗, u <:+: w}`. -/
def IsCodedSubshift {A : Type*} (S : Set (ℕ → A)) : Prop :=
  ∃ Y : Language A, InformationTheory.IsPrefixFree Y ∧
    prefixLanguage S = {u : List A | ∃ w ∈ Y∗, u <:+: w}

/-- Definitional unfolding for `IsCodedSubshift`. -/
lemma isCodedSubshift_def {A : Type*} (S : Set (ℕ → A)) :
    IsCodedSubshift S =
      ∃ Y : Language A, InformationTheory.IsPrefixFree Y ∧
        prefixLanguage S = {u : List A | ∃ w ∈ Y∗, u <:+: w} := by rfl

/-- Membership characterization for `IsCodedSubshift`. -/
@[simp] lemma isCodedSubshift_iff {A : Type*} {S : Set (ℕ → A)} :
    IsCodedSubshift S ↔
      ∃ Y : Language A, InformationTheory.IsPrefixFree Y ∧
        prefixLanguage S = {u : List A | ∃ w ∈ Y∗, u <:+: w} := by rfl

/-- For any `shift 1`-invariant configuration set `S ⊆ ℕ → A`, `prefixLanguage S` equals the
factor language of `prefixLanguage S`. -/
theorem prefixLanguage_eq_factors_of_mapsTo {A : Type*} {S : Set (ℕ → A)}
    (hmaps : Set.MapsTo (shift (1 : ℕ)) S S) :
    prefixLanguage S = {u : List A | ∃ w ∈ prefixLanguage S, u <:+: w} := by
  refine Set.ext fun u ↦ ⟨fun hu ↦ ⟨u, hu, List.infix_refl u⟩, fun ⟨w, hw, s, t, hst⟩ ↦ ?_⟩
  obtain ⟨y, hy, hyw⟩ := mem_prefixLanguage_iff.mp hw
  refine mem_prefixLanguage_iff.mpr
    ⟨shift s.length y, mapsTo_shift_of_mapsTo_one hmaps s.length hy,
      List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
  rw [length_prefixWord] at hj
  have hlen : w.length = s.length + (u.length + t.length) := by rw [← hst]; simp
  have hl1 : s.length + j < (prefixWord y w.length).length := by
    rw [length_prefixWord, hlen]; omega
  have hst' : prefixWord y w.length = s ++ (u ++ t) := by
    simpa only [List.append_assoc] using hyw.trans hst.symm
  have hget := congrArg (fun l : List A ↦ l[s.length + j]?) hst'
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem (by simp; omega),
    getElem_prefixWord _ _ _ hl1] at hget
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem_append_left hj, Option.some.injEq] at hget
  rw [getElem_prefixWord _ _ _ (by simp [hj]), shift_apply, hget]

private lemma floor_goldenRatio_eq_one : Nat.floor Real.goldenRatio = 1 :=
  (Nat.floor_eq_iff (zero_le_one.trans Real.one_lt_goldenRatio.le)).mpr
    ⟨by exact_mod_cast Real.one_lt_goldenRatio.le, by exact_mod_cast Real.goldenRatio_lt_two⟩

private lemma val_one_phi : (1 : Fin (Nat.floor Real.goldenRatio + 1)).val = 1 := by
  rw [Fin.val_one', floor_goldenRatio_eq_one]

private lemma phi_fin_lt_two (x : Fin (Nat.floor Real.goldenRatio + 1)) : x.1 < 2 := by
  have hfl := floor_goldenRatio_eq_one; have := x.2; omega

/-- The minimal forbidden word $1 1 0^k 1$ (`k : ℕ`) of `nonCanonicalBetaShift Real.goldenRatio`.
-/
noncomputable def oneOneZerosOne (k : ℕ) : List (Fin (Nat.floor Real.goldenRatio + 1)) :=
  1 :: 1 :: (List.replicate k 0 ++ [1])

private lemma length_oneOneZerosOne (k : ℕ) : (oneOneZerosOne k).length = k + 3 := by
  simp [oneOneZerosOne]

private lemma getElem_oneOneZerosOne_val {k m : ℕ} (hm : m < (oneOneZerosOne k).length) :
    ((oneOneZerosOne k)[m]).1 = if m = 0 ∨ m = 1 ∨ m = k + 2 then 1 else 0 := by
  have hmk : m < k + 3 := by simp [oneOneZerosOne] at hm; omega
  match m with
  | 0 => exact val_one_phi
  | 1 => exact val_one_phi
  | r + 2 =>
    change ((List.replicate k (0 : Fin (Nat.floor Real.goldenRatio + 1)) ++ [1])[r]'(by
      simp; omega)).1 = _
    by_cases hrk : r < k
    · rw [List.getElem_append_left (by simp [hrk]), List.getElem_replicate, Fin.val_zero,
        ite_eq_right (by omega)]
    · obtain rfl : r = k := by omega
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton]
      rw [val_one_phi]; simp

/-- Every word `oneOneZerosOne k` (`110^k1`) is forbidden in
`nonCanonicalBetaShift Real.goldenRatio`. -/
theorem oneOneZerosOne_notMem_prefixLanguage (k : ℕ) :
    oneOneZerosOne k ∉
      prefixLanguage
        (nonCanonicalBetaShift Real.goldenRatio :
          Set (ℕ → Fin (Nat.floor Real.goldenRatio + 1))) := by
  rw [mem_prefixLanguage_nonCanonicalBetaShift_iff,
    ← numerationLanguage_nonCanonicalPhiSeq_eq_factors,
    mem_numerationLanguage_nonCanonicalPhiSeq_iff]
  rintro ⟨_, h110⟩
  have hidx : ∀ (m : ℕ) (hm : m < ((oneOneZerosOne k).map Fin.val).length),
      ((oneOneZerosOne k).map Fin.val)[m] =
        if m = 0 ∨ m = 1 ∨ m = k + 2 then 1 else 0 := fun m hm ↦ by
    rw [List.getElem_map, getElem_oneOneZerosOne_val (by simpa using hm)]
  have hm0 : ((oneOneZerosOne k).map Fin.val)[0]'(by simp [length_oneOneZerosOne]) = 1 := by
    rw [hidx]; simp
  have hm1 : ((oneOneZerosOne k).map Fin.val)[1]'(by simp [length_oneOneZerosOne]) = 1 := by
    rw [hidx]; simp
  have hml : ((oneOneZerosOne k).map Fin.val)[k + 2]'(by simp [length_oneOneZerosOne]) = 1 := by
    rw [hidx]; simp
  have h0 := h110 0 (by simp [length_oneOneZerosOne]) hm0 hm1 (k + 2)
    (by simp [length_oneOneZerosOne]) (by omega)
  omega

/-- Every proper factor of `oneOneZerosOne k` belongs to
`prefixLanguage (nonCanonicalBetaShift Real.goldenRatio)` (minimality of `110^*1`). -/
theorem proper_infix_oneOneZerosOne_mem_prefixLanguage {k : ℕ}
    {u : List (Fin (Nat.floor Real.goldenRatio + 1))}
    (hinf : u <:+: oneOneZerosOne k) (hne : u ≠ oneOneZerosOne k) :
    u ∈
      prefixLanguage
        (nonCanonicalBetaShift Real.goldenRatio :
          Set (ℕ → Fin (Nat.floor Real.goldenRatio + 1))) := by
  rw [mem_prefixLanguage_nonCanonicalBetaShift_iff,
    ← numerationLanguage_nonCanonicalPhiSeq_eq_factors,
    mem_numerationLanguage_nonCanonicalPhiSeq_iff]
  obtain ⟨s, t, hst⟩ := hinf
  have hst_ne : s ≠ [] ∨ t ≠ [] := by
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, List.nil_append, List.append_nil] at hst; exact hne hst
  have hlen : s.length + u.length + t.length = k + 3 := by
    have := congrArg List.length hst; simp [length_oneOneZerosOne] at this; omega
  have hidx : ∀ (i : ℕ) (hi : i < u.length),
      (u[i]).1 = if s.length + i = 0 ∨ s.length + i = 1 ∨ s.length + i = k + 2 then 1 else 0 := by
    intro i hi
    have hsi : s.length + i < (oneOneZerosOne k).length := by rw [length_oneOneZerosOne]; omega
    have hst' : s ++ (u ++ t) = oneOneZerosOne k := by simpa only [List.append_assoc] using hst
    have hget := congrArg (fun l : List _ ↦ l[s.length + i]?) hst'
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hsi] at hget
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem_append_left hi, Option.some.injEq] at hget
    rw [hget, getElem_oneOneZerosOne_val hsi]
  refine ⟨fun d hd ↦ ?_, fun p hp hp0 hp1 q hq hpq ↦ ?_⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; have := phi_fin_lt_two x; omega
  · have hp' : p + 1 < u.length := by simpa using hp
    have hq' : q < u.length := by simpa using hq
    rw [List.getElem_map] at hp0 hp1 ⊢
    rw [hidx p (by omega)] at hp0
    rw [hidx (p + 1) (by omega)] at hp1
    rw [hidx q hq']
    have hc0 : s.length + p = 0 ∨ s.length + p = 1 ∨ s.length + p = k + 2 := by
      by_contra h; rw [ite_eq_right h] at hp0; omega
    have hc1 : s.length + (p + 1) = 0 ∨ s.length + (p + 1) = 1 ∨ s.length + (p + 1) = k + 2 := by
      by_contra h; rw [ite_eq_right h] at hp1; omega
    have hs0 : s.length = 0 := by omega
    have ht1 : 1 ≤ t.length := by
      rcases hst_ne with hs | ht
      · exact absurd (List.length_eq_zero_iff.mp hs0) hs
      · exact List.length_pos_of_ne_nil ht
    exact ite_eq_right (by omega)

/-- A binary sequence belongs to `nonCanonicalBetaShift Real.goldenRatio` iff it avoids every
minimal forbidden factor `oneOneZerosOne k` (`k : ℕ`). -/
theorem mem_nonCanonicalBetaShift_goldenRatio_iff
    {w : ℕ → Fin (Nat.floor Real.goldenRatio + 1)} :
    w ∈ nonCanonicalBetaShift Real.goldenRatio ↔
      ∀ k i : ℕ, prefixWord (shift i w) (k + 3) ≠ oneOneZerosOne k := by
  constructor
  · intro hw k i heq
    exact oneOneZerosOne_notMem_prefixLanguage k
      (heq ▸ prefixWord_mem_prefixLanguage
        ((nonCanonicalBetaShift Real.goldenRatio).mapsTo i hw) _)
  · intro hforb
    rw [mem_nonCanonicalBetaShift_iff]
    intro i
    rw [betaExpansion_goldenRatio_one]
    rcases Nat.lt_or_ge (w i).1 1 with h0 | h1
    · exact le_of_lt (toLex_lt_iff.mpr ⟨0, fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _),
        by simpa [shift_apply] using h0⟩)
    · have hw0 : (w i).1 = 1 := by have := phi_fin_lt_two (w i); omega
      rcases Nat.lt_or_ge (w (i + 1)).1 1 with h10 | h11
      · refine le_of_lt (toLex_lt_iff.mpr ⟨1, fun j hj ↦ ?_, by simpa [shift_apply] using h10⟩)
        obtain rfl : j = 0 := by omega
        simpa [shift_apply] using hw0
      · have hw1 : (w (i + 1)).1 = 1 := by have := phi_fin_lt_two (w (i + 1)); omega
        refine le_of_eq (congrArg toLex (funext fun j ↦ ?_))
        match j with
        | 0 => simpa [shift_apply] using hw0
        | 1 => simpa [shift_apply] using hw1
        | k + 2 =>
          simp only [shift_apply, show ¬ k + 2 < 2 by omega, ↓reduceIte]
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            by_contra hne
            have hwk : (w (i + (k + 2))).1 = 1 := by
              have := phi_fin_lt_two (w (i + (k + 2))); omega
            refine hforb k i (List.ext_getElem (by simp [length_oneOneZerosOne]) fun m hm _ ↦ ?_)
            rw [length_prefixWord] at hm
            apply Fin.ext
            rw [getElem_prefixWord _ _ _ (by simp [hm]), shift_apply,
              getElem_oneOneZerosOne_val (by rw [length_oneOneZerosOne]; exact hm)]
            match m with
            | 0 => simpa using hw0
            | 1 => simpa using hw1
            | r + 2 =>
              by_cases hrk : r < k
              · rw [ite_eq_right (by omega), ih r hrk]
              · obtain rfl : r = k := by omega
                rw [ite_eq_left_iff.mpr fun _ ↦ by omega, hwk]

private lemma val_getElem_of_prefixWord_eq_oneOneZerosOne
    {w : ℕ → Fin (Nat.floor Real.goldenRatio + 1)} {k i m : ℕ} (hm : m < k + 3)
    (heq : prefixWord (shift i w) (k + 3) = oneOneZerosOne k) :
    (w (i + m)).1 = if m = 0 ∨ m = 1 ∨ m = k + 2 then 1 else 0 := by
  have hget := congrArg (fun l : List _ ↦ (l[m]?).map Fin.val) heq
  rw [List.getElem?_eq_getElem (by simp [hm]),
    List.getElem?_eq_getElem (by rw [length_oneOneZerosOne]; exact hm),
    getElem_prefixWord _ _ _ (by simp [hm]), shift_apply, Option.map_some, Option.map_some,
    Option.some.injEq, getElem_oneOneZerosOne_val (by rw [length_oneOneZerosOne]; exact hm)] at hget
  exact hget

/-- `nonCanonicalBetaShift Real.goldenRatio` is not a subshift of finite type (`paper.tex:660`).
-/
theorem not_nonCanonicalPhi_isOfFiniteType :
    ¬ (nonCanonicalBetaShift Real.goldenRatio).IsOfFiniteType := by
  rintro ⟨F, hF⟩
  let M : ℕ := (F.biUnion Pattern.support).sup id + 1
  let x : ℕ → Fin (Nat.floor Real.goldenRatio + 1) :=
    fun j ↦ if j = 0 ∨ j = 1 ∨ j = M + 2 then 1 else 0
  have hx_not : x ∉ nonCanonicalBetaShift Real.goldenRatio := fun hx ↦
    (mem_nonCanonicalBetaShift_goldenRatio_iff.mp hx M 0)
      (List.ext_getElem (by simp [length_oneOneZerosOne]) fun m hm _ ↦ Fin.ext <| by
        rw [length_prefixWord] at hm
        rw [getElem_prefixWord _ _ _ (by simp [hm]), shift_zero,
          getElem_oneOneZerosOne_val (by rw [length_oneOneZerosOne]; exact hm)]
        dsimp only [x]; split_ifs
        · exact val_one_phi
        · exact Fin.val_zero _)
  rw [hF, Subshift.mem_ofForbidden_iff] at hx_not
  push Not at hx_not
  obtain ⟨p, hpF, g, hocc⟩ := hx_not
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · let y : ℕ → Fin (Nat.floor Real.goldenRatio + 1) := fun j ↦ if j < 2 then 1 else 0
    have hy_mem : y ∈ nonCanonicalBetaShift Real.goldenRatio :=
      mem_nonCanonicalBetaShift_goldenRatio_iff.mpr fun k i heq ↦ by
        have hget := val_getElem_of_prefixWord_eq_oneOneZerosOne (m := k + 2) (by omega) heq
        dsimp only [y] at hget
        rw [ite_eq_right (by omega), Fin.val_zero, ite_eq_left (by omega)] at hget
        omega
    rw [hF, Subshift.mem_ofForbidden_iff] at hy_mem
    refine hy_mem p (Finset.mem_coe.mpr hpF) 0 fun h hh ↦ ?_
    have hlt : h < M := Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨p, hpF, hh⟩))
    have hxy : y (0 + h) = x (0 + h) := by
      simp only [Nat.zero_add, y, x]; split_ifs <;> first | rfl | omega
    exact hxy.trans (hocc h hh)
  · have hM : 1 ≤ M := Nat.le_add_left 1 _
    have hshift_mem : shift g x ∈ nonCanonicalBetaShift Real.goldenRatio :=
      mem_nonCanonicalBetaShift_goldenRatio_iff.mpr fun k i heq ↦ by
        have h0 := val_getElem_of_prefixWord_eq_oneOneZerosOne (m := 0) (by omega) heq
        have h1 := val_getElem_of_prefixWord_eq_oneOneZerosOne (m := 1) (by omega) heq
        simp only [shift_apply] at h0 h1
        simp only [true_or, or_true, ↓reduceIte] at h0 h1
        have hc0 : g + (i + 0) = 0 ∨ g + (i + 0) = 1 ∨ g + (i + 0) = M + 2 := by
          dsimp only [x] at h0; by_contra h; rw [ite_eq_right h, Fin.val_zero] at h0; omega
        have hc1 : g + (i + 1) = 0 ∨ g + (i + 1) = 1 ∨ g + (i + 1) = M + 2 := by
          dsimp only [x] at h1; by_contra h; rw [ite_eq_right h, Fin.val_zero] at h1; omega
        omega
    rw [hF, Subshift.mem_ofForbidden_iff] at hshift_mem
    exact hshift_mem p (Finset.mem_coe.mpr hpF) 0 fun h hh ↦ by
      simpa [shift_apply] using hocc h hh

private def listPattern {A : Type*} [Inhabited A] (u : List A) : Pattern A ℕ where
  config k := if hk : k < u.length then u[k] else default
  support := Finset.range u.length
  condition k hk := dite_eq_right (by simpa [Finset.mem_range] using hk)

/-- Any `ℕ`-subshift defined by a finite set of forbidden finite words (`paper.tex:655`) is of
finite type (`Subshift.IsOfFiniteType`). -/
theorem isOfFiniteType_of_forbiddenFactors {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {Y : Subshift A ℕ} {X : Finset (List A)}
    (hY : ∀ w : ℕ → A, w ∈ Y ↔ ∀ u ∈ X, ¬ List.IsFactorOfInf u w) : Y.IsOfFiniteType := by
  classical
  refine ⟨X.image listPattern, ?_⟩
  ext w
  rw [Subshift.mem_ofForbidden_iff, hY]
  constructor
  · intro h p hp g hocc
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨u, huX, rfl⟩ := hp
    refine h u huX ⟨g, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    rw [List.length_infSlice] at hk
    rw [List.getElem_infSlice]
    have hmem : k ∈ (listPattern u).support := Finset.mem_range.mpr hk
    simpa [listPattern, hk] using hocc k hmem
  · intro h u huX ⟨g, hg⟩
    refine h (listPattern u) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huX)) g fun k hk ↦ ?_
    have hk' : k < u.length := Finset.mem_range.mp hk
    have hget := congrArg (fun l : List A ↦ l[k]?) hg
    rw [List.getElem?_eq_getElem (by simp [hk']), List.getElem?_eq_getElem hk',
      List.getElem_infSlice, Option.some.injEq] at hget
    simpa [listPattern, hk'] using hget

/-- Word-factor formulation (`paper.tex:655`) of `not_nonCanonicalPhi_isOfFiniteType`: no finite
set of forbidden factors defines `nonCanonicalBetaShift Real.goldenRatio`. -/
theorem not_exists_finset_forbiddenFactors_nonCanonicalPhi :
    ¬ ∃ X : Finset (List (Fin (Nat.floor Real.goldenRatio + 1))),
        ∀ w : ℕ → Fin (Nat.floor Real.goldenRatio + 1),
          w ∈ nonCanonicalBetaShift Real.goldenRatio ↔ ∀ u ∈ X, ¬ List.IsFactorOfInf u w :=
  fun ⟨_, hX⟩ ↦ not_nonCanonicalPhi_isOfFiniteType (isOfFiniteType_of_forbiddenFactors hX)

/-- `nonCanonicalBetaShift Real.goldenRatio` is not a coded subshift (`paper.tex:660-663`). -/
theorem not_nonCanonicalPhi_isCodedSubshift :
    ¬ IsCodedSubshift
        (nonCanonicalBetaShift Real.goldenRatio :
          Set (ℕ → Fin (Nat.floor Real.goldenRatio + 1))) := by
  rintro ⟨Y, _, hY⟩
  have h11_mem : ([1, 1] : List (Fin (Nat.floor Real.goldenRatio + 1))) ∈
      prefixLanguage
        (nonCanonicalBetaShift Real.goldenRatio :
          Set (ℕ → Fin (Nat.floor Real.goldenRatio + 1))) := by
    rw [mem_prefixLanguage_nonCanonicalBetaShift_iff,
      ← numerationLanguage_nonCanonicalPhiSeq_eq_factors,
      mem_numerationLanguage_nonCanonicalPhiSeq_iff]
    refine ⟨fun d hd ↦ ?_, fun p hp _ _ k hk _ ↦ by simp at hp hk; omega⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rw [val_one_phi]
  rw [hY] at h11_mem; obtain ⟨w, hw, x, y, hxy⟩ := h11_mem
  obtain ⟨L, hLflat, hL⟩ := Language.mem_kstar.mp hw
  have hww : w ++ w ∈ Y∗ := Language.mem_kstar.mpr ⟨L ++ L, by rw [List.flatten_append, hLflat],
    fun z hz ↦ (List.mem_append.mp hz).elim (hL z) (hL z)⟩
  have hbad : [1, 1] ++ y ++ x ++ [1, 1] ∈
      prefixLanguage
        (nonCanonicalBetaShift Real.goldenRatio :
          Set (ℕ → Fin (Nat.floor Real.goldenRatio + 1))) := by
    rw [hY]; refine ⟨w ++ w, hww, x, y, ?_⟩; rw [← hxy]; simp only [List.append_assoc]
  rw [mem_prefixLanguage_nonCanonicalBetaShift_iff,
    ← numerationLanguage_nonCanonicalPhiSeq_eq_factors,
    mem_numerationLanguage_nonCanonicalPhiSeq_iff] at hbad
  set u := ([1, 1] ++ y ++ x ++ [1, 1]).map Fin.val
  have hu0 : u[0]'(by simp [u]) = 1 := by rw [List.getElem_map]; exact val_one_phi
  have hu1 : u[1]'(by simp [u]) = 1 := by rw [List.getElem_map]; exact val_one_phi
  have hulast : u[([1, 1] ++ y ++ x).length + 1]'(by simp [u]; omega) = 1 := by
    rw [List.getElem_map]
    simp only [List.getElem_append_right (Nat.le_succ ([1, 1] ++ y ++ x).length),
      Nat.succ_eq_add_one, Nat.add_sub_cancel_left, List.getElem_cons_succ,
      List.getElem_cons_zero]
    exact val_one_phi
  have h0 := hbad.2 0 (by simp [u]) hu0 hu1 (([1, 1] ++ y ++ x).length + 1)
    (by simp [u]; omega) (by simp)
  omega

end CodedSubshiftAndPhiExample

section TopologicalEntropy

open SymbolicDynamics.FullShift

private lemma apply_zero_le_of_toLex_le'' {u v : ℕ → ℕ} (h : toLex u ≤ toLex v) : u 0 ≤ v 0 := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact (congrFun (toLex.injective heq) 0).le
  · obtain ⟨i, hpre, hlt⟩ := toLex_lt_iff.mp hlt
    cases i with | zero => exact hlt.le | succ i => exact (hpre 0 (Nat.succ_pos i)).le

private lemma oneSidedWordSet_eq_prefixBlocks {A : Type*} (Y : Set (ℕ → A)) (i : ℕ) :
    Dynamics.oneSidedWordSet Y i = prefixBlocks Y i := by
  ext w; rw [Dynamics.mem_oneSidedWordSet_iff, mem_prefixBlocks_iff]; simp [funext_iff]

private lemma ncard_oneSidedWordSet_shiftMax {K : ℕ} {a : ℕ → ℕ}
    (ha0 : 1 ≤ a 0) (ha0K : a 0 < K) (hshift : ∀ m ≥ 1, toLex (shift m a) ≤ toLex a)
    {Y : Subshift (Fin K) ℕ}
    (hY : ∀ w : ℕ → Fin K, w ∈ Y ↔ ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex a)
    (i : ℕ) :
    (Dynamics.oneSidedWordSet (Y : Set (ℕ → Fin K)) i).ncard = bertrandSeqOfWord a i := by
  let U := bertrandSeqOfWord a
  have hU := isPositionalNumeration_bertrandSeqOfWord ha0 hshift
  have hNU := numerationLanguage_bertrandSeqOfWord ha0 hshift
  have hbound := alphabetBound_of_satisfiesBertrandRecurrence ha0 hshift
    (satisfiesBertrandRecurrence_bertrandSeqOfWord a)
  have hrep_mem : ∀ m < U i, greedyRepAux U i m ∈ numerationLanguage U := fun m hm ↦ by
    have hpad := greedyRepAux_add_eq_replicate_zero_append hU
      (lt_apply_greedyRepLen hU m) (i - greedyRepLen U m)
    rw [Nat.sub_add_cancel (greedyRepLen_le_of_lt hm)] at hpad
    exact mem_numerationLanguage_iff_exists_replicate.mpr ⟨_, m, hpad.symm⟩
  have hdig_lt : ∀ {m : ℕ} (hm : m < U i) (k : Fin i),
      (greedyRepAux U i m)[k.1]'(by rw [length_greedyRepAux]; exact k.2) < K := fun hm k ↦ by
    have hmem := mem_alphabetSet_of_mem_numerationLanguage hU (hrep_mem _ hm)
      (List.getElem_mem (by rw [length_greedyRepAux]; exact k.2))
    rw [mem_alphabetSet_iff, hbound] at hmem; omega
  have hto_mem : ∀ m : Fin (U i),
      (fun k : Fin i ↦ ⟨(greedyRepAux U i m.1)[k.1]'(by rw [length_greedyRepAux]; exact k.2),
        hdig_lt m.2 k⟩) ∈ Dynamics.oneSidedWordSet (Y : Set (ℕ → Fin K)) i := fun m ↦ by
    have hfac := hrep_mem m.1 m.2; rw [hNU, mem_infSetFactors_iff] at hfac
    obtain ⟨x, hx, r, hr⟩ := hfac
    let y : ℕ → Fin K := fun n ↦ ⟨shift r x n,
      lt_of_le_of_lt (apply_zero_le_of_toLex_le'' (hx (r + n))) ha0K⟩
    refine Dynamics.mem_oneSidedWordSet_iff.mpr ⟨y, (hY y).mpr fun j ↦ by
      rw [show (shift j fun k ↦ (y k).1) = shift (r + j) x by
        ext k; simp [y, shift_apply, Nat.add_assoc]]
      exact hx (r + j), fun k ↦ Fin.ext ?_⟩
    have hget := congrArg (fun l : List ℕ ↦ l[k.1]?) hr
    rw [List.getElem?_eq_getElem (by rw [List.length_infSlice, length_greedyRepAux]; exact k.2),
      List.getElem?_eq_getElem (by rw [length_greedyRepAux]; exact k.2),
      List.getElem_infSlice, Option.some.injEq] at hget
    simpa [y, shift_apply] using hget
  have hinv_spec : ∀ v : Dynamics.oneSidedWordSet (Y : Set (ℕ → Fin K)) i,
      evalDigits U (List.ofFn fun k : Fin i ↦ (v.1 k).1) < U i ∧
        (List.ofFn fun k : Fin i ↦ (v.1 k).1) =
          greedyRepAux U i (evalDigits U (List.ofFn fun k : Fin i ↦ (v.1 k).1)) := fun v ↦ by
    let u : List ℕ := List.ofFn fun k : Fin i ↦ (v.1 k).1
    obtain ⟨y, hy, hyw⟩ := Dynamics.mem_oneSidedWordSet_iff.mp v.2
    have hu_fac : u ∈ infSetFactors {w : ℕ → ℕ | ∀ j : ℕ, toLex (shift j w) ≤ toLex a} := by
      refine mem_infSetFactors_iff.mpr ⟨fun n ↦ (y n).1, (hY y).mp hy, 0, ?_⟩
      rw [List.infSlice_zero_left, List.infPrefix_eq_ofFn]
      exact List.ext_getElem (by simp [u]) fun j hj _ ↦ by
        simp [u, hyw ⟨j, by simpa [u] using hj⟩]
    rw [← hNU, numerationLanguage_eq hU] at hu_fac
    exact ⟨by simpa [u] using hu_fac.1,
      by simpa [u] using greedyRepAux_unique hU (fun k _ hk ↦ hu_fac.2 k hk)⟩
  let e : Fin (U i) ≃ ↑(Dynamics.oneSidedWordSet (Y : Set (ℕ → Fin K)) i) :=
    { toFun := fun m ↦ ⟨_, hto_mem m⟩
      invFun := fun v ↦ ⟨evalDigits U (List.ofFn fun k : Fin i ↦ (v.1 k).1), (hinv_spec v).1⟩
      left_inv := fun m ↦ Fin.ext <| by
        have hlist : List.ofFn (fun k : Fin i ↦ (greedyRepAux U i m.1)[k.1]'(by
            rw [length_greedyRepAux]; exact k.2)) = greedyRepAux U i m.1 :=
          List.ext_getElem (by simp) fun j _ _ ↦ by simp
        dsimp only; rw [hlist, evalDigits_greedyRepAux hU m.2]
      right_inv := fun v ↦ Subtype.ext (funext fun k ↦ Fin.ext <| by
        have hget := congrArg (fun l : List ℕ ↦ l[k.1]?) (hinv_spec v).2
        rw [List.getElem?_eq_getElem (by simp),
          List.getElem?_eq_getElem (by rw [length_greedyRepAux]; exact k.2),
          List.getElem_ofFn, Option.some.injEq] at hget
        exact hget.symm) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_fin]

/-- Length-`i` factor count of `nonCanonicalBetaShift β` for an associated Bertrand system `U`. -/
theorem ncard_oneSidedWordSet_nonCanonicalBetaShift_of_bertrand {β : ℝ} (hβ : 1 < β)
    {U : ℕ → ℕ} (hB : IsBertrandNumeration U)
    (hNU : numerationLanguage U = infSetFactors (nonCanonicalBetaShiftSet β)) (i : ℕ) :
    (Dynamics.oneSidedWordSet (nonCanonicalBetaShift β).carrier i).ncard = U i := by
  rw [eq_bertrandSeqOfWord_of_satisfiesBertrandRecurrence
    (thm_new_bertrand_nonCanonical hB hβ hNU).2.2.1]
  exact ncard_oneSidedWordSet_shiftMax (betaExpansion_one_zero_pos hβ)
    (by rw [betaExpansion_one_zero_eq_floor]; exact Nat.lt_succ_self _)
    (fun m hm ↦ (toLex_shift_betaExpansion_one_lt hβ hm).le)
    (fun _ ↦ mem_nonCanonicalBetaShift_iff) i

/-- Length-`i` factor count of `nonCanonicalBetaShift β`. -/
theorem ncard_oneSidedWordSet_nonCanonicalBetaShift {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    (Dynamics.oneSidedWordSet (nonCanonicalBetaShift β).carrier i).ncard =
      bertrandSeqOfWord (betaExpansion β 1) i :=
  ncard_oneSidedWordSet_nonCanonicalBetaShift_of_bertrand hβ
    (isBertrandNumeration_bertrandSeqOfWord (betaExpansion_one_zero_pos hβ)
      fun m hm ↦ (toLex_shift_betaExpansion_one_lt hβ hm).le)
    (by rw [nonCanonicalBetaShiftSet_eq β]
        exact numerationLanguage_bertrandSeqOfWord (betaExpansion_one_zero_pos hβ)
          fun m hm ↦ (toLex_shift_betaExpansion_one_lt hβ hm).le) i

/-- Word complexity of `nonCanonicalBetaShift β` equals `U i`. -/
theorem wordComplexity_nonCanonicalBetaShift_of_bertrand {β : ℝ} (hβ : 1 < β)
    {U : ℕ → ℕ} (hB : IsBertrandNumeration U)
    (hNU : numerationLanguage U = infSetFactors (nonCanonicalBetaShiftSet β)) (i : ℕ) :
    wordComplexity (nonCanonicalBetaShift β).carrier i = U i := by
  rw [wordComplexity_def, ← oneSidedWordSet_eq_prefixBlocks, Nat.card_coe_set_eq]
  exact ncard_oneSidedWordSet_nonCanonicalBetaShift_of_bertrand hβ hB hNU i

/-- Length-`i` factor count of `canonicalBetaShift β` for an associated Bertrand system `U`. -/
theorem ncard_oneSidedWordSet_canonicalBetaShift_of_bertrand {β : ℝ} (hβ : 1 < β)
    {U : ℕ → ℕ} (hB : IsBertrandNumeration U)
    (hNU : numerationLanguage U = infSetFactors (canonicalBetaShiftSet β)) (i : ℕ) :
    (Dynamics.oneSidedWordSet (canonicalBetaShift β).carrier i).ncard = U i := by
  rw [eq_bertrandSeqOfWord_of_satisfiesBertrandRecurrence
    (thm_new_bertrand_canonical hB hβ hNU).2.2.1]
  exact ncard_oneSidedWordSet_shiftMax (one_le_quasiGreedyBetaExpansion_zero hβ)
    (quasiGreedyBetaExpansion_lt_ceil hβ 0)
    (fun m _ ↦ toLex_shift_quasiGreedyBetaExpansion_le hβ m)
    (fun _ ↦ mem_canonicalBetaShift_iff) i

/-- Word complexity of `canonicalBetaShift β` equals `U i`. -/
theorem wordComplexity_canonicalBetaShift_of_bertrand {β : ℝ} (hβ : 1 < β)
    {U : ℕ → ℕ} (hB : IsBertrandNumeration U)
    (hNU : numerationLanguage U = infSetFactors (canonicalBetaShiftSet β)) (i : ℕ) :
    wordComplexity (canonicalBetaShift β).carrier i = U i := by
  rw [wordComplexity_def, ← oneSidedWordSet_eq_prefixBlocks, Nat.card_coe_set_eq]
  exact ncard_oneSidedWordSet_canonicalBetaShift_of_bertrand hβ hB hNU i

private lemma tendsto_log_div_of_bertrand_limit {K : ℕ} {β : ℝ} {a : ℕ → ℕ} (hβ : 1 < β)
    {Y : Subshift (Fin K) ℕ}
    (hncard : ∀ i : ℕ, (Dynamics.oneSidedWordSet Y.carrier i).ncard = bertrandSeqOfWord a i)
    (hpos : 0 < ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1))
    (htend : Filter.Tendsto (fun i : ℕ ↦ (bertrandSeqOfWord a i : ℝ) / β ^ i) Filter.atTop
      (nhds (β / ((β - 1) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1))))) :
    Filter.Tendsto
      (fun i : ℕ ↦ Real.log ((Dynamics.oneSidedWordSet Y.carrier i).ncard : ℝ) / (i : ℝ))
      Filter.atTop (nhds (Real.log β)) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hL : 0 < β / ((β - 1) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)) :=
    div_pos hβpos (mul_pos (sub_pos.mpr hβ) hpos)
  have heq : ∀ᶠ i : ℕ in Filter.atTop,
      Real.log (bertrandSeqOfWord a i : ℝ) / (i : ℝ) =
        Real.log ((bertrandSeqOfWord a i : ℝ) / β ^ i) * (i : ℝ)⁻¹ + Real.log β :=
    Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ by
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
      have hpow_pos : (0 : ℝ) < β ^ i := pow_pos hβpos i
      have hq_pos : (0 : ℝ) < (bertrandSeqOfWord a i : ℝ) / β ^ i :=
        div_pos (Nat.cast_pos.mpr (one_le_bertrandSeqOfWord a i)) hpow_pos
      conv_lhs => rw [(div_mul_cancel₀ (bertrandSeqOfWord a i : ℝ) hpow_pos.ne').symm,
        Real.log_mul hq_pos.ne' hpow_pos.ne', Real.log_pow]
      field_simp [hi_pos.ne']⟩
  have hlim := (((Real.continuousAt_log hL.ne').tendsto.comp htend).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add
    (tendsto_const_nhds (x := Real.log β))
  rw [mul_zero, zero_add] at hlim
  exact (hlim.congr' (heq.mono fun _ h ↦ h.symm)).congr fun i ↦ by rw [hncard i]

private lemma coverEntropy_shiftMax {K : ℕ} {β : ℝ} {a : ℕ → ℕ}
    (ha0 : 1 ≤ a 0) (ha0K : 0 < K) {Y : Subshift (Fin K) ℕ}
    (hY : ∀ w : ℕ → Fin K, w ∈ Y ↔ ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex a)
    (htend : Filter.Tendsto
      (fun i : ℕ ↦ Real.log ((Dynamics.oneSidedWordSet (Y : Set (ℕ → Fin K)) i).ncard : ℝ) /
        (i : ℝ))
      Filter.atTop (nhds (Real.log β))) :
    @Dynamics.coverEntropy (ℕ → Fin K) (@Pi.uniformSpace ℕ (fun _ ↦ Fin K) fun _ ↦ ⊥)
      Dynamics.oneSidedShift Y.carrier = ((Real.log β : ℝ) : EReal) := by
  let _ : UniformSpace (Fin K) := ⊥; have _ : DiscreteUniformity (Fin K) := ⟨rfl⟩
  have hne : (Y : Set (ℕ → Fin K)).Nonempty :=
    ⟨fun _ ↦ ⟨0, ha0K⟩, (hY _).mpr fun _ ↦
      le_of_lt (toLex_lt_iff.mpr ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ha0⟩)⟩
  have hinv : Set.MapsTo Dynamics.oneSidedShift (Y : Set (ℕ → Fin K)) (Y : Set (ℕ → Fin K)) := by
    rw [Dynamics.oneSidedShift_eq_fullShift]; exact Y.mapsTo 1
  have hsInf := tendsto_nhds_unique (Dynamics.tendsto_oneSidedLogWordSeq_div hne hinv)
    (by simpa only [Dynamics.oneSidedLogWordSeq_def] using htend)
  change @Dynamics.coverEntropy (ℕ → Fin K) (@Pi.uniformSpace ℕ (fun _ ↦ Fin K) fun _ ↦ ⊥)
    Dynamics.oneSidedShift (Y : Set (ℕ → Fin K)) = ((Real.log β : ℝ) : EReal)
  rw [Dynamics.coverEntropy_oneSidedShift_eq_sInf hne hinv, hsInf]

/-- Proposition `\label{pro : SimpleParryDominantRoot}` (word-count limit form): for all `β > 1`,
`(1 / i) * log #(W_i(S'_β)) → log β`. -/
theorem pro_nonCanonicalBetaShift_entropy {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto
      (fun i : ℕ ↦
        Real.log ((Dynamics.oneSidedWordSet (nonCanonicalBetaShift β).carrier i).ncard : ℝ) /
          (i : ℝ))
      Filter.atTop (nhds (Real.log β)) := by
  have hB := isBertrandNumeration_bertrandSeqOfWord (betaExpansion_one_zero_pos hβ)
    fun m hm ↦ (toLex_shift_betaExpansion_one_lt hβ hm).le
  have hNU : numerationLanguage (bertrandSeqOfWord (betaExpansion β 1)) =
      infSetFactors (nonCanonicalBetaShiftSet β) := by
    rw [nonCanonicalBetaShiftSet_eq β]
    exact numerationLanguage_bertrandSeqOfWord (betaExpansion_one_zero_pos hβ)
      fun m hm ↦ (toLex_shift_betaExpansion_one_lt hβ hm).le
  obtain ⟨_, _, _, _, hpos, hlim, _⟩ := thm_new_bertrand_nonCanonical hB hβ hNU
  exact tendsto_log_div_of_bertrand_limit hβ (ncard_oneSidedWordSet_nonCanonicalBetaShift hβ)
    hpos hlim

/-- Word-complexity limit form of `\label{pro : SimpleParryDominantRoot}` for `S'_β`. -/
theorem pro_nonCanonicalBetaShift_wordComplexity_entropy {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto
      (fun i : ℕ ↦ Real.log (wordComplexity (nonCanonicalBetaShift β).carrier i : ℝ) / (i : ℝ))
      Filter.atTop (nhds (Real.log β)) :=
  (pro_nonCanonicalBetaShift_entropy hβ).congr fun i ↦ by
    rw [wordComplexity_def, ← oneSidedWordSet_eq_prefixBlocks, Nat.card_coe_set_eq]

/-- Proposition `\label{pro : SimpleParryDominantRoot}` (`coverEntropy` form) for `S'_β`. -/
theorem pro_nonCanonicalBetaShift_coverEntropy {β : ℝ} (hβ : 1 < β) :
    @Dynamics.coverEntropy (ℕ → Fin (Nat.floor β + 1))
      (@Pi.uniformSpace ℕ (fun _ ↦ Fin (Nat.floor β + 1)) fun _ ↦ ⊥)
      Dynamics.oneSidedShift (nonCanonicalBetaShift β).carrier =
      ((Real.log β : ℝ) : EReal) :=
  coverEntropy_shiftMax (betaExpansion_one_zero_pos hβ) (Nat.succ_pos _)
    (fun _ ↦ mem_nonCanonicalBetaShift_iff) (pro_nonCanonicalBetaShift_entropy hβ)

/-- Canonical counterpart (`paper.tex:687`): for all `β > 1`, `(1 / i) * log #(W_i(S_β)) → log β`.
-/
theorem pro_canonicalBetaShift_entropy {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto
      (fun i : ℕ ↦
        Real.log ((Dynamics.oneSidedWordSet (canonicalBetaShift β).carrier i).ncard : ℝ) /
          (i : ℝ))
      Filter.atTop (nhds (Real.log β)) := by
  have hB := isBertrandNumeration_bertrandSeqOfWord (one_le_quasiGreedyBetaExpansion_zero hβ)
    fun m _ ↦ toLex_shift_quasiGreedyBetaExpansion_le hβ m
  have hNU : numerationLanguage (bertrandSeqOfWord (quasiGreedyBetaExpansion β)) =
      infSetFactors (canonicalBetaShiftSet β) := by
    rw [canonicalBetaShiftSet_eq_of_one_lt hβ]
    exact numerationLanguage_bertrandSeqOfWord (one_le_quasiGreedyBetaExpansion_zero hβ)
      fun m _ ↦ toLex_shift_quasiGreedyBetaExpansion_le hβ m
  obtain ⟨_, _, _, _, hpos, hlim, _⟩ := thm_new_bertrand_canonical hB hβ hNU
  exact tendsto_log_div_of_bertrand_limit hβ
    (ncard_oneSidedWordSet_canonicalBetaShift_of_bertrand hβ hB hNU) hpos hlim

/-- Canonical counterpart (`paper.tex:687`, `coverEntropy` form) for `S_β`. -/
theorem pro_canonicalBetaShift_coverEntropy {β : ℝ} (hβ : 1 < β) :
    @Dynamics.coverEntropy (ℕ → Fin (Nat.ceil β))
      (@Pi.uniformSpace ℕ (fun _ ↦ Fin (Nat.ceil β)) fun _ ↦ ⊥)
      Dynamics.oneSidedShift (canonicalBetaShift β).carrier =
      ((Real.log β : ℝ) : EReal) :=
  coverEntropy_shiftMax (one_le_quasiGreedyBetaExpansion_zero hβ)
    (Nat.ceil_pos.mpr (zero_lt_one.trans hβ)) (fun _ ↦ mem_canonicalBetaShift_iff)
    (pro_canonicalBetaShift_entropy hβ)

end TopologicalEntropy

section SimpleParryWordCountRelation

/-- Final unlabelled Proposition (`paper.tex:693-704`): for a simple Parry number `β > 1` with
`d_β(1) = t_0 ⋯ t_{n-1} 0^ω` (`1 ≤ n`, `t_{n-1} ≠ 0`), and Bertrand systems `U`, `U'` associated
with `S_β` and `S'_β`, we have `U' (i + n) = U (i + n) + U' i` for all `i : ℕ`. -/
theorem simpleParry_bertrandSeq_add_eq {β : ℝ} {n : ℕ} {U U' : ℕ → ℕ}
    (hβ : 1 < β) (hn : 1 ≤ n) (htn : betaExpansion β 1 (n - 1) ≠ 0)
    (htz : ∀ k ≥ n, betaExpansion β 1 k = 0)
    (hU : IsBertrandNumeration U) (hU' : IsBertrandNumeration U')
    (hNU : numerationLanguage U = infSetFactors (canonicalBetaShiftSet β))
    (hNU' : numerationLanguage U' = infSetFactors (nonCanonicalBetaShiftSet β)) :
    ∀ i : ℕ, U' (i + n) = U (i + n) + U' i := by
  have hrecU := (thm_new_bertrand_canonical hU hβ hNU).2.2.1
  have hrecU' := (thm_new_bertrand_nonCanonical hU' hβ hNU').2.2.1
  have hqg := quasiGreedyBetaExpansion_of_isSimpleParry hβ hn htn htz
  have hlt_n : ∀ k < n, U' k = U k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [hrecU' k, hrecU k]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjk := Finset.mem_range.mp hj
      rw [congrFun hqg j, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
        ih (k - 1 - j) (by omega) (by omega)]
  have hU_rec : ∀ i : ℕ,
      U (i + n) = ∑ j ∈ Finset.range n, betaExpansion β 1 j * U (i + n - 1 - j) := fun i ↦ by
    have hsol := simpleParryRecurrence_isSolution (R := ℤ) hn le_rfl (fun m ↦ congrFun hqg m)
      (Nat.pos_of_ne_zero htn) htz hrecU i
    have hsol' : (U (i + n) : ℤ) =
        ∑ j ∈ Finset.range n, (betaExpansion β 1 j : ℤ) * (U (i + n - 1 - j) : ℤ) := by
      change (U (i + n) : ℤ) =
        ∑ m : Fin n, (betaExpansion β 1 (n - 1 - m.1) : ℤ) * (U (i + m.1) : ℤ) at hsol
      rw [hsol]
      refine Finset.sum_bij (fun (m : Fin n) _ ↦ n - 1 - m.1)
        (fun _ _ ↦ Finset.mem_range.mpr (by omega))
        (fun m₁ _ m₂ _ h ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨n - 1 - j, by rw [Finset.mem_range] at hj; omega⟩,
          Finset.mem_univ _, by rw [Finset.mem_range] at hj; dsimp only; omega⟩)
        fun m _ ↦ by rw [show i + m.1 = i + n - 1 - (n - 1 - m.1) by omega]
    exact_mod_cast hsol'
  have hU'_rec : ∀ i : ℕ, U' (i + n) =
      (∑ j ∈ Finset.range n, betaExpansion β 1 j * U' (i + n - 1 - j)) + 1 := fun i ↦ by
    rw [hrecU' (i + n), Nat.add_comm i n, Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range i,
        betaExpansion β 1 (n + r) * U' (n + i - 1 - (n + r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [htz (n + r) (Nat.le_add_right n r)]
    rw [hzero, add_zero]
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [hU'_rec i, hU_rec i, hrecU' i]
    have hsplit : ∑ j ∈ Finset.range n, betaExpansion β 1 j * U' (i + n - 1 - j) =
        ∑ j ∈ Finset.range n, (betaExpansion β 1 j * U (i + n - 1 - j) +
          if j < i then betaExpansion β 1 j * U' (i - 1 - j) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjn := Finset.mem_range.mp hj
      by_cases hji : j < i
      · have hih := ih (i - 1 - j) (by omega)
        rw [show i - 1 - j + n = i + n - 1 - j by omega] at hih
        simp only [hji, ↓reduceIte, hih, mul_add]
      · simp only [hji, ↓reduceIte, add_zero, hlt_n (i + n - 1 - j) (by omega)]
    have htail : ∑ j ∈ Finset.range n,
        (if j < i then betaExpansion β 1 j * U' (i - 1 - j) else 0) =
        ∑ j ∈ Finset.range i, betaExpansion β 1 j * U' (i - 1 - j) := by
      have h1 : ∑ j ∈ Finset.range n,
          (if j < i then betaExpansion β 1 j * U' (i - 1 - j) else 0) =
          ∑ j ∈ Finset.range (min n i), betaExpansion β 1 j * U' (i - 1 - j) := by
        rw [← Finset.sum_filter,
          show (Finset.range n).filter (· < i) = Finset.range (min n i) by ext j; simp]
      rcases le_total n i with hni | hin
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hni
        rw [h1, min_eq_left hni, Finset.sum_range_add]
        have hz : ∑ r ∈ Finset.range d,
            betaExpansion β 1 (n + r) * U' (n + d - 1 - (n + r)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [htz (n + r) (Nat.le_add_right n r)]
        rw [hz, add_zero]
      · rw [h1, min_eq_right hin]
    rw [hsplit, Finset.sum_add_distrib, htail]; omega

end SimpleParryWordCountRelation

end Papers.arxiv_2202_04938
