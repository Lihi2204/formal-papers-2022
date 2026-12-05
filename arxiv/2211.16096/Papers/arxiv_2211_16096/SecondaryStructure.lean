module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Siddhiprada Bhoi, Paramapalli
   Udaya, Abhay Kumar Singh, "Construction of Multiple Constrained DNA Codes", arXiv:2211.16096
   (v1), https://arxiv.org/abs/2211.16096. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16096.Defs
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Tactic

/-!
# Secondary Structure Avoidance, Free Energy Bounds, and Code Parameters over `S`

Formalization of secondary-structure, Nussinov–Jacobson free-energy, and metric-embedding results
for DNA codes over the 11-element length-3 alphabet `S` via `phi : (Fin n → ZMod 11) → S^n`.
All proofs use standard Lean axioms.

## Main declarations

* `isDisjointSecCompSubseq_of_hasSecondaryStructureStem`, `no_stem_gt_of_no_disjointSecComp`,
  `fig1Seq`, `fig1Seq_hasStem_five`, `fig1Seq_no_disjointSecComp_six`, `fig1Seq_no_stem_gt_five`,
  `lemma1TextSeq`, `lemma1TextSeq_has_disjointSecComp_six`: stem avoidance (`Lemma 1`), concrete
  26-base Fig. 1 witness, and comparison with the 24-base inline sequence.
* `nussinovEnergy0_ge_of_ne_G`, `nussinovEnergy_SCode_ge`, `nussinovEnergy_tca_eq`,
  `nussinovEnergy_phi0_one`: NJ free-energy lower bound `E_{1, 3n} ≥ -4n` and sharpness (`Prop 1`).
* `no_disjointSecComp_of_six_blocks`, `not_SCode_stem_le_one`, `exists_SCode_stem_two_of_le`,
  `SCode_no_disjointSecComp_three`, `SCode_no_stem_gt_two`: 6-block criterion (`Lemma 2`),
  refutation of stem `≤ 1`, and sharp bound `≤ 2`.
* `hammingDist_phi`, `phiDist_self`, `phiDist_eq_zero`, `phiDist_comm`, `phiDist_triangle`,
  `phi_bijOn_SCode`, `phi_isometry`, `WithPhiDist`, `withPhiDistMap`, `phi_isometry_isometry`:
  metric properties of `phiDist` and isometry of `phi` (`Proposition 2`).
* `phi_code_parameters`, `theorem1_stem_le_one_refuted`, `le_hammingDist_compSeq_SCode`,
  `union_compSeq_parameters`, `le_hammingDist_revCompSeq_SCode`, `phi_code_revCompConstraint`:
  code parameters (`Theorem 1`), complement bounds, and RC constraint (`Lemmas 3–5`).

## Source correspondence & errata

* `DNA_Constraint_code.tex` (`arXiv:2211.16096v1`): Sec. 2
  (`Lemma 1`, Fig. 1 `Capture.jpg`), Sec. 3 (`Prop 1`, `Lemma 2`), Sec. 3.1 (`Prop 2`, `Thm 1`,
  `Lemmas 3–5`), Appendix (`Prop 1`).
* Erratum (`DNA_Constraint_code.tex:148,152`): inline text omits the `CC` loop of Fig. 1;
  `lemma1TextSeq` admits a length-6 disjoint sec-comp at `11..16` and `18..23`, whereas `fig1Seq`
  does not.
* Erratum (`DNA_Constraint_code.tex:168-169,186-187`): `SCode` does not avoid stem length `2`
  (`phi ![10, 10, 10, 10]` has stem length `2`); the sharp bound is `≤ 2`.
-/

public section

namespace Papers.arxiv_2211_16096

open Finset

/-! ### Stem-length avoidance from disjoint secondary-complement avoidance -/

section Lemma1

/-- A valid secondary structure stem of length `m` yields a pair of disjoint secondary-complement
contiguous subsequences of length `m`. -/
theorem isDisjointSecCompSubseq_of_hasSecondaryStructureStem {n m : ℕ}
    {x : Fin n → Nucleotide} (h : HasSecondaryStructureStem x m) :
    IsDisjointSecCompSubseq x m := by
  rw [hasSecondaryStructureStem_iff] at h
  obtain ⟨P, hP⟩ := h
  rw [hasStemOfLength_iff] at hP
  obtain ⟨p, hp_mem, hp_step⟩ := hP
  rw [isDisjointSecCompSubseq_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, 0, le_rfl, Nat.zero_le n, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
  · have h_anti : ∀ t (ht : t + 1 < m),
        ((p ⟨t + 1, ht⟩).2 : ℕ) + 1 = (p ⟨t, Nat.lt_of_succ_lt ht⟩).2 := fun t ht ↦ by
      rcases (hp_step t ht).2 with hleft | hright
      · exact hleft
      · exfalso
        set a := p ⟨t, Nat.lt_of_succ_lt ht⟩; set b := p ⟨t + 1, ht⟩
        have ha_mem := hp_mem ⟨t, Nat.lt_of_succ_lt ht⟩; have hb_mem := hp_mem ⟨t + 1, ht⟩
        have hstep1 : (b.1 : ℕ) = (a.1 : ℕ) + 1 := (hp_step t ht).1
        have hstep2 : (a.2 : ℕ) + 1 = (b.2 : ℕ) := hright
        have hab_ne : a ≠ b := fun heq ↦ by
          have : (b.1 : ℕ) = (a.1 : ℕ) := congrArg (fun q ↦ (q.1 : ℕ)) heq.symm; omega
        have hdisj := P.disjoint a ha_mem b hb_mem hab_ne
        have hord_b : (b.1 : ℕ) < (b.2 : ℕ) := P.ordered b hb_mem
        have hne : (a.2 : ℕ) ≠ (b.1 : ℕ) := fun h ↦ hdisj.2.2.1 (Fin.ext h)
        exact P.noncrossing a ha_mem b hb_mem
          ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    have h_coords : ∀ t (ht : t < m), ((p ⟨t, ht⟩).1 : ℕ) = ((p ⟨0, hm⟩).1 : ℕ) + t ∧
        ((p ⟨t, ht⟩).2 : ℕ) + t = ((p ⟨0, hm⟩).2 : ℕ) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hi := ih (Nat.lt_of_succ_lt ht)
        have h1 := (hp_step t ht).1; have h2 := h_anti t ht; omega
    let i : ℕ := ((p ⟨0, hm⟩).1 : ℕ)
    let j : ℕ := ((p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).2 : ℕ)
    have hlast := h_coords (m - 1) (Nat.sub_lt hm zero_lt_one)
    have hord : ((p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).1 : ℕ) < j :=
      P.ordered _ (hp_mem ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    have hlt_n : ((p ⟨0, hm⟩).2 : ℕ) < n := (p ⟨0, hm⟩).2.isLt
    refine ⟨i, j, by omega, by omega, fun t ht ↦ ?_⟩
    have hct := h_coords t ht
    rw [show (⟨i + t, by omega⟩ : Fin n) = (p ⟨t, ht⟩).1 from Fin.ext (by dsimp; omega),
      show (⟨j + m - 1 - t, by omega⟩ : Fin n) = (p ⟨t, ht⟩).2 from Fin.ext (by dsimp; omega)]
    exact P.pairing (p ⟨t, ht⟩) (hp_mem ⟨t, ht⟩)

/-- If a DNA sequence contains no disjoint secondary-complement subsequences of length `l + 1`,
then it admits no valid secondary structure with a stem of length greater than `l`. -/
theorem no_stem_gt_of_no_disjointSecComp {n l : ℕ} (_hl : 1 ≤ l) {x : Fin n → Nucleotide}
    (hfree : ¬ IsDisjointSecCompSubseq x (l + 1)) :
    ∀ m, l < m → ¬ HasSecondaryStructureStem x m :=
  fun _ hm hstem ↦ hfree (isDisjointSecCompSubseq_of_le (by omega)
    (isDisjointSecCompSubseq_of_hasSecondaryStructureStem hstem))

/-- The 26-nucleotide DNA sequence `ATTCAAAATGGACCTCCGTAATGGAT`. -/
@[expose] def fig1Seq : Fin 26 → Nucleotide :=
  ![.A, .T, .T, .C, .A, .A, .A, .A, .T, .G, .G, .A, .C,
    .C, .T, .C, .C, .G, .T, .A, .A, .T, .G, .G, .A, .T]

/-- The 24-nucleotide DNA sequence `ATTCAAAATGGATCCGTAATGGAT`. -/
@[expose] def lemma1TextSeq : Fin 24 → Nucleotide :=
  ![.A, .T, .T, .C, .A, .A, .A, .A, .T, .G, .G, .A,
    .T, .C, .C, .G, .T, .A, .A, .T, .G, .G, .A, .T]

private def hasDisjointSecCompBool {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) : Bool :=
  (List.range (n + 1)).any fun i ↦ (List.range (n + 1)).any fun j ↦
    decide (i + l ≤ j) && decide (j + l ≤ n) &&
      (List.range l).all fun t ↦ if hi : i + t < n then if hj : j + l - 1 - t < n then
        Nucleotide.isSecCompBool (x ⟨i + t, hi⟩) (x ⟨j + l - 1 - t, hj⟩) else false else false

private theorem isDisjointSecCompSubseq_implies_bool {n l : ℕ} {x : Fin n → Nucleotide}
    (h : IsDisjointSecCompSubseq x l) : hasDisjointSecCompBool x l = true := by
  rw [isDisjointSecCompSubseq_def] at h
  obtain ⟨i, j, hij, hjn, hcomp⟩ := h
  simp only [hasDisjointSecCompBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨i, by omega, j, by omega, ⟨hij, hjn⟩, fun t ht ↦ ?_⟩
  have hi : i + t < n := by omega
  have hj : j + l - 1 - t < n := by omega
  simp only [hi, hj, ↓reduceDIte]; exact hcomp t ht

private def fig1PairsList : List (Fin 26 × Fin 26) :=
  [(0, 25), (1, 24), (2, 23), (3, 22), (4, 21), (7, 18), (8, 17), (9, 16), (10, 15), (11, 14)]

/-- `fig1Seq` admits a valid secondary structure with a stem of length `5`. -/
theorem fig1Seq_hasStem_five : HasSecondaryStructureStem fig1Seq 5 := by
  have hord : fig1PairsList.all (fun p ↦ decide (p.1 < p.2)) = true := by decide
  have hpair : fig1PairsList.all
      (fun p ↦ Nucleotide.isSecCompBool (fig1Seq p.1) (fig1Seq p.2)) = true := by decide
  have hdisj : fig1PairsList.all (fun p ↦ fig1PairsList.all fun q ↦ !decide (p ≠ q) ||
      (decide (p.1 ≠ q.1) && decide (p.1 ≠ q.2) &&
        decide (p.2 ≠ q.1) && decide (p.2 ≠ q.2))) = true := by decide
  have hnc : fig1PairsList.all (fun p ↦ fig1PairsList.all fun q ↦
      !decide (p.1 < q.1 && q.1 < p.2 && p.2 < q.2)) = true := by decide
  let P : ValidSecondaryStructure fig1Seq :=
    { pairs := fig1PairsList.toFinset
      ordered := fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp hord p (List.mem_toFinset.mp hp))
      pairing := fun p hp ↦ List.all_eq_true.mp hpair p (List.mem_toFinset.mp hp)
      disjoint := fun p hp q hq hpq ↦ by
        have h1 := List.all_eq_true.mp
          (List.all_eq_true.mp hdisj p (List.mem_toFinset.mp hp)) q (List.mem_toFinset.mp hq)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          Bool.and_eq_true, decide_eq_true_eq] at h1
        have h2 := h1.resolve_left (not_not.mpr hpq)
        exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
      noncrossing := fun p hp q hq hc ↦ by
        have h1 := List.all_eq_true.mp
          (List.all_eq_true.mp hnc p (List.mem_toFinset.mp hp)) q (List.mem_toFinset.mp hq)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
          decide_eq_true_eq] at h1
        exact h1 ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩ }
  rw [hasSecondaryStructureStem_iff]
  refine ⟨P, (hasStemOfLength_iff P 5).mpr ⟨![(0, 25), (1, 24), (2, 23), (3, 22), (4, 21)],
    fun t ↦ by fin_cases t <;> simp [P, fig1PairsList],
    fun t ht ↦ by rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with
      rfl | rfl | rfl | rfl <;> simp⟩⟩

/-- `fig1Seq` contains no disjoint secondary-complement subsequences of length `6`. -/
theorem fig1Seq_no_disjointSecComp_six : ¬ IsDisjointSecCompSubseq fig1Seq 6 := fun h ↦ by
  have hb := isDisjointSecCompSubseq_implies_bool h; revert hb; decide

/-- `fig1Seq` admits no valid secondary structure of stem length greater than `5`. -/
theorem fig1Seq_no_stem_gt_five : ∀ m, 5 < m → ¬ HasSecondaryStructureStem fig1Seq m :=
  no_stem_gt_of_no_disjointSecComp (by omega) fig1Seq_no_disjointSecComp_six

/-- The 24-nucleotide sequence `lemma1TextSeq` (`ATTCAAAATGGATCCGTAATGGAT`) contains disjoint
secondary-complement subsequences of length `6` at positions `11..16` (`ATCCGT`) and `18..23`
(`ATGGAT`). -/
theorem lemma1TextSeq_has_disjointSecComp_six : IsDisjointSecCompSubseq lemma1TextSeq 6 := by
  rw [isDisjointSecCompSubseq_def]
  have h6 : ∀ t : Fin 6, Nucleotide.IsSecComp (lemma1TextSeq ⟨11 + t.1, by omega⟩)
      (lemma1TextSeq ⟨18 + 6 - 1 - t.1, by omega⟩) := by decide
  exact ⟨11, 18, by decide, by decide, fun t ht ↦ h6 ⟨t, ht⟩⟩

end Lemma1

/-! ### Nussinov–Jacobson free energy lower bound and sharpness on `SCode n` -/

section Proposition1

private lemma le_fold_min {α : Type*} (s : Finset α) (z c : ℤ) (f : α → ℤ)
    (hz : c ≤ z) (hf : ∀ y ∈ s, c ≤ f y) : c ≤ s.fold min z f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert a s ha ih =>
    rw [fold_insert ha]
    exact le_min (hf a (mem_insert_self a s)) (ih fun y hy ↦ hf y (mem_insert_of_mem hy))

private lemma fold_min_le_left {α : Type*} (s : Finset α) (z : ℤ) (f : α → ℤ) :
    s.fold min z f ≤ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [fold_insert ha]; exact min_le_of_right_le ih

private lemma fold_min_le_mem {α : Type*} (s : Finset α) (z : ℤ) (f : α → ℤ)
    {y : α} (hy : y ∈ s) : s.fold min z f ≤ f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hy
  | @insert a s ha ih =>
    rw [fold_insert ha]
    exact (mem_insert.mp hy).elim (fun h ↦ h ▸ min_le_left _ _) (fun h ↦ min_le_of_right_le (ih h))

/-- Any `G`-free subsequence `x[a .. b-1]` has Nussinov–Jacobson free energy at least `-4` times
the number of `T` nucleotides in `[a, b)`. -/
theorem nussinovEnergy0_ge_of_ne_G {N : ℕ} (x : Fin N → Nucleotide) (a b : ℕ)
    (hG : ∀ m (hm : m < N), a ≤ m → m < b → x ⟨m, hm⟩ ≠ .G) :
    -(4 * (((Finset.Ico a b).filter
      (fun m ↦ ∃ hm : m < N, x ⟨m, hm⟩ = .T)).card : ℤ)) ≤ nussinovEnergy0 x a b := by
  let fT (u v : ℕ) : ℕ := ((Ico u v).filter (fun m ↦ ∃ hm : m < N, x ⟨m, hm⟩ = .T)).card
  change -(4 * (fT a b : ℤ)) ≤ nussinovEnergy0 x a b
  suffices h : ∀ d a b : ℕ, b - a ≤ d →
      (∀ m (hm : m < N), a ≤ m → m < b → x ⟨m, hm⟩ ≠ .G) →
      -(4 * (fT a b : ℤ)) ≤ nussinovEnergy0 x a b from h (b - a) a b le_rfl hG
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hbd hG'
    by_cases hbase : b ≤ a + 2 ∨ ¬ b ≤ N
    · rw [nussinovEnergy0_eq_zero x hbase]; omega
    · push Not at hbase; obtain ⟨hab, hbN⟩ := hbase
      rw [nussinovEnergy0_eq x hab hbN]
      refine le_fold_min _ _ _ _ ?_ ?_
      · have haN : a < N := by omega
        have hb1N : b - 1 < N := by omega
        have hmu := Nucleotide.interactionEnergy_ge_neg_four_of_ne_G
          (hG' a haN le_rfl (by omega)) (hG' (b - 1) hb1N (by omega) (by omega))
        have hih := ih (b - 1 - (a + 1)) (by omega) (a + 1) (b - 1) le_rfl
          (fun m hm h1 h2 ↦ hG' m hm (by omega) (by omega))
        have hsub : fT (a + 1) (b - 1) ≤ fT a b :=
          card_le_card (filter_subset_filter _ (Ico_subset_Ico (by omega) (by omega)))
        by_cases hneg : (x ⟨a, haN⟩).interactionEnergy (x ⟨b - 1, hb1N⟩) < 0
        · have hinc : ∀ m (hm : m < N), a ≤ m → m < b → ¬ (a + 1 ≤ m ∧ m < b - 1) →
              x ⟨m, hm⟩ = .T → fT (a + 1) (b - 1) + 1 ≤ fT a b := fun m hmN hm1 hm2 hnot hmT ↦ by
            have hmem : m ∈ (Ico a b).filter (fun r ↦ ∃ hr : r < N, x ⟨r, hr⟩ = .T) :=
              mem_filter.mpr ⟨mem_Ico.mpr ⟨hm1, hm2⟩, ⟨hmN, hmT⟩⟩
            have hnmem : m ∉ (Ico (a + 1) (b - 1)).filter
                (fun r ↦ ∃ hr : r < N, x ⟨r, hr⟩ = .T) := by
              simp only [mem_filter, mem_Ico]; tauto
            simpa only [fT, ← card_insert_of_notMem hnmem] using card_le_card
              (insert_subset_iff.mpr ⟨hmem, filter_subset_filter _
                (Ico_subset_Ico (by omega) (by omega))⟩)
          have hcard : fT (a + 1) (b - 1) + 1 ≤ fT a b :=
            (hmu.2 hneg).elim (fun hTa ↦ hinc a haN le_rfl (by omega) (by omega) hTa)
              (fun hTb ↦ hinc (b - 1) hb1N (by omega) (by omega) (by omega) hTb)
          have := hmu.1; omega
        · omega
      · intro ⟨k, hk⟩ _; have hk' := mem_Ico.mp hk
        have hkl := ih (k - a) (by omega) a k le_rfl (fun m hm h1 h2 ↦ hG' m hm h1 (by omega))
        have hkr := ih (b - k) (by omega) k b le_rfl (fun m hm h1 h2 ↦ hG' m hm (by omega) h2)
        have hcard_eq : fT a b = fT a k + fT k b := by
          dsimp only [fT]
          rw [← card_union_of_disjoint ((Ico_disjoint_Ico_consecutive a k b).mono
            (filter_subset _ _) (filter_subset _ _)),
            ← filter_union, Ico_union_Ico_eq_Ico (by omega) (by omega)]
        dsimp only; omega

/-- Every codeword in `SCode n` is `G`-free. -/
theorem SCode_ne_G {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n)
    (k : Fin (3 * n)) : x k ≠ .G := by
  rw [mem_SCode_iff] at hx
  obtain ⟨z, hz⟩ := mem_S_iff.mp (hx ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
  have hblk := congrArg (fun w ↦ w ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩) hz
  rw [blockEquiv_symm_apply, show (⟨3 * (k.1 / 3) + k.1 % 3, by omega⟩ : Fin (3 * n)) = k from
    Fin.ext (by dsimp; omega)] at hblk
  rw [← hblk]; exact (by decide : ∀ (a : ZMod 11) (j : Fin 3), phi0 a j ≠ .G) z _

/-- Every codeword in `SCode n` contains at most `n` occurrences of `T`. -/
theorem SCode_card_T_le {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n) :
    ((Finset.Ico 0 (3 * n)).filter (fun m ↦ ∃ hm : m < 3 * n, x ⟨m, hm⟩ = .T)).card ≤ n := by
  rw [mem_SCode_iff] at hx
  let S_T := (Ico 0 (3 * n)).filter (fun m ↦ ∃ hm : m < 3 * n, x ⟨m, hm⟩ = .T)
  have huniqueT : ∀ (a : ZMod 11) (j₁ j₂ : Fin 3),
      phi0 a j₁ = .T → phi0 a j₂ = .T → j₁ = j₂ := by decide
  have hinj : Set.InjOn (fun m ↦ m / 3) (S_T : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    dsimp only at heq
    simp only [S_T, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hm₁ hm₂
    obtain ⟨_, hm₁N, hT₁⟩ := hm₁; obtain ⟨_, hm₂N, hT₂⟩ := hm₂
    obtain ⟨z, hz⟩ := mem_S_iff.mp (hx ⟨m₁ / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
    have hphi : ∀ m (hm : m < 3 * n), m / 3 = m₁ / 3 → x ⟨m, hm⟩ = .T →
        phi0 z ⟨m % 3, Nat.mod_lt _ (by omega)⟩ = .T := fun m hm hdiv hT ↦ by
      have hblk := congrArg (fun w ↦ w ⟨m % 3, Nat.mod_lt _ (by omega)⟩) hz
      rw [blockEquiv_symm_apply, show (⟨3 * (m₁ / 3) + m % 3, by omega⟩ : Fin (3 * n)) =
        ⟨m, hm⟩ from Fin.ext (by dsimp; omega)] at hblk
      exact hblk.trans hT
    have hj := congrArg Fin.val (huniqueT z _ _ (hphi m₁ hm₁N rfl hT₁)
      (hphi m₂ hm₂N heq.symm hT₂))
    dsimp at hj; omega
  have hmaps : ∀ m ∈ S_T, m / 3 ∈ Ico 0 n := fun m hm ↦ by
    rw [mem_filter, mem_Ico] at hm
    exact mem_Ico.mpr ⟨Nat.zero_le _, Nat.div_lt_of_lt_mul (by omega)⟩
  calc S_T.card ≤ (Ico 0 n).card := card_le_card_of_injOn (fun m ↦ m / 3) hmaps hinj
    _ = n := by simp

/-- Every codeword in `SCode n` has Nussinov–Jacobson free energy `E_{1, 3n} ≥ -4n`. -/
theorem nussinovEnergy_SCode_ge {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n) :
    -(4 * (n : ℤ)) ≤ nussinovEnergy x 1 (3 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nussinovEnergy_def]
  · rw [nussinovEnergy_one (by omega) x]
    have := nussinovEnergy0_ge_of_ne_G x 0 (3 * n) (fun m hm _ _ ↦ SCode_ne_G hx ⟨m, hm⟩)
    have := SCode_card_T_le hx; omega

/-- The `n`-fold repetition of `TCA` achieves `E_{1, 3n} = -4n`, proving sharpness of the
free-energy lower bound on `SCode n`. -/
theorem nussinovEnergy_tca_eq (n : ℕ) :
    nussinovEnergy (phi (fun _ : Fin n ↦ (10 : ZMod 11))) 1 (3 * n) = -(4 * (n : ℤ)) := by
  let x := phi (fun _ : Fin n ↦ (10 : ZMod 11))
  have hge := nussinovEnergy_SCode_ge (phi_mem_SCode (fun _ : Fin n ↦ (10 : ZMod 11)))
  have hle : nussinovEnergy x 1 (3 * n) ≤ -(4 * (n : ℤ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nussinovEnergy_def]
    · rw [nussinovEnergy_one (by omega) x]
      have hx_at : ∀ q (r : Fin 3) (hqr : 3 * q + r.1 < 3 * n),
          x ⟨3 * q + r.1, hqr⟩ = phi0 (10 : ZMod 11) r := fun q r hqr ↦ by
        dsimp only [x]; rw [phi_apply_fin]; congr 1; ext; dsimp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hblk_le : ∀ i, i < n → nussinovEnergy0 x (3 * i) (3 * i + 3) ≤ -4 := fun i hi ↦ by
        rw [nussinovEnergy0_eq x (by omega) (by omega)]
        refine le_trans (fold_min_le_left _ _ _) ?_
        rw [nussinovEnergy0_eq_zero x (Or.inl (by omega)), zero_add,
          show (⟨3 * i, by omega⟩ : Fin (3 * n)) = ⟨3 * i + (0 : Fin 3).1, by omega⟩ from rfl,
          show (⟨3 * i + 3 - 1, by omega⟩ : Fin (3 * n)) =
            ⟨3 * i + (2 : Fin 3).1, by omega⟩ from rfl,
          hx_at i 0 (by omega), hx_at i 2 (by omega)]
        simp
      have hprefix : ∀ m, m ≤ n → nussinovEnergy0 x 0 (3 * m) ≤ -(4 * (m : ℤ)) := by
        intro m; induction m with
        | zero => intro _; rw [Nat.mul_zero, nussinovEnergy0_eq_zero x (Or.inl (by omega))]; simp
        | succ m ih =>
          intro hm; rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simpa using hblk_le 0 hm
          · rw [nussinovEnergy0_eq x (by omega) (by omega)]
            have hmem : (⟨3 * m, mem_Ico.mpr ⟨by omega, by omega⟩⟩ :
                {k // k ∈ Ico 1 (3 * (m + 1))}) ∈ (Ico 1 (3 * (m + 1))).attach := mem_attach _ _
            refine le_trans (fold_min_le_mem _ _ _ hmem) ?_; dsimp
            have := ih (by omega); have := hblk_le m (by omega)
            rw [show nussinovEnergy0 x (3 * m) (3 * (m + 1)) =
              nussinovEnergy0 x (3 * m) (3 * m + 3) by congr 1]
            omega
      exact hprefix n le_rfl
  exact le_antisymm hle hge

/-- Evaluation of the single-block Nussinov–Jacobson free energy `E_{1, 3}(phi0 k)` for all
`k : ZMod 11`: `-4` for `k = 10` (`TCA`) and `0` otherwise. -/
theorem nussinovEnergy_phi0_one (k : ZMod 11) :
    nussinovEnergy (phi (fun _ : Fin 1 ↦ k)) 1 3 = if k = 10 then -4 else 0 := by
  let x := phi (fun _ : Fin 1 ↦ k)
  rw [nussinovEnergy_one (by decide) x]
  have hx_eq : nussinovEnergy0 x 0 3 = min ((x 0).interactionEnergy (x 2)) 0 := by
    apply le_antisymm
    · rw [nussinovEnergy0_eq x (by decide) (by decide)]
      refine le_min (le_trans (fold_min_le_left _ _ _) ?_) ?_
      · rw [nussinovEnergy0_eq_zero x (Or.inl (by decide)), zero_add]; rfl
      · have hmem : (⟨1, mem_Ico.mpr ⟨by decide, by decide⟩⟩ :
            {j // j ∈ Ico 1 3}) ∈ (Ico 1 3).attach := mem_attach _ _
        refine le_trans (fold_min_le_mem _ _ _ hmem) ?_; dsimp
        rw [nussinovEnergy0_eq_zero x (Or.inl (by decide)),
          nussinovEnergy0_eq_zero x (Or.inl (by decide))]; simp
    · rw [nussinovEnergy0_eq x (by decide) (by decide)]
      refine le_fold_min _ _ _ _ ?_ ?_
      · rw [nussinovEnergy0_eq_zero x (Or.inl (by decide)), zero_add]; exact min_le_left _ _
      · intro ⟨j, hj⟩ _; dsimp; have hj' := mem_Ico.mp hj
        rw [nussinovEnergy0_eq_zero x (Or.inl (by omega)),
          nussinovEnergy0_eq_zero x (Or.inl (by omega)), add_zero]
        exact min_le_right _ _
  have h0 : x 0 = phi0 k 0 := by dsimp only [x]; rw [phi_apply_fin]; rfl
  have h2 : x 2 = phi0 k 2 := by dsimp only [x]; rw [phi_apply_fin]; rfl
  rw [hx_eq, h0, h2]; fin_cases k <;> decide

end Proposition1

/-! ### Six-block avoidance criterion, refutation of stem `≤ 1`, and sharp stem bound `≤ 2` -/

section Lemma2

private lemma mul_add_lt_mul_six {m q r : ℕ} (hq : q < 6) (hr : r < m) :
    m * q + r < m * 6 := by nlinarith

private def sixBlockWord {m n : ℕ} (hm : 0 < m) (x : Fin (m * n) → Nucleotide)
    (b : Fin 6 → Fin n) : Fin (m * 6) → Nucleotide := fun k ↦
  x ⟨m * (b ⟨k.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩).1 + k.1 % m, by
    have hb := (b ⟨k.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩).isLt
    have hr := Nat.mod_lt k.1 hm; nlinarith⟩

private theorem sixBlockWord_at {m n : ℕ} (hm : 0 < m) (x : Fin (m * n) → Nucleotide)
    (b : Fin 6 → Fin n) (q : Fin 6) (r : ℕ) (hr : r < m) :
    sixBlockWord hm x b ⟨m * q.1 + r, mul_add_lt_mul_six q.isLt hr⟩ =
      x ⟨m * (b q).1 + r, by have := (b q).isLt; nlinarith⟩ := by
  dsimp only [sixBlockWord]
  have hdiv : (m * q.1 + r) / m = q.1 := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (m * q.1 + r) % m = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  congr 1; ext; dsimp; simp [hdiv, hmod]

private theorem sixBlockWord_mem {m n : ℕ} (hm : 0 < m) (U : Set (Fin m → Nucleotide))
    {x : Fin (m * n) → Nucleotide}
    (hx : ∀ i : Fin n, (fun j : Fin m ↦ x ⟨m * i.1 + j.1, by nlinarith [i.isLt, j.isLt]⟩) ∈ U)
    (b : Fin 6 → Fin n) :
    ∀ r : Fin 6, (fun s : Fin m ↦
      sixBlockWord hm x b ⟨m * r.1 + s.1, by nlinarith [r.isLt, s.isLt]⟩) ∈ U := by
  intro r
  have heq : (fun s : Fin m ↦
      sixBlockWord hm x b ⟨m * r.1 + s.1, by nlinarith [r.isLt, s.isLt]⟩) =
      fun s : Fin m ↦ x ⟨m * (b r).1 + s.1, by have := (b r).isLt; nlinarith [s.isLt]⟩ := by
    ext s; exact sixBlockWord_at hm x b r s.1 s.isLt
  rw [heq]; exact hx (b r)

/-- If every concatenation of `6` blocks from `U ⊆ S_{DNA}^m` avoids length-`l` disjoint
secondary-complement subsequences (`2 ≤ l ≤ m / 2`), then every `n`-block concatenation (`n ≥ 6`)
avoids length-`L` disjoint secondary-complement subsequences for all `L > l`. -/
theorem no_disjointSecComp_of_six_blocks {m l n : ℕ} (U : Set (Fin m → Nucleotide))
    (hn : 6 ≤ n) (hl1 : 2 ≤ l) (hl2 : l ≤ m / 2)
    (hU6 : ∀ y ∈ {w : Fin (m * 6) → Nucleotide |
        ∀ i : Fin 6, (fun j : Fin m ↦ w ⟨m * i.1 + j.1, by nlinarith [i.isLt, j.isLt]⟩) ∈ U},
      ¬ IsDisjointSecCompSubseq y l) :
    ∀ x ∈ {w : Fin (m * n) → Nucleotide |
        ∀ i : Fin n, (fun j : Fin m ↦ w ⟨m * i.1 + j.1, by nlinarith [i.isLt, j.isLt]⟩) ∈ U},
      ∀ L, l < L → ¬ IsDisjointSecCompSubseq x L := by
  intro x hx L hL hdisj
  have hm_pos : 0 < m := by omega
  have hlm : l ≤ m := by omega
  have hl_sub : IsDisjointSecCompSubseq x l := isDisjointSecCompSubseq_of_le (by omega) hdisj
  rw [isDisjointSecCompSubseq_def] at hl_sub
  obtain ⟨i, j, hij, hjn, hcomp⟩ := hl_sub
  let bi : ℕ := i / m; let bi' : ℕ := (i + l - 1) / m
  let bj : ℕ := j / m; let bj' : ℕ := (j + l - 1) / m
  have hbi_eq : m * bi + i % m = i := Nat.div_add_mod i m
  have hbj_eq : m * bj + j % m = j := Nat.div_add_mod j m
  have hi_mod : i % m < m := Nat.mod_lt i hm_pos; have hj_mod : j % m < m := Nat.mod_lt j hm_pos
  have hdiv_succ : ∀ s, (s + l - 1) / m ≤ s / m + 1 := fun s ↦ by
    have hs_eq := Nat.div_add_mod s m; have hs_mod := Nat.mod_lt s hm_pos
    have hm2 : Nat.succ (s / m + 1) * m = m * (s / m) + 2 * m := by rw [Nat.succ_eq_add_one]; ring
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega))
  have hbi'_le_succ : bi' ≤ bi + 1 := hdiv_succ i
  have hbj'_le_succ : bj' ≤ bj + 1 := hdiv_succ j
  have hbi_le_bi' : bi ≤ bi' := Nat.div_le_div_right (by omega)
  have hbi'_le_bj : bi' ≤ bj := Nat.div_le_div_right (by omega)
  have hbj_le_bj' : bj ≤ bj' := Nat.div_le_div_right (by omega)
  have hbj'_lt_n : bj' < n := Nat.div_lt_of_lt_mul (by omega)
  by_cases hsep : bi' < bj
  · let b : Fin 6 → Fin n :=
      ![⟨bi, by omega⟩, ⟨bi', by omega⟩, ⟨bj, by omega⟩, ⟨bj', hbj'_lt_n⟩,
        ⟨0, by omega⟩, ⟨0, by omega⟩]
    refine hU6 (sixBlockWord hm_pos x b) (sixBlockWord_mem hm_pos U hx b) ?_
    rw [isDisjointSecCompSubseq_def]
    have hseg : ∀ (s bs bs' q₀ : ℕ) (hq0 : q₀ + 1 < 6),
        bs = s / m → bs' = (s + l - 1) / m → bs' ≤ bs + 1 →
        (b ⟨q₀, by omega⟩).1 = bs → (b ⟨q₀ + 1, hq0⟩).1 = bs' →
        ∀ t (ht : t < l) (hs_bnd : s + t < m * n) (hw_bnd : q₀ * m + s % m + t < m * 6),
        sixBlockWord hm_pos x b ⟨q₀ * m + s % m + t, hw_bnd⟩ = x ⟨s + t, hs_bnd⟩ := by
      intro s bs bs' q₀ hq0 hbs hbs' hbs_succ hb0 hb1 t ht hs_bnd hw_bnd
      have hs_eq : m * bs + s % m = s := hbs ▸ Nat.div_add_mod s m
      have hs_mod : s % m < m := Nat.mod_lt s hm_pos
      by_cases hwrap : s % m + t < m
      · rw [show (⟨q₀ * m + s % m + t, hw_bnd⟩ : Fin (m * 6)) =
            ⟨m * (⟨q₀, by omega⟩ : Fin 6).1 + (s % m + t), mul_add_lt_mul_six (by omega) hwrap⟩
            from Fin.ext (by dsimp; ring), sixBlockWord_at hm_pos x b ⟨q₀, by omega⟩ _ hwrap]
        exact congrArg x (Fin.ext (by dsimp; rw [hb0]; omega))
      · have hwrap2 : s % m + t - m < m := by omega
        have hmq : m * (q₀ + 1) = q₀ * m + m := by ring
        have hmb : m * (bs + 1) = m * bs + m := by ring
        have h_eq : s + t = m * (bs + 1) + (s % m + t - m) := by omega
        have hdiv : (s + t) / m = bs + 1 := by
          rw [h_eq, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hwrap2, add_zero]
        have hbs'_eq : bs' = bs + 1 :=
          le_antisymm hbs_succ (hbs' ▸ hdiv ▸ Nat.div_le_div_right (by omega))
        rw [show (⟨q₀ * m + s % m + t, hw_bnd⟩ : Fin (m * 6)) =
            ⟨m * (⟨q₀ + 1, hq0⟩ : Fin 6).1 + (s % m + t - m), mul_add_lt_mul_six hq0 hwrap2⟩
            from Fin.ext (by dsimp; omega), sixBlockWord_at hm_pos x b ⟨q₀ + 1, hq0⟩ _ hwrap2]
        exact congrArg x (Fin.ext (by dsimp; rw [hb1, hbs'_eq]; exact h_eq.symm))
    refine ⟨i % m, 2 * m + j % m, by omega, by omega, fun t ht ↦ ?_⟩
    rw [show (⟨i % m + t, by omega⟩ : Fin (m * 6)) = ⟨0 * m + i % m + t, by omega⟩ from
        Fin.ext (by dsimp; omega), hseg i bi bi' 0 (by omega) rfl rfl hbi'_le_succ rfl rfl t ht
        (by omega) (by omega),
      show (⟨2 * m + j % m + l - 1 - t, by omega⟩ : Fin (m * 6)) =
        ⟨2 * m + j % m + (l - 1 - t), by omega⟩ from Fin.ext (by dsimp; omega),
      hseg j bj bj' 2 (by omega) rfl rfl hbj'_le_succ rfl rfl (l - 1 - t)
        (by omega) (by omega) (by omega),
      show (⟨j + (l - 1 - t), by omega⟩ : Fin (m * n)) =
        ⟨j + l - 1 - t, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hcomp t ht
  · have hbi'_eq_bj : bi' = bj := by omega
    let b : Fin 6 → Fin n := fun r ↦ ⟨min (bi + r.1) (n - 1), by omega⟩
    refine hU6 (sixBlockWord hm_pos x b) (sixBlockWord_mem hm_pos U hx b) ?_
    rw [isDisjointSecCompSubseq_def]
    have hmbi_le : m * bi ≤ i := by omega
    have hlt_3m : j + l - 1 < m * (bi + 3) := by
      have hm1 : m * (bj' + 1) = m * bj' + m := by ring
      have hdiv_bj' : m * bj' + (j + l - 1) % m = j + l - 1 := Nat.div_add_mod (j + l - 1) m
      have hmod_bj' : (j + l - 1) % m < m := Nat.mod_lt (j + l - 1) hm_pos
      have h1 : j + l - 1 < m * (bj' + 1) := by omega
      have h2 : m * (bj' + 1) ≤ m * (bi + 3) := Nat.mul_le_mul_left m (by omega)
      omega
    have h_3m_le : m * (bi + 3) ≤ m * bi + m * 6 := by
      have hm36 : m * (bi + 3) + m * 3 = m * bi + m * 6 := by ring
      omega
    have shift_eq : ∀ u (hu : m * bi ≤ u) (hu3 : u < m * (bi + 3)) (hun : u < m * n),
        sixBlockWord hm_pos x b ⟨u - m * bi, by omega⟩ = x ⟨u, hun⟩ := fun u hu hu3 hun ↦ by
      have hm3 : m * (bi + 3) = m * bi + m * 3 := by ring
      have hq_lt : (u - m * bi) / m < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hr_lt : (u - m * bi) % m < m := Nat.mod_lt _ hm_pos
      have hdiv_add := Nat.div_add_mod (u - m * bi) m
      rw [show (⟨u - m * bi, by omega⟩ : Fin (m * 6)) =
          ⟨m * (⟨(u - m * bi) / m, by omega⟩ : Fin 6).1 + (u - m * bi) % m,
            mul_add_lt_mul_six (by omega) hr_lt⟩ from Fin.ext (by dsimp; omega),
        sixBlockWord_at hm_pos x b _ _ hr_lt]
      have hu_eq : u = m * bi + (u - m * bi) := (Nat.add_sub_of_le hu).symm
      have hq_eq : bi + (u - m * bi) / m = u / m := by
        conv_rhs => rw [hu_eq, Nat.mul_add_div hm_pos]
      have hr_eq : (u - m * bi) % m = u % m := by conv_rhs => rw [hu_eq, Nat.mul_add_mod]
      have hdiv_lt : u / m < n := Nat.div_lt_of_lt_mul hun
      have hb_eq : (b ⟨(u - m * bi) / m, by omega⟩).1 = u / m := by dsimp [b]; omega
      exact congrArg x (Fin.ext (by dsimp; rw [hb_eq, hr_eq]; exact Nat.div_add_mod u m))
    refine ⟨i - m * bi, j - m * bi, by omega, by omega, fun t ht ↦ ?_⟩
    rw [show (⟨(i - m * bi) + t, by omega⟩ : Fin (m * 6)) = ⟨i + t - m * bi, by omega⟩ from
        Fin.ext (by dsimp; omega), shift_eq (i + t) (by omega) (by omega) (by omega),
      show (⟨(j - m * bi) + l - 1 - t, by omega⟩ : Fin (m * 6)) =
        ⟨j + l - 1 - t - m * bi, by omega⟩ from Fin.ext (by dsimp; omega),
      shift_eq (j + l - 1 - t) (by omega) (by omega) (by omega)]
    exact hcomp t ht

private theorem hasStem_two_of_nested_pairs {n : ℕ} {x : Fin n → Nucleotide}
    {a₁ a₂ b₂ b₁ : Fin n} (h1 : a₁.1 + 1 = a₂.1) (h2 : a₂ < b₂) (h3 : b₂.1 + 1 = b₁.1)
    (hp1 : Nucleotide.IsSecComp (x a₁) (x b₁)) (hp2 : Nucleotide.IsSecComp (x a₂) (x b₂)) :
    HasSecondaryStructureStem x 2 := by
  have ha1_lt : a₁ < b₁ := Fin.lt_def.mpr (by have : (a₂ : ℕ) < b₂ := h2; omega)
  have hdisj1 : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
    have : (a₂ : ℕ) < b₂ := h2
    exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
      Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
  let P : ValidSecondaryStructure x :=
    { pairs := {(a₁, b₁), (a₂, b₂)}
      ordered := fun p hp ↦ (mem_insert.mp hp).elim (fun e ↦ e ▸ ha1_lt)
        (fun hs ↦ mem_singleton.mp hs ▸ h2)
      pairing := fun p hp ↦ (mem_insert.mp hp).elim (fun e ↦ e ▸ hp1)
        (fun hs ↦ mem_singleton.mp hs ▸ hp2)
      disjoint := fun p hp q hq hpq ↦ by
        rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
        · exact absurd rfl hpq
        · rw [mem_singleton.mp hq']; exact hdisj1
        · rw [mem_singleton.mp hp']
          exact ⟨hdisj1.1.symm, hdisj1.2.2.1.symm, hdisj1.2.1.symm, hdisj1.2.2.2.symm⟩
        · rw [mem_singleton.mp hp', mem_singleton.mp hq'] at hpq; exact absurd rfl hpq
      noncrossing := fun p hp q hq ⟨c1, _, c3⟩ ↦ by
        rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
        · exact lt_irrefl _ c1
        · rw [mem_singleton.mp hq'] at c3; change (b₁ : ℕ) < b₂ at c3; omega
        · rw [mem_singleton.mp hp'] at c1; change (a₂ : ℕ) < a₁ at c1; omega
        · rw [mem_singleton.mp hp', mem_singleton.mp hq'] at c1; exact lt_irrefl _ c1 }
  rw [hasSecondaryStructureStem_iff]
  refine ⟨P, (hasStemOfLength_iff P 2).mpr ⟨![(a₁, b₁), (a₂, b₂)], ?_, ?_⟩⟩
  · intro t; fin_cases t
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  · intro t ht; rcases (by omega : t = 0) with rfl; exact ⟨h1.symm, Or.inl h3⟩

private theorem phi_ten4_stem_two :
    HasSecondaryStructureStem (phi (![10, 10, 10, 10] : Fin 4 → ZMod 11)) 2 := by
  have hx : ∀ k : Fin 4 → ZMod 11, ∀ i : Fin 12,
      phi k i = phi0 (k ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
        ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩ := fun k i ↦ phi_apply_fin k i
  exact hasStem_two_of_nested_pairs (a₁ := 2) (a₂ := 3) (b₂ := 8) (b₁ := 9) rfl (by decide) rfl
    (by rw [hx _ 2, hx _ 9]; decide) (by rw [hx _ 3, hx _ 8]; decide)

/-- Counterexample refuting the stem-length `≤ 1` claim on `SCode`: `phi ![10, 10, 10, 10]`
(`TCATCATCATCA`) belongs to `SCode 4` and has a secondary structure stem of length `2`. -/
theorem not_SCode_stem_le_one : ∃ x ∈ SCode 4, HasSecondaryStructureStem x 2 :=
  ⟨phi (![10, 10, 10, 10] : Fin 4 → ZMod 11), phi_mem_SCode _, phi_ten4_stem_two⟩

/-- For every `n ≥ 3`, `SCode n` contains a codeword (`TCA ... TCA`) with stem length `2`. -/
theorem exists_SCode_stem_two_of_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ x ∈ SCode n, HasSecondaryStructureStem x 2 := by
  let x := phi (fun _ : Fin n ↦ (10 : ZMod 11))
  have hx_at : ∀ k (hk : k < 3 * n), x ⟨k, hk⟩ = phi0 10 ⟨k % 3, Nat.mod_lt _ (by decide)⟩ :=
    fun k hk ↦ by dsimp only [x]; rw [phi_apply_fin]
  exact ⟨x, phi_mem_SCode _, hasStem_two_of_nested_pairs
    (a₁ := ⟨2, by omega⟩) (a₂ := ⟨3, by omega⟩) (b₂ := ⟨5, by omega⟩) (b₁ := ⟨6, by omega⟩)
    rfl (Fin.lt_def.mpr (by dsimp; omega)) rfl
    (by rw [hx_at 2 _, hx_at 6 _]; decide) (by rw [hx_at 3 _, hx_at 5 _]; decide)⟩

/-- In any codeword `x ∈ SCode n`, every occurrence of `T` is immediately followed by `C`. -/
theorem SCode_T_next_eq_C {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n)
    {k : ℕ} (hk : k < 3 * n) (hT : x ⟨k, hk⟩ = .T) :
    ∃ hk1 : k + 1 < 3 * n, x ⟨k + 1, hk1⟩ = .C := by
  rw [mem_SCode_iff] at hx
  obtain ⟨z, hz⟩ := mem_S_iff.mp (hx ⟨k / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
  have hphiT : phi0 z ⟨k % 3, Nat.mod_lt _ (by omega)⟩ = .T := by
    have hblk := congrArg (fun w ↦ w ⟨k % 3, Nat.mod_lt _ (by omega)⟩) hz
    rw [blockEquiv_symm_apply, show (⟨3 * (k / 3) + k % 3, by omega⟩ : Fin (3 * n)) =
      ⟨k, hk⟩ from Fin.ext (by dsimp; omega)] at hblk
    exact hblk.trans hT
  have h_next : ∀ (a : ZMod 11) (j : Fin 3), phi0 a j = .T →
      j.1 + 1 < 3 ∧ (if h : j.1 + 1 < 3 then phi0 a ⟨j.1 + 1, h⟩ = .C else False) := by
    intro a j; fin_cases a <;> fin_cases j <;> decide
  obtain ⟨hj1, hC'⟩ := h_next z ⟨k % 3, Nat.mod_lt _ (by omega)⟩ hphiT
  have hC : phi0 z ⟨k % 3 + 1, hj1⟩ = .C := by simpa [hj1] using hC'
  have hk1 : k + 1 < 3 * n := by
    have : k / 3 + 1 ≤ n := Nat.div_lt_of_lt_mul (by omega); dsimp at hj1; omega
  refine ⟨hk1, ?_⟩
  have hblk := congrArg (fun w ↦ w ⟨k % 3 + 1, hj1⟩) hz
  rw [blockEquiv_symm_apply, show (⟨3 * (k / 3) + (k % 3 + 1), by omega⟩ : Fin (3 * n)) =
    ⟨k + 1, hk1⟩ from Fin.ext (by dsimp; omega)] at hblk
  exact hblk.symm.trans hC

/-- No codeword in `SCode n` contains disjoint secondary-complement subsequences of length `3`. -/
theorem SCode_no_disjointSecComp_three {n : ℕ} {x : Fin (3 * n) → Nucleotide}
    (hx : x ∈ SCode n) : ¬ IsDisjointSecCompSubseq x 3 := by
  intro h; rw [isDisjointSecCompSubseq_def] at h
  obtain ⟨i, j, hij, hjn, hcomp⟩ := h
  have hpair : ∀ t (ht : t < 3), (x ⟨i + t, by omega⟩ = .A ∧ x ⟨j + 3 - 1 - t, by omega⟩ = .T) ∨
      (x ⟨i + t, by omega⟩ = .T ∧ x ⟨j + 3 - 1 - t, by omega⟩ = .A) := fun t ht ↦
    (Nucleotide.isSecComp_of_ne_G (SCode_ne_G hx _) (SCode_ne_G hx _)).mp (hcomp t ht)
  have h_not_T : ∀ t (ht : t + 1 < 3), x ⟨i + t, by omega⟩ ≠ .T := fun t ht hT ↦ by
    obtain ⟨_, hC⟩ := SCode_T_next_eq_C hx (by omega) hT
    rw [show (⟨i + t + 1, by omega⟩ : Fin (3 * n)) = ⟨i + (t + 1), by omega⟩ from
      Fin.ext (by dsimp; omega)] at hC
    rcases hpair (t + 1) ht with ⟨hA, _⟩ | ⟨hT', _⟩ <;> simp_all
  have hxj2 : x ⟨j + 3 - 1 - 0, by omega⟩ = .T :=
    (hpair 0 (by decide)).elim And.right (fun h ↦ absurd h.1 (h_not_T 0 (by decide)))
  have hxj1 : x ⟨j + 3 - 1 - 1, by omega⟩ = .T :=
    (hpair 1 (by decide)).elim And.right (fun h ↦ absurd h.1 (h_not_T 1 (by decide)))
  obtain ⟨_, hC⟩ := SCode_T_next_eq_C hx (by omega) hxj1
  rw [show (⟨j + 3 - 1 - 1 + 1, by omega⟩ : Fin (3 * n)) = ⟨j + 3 - 1 - 0, by omega⟩ from
    Fin.ext (by dsimp only; omega), hxj2] at hC
  exact absurd hC (by decide)

/-- Every codeword in `SCode n` is free from secondary structures of stem length greater than
`2`. -/
theorem SCode_no_stem_gt_two {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n) :
    ∀ m, 2 < m → ¬ HasSecondaryStructureStem x m :=
  no_stem_gt_of_no_disjointSecComp (by omega) (SCode_no_disjointSecComp_three hx)

end Lemma2

/-! ### Metric properties of `phiDist` and isometry of `phi` -/

section Proposition2

private def blockFinEquiv (n : ℕ) : Fin n × Fin 3 ≃ Fin (3 * n) where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := Fin.ext (by dsimp; omega)

private theorem hammingDist_blockEquiv {n : ℕ} (x y : Fin (3 * n) → Nucleotide) :
    hammingDist x y =
      ∑ i : Fin n, hammingDist ((blockEquiv n).symm x i) ((blockEquiv n).symm y i) := by
  have hcard : (univ.filter (fun k : Fin (3 * n) ↦ x k ≠ y k)).card =
      (univ.filter (fun p : Fin n × Fin 3 ↦
        (blockEquiv n).symm x p.1 p.2 ≠ (blockEquiv n).symm y p.1 p.2)).card := by
    refine card_nbij' (blockFinEquiv n).symm (blockFinEquiv n) ?_ ?_
      (fun k _ ↦ (blockFinEquiv n).apply_symm_apply k)
      (fun p _ ↦ (blockFinEquiv n).symm_apply_apply p)
    · intro k hk; simp only [blockFinEquiv, Equiv.coe_fn_symm_mk] at hk ⊢
      simpa [blockEquiv_symm_apply, show (⟨3 * (k.1 / 3) + k.1 % 3, by omega⟩ : Fin (3 * n)) = k
        from Fin.ext (by dsimp; omega)] using hk
    · intro p hp; simp only [blockFinEquiv, Equiv.coe_fn_mk] at hp ⊢
      simpa [blockEquiv_symm_apply] using hp
  simp only [hammingDist]
  rw [hcard, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ ↦ (card_filter _ _).symm

/-- `phi` preserves Hamming distance: `d_H(φ(x), φ(y)) = d(x, y)`. -/
theorem hammingDist_phi {n : ℕ} (x y : Fin n → ZMod 11) :
    hammingDist (phi x) (phi y) = phiDist x y := by
  rw [hammingDist_blockEquiv, phiDist_def]; simp [phiCoordDist_def]

/-- Reflexivity of `phiDist`. -/
@[simp] theorem phiDist_self {n : ℕ} (x : Fin n → ZMod 11) : phiDist x x = 0 := by
  rw [← hammingDist_phi, hammingDist_self]

/-- Non-degeneracy of `phiDist`. -/
@[simp] theorem phiDist_eq_zero {n : ℕ} {x y : Fin n → ZMod 11} : phiDist x y = 0 ↔ x = y := by
  rw [← hammingDist_phi, hammingDist_eq_zero]; exact phi_injective.eq_iff

/-- Symmetry of `phiDist`. -/
theorem phiDist_comm {n : ℕ} (x y : Fin n → ZMod 11) : phiDist x y = phiDist y x := by
  rw [← hammingDist_phi, ← hammingDist_phi, hammingDist_comm]

/-- Triangle inequality for `phiDist`. -/
theorem phiDist_triangle {n : ℕ} (x y z : Fin n → ZMod 11) :
    phiDist x z ≤ phiDist x y + phiDist y z := by
  rw [← hammingDist_phi, ← hammingDist_phi, ← hammingDist_phi]
  exact hammingDist_triangle (phi x) (phi y) (phi z)

/-- `phi` restricts to a bijection from `Fin n → ZMod 11` onto `SCode n`. -/
theorem phi_bijOn_SCode (n : ℕ) : Set.BijOn (@phi n) Set.univ (SCode n) := by
  refine ⟨fun x _ ↦ phi_mem_SCode x, phi_injective.injOn, fun w hw ↦ ?_⟩
  rw [mem_SCode_iff] at hw
  choose x hx using fun i ↦ mem_S_iff.mp (hw i)
  refine ⟨x, Set.mem_univ _, (blockEquiv n).symm.injective ?_⟩
  rw [blockEquiv_symm_phi]; ext i j; exact congrFun (hx i) j

/-- `phi` is a bijection from `Fin n → ZMod 11` onto `SCode n` preserving distance. -/
theorem phi_isometry (n : ℕ) :
    Set.BijOn (@phi n) Set.univ (SCode n) ∧
      ∀ x y : Fin n → ZMod 11, hammingDist (phi x) (phi y) = phiDist x y :=
  ⟨phi_bijOn_SCode n, hammingDist_phi⟩

/-- Type synonym for `Fin n → ZMod 11` equipped with the induced `φ`-metric `phiDist`. -/
@[ext]
structure WithPhiDist (n : ℕ) where
  /-- Underlying `ZMod 11` vector. -/
  toFun : Fin n → ZMod 11

/-- Metric-space embedding from `WithPhiDist n` into Hamming space over `Nucleotide`. -/
def withPhiDistMap (n : ℕ) (x : WithPhiDist n) : Hamming (fun _ : Fin (3 * n) ↦ Nucleotide) :=
  Hamming.toHamming (phi x.toFun)

/-- Evaluation lemma for `withPhiDistMap`. -/
theorem withPhiDistMap_apply (n : ℕ) (x : WithPhiDist n) :
    withPhiDistMap n x = Hamming.toHamming (phi x.toFun) := (rfl)

/-- `withPhiDistMap` is injective. -/
theorem withPhiDistMap_injective (n : ℕ) : Function.Injective (withPhiDistMap n) := fun _ _ h ↦ by
  ext i; exact congrFun (phi_injective (Hamming.toHamming.injective h)) i

/-- Metric space structure on `WithPhiDist n` induced by `phi` into Hamming space. -/
noncomputable instance instMetricSpaceWithPhiDist (n : ℕ) : MetricSpace (WithPhiDist n) :=
  MetricSpace.induced (withPhiDistMap n) (withPhiDistMap_injective n) inferInstance

/-- `withPhiDistMap` is an `Isometry` onto `Hamming.toHamming '' SCode n`. -/
theorem phi_isometry_isometry (n : ℕ) : Isometry (withPhiDistMap n) :=
  MetricSpace.isometry_induced (withPhiDistMap n) (withPhiDistMap_injective n)

/-- Distance on `WithPhiDist n` equals `phiDist` cast to `ℝ`. -/
theorem withPhiDist_dist_eq {n : ℕ} (x y : WithPhiDist n) :
    dist x y = (phiDist x.toFun y.toFun : ℝ) := by
  rw [← (phi_isometry_isometry n).dist_eq x y, withPhiDistMap_apply, withPhiDistMap_apply,
    Hamming.dist_eq_hammingDist, ← hammingDist_phi]; rfl

/-- `withPhiDistMap` is a bijection from `Set.univ` onto `Hamming.toHamming '' SCode n`. -/
theorem phi_isometry_bijOn (n : ℕ) :
    Set.BijOn (withPhiDistMap n) Set.univ (Hamming.toHamming '' SCode n) := by
  refine ⟨fun x _ ↦ ⟨phi x.toFun, phi_mem_SCode x.toFun, rfl⟩,
    (withPhiDistMap_injective n).injOn, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x, -, hx⟩ := (phi_bijOn_SCode n).surjOn hw
  exact ⟨⟨x⟩, Set.mem_univ _, by rw [withPhiDistMap_apply, hx]⟩

end Proposition2

/-! ### Code parameters of `phi '' C` and refutation of the stem `≤ 1` claim -/

section Theorem1

/-- Every code `C ⊆ Fin n → ZMod 11` maps under `phi` to a DNA code `phi '' C` of the same
cardinality, minimum Hamming distance `phiMinDist C`, and stem length at most `2`. -/
theorem phi_code_parameters {n : ℕ} (C : Set (Fin n → ZMod 11)) :
    Nat.card (phi '' C) = Nat.card C ∧
      Set.hammingMinDist (phi '' C) = phiMinDist C ∧
      ∀ y ∈ phi '' C, ∀ m, 2 < m → ¬ HasSecondaryStructureStem y m := by
  refine ⟨Nat.card_image_of_injective phi_injective C, ?_, ?_⟩
  · rw [Set.hammingMinDist_def, phiMinDist_def]; congr 1; ext d; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, huv, rfl⟩
      exact ⟨x, hx, y, hy, fun hxy ↦ huv (congrArg phi hxy), (hammingDist_phi x y).symm⟩
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨phi x, ⟨x, hx, rfl⟩, phi y, ⟨y, hy, rfl⟩,
        fun huv ↦ hxy (phi_injective huv), hammingDist_phi x y⟩
  · rintro _ ⟨x, _, rfl⟩ m hm; exact SCode_no_stem_gt_two (phi_mem_SCode x) m hm

/-- Counterexample refuting the stem-length `≤ 1` bound: there exists `n ≥ 1` and a nontrivial
code `C ⊆ Fin n → ZMod 11` with `phiMinDist C ≤ n` whose image `phi '' C` contains a codeword
with stem length `2`. -/
theorem theorem1_stem_le_one_refuted :
    ∃ (n : ℕ) (C : Set (Fin n → ZMod 11)),
      1 ≤ n ∧ C.Nontrivial ∧ phiMinDist C ≤ n ∧
        ∃ y ∈ phi '' C, HasSecondaryStructureStem y 2 := by
  let a : Fin 4 → ZMod 11 := ![10, 10, 10, 10]
  let b : Fin 4 → ZMod 11 := ![10, 10, 10, 0]
  have hab : a ≠ b := fun h ↦ by have h3 := congrFun h 3; revert h3; decide
  have hdist : phiDist a b = 2 := by
    rw [phiDist_def, Fin.sum_univ_four]
    simp only [a, b, phiCoordDist_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    decide
  have hmin : phiMinDist {a, b} ≤ 4 := by
    rw [phiMinDist_def]
    exact le_trans (Nat.sInf_le ⟨a, Set.mem_insert a {b}, b, Set.mem_insert_of_mem a rfl,
      hab, hdist⟩) (by omega)
  exact ⟨4, {a, b}, by omega, ⟨a, Set.mem_insert a {b}, b, Set.mem_insert_of_mem a rfl, hab⟩,
    hmin, phi a, ⟨a, Set.mem_insert a {b}, rfl⟩, phi_ten4_stem_two⟩

/-- Literal negation of the `SCode` stem-length `≤ 1` claim in Lemma 2 and Theorem 1. -/
theorem lemma2_stem_le_one_literal_refuted :
    ¬ (∀ (n : ℕ) (x : Fin (3 * n) → Nucleotide), x ∈ SCode n →
      ∀ m, 1 < m → ¬ HasSecondaryStructureStem x m) :=
  fun h ↦ let ⟨x, hx, hs⟩ := not_SCode_stem_le_one; h 4 x hx 2 (by omega) hs

end Theorem1

/-! ### Complement distance, `C ∪ C^c` parameters, and reverse-complement constraint -/

section Lemmas345

/-- Distinctness of any two triplets in `S` under Watson–Crick complementation. -/
theorem one_le_hammingDist_compSeq_S {u v : Fin 3 → Nucleotide} (hu : u ∈ S) (hv : v ∈ S) :
    1 ≤ hammingDist u (compSeq v) := by
  rw [mem_S_iff] at hu hv; obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
  have hne : ∀ x y : ZMod 11, phi0 x ≠ compSeq (phi0 y) := by
    simp only [Function.ne_iff, compSeq_apply]; decide
  exact Nat.succ_le_of_lt (hammingDist_pos.mpr (hne a b))

private theorem blockEquiv_symm_compSeq {n : ℕ} (y : Fin (3 * n) → Nucleotide) (i : Fin n) :
    (blockEquiv n).symm (compSeq y) i = compSeq ((blockEquiv n).symm y i) := by
  ext j; simp [blockEquiv_symm_apply, compSeq_apply]

/-- Any two codewords `x, y ∈ SCode n` satisfy `d_H(x, y^c) ≥ n`. -/
theorem le_hammingDist_compSeq_SCode {n : ℕ} {x y : Fin (3 * n) → Nucleotide}
    (hx : x ∈ SCode n) (hy : y ∈ SCode n) : n ≤ hammingDist x (compSeq y) := by
  rw [hammingDist_blockEquiv]; rw [mem_SCode_iff] at hx hy
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, hammingDist ((blockEquiv n).symm x i) ((blockEquiv n).symm (compSeq y) i) :=
      sum_le_sum fun i _ ↦ by
        rw [blockEquiv_symm_compSeq]; exact one_le_hammingDist_compSeq_S (hx i) (hy i)

/-- For `n ≥ 1`, any subcode `C ⊆ SCode n` is disjoint from its complement `compSeq '' C`. -/
theorem disjoint_compSeq_image_SCode {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin (3 * n) → Nucleotide)} (hC : C ⊆ SCode n) : Disjoint C (compSeq '' C) := by
  rw [Set.disjoint_left]; rintro x hx ⟨y, hy, rfl⟩
  have hle := le_hammingDist_compSeq_SCode (hC hx) (hC hy); rw [hammingDist_self] at hle; omega

/-- For a nontrivial DNA code `C ⊆ SCode n` (`n ≥ 1`) with `d_H(C) ≤ n`, `C ∪ C^c` has twice
the cardinality of `C` and the same minimum Hamming distance `d_H(C)`. -/
theorem union_compSeq_parameters {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin (3 * n) → Nucleotide)} (hC : C ⊆ SCode n) (hCnt : C.Nontrivial)
    (hd : Set.hammingMinDist C ≤ n) :
    Nat.card (C ∪ compSeq '' C : Set (Fin (3 * n) → Nucleotide)) = 2 * Nat.card C ∧
      Set.hammingMinDist (C ∪ compSeq '' C) = Set.hammingMinDist C := by
  have hdisj := disjoint_compSeq_image_SCode hn hC
  refine ⟨?_, le_antisymm (Set.hammingMinDist_le_of_subset hCnt Set.subset_union_left) ?_⟩
  · classical
    rw [Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum,
      Nat.card_image_of_injective compSeq_injective]; omega
  · rw [Set.le_hammingMinDist_iff (hCnt.mono Set.subset_union_left)]
    intro u hu v hv huv
    rcases hu with huC | ⟨x, hx, rfl⟩ <;> rcases hv with hvC | ⟨y, hy, rfl⟩
    · exact Set.hammingMinDist_le huC hvC huv
    · exact le_trans hd (le_hammingDist_compSeq_SCode (hC huC) (hC hy))
    · rw [hammingDist_comm]; exact le_trans hd (le_hammingDist_compSeq_SCode (hC hvC) (hC hx))
    · rw [hammingDist_compSeq]
      exact Set.hammingMinDist_le hx hy (fun hxy ↦ huv (congrArg compSeq hxy))

/-- Any two triplets in `S` are distinct after reverse complementation: `d_H(u, v^{rc}) ≥ 1`. -/
theorem one_le_hammingDist_revCompSeq_S {u v : Fin 3 → Nucleotide} (hu : u ∈ S) (hv : v ∈ S) :
    1 ≤ hammingDist u (revCompSeq v) := by
  rw [mem_S_iff] at hu hv; obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
  have hne : ∀ x y : ZMod 11, phi0 x ≠ revCompSeq (phi0 y) := by
    simp only [Function.ne_iff, revCompSeq_apply]; decide
  exact Nat.succ_le_of_lt (hammingDist_pos.mpr (hne a b))

private theorem blockEquiv_symm_revCompSeq {n : ℕ} (y : Fin (3 * n) → Nucleotide) (i : Fin n) :
    (blockEquiv n).symm (revCompSeq y) i = revCompSeq ((blockEquiv n).symm y i.rev) := by
  ext j; simp only [blockEquiv_symm_apply, revCompSeq_apply]
  refine congrArg (fun k ↦ (y k).comp) (Fin.ext ?_)
  have hi : i.1 < n := i.isLt; have hj : j.1 < 3 := j.isLt; simp only [Fin.val_rev]; omega

/-- Any two codewords `x, y ∈ SCode n` satisfy `d_H(x, y^{rc}) ≥ n`. -/
theorem le_hammingDist_revCompSeq_SCode {n : ℕ} {x y : Fin (3 * n) → Nucleotide}
    (hx : x ∈ SCode n) (hy : y ∈ SCode n) : n ≤ hammingDist x (revCompSeq y) := by
  rw [hammingDist_blockEquiv]; rw [mem_SCode_iff] at hx hy
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n,
        hammingDist ((blockEquiv n).symm x i) ((blockEquiv n).symm (revCompSeq y) i) :=
      sum_le_sum fun i _ ↦ by
        rw [blockEquiv_symm_revCompSeq]; exact one_le_hammingDist_revCompSeq_S (hx i) (hy i.rev)

/-- If `C ⊆ Fin n → ZMod 11` has `phiMinDist C ≤ n`, then `phi '' C` satisfies the
reverse-complement constraint. -/
theorem phi_code_revCompConstraint {n : ℕ} {C : Set (Fin n → ZMod 11)}
    (hd : phiMinDist C ≤ n) : SatisfiesRevCompConstraint (phi '' C) := by
  rw [satisfiesRevCompConstraint_iff]; rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
  rw [(phi_code_parameters C).2.1]
  exact le_trans hd (le_hammingDist_revCompSeq_SCode (phi_mem_SCode x) (phi_mem_SCode y))

end Lemmas345

end Papers.arxiv_2211_16096
