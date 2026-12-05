module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawsan Khaskeia, Robert Shwartz,
   "Generalization of the basis theorem for the B-type Coxeter groups", arXiv:2205.00596,
   https://arxiv.org/abs/2205.00596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00596.ParabolicOGS
public import Papers.arxiv_2205_00596.SymmetricFactorization
import Mathlib.Tactic.FinCases

/-!
# Parabolic OGS Characterization of Elementary Elements and Factorizations in $\dot{S}_n \le B_n$

This module formalizes the characterization of standard OGS elementary elements of $S_n$ via the
generalized standard OGS presentation of $\dot{S}_n \le B_n$, together with the recursive parabolic
splitting of generalized standard OGS words of $\dot{S}_n$ into standard OGS elementary
factorizations and the negative-exponent formulas for the elementary factor count $z(\pi)$ and
descent set $\mathrm{des}(\pi)$, from the second half of Section 3 of Sawsan Khaskeia and Robert
Shwartz, *"Generalization of the basis theorem for the B-type Coxeter groups"*,
`arXiv:2205.00596v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.IsBnParabolicSElemWord`,
  `Papers.arxiv_2205_00596.isBnParabolicSWord_of_isBnParabolicSElemWord`,
  `Papers.arxiv_2205_00596.bnWordEval_mem_bnParabolicS_of_isBnParabolicSElemWord`,
  `Papers.arxiv_2205_00596.isSymOGSElementary_iff_bnCanonicalWord`,
  `Papers.arxiv_2205_00596.isSymOGSElementary_perm_iff_bnCanonicalWord`,
  `Papers.arxiv_2205_00596.symMaj_of_isBnParabolicSElemWord`: characterization of standard OGS
  elementary permutations via their generalized standard OGS presentation in $\dot{S}_n \le B_n$.
* `Papers.arxiv_2205_00596.splitBnParabolicWord`,
  `Papers.arxiv_2205_00596.isSymOGSElementaryFactorization_map_splitBnParabolicWord`,
  `Papers.arxiv_2205_00596.symCanonicalElemFactors_eq_map_splitBnParabolicWord`: recursive
  parabolic OGS splitting producing the canonical standard OGS elementary factorization in $S_n$.
* `Papers.arxiv_2205_00596.symElemFactorCount_eq_length_neg_bnCanonicalWord`,
  `Papers.arxiv_2205_00596.symElemFactorCount_perm_eq_length_neg_bnCanonicalWord`,
  `Papers.arxiv_2205_00596.symElemFactorCount_eq_card_neg_bnOGSExp`,
  `Papers.arxiv_2205_00596.symElemFactorCount_perm_eq_card_neg_bnOGSExp`,
  `Papers.arxiv_2205_00596.symDes_eq_toFinset_neg_bnCanonicalWord`,
  `Papers.arxiv_2205_00596.mem_symDes_iff_bnOGSExp_ofPerm_lt_zero`: negative-exponent count and
  descent-set characterizations for elements of $S_n$ and $\dot{S}_n$.
* `Papers.arxiv_2205_00596.bnParabolicS_elementary_example_ten`,
  `Papers.arxiv_2205_00596.bnParabolicS_factorization_example_twelve`: worked examples in
  $\dot{S}_{10}$ and $\dot{S}_{12}$.

## Source correspondence

*  (`main.tex:1045-1124`): `IsBnParabolicSElemWord`,
  `isBnParabolicSWord_of_isBnParabolicSElemWord`,
  `bnWordEval_mem_bnParabolicS_of_isBnParabolicSElemWord`,
  `bnCanonicalWord_ofPerm_of_isSymOGSElementary`, `isSymOGSElementary_iff_bnCanonicalWord`,
  `isSymOGSElementary_perm_iff_bnCanonicalWord`, `symMaj_of_isBnParabolicSElemWord`.
* Worked elementary example in $\dot{S}_{10}$ (`main.tex:1126-1157`):
  `bnParabolicS_elementary_example_ten`.
*  (`main.tex:1162-1256`): `splitBnParabolicWord`,
  `isBnParabolicSElemWord_mem_splitBnParabolicWord`, `bnWordEval_prod_splitBnParabolicWord`,
  `length_splitBnParabolicWord`, `isSymOGSElementaryFactorization_map_splitBnParabolicWord`,
  `symCanonicalElemFactors_eq_map_splitBnParabolicWord`,
  `symElemFactorCount_eq_length_neg_bnCanonicalWord`,
  `symElemFactorCount_perm_eq_length_neg_bnCanonicalWord`,
  `symElemFactorCount_eq_card_neg_bnOGSExp`, `symElemFactorCount_perm_eq_card_neg_bnOGSExp`,
  `symDes_eq_toFinset_neg_bnCanonicalWord`, `mem_symDes_iff_bnOGSExp_ofPerm_lt_zero`.
* Worked factorization example in $\dot{S}_{12}$ (`main.tex:1259-1282`):
  `bnParabolicS_factorization_example_twelve`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2205_00596

/-! ### Generalized standard OGS characterization of elementary elements in $\dot{S}_n$ -/

/-- Sparse canonical $B_n$ word predicate characterizing generalized standard OGS presentations of
standard OGS elementary elements in $\dot{S}_n \le B_n$: a nonempty canonical $B_n$ word whose
first exponent is strictly negative, whose remaining exponents are strictly positive, and whose
exponents sum to zero. -/
@[expose] def IsBnParabolicSElemWord (n : ℕ) (w : List (ℕ × ℤ)) : Prop :=
  IsBnCanonicalWord n w ∧ w ≠ [] ∧ (∀ h : w ≠ [], (w.head h).2 < 0) ∧
    (∀ p ∈ w.tail, 0 < p.2) ∧ (w.map Prod.snd).sum = 0

theorem isBnParabolicSElemWord_iff (n : ℕ) (w : List (ℕ × ℤ)) :
    IsBnParabolicSElemWord n w ↔
      IsBnCanonicalWord n w ∧ w ≠ [] ∧ (∀ h : w ≠ [], (w.head h).2 < 0) ∧
        (∀ p ∈ w.tail, 0 < p.2) ∧ (w.map Prod.snd).sum = 0 :=
  Iff.rfl

@[simp] theorem not_isBnParabolicSElemWord_nil (n : ℕ) : ¬ IsBnParabolicSElemWord n [] :=
  fun h ↦ h.2.1 rfl

private lemma sum_map_snd_nonneg {l : List (ℕ × ℤ)} (hpos : ∀ p ∈ l, 0 < p.2) :
    0 ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := hpos p List.mem_cons_self
    have hr := ih fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    omega

/-- Every word `w` satisfying `IsBnParabolicSElemWord n w` satisfies the parabolic OGS word
predicate `IsBnParabolicSWord n w`. -/
theorem isBnParabolicSWord_of_isBnParabolicSElemWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSElemWord n w) : IsBnParabolicSWord n w := by
  obtain ⟨hcan, hne, hhead, htail, hsum⟩ := hw
  obtain ⟨hpw, hmem⟩ := (isBnCanonicalWord_iff n w).mp hcan
  rw [isBnParabolicSWord_iff]
  refine ⟨⟨hcan, hhead⟩, hsum, fun r hr1 hr ↦ ?_⟩
  cases w with
  | nil => contradiction
  | cons p₁ tail =>
    cases r with
    | zero => omega
    | succ s =>
      simp only [List.length_cons, List.drop_succ_cons] at hr ⊢
      have hp₁_neg : p₁.2 < 0 := hhead (List.cons_ne_nil _ _)
      have hp₁_b := hmem p₁ List.mem_cons_self
      have htail_pos : ∀ q ∈ tail, 0 < q.2 := htail
      have hsplit : (tail.map Prod.snd).sum =
          ((tail.take s).map Prod.snd).sum + ((tail.drop s).map Prod.snd).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have htake_nn : 0 ≤ ((tail.take s).map Prod.snd).sum :=
        sum_map_snd_nonneg fun q hq ↦ htail_pos q (List.mem_of_mem_take hq)
      have hdrop_nn : 0 ≤ ((tail.drop s).map Prod.snd).sum :=
        sum_map_snd_nonneg fun q hq ↦ htail_pos q (List.mem_of_mem_drop hq)
      simp only [List.map_cons, List.sum_cons] at hsum
      have hp₁_le : p₁.1 ≤ (((p₁ :: tail)[s]'(by simp; omega)).1) := by
        cases s with
        | zero => exact le_rfl
        | succ t =>
          have hmem_t : tail[t] ∈ tail := List.getElem_mem (by omega)
          exact Nat.le_of_lt ((List.pairwise_cons.mp hpw).1 _ hmem_t)
      simp only [Nat.add_sub_cancel]
      exact ⟨hdrop_nn, by omega⟩

/-- Every word `w` satisfying `IsBnParabolicSElemWord n w` evaluates in `SignedPerm n` to an
element of the standard parabolic subgroup `bnParabolicS n`. -/
theorem bnWordEval_mem_bnParabolicS_of_isBnParabolicSElemWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSElemWord n w) : bnWordEval n w ∈ bnParabolicS n :=
  bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord
    (isBnParabolicSWord_of_isBnParabolicSElemWord hw)

private lemma filter_map_bnToSymExp_of_pos {l : List (ℕ × ℤ)} (hpos : ∀ p ∈ l, 0 < p.2) :
    ((l.map fun p ↦ (p.1, bnToSymExp p.1 p.2)).filter fun q ↦ decide (0 < q.2)) =
      l.map (fun p ↦ (p.1, p.2.toNat)) ∧
    Nat.cast (R := ℤ) (((l.map fun p ↦ (p.1, p.2.toNat)).map Prod.snd).sum) =
      (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    have hp : 0 < p.2 := hpos p List.mem_cons_self
    obtain ⟨ih_eq, ih_sum⟩ := ih fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    have hexp : bnToSymExp p.1 p.2 = p.2.toNat := bnToSymExp_of_nonneg p.1 (le_of_lt hp)
    have hp_nat : 0 < p.2.toNat := by omega
    simp only [List.map_cons, hexp, List.filter_cons, decide_eq_true hp_nat, ↓reduceIte, ih_eq,
      List.sum_cons, Nat.cast_add, ih_sum]
    exact ⟨trivial, by omega⟩

private lemma elemWord_symCanonicalWord_props {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSElemWord n w) :
    let f := symCanonicalWord (bnWordEval n w).perm
    ∃ hf : f ≠ [],
      IsSymOGSElementary (bnWordEval n w).perm ∧
      (f.map Prod.snd).sum = (w.head hw.2.1).1 ∧
      symMaj (bnWordEval n w).perm = (w.head hw.2.1).1 ∧
      f.getLast hf = ((w.getLast hw.2.1).1, (w.getLast hw.2.1).2.toNat) ∧
      (w.head hw.2.1).1 ≤ (f.head hf).1 ∧
      ((f.head hf).1 = (w.head hw.2.1).1 →
        -((w.head hw.2.1).1 : ℤ) < (w.head hw.2.1).2 ∧
          (f.head hf).2 = (((w.head hw.2.1).1 : ℤ) + (w.head hw.2.1).2).toNat) := by
  have hmem_S := bnWordEval_mem_bnParabolicS_of_isBnParabolicSElemWord hw
  have hcan_eq : bnCanonicalWord (bnWordEval n w) = w :=
    (eq_bnCanonicalWord_iff.mpr ⟨hw.1, rfl⟩).symm
  have hf_eq := symCanonicalWord_perm_of_mem_bnParabolicS hmem_S
  rw [hcan_eq] at hf_eq
  obtain ⟨hcan, hne, hhead, htail, hsum⟩ := hw
  obtain ⟨hpw, hbounds⟩ := (isBnCanonicalWord_iff n w).mp hcan
  rcases w with _ | ⟨⟨k₁, i₁⟩, tail⟩
  · contradiction
  · have hi₁_neg : i₁ < 0 := hhead (List.cons_ne_nil _ _)
    have hk₁_b := hbounds (k₁, i₁) List.mem_cons_self
    have htail_pos : ∀ p ∈ tail, 0 < p.2 := htail
    simp only [List.map_cons, List.sum_cons, List.head_cons] at hsum ⊢
    have htail_ne : tail ≠ [] := by
      rintro rfl; simp at hsum; omega
    set tmap := tail.map fun p : ℕ × ℤ ↦ (p.1, p.2.toNat)
    obtain ⟨htail_f, htail_sum⟩ := filter_map_bnToSymExp_of_pos htail_pos
    change ((tmap.map Prod.snd).sum : ℤ) = (tail.map Prod.snd).sum at htail_sum
    have hexp₁ : bnToSymExp k₁ i₁ = ((k₁ : ℤ) + i₁).toNat := bnToSymExp_of_neg k₁ hi₁_neg
    have htmap_ne : tmap ≠ [] := by
      cases htail_eq : tail with
      | nil => exact absurd htail_eq htail_ne
      | cons _ _ => simp [tmap, htail_eq]
    have hlast_w : ((k₁, i₁) :: tail).getLast (List.cons_ne_nil _ _) = tail.getLast htail_ne :=
      List.getLast_cons htail_ne
    have hlast_tmap : tmap.getLast htmap_ne =
        ((tail.getLast htail_ne).1, (tail.getLast htail_ne).2.toNat) :=
      List.getLast_map (f := fun p : ℕ × ℤ ↦ (p.1, p.2.toNat)) htmap_ne
    by_cases hgt : -(k₁ : ℤ) < i₁
    · have hpos₁ : 0 < ((k₁ : ℤ) + i₁).toNat := by omega
      have hf_form : symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm =
          (k₁, ((k₁ : ℤ) + i₁).toNat) :: tmap := by
        rw [hf_eq]
        simp only [List.map_cons, hexp₁, List.filter_cons, decide_eq_true hpos₁, ↓reduceIte]
        exact congrArg _ htail_f
      have hf_ne : symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm ≠ [] := by
        rw [hf_form]; exact List.cons_ne_nil _ _
      have hf_sum :
          ((symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm).map Prod.snd).sum = k₁ := by
        rw [hf_form, List.map_cons, List.sum_cons]
        change ((k₁ : ℤ) + i₁).toNat + (tmap.map Prod.snd).sum = k₁
        omega
      have hf_hd : (symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm).head hf_ne =
          (k₁, ((k₁ : ℤ) + i₁).toNat) := by simp only [hf_form, List.head_cons]
      have helem : IsSymOGSElementary (bnWordEval n ((k₁, i₁) :: tail)).perm :=
        ⟨hf_ne, isSymOGSCanonical_symCanonicalWord _, by rw [hf_sum, hf_hd]⟩
      refine ⟨hf_ne, helem, hf_sum, ?_, ?_, ?_, fun _ ↦ ⟨hgt, by rw [hf_hd]⟩⟩
      · rw [symMaj_of_isSymOGSElementary helem, hf_sum]
      · simp only [hf_form, List.getLast_cons htmap_ne, hlast_tmap, hlast_w]
      · rw [hf_hd]
    · have hi₁_eq : i₁ = -(k₁ : ℤ) := by omega
      have hzero₁ : ¬ (0 < ((k₁ : ℤ) + i₁).toNat) := by omega
      have hf_form : symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm = tmap := by
        rw [hf_eq]
        simp only [List.map_cons, hexp₁, List.filter_cons, decide_eq_false hzero₁,
          Bool.false_eq_true, ↓reduceIte]
        exact htail_f
      have hf_ne : symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm ≠ [] := by
        rw [hf_form]; exact htmap_ne
      have hf_sum :
          ((symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm).map Prod.snd).sum = k₁ := by
        rw [hf_form]; omega
      have hhead_gt : k₁ < ((symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm).head
          hf_ne).1 := by
        have hhd_tmap : ((symCanonicalWord (bnWordEval n ((k₁, i₁) :: tail)).perm).head hf_ne).1 =
            (tmap.head htmap_ne).1 := by simp only [hf_form]
        rw [hhd_tmap]
        rcases htail_eq : tail with _ | ⟨p₂, tail'⟩
        · exact absurd htail_eq htail_ne
        · have hlt₁₂ : k₁ < p₂.1 :=
            (List.pairwise_cons.mp (htail_eq ▸ hpw)).1 p₂ List.mem_cons_self
          have hhd_eq : (tmap.head htmap_ne).1 = p₂.1 := by simp [tmap, htail_eq]
          rwa [hhd_eq]
      have helem : IsSymOGSElementary (bnWordEval n ((k₁, i₁) :: tail)).perm :=
        ⟨hf_ne, isSymOGSCanonical_symCanonicalWord _, by rw [hf_sum]; exact Nat.le_of_lt hhead_gt⟩
      refine ⟨hf_ne, helem, hf_sum, ?_, ?_, Nat.le_of_lt hhead_gt, fun heq ↦ ?_⟩
      · rw [symMaj_of_isSymOGSElementary helem, hf_sum]
      · simp only [hf_form, hlast_tmap, hlast_w]
      · exact absurd heq (ne_of_gt hhead_gt)

/-- If `w` satisfies `IsBnParabolicSElemWord n w`, then `(bnWordEval n w).perm` is a standard OGS
elementary element of `S_n`. -/
theorem isSymOGSElementary_perm_of_isBnParabolicSElemWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSElemWord n w) : IsSymOGSElementary (bnWordEval n w).perm :=
  (elemWord_symCanonicalWord_props hw).choose_spec.1

/-- If `w` satisfies `IsBnParabolicSElemWord n w`, the major index `symMaj` of
`(bnWordEval n w).perm` equals the first OGS index `(w.head _).1` of `w`. -/
theorem symMaj_perm_of_isBnParabolicSElemWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSElemWord n w) :
    symMaj (bnWordEval n w).perm = (w.head hw.2.1).1 :=
  (elemWord_symCanonicalWord_props hw).choose_spec.2.2.1

private lemma map_natCast_snd_props (l : List (ℕ × ℕ)) :
    ((l.map fun p ↦ (p.1, (p.2 : ℤ))).map Prod.snd).sum = ((l.map Prod.snd).sum : ℤ) ∧
      ((l.map fun p ↦ (p.1, (p.2 : ℤ))).map fun q ↦ (q.1, bnToSymExp q.1 q.2)) = l := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, ih.1, Nat.cast_add]
    · simp only [List.map_cons, bnToSymExp_of_nonneg p.1 (Nat.cast_nonneg p.2),
        Int.toNat_natCast, Prod.mk.eta, ih.2]

/-- Explicit two-case formula for the generalized standard OGS canonical word
`bnCanonicalWord (SignedPerm.permEmbedHom n σ)` of a standard OGS elementary permutation `σ`. -/
theorem bnCanonicalWord_ofPerm_of_isSymOGSElementary {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsSymOGSElementary σ) :
    bnCanonicalWord (SignedPerm.permEmbedHom n σ) =
      if symMaj σ < ((symCanonicalWord σ).head hσ.choose).1 then
        (symMaj σ, -(symMaj σ : ℤ)) :: (symCanonicalWord σ).map (fun p ↦ (p.1, (p.2 : ℤ)))
      else
        (((symCanonicalWord σ).head hσ.choose).1,
          (((symCanonicalWord σ).head hσ.choose).2 : ℤ) -
            (((symCanonicalWord σ).head hσ.choose).1 : ℤ)) ::
          (symCanonicalWord σ).tail.map (fun p ↦ (p.1, (p.2 : ℤ))) := by
  set u := symCanonicalWord σ
  have hu_ne : u ≠ [] := hσ.choose
  obtain ⟨hpw, hbounds⟩ := (isSymOGSCanonical_iff n u).mp hσ.choose_spec.1
  have hsum_le : (u.map Prod.snd).sum ≤ (u.head hu_ne).1 := hσ.choose_spec.2
  have hmaj_eq : symMaj σ = (u.map Prod.snd).sum := symMaj_of_isSymOGSElementary hσ
  rcases hu_eq : u with _ | ⟨⟨k₁, a₁⟩, utail⟩
  · exact absurd hu_eq hu_ne
  · have hhd : u.head hσ.choose = (k₁, a₁) := by simp [hu_eq]
    have hhd' : u.head hu_ne = (k₁, a₁) := by simp [hu_eq]
    have htl : u.tail = utail := by simp [hu_eq]
    have hu_sym : symCanonicalWord σ = (k₁, a₁) :: utail := hu_eq
    rw [hhd'] at hsum_le
    rw [hhd, htl]
    dsimp only
    have hk₁_b := hbounds (k₁, a₁) (hu_eq ▸ List.mem_cons_self)
    have hM_sum : symMaj σ = a₁ + (utail.map Prod.snd).sum := by
      rw [hmaj_eq, hu_eq, List.map_cons, List.sum_cons]
    split_ifs with hlt
    · rw [hu_sym]
      set w : List (ℕ × ℤ) :=
        (symMaj σ, -(symMaj σ : ℤ)) :: ((k₁, a₁) :: utail).map (fun p ↦ (p.1, (p.2 : ℤ)))
      have hw_elem : IsBnParabolicSElemWord n w := by
        refine ⟨(isBnCanonicalWord_iff n w).mpr ⟨?_, ?_⟩, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun q hq ↦ ?_, ?_⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            have hk₁_le : k₁ ≤ p.1 :=
              head_fst_le_of_pairwise (hu_eq ▸ hpw) (List.cons_ne_nil _ _) hp
            exact lt_of_lt_of_le hlt hk₁_le
          · rw [List.pairwise_map]; exact hu_eq ▸ hpw
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
            have hpb := hbounds p (hu_eq ▸ hp)
            exact ⟨by omega, hpb.2.1, by omega, by omega, by omega⟩
        · intro _; simp only [w, List.head_cons]; omega
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          have hpb := hbounds p (hu_eq ▸ hp)
          exact Int.natCast_pos.mpr hpb.2.2.1
        · obtain ⟨hsum_z, -⟩ := map_natCast_snd_props utail
          simp only [w, List.map_cons, List.sum_cons, hsum_z]; omega
      have heval : bnWordEval n w = SignedPerm.permEmbedHom n σ := by
        rw [bnWordEval_eq_ofPerm_symOGSWordProd
          (isBnParabolicSWord_of_isBnParabolicSElemWord hw_elem)]
        congr 1
        obtain ⟨-, hmap_id⟩ := map_natCast_snd_props utail
        have h0 : bnToSymExp (symMaj σ) (-(symMaj σ : ℤ)) = 0 := by
          rw [bnToSymExp_of_neg _ (by omega)]; omega
        have ha₁ : bnToSymExp k₁ (a₁ : ℤ) = a₁ := by
          rw [bnToSymExp_of_nonneg k₁ (Nat.cast_nonneg a₁)]; exact Int.toNat_natCast a₁
        simp only [w, List.map_cons, h0, ha₁, hmap_id, symOGSWordProd_cons, pow_zero, one_mul]
        have hprod := symOGSWordProd_symCanonicalWord σ
        rwa [hu_sym, symOGSWordProd_cons] at hprod
      exact (eq_bnCanonicalWord_iff.mpr ⟨hw_elem.1, heval⟩).symm
    · have hM_eq : symMaj σ = k₁ := by omega
      set w : List (ℕ × ℤ) :=
        (k₁, (a₁ : ℤ) - (k₁ : ℤ)) :: utail.map (fun p ↦ (p.1, (p.2 : ℤ)))
      have hw_elem : IsBnParabolicSElemWord n w := by
        refine ⟨(isBnCanonicalWord_iff n w).mpr ⟨?_, ?_⟩, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · have hfst : w.map Prod.fst = ((k₁, a₁) :: utail).map Prod.fst := by
            simp [w, List.map_map, Function.comp_def]
          have hpw_fst : (((k₁, a₁) :: utail).map Prod.fst).Pairwise (· < ·) :=
            List.pairwise_map.mpr (hu_eq ▸ hpw)
          exact List.pairwise_map.mp (hfst ▸ hpw_fst)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨by omega, hk₁_b.2.1, by omega, by omega, by omega⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
            have hpb := hbounds p (hu_eq ▸ List.mem_cons_of_mem _ hp)
            exact ⟨by omega, hpb.2.1, by omega, by omega, by omega⟩
        · intro _; simp only [w, List.head_cons]; omega
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          have hpb := hbounds p (hu_eq ▸ List.mem_cons_of_mem _ hp)
          exact Int.natCast_pos.mpr hpb.2.2.1
        · obtain ⟨hsum_z, -⟩ := map_natCast_snd_props utail
          simp only [w, List.map_cons, List.sum_cons, hsum_z]; omega
      have heval : bnWordEval n w = SignedPerm.permEmbedHom n σ := by
        rw [bnWordEval_eq_ofPerm_symOGSWordProd
          (isBnParabolicSWord_of_isBnParabolicSElemWord hw_elem)]
        congr 1
        obtain ⟨-, hmap_id⟩ := map_natCast_snd_props utail
        have ha₁ : bnToSymExp k₁ ((a₁ : ℤ) - (k₁ : ℤ)) = a₁ := by
          rw [bnToSymExp_of_neg _ (by omega)]; omega
        simp only [w, List.map_cons, ha₁, hmap_id, ← hu_eq]
        exact symOGSWordProd_symCanonicalWord σ
      exact (eq_bnCanonicalWord_iff.mpr ⟨hw_elem.1, heval⟩).symm

/-- Generalized standard OGS characterization of standard OGS elementary permutations:
`σ : Equiv.Perm (Fin n)` is a standard OGS elementary element of `S_n` if and only if
`bnCanonicalWord (SignedPerm.permEmbedHom n σ)` satisfies `IsBnParabolicSElemWord n`. -/
theorem isSymOGSElementary_iff_bnCanonicalWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsSymOGSElementary σ ↔
      IsBnParabolicSElemWord n (bnCanonicalWord (SignedPerm.permEmbedHom n σ)) := by
  refine ⟨fun hσ ↦ ?_, fun hw ↦ ?_⟩
  · have hform := bnCanonicalWord_ofPerm_of_isSymOGSElementary hσ
    set u := symCanonicalWord σ
    have hu_ne : u ≠ [] := hσ.choose
    obtain ⟨hpw, hbounds⟩ := (isSymOGSCanonical_iff n u).mp hσ.choose_spec.1
    have hsum_le : (u.map Prod.snd).sum ≤ (u.head hu_ne).1 := hσ.choose_spec.2
    have hmaj_eq : symMaj σ = (u.map Prod.snd).sum := symMaj_of_isSymOGSElementary hσ
    have hcan := isBnCanonicalWord_bnCanonicalWord (SignedPerm.permEmbedHom n σ)
    have hsum0 : ((bnCanonicalWord (SignedPerm.permEmbedHom n σ)).map Prod.snd).sum = 0 :=
      ((isBnParabolicSWord_iff n _).mp
        (isBnParabolicSWord_bnCanonicalWord (ofPerm_mem_bnParabolicS n σ))).2.1
    refine ⟨hcan, ?_, ?_, ?_, hsum0⟩
    · rw [hform]; split_ifs <;> exact List.cons_ne_nil _ _
    · intro hne
      rcases hu_eq : u with _ | ⟨⟨k₁, a₁⟩, utail⟩
      · exact absurd hu_eq hu_ne
      · have hk₁_b := hbounds (k₁, a₁) (hu_eq ▸ List.mem_cons_self)
        have hM_pos : 0 < symMaj σ := by
          rw [hmaj_eq, hu_eq, List.map_cons, List.sum_cons]; have := hk₁_b.2.2.1; omega
        simp only [hform, u, hu_eq, List.head_cons]
        split_ifs <;> simp <;> omega
    · intro q hq
      rw [hform] at hq
      split_ifs at hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact Int.natCast_pos.mpr (hbounds p hp).2.2.1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact Int.natCast_pos.mpr (hbounds p (List.mem_of_mem_tail hp)).2.2.1
  · have h := isSymOGSElementary_perm_of_isBnParabolicSElemWord hw
    rwa [bnWordEval_bnCanonicalWord, SignedPerm.permEmbedHom_def] at h

/-- Parabolic subgroup version of the generalized standard OGS elementary characterization: for
every `π ∈ bnParabolicS n`, `π.perm` is a standard OGS elementary element of `S_n` if and only if
`bnCanonicalWord π` satisfies `IsBnParabolicSElemWord n`. -/
theorem isSymOGSElementary_perm_iff_bnCanonicalWord {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    IsSymOGSElementary π.perm ↔ IsBnParabolicSElemWord n (bnCanonicalWord π) := by
  conv_rhs => rw [← ofPerm_perm_of_mem_bnParabolicS hπ]
  exact isSymOGSElementary_iff_bnCanonicalWord π.perm

/-- When `bnCanonicalWord (SignedPerm.permEmbedHom n σ)` satisfies `IsBnParabolicSElemWord n`,
the major index `symMaj σ` equals the first OGS generator index of
`bnCanonicalWord (SignedPerm.permEmbedHom n σ)`. -/
theorem symMaj_of_isBnParabolicSElemWord {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hw : IsBnParabolicSElemWord n (bnCanonicalWord (SignedPerm.permEmbedHom n σ))) :
    symMaj σ = ((bnCanonicalWord (SignedPerm.permEmbedHom n σ)).head hw.2.1).1 := by
  have h := symMaj_perm_of_isBnParabolicSElemWord hw
  have hperm : (SignedPerm.permEmbedHom n σ).perm = σ := by simp [SignedPerm.permEmbedHom_def]
  rwa [bnWordEval_bnCanonicalWord, hperm] at h

/-- Worked parabolic elementary example in `SignedPerm 10`:
$\pi = \tau_6^{-5} \cdot \tau_8^2 \cdot \tau_9^2 \cdot \tau_{10}$ belongs to $\dot{S}_{10}$, has
sparse $B_{10}$ canonical word `[(6, -5), (8, 2), (9, 2), (10, 1)]`, embeds a standard OGS
elementary permutation in $S_{10}$ with standard OGS word `[(6, 1), (8, 2), (9, 2), (10, 1)]`,
major index `6`, singleton descent set `{6}`, and one-line notation
`[1, 4, 5, 7, 8, 10, 2, 3, 6, 9]`. -/
theorem bnParabolicS_elementary_example_ten :
    let π : SignedPerm 10 :=
      bnGenTau 10 6 ^ (-5 : ℤ) * bnGenTau 10 8 ^ (2 : ℤ) * bnGenTau 10 9 ^ (2 : ℤ) *
        bnGenTau 10 10
    π ∈ bnParabolicS 10 ∧
      bnCanonicalWord π = [(6, -5), (8, 2), (9, 2), (10, 1)] ∧
      IsSymOGSElementary π.perm ∧
      symCanonicalWord π.perm = [(6, 1), (8, 2), (9, 2), (10, 1)] ∧
      symMaj π.perm = 6 ∧
      symDes π.perm = {6} ∧
      List.ofFn (bnOneLine π) = [1, 4, 5, 7, 8, 10, 2, 3, 6, 9] := by
  let π : SignedPerm 10 :=
    bnGenTau 10 6 ^ (-5 : ℤ) * bnGenTau 10 8 ^ (2 : ℤ) * bnGenTau 10 9 ^ (2 : ℤ) * bnGenTau 10 10
  set w : List (ℕ × ℤ) := [(6, -5), (8, 2), (9, 2), (10, 1)]
  have hw_elem : IsBnParabolicSElemWord 10 w := by
    rw [isBnParabolicSElemWord_iff, isBnCanonicalWord_iff]; decide
  have heval : bnWordEval 10 w = π := by simp [bnWordEval_def, w, π, mul_assoc]
  have hmem : π ∈ bnParabolicS 10 :=
    heval ▸ bnWordEval_mem_bnParabolicS_of_isBnParabolicSElemWord hw_elem
  have hword : bnCanonicalWord π = w := (eq_bnCanonicalWord_iff.mpr ⟨hw_elem.1, heval⟩).symm
  have helem : IsSymOGSElementary π.perm :=
    (isSymOGSElementary_perm_iff_bnCanonicalWord hmem).mpr (hword ▸ hw_elem)
  have hsym_word : symCanonicalWord π.perm = [(6, 1), (8, 2), (9, 2), (10, 1)] := by
    rw [symCanonicalWord_perm_of_mem_bnParabolicS hmem, hword]
    simp only [w, List.map_cons, List.map_nil, bnToSymExp_def]
    decide
  have hmaj : symMaj π.perm = 6 := by
    have h := symMaj_perm_of_isBnParabolicSElemWord hw_elem
    rw [heval] at h; exact h
  have hdes : symDes π.perm = {6} := by
    rw [symDes_eq_singleton_symMaj_of_isSymOGSElementary helem, hmaj]
  have hp_ofPerm : π = SignedPerm.permEmbedHom 10
      (symGenT 10 6 ^ 1 * symGenT 10 8 ^ 2 * symGenT 10 9 ^ 2 * symGenT 10 10 ^ 1) := by
    rw [← ofPerm_perm_of_mem_bnParabolicS hmem, ← symOGSWordProd_symCanonicalWord π.perm, hsym_word]
    simp [symOGSWordProd_def, mul_assoc]
  have hfn : bnOneLine π = ![1, 4, 5, 7, 8, 10, 2, 3, 6, 9] := funext fun j ↦ by
    rw [hp_ofPerm, bnOneLine_ofPerm, symOneLine_mul, symOneLine_mul, symOneLine_mul,
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide)]
    fin_cases j <;> decide
  exact ⟨hmem, hword, helem, hsym_word, hmaj, hdes, by rw [hfn]; decide⟩

/-! ### Parabolic OGS splitting and standard OGS elementary factorizations -/

private def splitBnParabolicWordAux : ℕ → List (ℕ × ℤ) → List (List (ℕ × ℤ))
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, (k₁, i₁) :: rest =>
    let posPart := rest.takeWhile fun p ↦ decide (0 < p.2)
    match rest.dropWhile (fun p ↦ decide (0 < p.2)) with
    | [] => [(k₁, i₁) :: posPart]
    | (k₂, i₂) :: tail =>
      let S := -i₁ - (posPart.map Prod.snd).sum
      if S ≤ 0 then
        ((k₁, i₁) :: posPart) :: splitBnParabolicWordAux m ((k₂, i₂) :: tail)
      else
        ((k₁, i₁) :: posPart ++ [(k₂, S)]) :: splitBnParabolicWordAux m ((k₂, i₂ - S) :: tail)

private lemma splitBnParabolicWordAux_eq_of_le :
    ∀ (m₁ m₂ : ℕ) (w : List (ℕ × ℤ)), w.length ≤ m₁ → w.length ≤ m₂ →
      splitBnParabolicWordAux m₁ w = splitBnParabolicWordAux m₂ w
  | 0, m₂, w, h₁, _ => by
    cases w with
    | nil => cases m₂ <;> rfl
    | cons _ _ => simp at h₁
  | m₁ + 1, 0, w, _, h₂ => by
    cases w with
    | nil => rfl
    | cons _ _ => simp at h₂
  | m₁ + 1, m₂ + 1, [], _, _ => rfl
  | m₁ + 1, m₂ + 1, (k₁, i₁) :: rest, h₁, h₂ => by
    simp only [splitBnParabolicWordAux]
    have hlen_dw : (rest.dropWhile fun p ↦ decide (0 < p.2)).length ≤ rest.length := by
      have h := congrArg List.length
        (List.takeWhile_append_dropWhile (p := fun p : ℕ × ℤ ↦ decide (0 < p.2)) (l := rest))
      rw [List.length_append] at h; omega
    rcases hrem : rest.dropWhile (fun p ↦ decide (0 < p.2)) with _ | ⟨⟨k₂, i₂⟩, tail⟩
    · rw [hrem]
    · rw [hrem] at hlen_dw ⊢
      dsimp only
      simp only [List.length_cons] at h₁ h₂ hlen_dw
      split_ifs
      · rw [splitBnParabolicWordAux_eq_of_le m₁ m₂ ((k₂, i₂) :: tail)
          (by simp; omega) (by simp; omega)]
      · rw [splitBnParabolicWordAux_eq_of_le m₁ m₂ ((k₂, i₂ - _) :: tail)
          (by simp; omega) (by simp; omega)]

/-- Recursive left-to-right splitting of a sparse parabolic OGS word `w` into generalized standard
OGS elementary factor words in $\dot{S}_n$, one for each negative exponent in `w`. -/
def splitBnParabolicWord (w : List (ℕ × ℤ)) : List (List (ℕ × ℤ)) :=
  splitBnParabolicWordAux w.length w

theorem splitBnParabolicWord_def (w : List (ℕ × ℤ)) :
    splitBnParabolicWord w =
      match w with
      | [] => []
      | (k₁, i₁) :: rest =>
        let posPart := rest.takeWhile fun p ↦ decide (0 < p.2)
        match rest.dropWhile (fun p ↦ decide (0 < p.2)) with
        | [] => [(k₁, i₁) :: posPart]
        | (k₂, i₂) :: tail =>
          let S := -i₁ - (posPart.map Prod.snd).sum
          if S ≤ 0 then
            ((k₁, i₁) :: posPart) :: splitBnParabolicWord ((k₂, i₂) :: tail)
          else
            ((k₁, i₁) :: posPart ++ [(k₂, S)]) ::
              splitBnParabolicWord ((k₂, i₂ - S) :: tail) := by
  cases w with
  | nil => rfl
  | cons p₁ rest =>
    rcases p₁ with ⟨k₁, i₁⟩
    conv_lhs => dsimp only [splitBnParabolicWord, List.length_cons, splitBnParabolicWordAux]
    dsimp only
    have hlen_dw : (rest.dropWhile fun p ↦ decide (0 < p.2)).length ≤ rest.length := by
      have h := congrArg List.length
        (List.takeWhile_append_dropWhile (p := fun p : ℕ × ℤ ↦ decide (0 < p.2)) (l := rest))
      rw [List.length_append] at h; omega
    rcases hrem : rest.dropWhile (fun p ↦ decide (0 < p.2)) with _ | ⟨⟨k₂, i₂⟩, tail⟩
    · rw [hrem]
    · rw [hrem] at hlen_dw ⊢
      simp only [List.length_cons] at hlen_dw
      dsimp only [splitBnParabolicWord]
      split_ifs
      · rw [splitBnParabolicWordAux_eq_of_le rest.length _ ((k₂, i₂) :: tail)
          (by simp; omega) le_rfl]
      · rw [splitBnParabolicWordAux_eq_of_le rest.length _ ((k₂, i₂ - _) :: tail)
          (by simp; omega) le_rfl]

@[simp] theorem splitBnParabolicWord_nil : splitBnParabolicWord [] = [] := (rfl)

theorem splitBnParabolicWord_cons (k₁ : ℕ) (i₁ : ℤ) (rest : List (ℕ × ℤ)) :
    splitBnParabolicWord ((k₁, i₁) :: rest) =
      let posPart := rest.takeWhile fun p ↦ decide (0 < p.2)
      match rest.dropWhile (fun p ↦ decide (0 < p.2)) with
      | [] => [(k₁, i₁) :: posPart]
      | (k₂, i₂) :: tail =>
        let S := -i₁ - (posPart.map Prod.snd).sum
        if S ≤ 0 then
          ((k₁, i₁) :: posPart) :: splitBnParabolicWord ((k₂, i₂) :: tail)
        else
          ((k₁, i₁) :: posPart ++ [(k₂, S)]) :: splitBnParabolicWord ((k₂, i₂ - S) :: tail) :=
  splitBnParabolicWord_def ((k₁, i₁) :: rest)

private lemma of_mem_takeWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) ih
    · simp at hx

private lemma not_of_dropWhile_eq_cons {α : Type*} {p : α → Bool} {l : List α} {x : α}
    {xs : List α} (h : l.dropWhile p = x :: xs) : p x = false := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    rw [List.dropWhile_cons] at h
    split_ifs at h with ha
    · exact ih h
    · injection h with hax _; subst hax; exact Bool.eq_false_iff.mpr ha

private lemma filter_neg_eq_nil_of_pos {l : List (ℕ × ℤ)} (hpos : ∀ p ∈ l, 0 < p.2) :
    l.filter (fun p ↦ decide (p.2 < 0)) = [] := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    have hp : ¬ (p.2 < 0) := not_lt_of_gt (hpos p List.mem_cons_self)
    simp [hp, ih fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)]

private lemma splitBnParabolicWord_props {n : ℕ} {w : List (ℕ × ℤ)} (hw : IsBnParabolicSWord n w) :
    let ws := splitBnParabolicWord w
    let fs := ws.map fun u ↦ symCanonicalWord (bnWordEval n u).perm
    (∀ u ∈ ws, IsBnParabolicSElemWord n u) ∧
      (ws.map (bnWordEval n)).prod = bnWordEval n w ∧
      ws.map (fun u ↦ symMaj (bnWordEval n u).perm) =
        (w.filter fun p ↦ decide (p.2 < 0)).map Prod.fst ∧
      (∀ hw_ne : w ≠ [], ∃ u₀ ws', ws = u₀ :: ws' ∧ ∃ hu₀ : u₀ ≠ [], u₀.head hu₀ = w.head hw_ne) ∧
      IsValidSymElemChain n fs ∧
      IsCanonicalSymElemChain fs := by
  suffices hrec : ∀ (m : ℕ) {w : List (ℕ × ℤ)}, w.length ≤ m → IsBnParabolicSWord n w →
      let ws := splitBnParabolicWord w
      let fs := ws.map fun u ↦ symCanonicalWord (bnWordEval n u).perm
      (∀ u ∈ ws, IsBnParabolicSElemWord n u) ∧
        (ws.map (bnWordEval n)).prod = bnWordEval n w ∧
        ws.map (fun u ↦ symMaj (bnWordEval n u).perm) =
          (w.filter fun p ↦ decide (p.2 < 0)).map Prod.fst ∧
        (∀ hw_ne : w ≠ [],
          ∃ u₀ ws', ws = u₀ :: ws' ∧ ∃ hu₀ : u₀ ≠ [], u₀.head hu₀ = w.head hw_ne) ∧
        IsValidSymElemChain n fs ∧
        IsCanonicalSymElemChain fs from
    hrec w.length le_rfl hw
  intro m
  induction m with
  | zero =>
    intro w hlen _
    cases w with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro w hlen hw_cur
    rcases w with _ | ⟨⟨k₁, i₁⟩, rest⟩
    · simp
    · obtain ⟨⟨hcan, hhead_neg⟩, hsum, hdrop⟩ := (isBnParabolicSWord_iff n _).mp hw_cur
      obtain ⟨hpw, hmem⟩ := (isBnCanonicalWord_iff n _).mp hcan
      have hi₁_neg : i₁ < 0 := hhead_neg (List.cons_ne_nil _ _)
      have hk₁_b := hmem (k₁, i₁) List.mem_cons_self
      dsimp only
      rw [splitBnParabolicWord_cons]
      set posPart := rest.takeWhile fun p ↦ decide (0 < p.2)
      have hrest_eq : posPart ++ rest.dropWhile (fun p ↦ decide (0 < p.2)) = rest :=
        List.takeWhile_append_dropWhile
      have hpos_part : ∀ p ∈ posPart, 0 < p.2 :=
        fun p hp ↦ of_decide_eq_true
          (of_mem_takeWhile (p := fun q : ℕ × ℤ ↦ decide (0 < q.2)) hp)
      have hpos_filter : posPart.filter (fun p ↦ decide (p.2 < 0)) = [] :=
        filter_neg_eq_nil_of_pos hpos_part
      rcases hrem : rest.dropWhile (fun p ↦ decide (0 < p.2)) with _ | ⟨⟨k₂, i₂⟩, tail⟩
      · rw [hrem]
        dsimp only
        have hpos_eq : posPart = rest := by rw [← hrest_eq, hrem, List.append_nil]
        have hw_elem : IsBnParabolicSElemWord n ((k₁, i₁) :: posPart) := by
          rw [hpos_eq]
          exact ⟨hcan, List.cons_ne_nil _ _, hhead_neg, hpos_eq ▸ hpos_part, hsum⟩
        have hf_elem : IsSymOGSElementaryWord n
            (symCanonicalWord (bnWordEval n ((k₁, i₁) :: posPart)).perm) :=
          isSymOGSElementary_perm_of_isBnParabolicSElemWord hw_elem
        have hmaj₁ : symMaj (bnWordEval n ((k₁, i₁) :: posPart)).perm = k₁ :=
          symMaj_perm_of_isBnParabolicSElemWord hw_elem
        refine ⟨fun u hu ↦ (List.mem_singleton.mp hu) ▸ hw_elem, by simp [hpos_eq], ?_, ?_,
          ⟨fun f hf ↦ (List.mem_singleton.mp hf) ▸ hf_elem, List.isChain_singleton _⟩,
          List.isChain_singleton _⟩
        · simp only [List.map_singleton, hmaj₁, List.filter_cons, decide_eq_true hi₁_neg,
            ↓reduceIte, ← hpos_eq, hpos_filter]
        · intro _; exact ⟨(k₁, i₁) :: posPart, [], rfl, List.cons_ne_nil _ _, by simp [hpos_eq]⟩
      · rw [hrem] at hrest_eq ⊢
        have hw_split : (k₁, i₁) :: rest = ((k₁, i₁) :: posPart) ++ ((k₂, i₂) :: tail) := by
          simp [← hrest_eq]
        have hpw_split := List.pairwise_append.mp (hw_split ▸ hpw)
        have hk₂_mem : (k₂, i₂) ∈ (k₁, i₁) :: rest := by
          rw [hw_split]; exact List.mem_append_right _ List.mem_cons_self
        have hk₂_b := hmem (k₂, i₂) hk₂_mem
        have hi₂_not_pos : ¬ (0 < i₂) :=
          of_decide_eq_false
            (not_of_dropWhile_eq_cons (p := fun p : ℕ × ℤ ↦ decide (0 < p.2)) hrem)
        have hi₂_neg : i₂ < 0 := by have := hk₂_b.2.2.2.2; omega
        set S : ℤ := -i₁ - (posPart.map Prod.snd).sum
        have hS_eq : S = i₂ + (tail.map Prod.snd).sum := by
          have hs := hsum
          rw [hw_split, List.map_append, List.sum_append] at hs
          simp only [List.map_cons, List.sum_cons] at hs
          dsimp only [S]; omega
        set r : ℕ := ((k₁, i₁) :: posPart).length
        have hr_len : r = posPart.length + 1 := rfl
        have hw_len_eq : ((k₁, i₁) :: rest).length = r + (tail.length + 1) := by
          simp only [hw_split, List.length_append, List.length_cons, r]
        have hdrop_r : ((k₁, i₁) :: rest).drop r = (k₂, i₂) :: tail := by
          rw [hw_split]; exact List.drop_left
        have hS_nonneg : 0 ≤ S := by
          have hb := (hdrop r (by omega) (by omega)).1
          rw [hdrop_r, List.map_cons, List.sum_cons, ← hS_eq] at hb
          exact hb
        have hpos_nn : 0 ≤ (posPart.map Prod.snd).sum := sum_map_snd_nonneg hpos_part
        have hk₁_lt_k₂ : k₁ < k₂ :=
          hpw_split.2.2 (k₁, i₁) List.mem_cons_self (k₂, i₂) List.mem_cons_self
        have hS_lt_k₂ : S < (k₂ : ℤ) := by dsimp only [S]; omega
        have htail_sum_pos : 0 < (tail.map Prod.snd).sum := by omega
        have htail_ne : tail ≠ [] := by
          rintro rfl; simp at htail_sum_pos
        have htail_len_pos : 0 < tail.length := List.length_pos_of_ne_nil htail_ne
        have hdrop_r1 : ((k₁, i₁) :: rest).drop (r + 1) = tail := by
          have hassoc : (k₁, i₁) :: rest = (((k₁, i₁) :: posPart) ++ [(k₂, i₂)]) ++ tail := by
            simp [hw_split]
          have hl : (((k₁, i₁) :: posPart) ++ [(k₂, i₂)]).length = r + 1 := by simp [r]
          rw [hassoc, ← hl, List.drop_left]
        have hget_r : (((k₁, i₁) :: rest)[r]'(by omega)) = (k₂, i₂) := by
          have hget? : ((k₁, i₁) :: rest)[r]? = (((k₂, i₂) :: tail))[0]? := by
            rw [hw_split, List.getElem?_append_right (le_rfl : ((k₁, i₁) :: posPart).length ≤ r),
              Nat.sub_self]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp)] at hget?
          exact Option.some.inj hget?
        have htail_sum_le : (tail.map Prod.snd).sum ≤ (k₂ : ℤ) := by
          have hb := (hdrop (r + 1) (by omega) (by omega)).2
          simp only [hdrop_r1, Nat.add_sub_cancel, hget_r] at hb
          exact hb
        have hrem_len_le : tail.length + 1 ≤ m := by
          simp only [List.length_cons] at hlen hw_len_eq; omega
        dsimp only
        split_ifs with hS_le
        · have hS0 : S = 0 := le_antisymm hS_le hS_nonneg
          set w₁ := (k₁, i₁) :: posPart
          set w' := (k₂, i₂) :: tail
          have hw₁_elem : IsBnParabolicSElemWord n w₁ := by
            refine ⟨(isBnCanonicalWord_iff n w₁).mpr ⟨hpw_split.1, fun p hp ↦
              hmem p (hw_split ▸ List.mem_append_left _ hp)⟩, List.cons_ne_nil _ _, ?_,
              hpos_part, ?_⟩
            · intro _; exact hi₁_neg
            · simp only [w₁, List.map_cons, List.sum_cons]; dsimp only [S] at hS0; omega
          have hw'_par : IsBnParabolicSWord n w' := by
            rw [isBnParabolicSWord_iff]
            refine ⟨⟨(isBnCanonicalWord_iff n w').mpr ⟨hpw_split.2.1, fun p hp ↦
                hmem p (hw_split ▸ List.mem_append_right _ hp)⟩, fun _ ↦ hi₂_neg⟩, ?_, ?_⟩
            · simp only [w', List.map_cons, List.sum_cons]; omega
            · intro s hs1 hs_lt
              have hrs_lt : r + s < ((k₁, i₁) :: rest).length := by
                rw [hw_len_eq]; simp only [w', List.length_cons] at hs_lt; omega
              have hb := hdrop (r + s) (by omega) hrs_lt
              have hdrop_rs : ((k₁, i₁) :: rest).drop (r + s) = w'.drop s := by
                rw [← List.drop_drop, hdrop_r]
              have hget_rs : (((k₁, i₁) :: rest)[r + s - 1]'(by omega)) = w'[s - 1] := by
                have hidx : r + s - 1 = r + (s - 1) := by omega
                have hget? : ((k₁, i₁) :: rest)[r + (s - 1)]? = w'[s - 1]? := by
                  rw [hw_split,
                    List.getElem?_append_right (by simp [r, w₁] : w₁.length ≤ r + (s - 1)),
                    show r + (s - 1) - w₁.length = s - 1 by simp [r, w₁]]
                rw [List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by omega)] at hget?
                simpa [hidx] using Option.some.inj hget?
              rwa [hdrop_rs, hget_rs] at hb
          obtain ⟨ih_el, ih_pr, ih_maj, ih_hd, ih_val, ih_can⟩ :=
            ih (by simpa [w'] using hrem_len_le) hw'_par
          obtain ⟨u₂, ws'', hws'_eq, hu₂_ne, hu₂_hd⟩ := ih_hd (List.cons_ne_nil _ _)
          have hu₂_el : IsBnParabolicSElemWord n u₂ :=
            ih_el u₂ (hws'_eq ▸ List.mem_cons_self)
          obtain ⟨hf₁_ne, hf₁_el, -, hmaj₁, hf₁_last, -, -⟩ :=
            elemWord_symCanonicalWord_props hw₁_elem
          obtain ⟨hf₂_ne, -, hf₂_sum, -, -, hf₂_hd_ge, -⟩ :=
            elemWord_symCanonicalWord_props hu₂_el
          have hf₁_last_lt : ((symCanonicalWord (bnWordEval n w₁).perm).getLast hf₁_ne).1 < k₂ := by
            rw [hf₁_last]
            exact hpw_split.2.2 (w₁.getLast (List.cons_ne_nil _ _))
              (List.getLast_mem (List.cons_ne_nil _ _)) (k₂, i₂) List.mem_cons_self
          have hu₂_hd_fst : (u₂.head hu₂_ne).1 = k₂ := by simp [hu₂_hd, w']
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro u hu
            exact (List.mem_cons.mp hu).elim (· ▸ hw₁_elem) (ih_el u)
          · rw [List.map_cons, List.prod_cons, ih_pr, ← bnWordEval_append, ← hw_split]
          · rw [List.map_cons, hmaj₁, ih_maj, hw_split, List.filter_append, List.map_append]
            simp [w₁, hi₁_neg, hpos_filter]
          · intro _; exact ⟨w₁, splitBnParabolicWord w', rfl, List.cons_ne_nil _ _, rfl⟩
          · refine ⟨fun f hf ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hf with rfl | hf'
              · exact hf₁_el
              · exact ih_val.1 f hf'
            · rw [hws'_eq] at ih_val ⊢
              simp only [List.map_cons, List.isChain_cons_cons]
              exact ⟨fun _ ↦ by rw [hf₂_sum, hu₂_hd_fst]; exact Nat.le_of_lt hf₁_last_lt,
                ih_val.2⟩
          · rw [hws'_eq] at ih_can ⊢
            simp only [List.map_cons, List.isChain_cons_cons, isCanonicalSymElemChain_iff]
              at ih_can ⊢
            refine ⟨fun _ _ heq ↦ ?_, ih_can⟩
            rw [hu₂_hd_fst] at hf₂_hd_ge
            exact absurd heq (ne_of_lt (lt_of_lt_of_le hf₁_last_lt hf₂_hd_ge))
        · have hS_pos : 0 < S := by omega
          set w₁ := (k₁, i₁) :: posPart ++ [(k₂, S)]
          set w' := (k₂, i₂ - S) :: tail
          have hw₁_ne : w₁ ≠ [] := by simp [w₁]
          have hw₁_elem : IsBnParabolicSElemWord n w₁ := by
            refine ⟨(isBnCanonicalWord_iff n w₁).mpr ⟨?_, ?_⟩, hw₁_ne, ?_, ?_, ?_⟩
            · rw [List.pairwise_append]
              exact ⟨hpw_split.1, List.pairwise_singleton _ _, fun a ha b hb ↦ by
                rw [List.mem_singleton.mp hb]
                exact hpw_split.2.2 a ha (k₂, i₂) List.mem_cons_self⟩
            · intro p hp
              rcases List.mem_append.mp hp with hp₀ | hp₁
              · exact hmem p (hw_split ▸ List.mem_append_left _ hp₀)
              · rw [List.mem_singleton.mp hp₁]
                exact ⟨hk₂_b.1, hk₂_b.2.1, by omega, hS_lt_k₂, by omega⟩
            · intro _; simp only [w₁, List.cons_append, List.head_cons]; exact hi₁_neg
            · intro p hp
              simp only [w₁, List.cons_append, List.tail_cons] at hp
              rcases List.mem_append.mp hp with hp₀ | hp₁
              · exact hpos_part p hp₀
              · rw [List.mem_singleton.mp hp₁]; exact hS_pos
            · simp only [w₁, List.cons_append, List.map_cons, List.map_append, List.map_nil,
                List.sum_cons, List.sum_append, List.sum_nil]
              dsimp only [S]; omega
          have hi₂S_neg : i₂ - S < 0 := by omega
          have hi₂S_lo : -(k₂ : ℤ) ≤ i₂ - S := by omega
          have hw'_par : IsBnParabolicSWord n w' := by
            rw [isBnParabolicSWord_iff]
            refine ⟨⟨(isBnCanonicalWord_iff n w').mpr ⟨?_, ?_⟩, fun _ ↦ hi₂S_neg⟩, ?_, ?_⟩
            · have hfst : w'.map Prod.fst = ((k₂, i₂) :: tail).map Prod.fst := rfl
              have hpw_fst : (((k₂, i₂) :: tail).map Prod.fst).Pairwise (· < ·) :=
                List.pairwise_map.mpr hpw_split.2.1
              exact List.pairwise_map.mp (hfst ▸ hpw_fst)
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hk₂_b.1, hk₂_b.2.1, hi₂S_lo, by omega, by omega⟩
              · exact hmem p (hw_split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp'))
            · simp only [w', List.map_cons, List.sum_cons]; omega
            · intro s hs1 hs_lt
              have hrs_lt : r + s < ((k₁, i₁) :: rest).length := by
                rw [hw_len_eq]; simp only [w', List.length_cons] at hs_lt; omega
              have hb := hdrop (r + s) (by omega) hrs_lt
              have hdrop_rs : ((k₁, i₁) :: rest).drop (r + s) = w'.drop s := by
                rw [← List.drop_drop, hdrop_r]
                cases s with
                | zero => omega
                | succ t => rfl
              have hget_rs : (((k₁, i₁) :: rest)[r + s - 1]'(by omega)).1 = (w'[s - 1]).1 := by
                have hs_lt' : s - 1 < ((k₂, i₂) :: tail).length := by
                  simp only [w', List.length_cons] at hs_lt
                  simp only [List.length_cons]; omega
                have hidx : r + s - 1 = r + (s - 1) := by omega
                have hget? : ((k₁, i₁) :: rest)[r + (s - 1)]? = (((k₂, i₂) :: tail))[s - 1]? := by
                  rw [hw_split, List.getElem?_append_right
                    (by simp [r] : ((k₁, i₁) :: posPart).length ≤ r + (s - 1)),
                    show r + (s - 1) - ((k₁, i₁) :: posPart).length = s - 1 by simp [r]]
                rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hs_lt'] at hget?
                have heq_elem : (((k₁, i₁) :: rest)[r + s - 1]'(by omega)) =
                    (((k₂, i₂) :: tail)[s - 1]'hs_lt') := by
                  simpa [hidx] using Option.some.inj hget?
                rw [heq_elem]
                rcases s with _ | _ | t
                · omega
                · rfl
                · rfl
              rwa [hdrop_rs, hget_rs] at hb
          obtain ⟨ih_el, ih_pr, ih_maj, ih_hd, ih_val, ih_can⟩ :=
            ih (by simpa [w'] using hrem_len_le) hw'_par
          obtain ⟨u₂, ws'', hws'_eq, hu₂_ne, hu₂_hd⟩ := ih_hd (List.cons_ne_nil _ _)
          have hu₂_el : IsBnParabolicSElemWord n u₂ :=
            ih_el u₂ (hws'_eq ▸ List.mem_cons_self)
          obtain ⟨hf₁_ne, hf₁_el, -, hmaj₁, hf₁_last, -, -⟩ :=
            elemWord_symCanonicalWord_props hw₁_elem
          obtain ⟨hf₂_ne, -, hf₂_sum, -, -, -, hf₂_hd_eq⟩ :=
            elemWord_symCanonicalWord_props hu₂_el
          have hw₁_last : w₁.getLast hw₁_ne = (k₂, S) := by simp [w₁]
          have hf₁_last_eq : (symCanonicalWord (bnWordEval n w₁).perm).getLast hf₁_ne =
              (k₂, S.toNat) := by rw [hf₁_last, hw₁_last]
          have hu₂_hd_pair : u₂.head hu₂_ne = (k₂, i₂ - S) := by simp [hu₂_hd, w']
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro u hu
            exact (List.mem_cons.mp hu).elim (· ▸ hw₁_elem) (ih_el u)
          · rw [List.map_cons, List.prod_cons, ih_pr, hw_split]
            have hzpow : bnGenTau n k₂ ^ S * bnGenTau n k₂ ^ (i₂ - S) = bnGenTau n k₂ ^ i₂ := by
              rw [← zpow_add]; congr 1; omega
            simp only [w₁, w', bnWordEval_append, bnWordEval_cons, bnWordEval_nil, mul_one]
            rw [mul_assoc _ (bnGenTau n k₂ ^ S), ← mul_assoc (bnGenTau n k₂ ^ S), hzpow]
          · have hmaj₁_eq : symMaj (bnWordEval n w₁).perm = k₁ := by
              rw [hmaj₁]; simp [w₁]
            rw [List.map_cons, hmaj₁_eq, ih_maj, hw_split, List.filter_append, List.map_append]
            simp [w', hi₁_neg, hi₂_neg, hi₂S_neg, hpos_filter]
          · intro _; exact ⟨w₁, splitBnParabolicWord w', rfl, hw₁_ne, by simp [w₁]⟩
          · refine ⟨fun f hf ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hf with rfl | hf'
              · exact hf₁_el
              · exact ih_val.1 f hf'
            · rw [hws'_eq] at ih_val ⊢
              simp only [List.map_cons, List.isChain_cons_cons]
              exact ⟨fun _ ↦ by rw [hf₁_last_eq, hf₂_sum, hu₂_hd_pair], ih_val.2⟩
          · rw [hws'_eq] at ih_can ⊢
            simp only [List.map_cons, List.isChain_cons_cons, isCanonicalSymElemChain_iff]
              at ih_can ⊢
            refine ⟨fun _ _ heq ↦ ?_, ih_can⟩
            rw [hf₁_last_eq] at heq ⊢
            have hu₂_fst : (u₂.head hu₂_ne).1 = k₂ := by rw [hu₂_hd_pair]
            obtain ⟨hi₂S_gt, hf₂_snd⟩ := hf₂_hd_eq (heq.symm.trans hu₂_fst.symm)
            rw [hu₂_hd_pair] at hi₂S_gt hf₂_snd
            rw [hf₂_snd]
            change S.toNat + ((k₂ : ℤ) + (i₂ - S)).toNat < k₂
            omega

/-- Every factor word `u ∈ splitBnParabolicWord w` of a parabolic OGS word `w` satisfies
`IsBnParabolicSElemWord n u`. -/
theorem isBnParabolicSElemWord_mem_splitBnParabolicWord {n : ℕ} {w u : List (ℕ × ℤ)}
    (hw : IsBnParabolicSWord n w) (hu : u ∈ splitBnParabolicWord w) :
    IsBnParabolicSElemWord n u :=
  (splitBnParabolicWord_props hw).1 u hu

/-- The factor evaluations `bnWordEval n u` along `splitBnParabolicWord w` multiply to
`bnWordEval n w`. -/
theorem bnWordEval_prod_splitBnParabolicWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSWord n w) :
    ((splitBnParabolicWord w).map (bnWordEval n)).prod = bnWordEval n w :=
  (splitBnParabolicWord_props hw).2.1

/-- For every parabolic OGS word `w`, the list of factor major indices along
`splitBnParabolicWord w` coincides with the generator indices of the negative-exponent entries of
`w`. -/
theorem map_symMaj_splitBnParabolicWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSWord n w) :
    (splitBnParabolicWord w).map (fun u ↦ symMaj (bnWordEval n u).perm) =
      (w.filter fun p ↦ decide (p.2 < 0)).map Prod.fst :=
  (splitBnParabolicWord_props hw).2.2.1

/-- For every parabolic OGS word `w`, the number of factors in `splitBnParabolicWord w` equals the
number of negative exponents in `w`. -/
theorem length_splitBnParabolicWord {n : ℕ} {w : List (ℕ × ℤ)} (hw : IsBnParabolicSWord n w) :
    (splitBnParabolicWord w).length = (w.filter fun p ↦ decide (p.2 < 0)).length := by
  have h := congrArg List.length (map_symMaj_splitBnParabolicWord hw)
  simpa using h

/-- Mapping each factor `u ∈ splitBnParabolicWord w` to `symCanonicalWord (bnWordEval n u).perm`
yields the standard OGS elementary factorization of `(bnWordEval n w).perm`. -/
theorem isSymOGSElementaryFactorization_map_splitBnParabolicWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSWord n w) :
    IsSymOGSElementaryFactorization (bnWordEval n w).perm
      ((splitBnParabolicWord w).map fun u ↦ symCanonicalWord (bnWordEval n u).perm) := by
  obtain ⟨hel, hpr, -, -, hval, hcan⟩ := splitBnParabolicWord_props hw
  rw [isSymOGSElementaryFactorization_iff_canonicalChain]
  refine ⟨hval, hcan, ?_⟩
  have hprod_ofPerm :
      SignedPerm.permEmbedHom n
        ((((splitBnParabolicWord w).map fun u ↦
          symCanonicalWord (bnWordEval n u).perm).map (symOGSWordProd n)).prod) =
      SignedPerm.permEmbedHom n (bnWordEval n w).perm := by
    rw [map_list_prod, List.map_map, List.map_map,
      ofPerm_perm_of_mem_bnParabolicS (bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hw),
      ← hpr]
    refine congrArg List.prod (List.map_congr_left fun u hu ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [symOGSWordProd_symCanonicalWord,
      ofPerm_perm_of_mem_bnParabolicS (bnWordEval_mem_bnParabolicS_of_isBnParabolicSElemWord
        (hel u hu))]
  exact SignedPerm.permEmbedHom_injective n hprod_ofPerm

/-- Parabolic splitting of `bnCanonicalWord (SignedPerm.permEmbedHom n σ)` yields the standard OGS
elementary factorization of `σ : Equiv.Perm (Fin n)`. -/
theorem isSymOGSElementaryFactorization_ofPerm_splitBnParabolicWord {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    IsSymOGSElementaryFactorization σ
      ((splitBnParabolicWord (bnCanonicalWord (SignedPerm.permEmbedHom n σ))).map fun u ↦
        symCanonicalWord (bnWordEval n u).perm) := by
  have h := isSymOGSElementaryFactorization_map_splitBnParabolicWord
    (isBnParabolicSWord_bnCanonicalWord (ofPerm_mem_bnParabolicS n σ))
  have hperm : (SignedPerm.permEmbedHom n σ).perm = σ := by simp [SignedPerm.permEmbedHom_def]
  rwa [bnWordEval_bnCanonicalWord, hperm] at h

/-- Explicit equality between `symCanonicalElemFactors σ` and the converted parabolic split factors
of `bnCanonicalWord (SignedPerm.permEmbedHom n σ)`. -/
theorem symCanonicalElemFactors_eq_map_splitBnParabolicWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symCanonicalElemFactors σ =
      (splitBnParabolicWord (bnCanonicalWord (SignedPerm.permEmbedHom n σ))).map fun u ↦
        symCanonicalWord (bnWordEval n u).perm :=
  ((isSymOGSElementaryFactorization_iff σ _).mp
    (isSymOGSElementaryFactorization_ofPerm_splitBnParabolicWord σ)).symm

private lemma filter_neg_bnCanonicalWord {n : ℕ} (g : SignedPerm n) :
    (bnCanonicalWord g).filter (fun p ↦ decide (p.2 < 0)) =
      ((List.finRange n).filter fun k : Fin n ↦ decide (bnOGSExp g k < 0)).map
        fun k : Fin n ↦ ((k : ℕ) + 1, bnOGSExp g k) := by
  rw [bnCanonicalWord_def]
  have haux : ∀ l : List (Fin n),
      (l.filterMap fun k : Fin n ↦
        if bnOGSExp g k = 0 then none else some ((k : ℕ) + 1, bnOGSExp g k)).filter
          (fun p ↦ decide (p.2 < 0)) =
      (l.filter fun k : Fin n ↦ decide (bnOGSExp g k < 0)).map
        fun k : Fin n ↦ ((k : ℕ) + 1, bnOGSExp g k) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hk0 : bnOGSExp g k = 0
      · simp [hk0, ih]
      · simp only [hk0, ↓reduceIte, List.filter_cons]
        by_cases hneg : bnOGSExp g k < 0 <;> simp [hneg, ih]
  exact haux (List.finRange n)

/-- The standard OGS elementary factor count `z(σ) = symElemFactorCount σ` equals the number of
negative exponents in `bnCanonicalWord (SignedPerm.permEmbedHom n σ)`. -/
theorem symElemFactorCount_eq_length_neg_bnCanonicalWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symElemFactorCount σ =
      ((bnCanonicalWord (SignedPerm.permEmbedHom n σ)).filter fun p ↦ decide (p.2 < 0)).length := by
  have hfac := isSymOGSElementaryFactorization_ofPerm_splitBnParabolicWord σ
  rw [← hfac.2.2, List.length_map]
  exact length_splitBnParabolicWord
    (isBnParabolicSWord_bnCanonicalWord (ofPerm_mem_bnParabolicS n σ))

/-- For `π ∈ bnParabolicS n`, `symElemFactorCount π.perm` equals the number of negative exponents
in `bnCanonicalWord π`. -/
theorem symElemFactorCount_perm_eq_length_neg_bnCanonicalWord {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    symElemFactorCount π.perm =
      ((bnCanonicalWord π).filter fun p ↦ decide (p.2 < 0)).length := by
  conv_rhs => rw [← ofPerm_perm_of_mem_bnParabolicS hπ]
  exact symElemFactorCount_eq_length_neg_bnCanonicalWord π.perm

/-- Dense-tuple form of the elementary factor count formula: `symElemFactorCount σ` equals the
cardinality of `{k : Fin n | bnOGSExp (SignedPerm.permEmbedHom n σ) k < 0}`. -/
theorem symElemFactorCount_eq_card_neg_bnOGSExp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symElemFactorCount σ =
      (Finset.univ.filter fun k : Fin n ↦ bnOGSExp (SignedPerm.permEmbedHom n σ) k < 0).card := by
  rw [symElemFactorCount_eq_length_neg_bnCanonicalWord, filter_neg_bnCanonicalWord,
    List.length_map]
  have hnodup : ((List.finRange n).filter fun k : Fin n ↦
      decide (bnOGSExp (SignedPerm.permEmbedHom n σ) k < 0)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp

/-- For `π ∈ bnParabolicS n`, `symElemFactorCount π.perm` equals the cardinality of
`{k : Fin n | bnOGSExp π k < 0}`. -/
theorem symElemFactorCount_perm_eq_card_neg_bnOGSExp {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    symElemFactorCount π.perm =
      (Finset.univ.filter fun k : Fin n ↦ bnOGSExp π k < 0).card := by
  conv_rhs => rw [← ofPerm_perm_of_mem_bnParabolicS hπ]
  exact symElemFactorCount_eq_card_neg_bnOGSExp π.perm

/-- The left descent set `symDes σ` equals the finset of 1-indexed generator indices `k_j` whose
exponent in `bnCanonicalWord (SignedPerm.permEmbedHom n σ)` is strictly negative. -/
theorem symDes_eq_toFinset_neg_bnCanonicalWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symDes σ =
      (((bnCanonicalWord (SignedPerm.permEmbedHom n σ)).filter fun p ↦
        decide (p.2 < 0)).map Prod.fst).toFinset := by
  have hfac := isSymOGSElementaryFactorization_ofPerm_splitBnParabolicWord σ
  rw [symDes_eq_toFinset_symMaj_of_factorization hfac, List.map_map,
    ← map_symMaj_splitBnParabolicWord
      (isBnParabolicSWord_bnCanonicalWord (ofPerm_mem_bnParabolicS n σ))]
  congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [symOGSWordProd_symCanonicalWord]

/-- For `π ∈ bnParabolicS n`, `symDes π.perm` equals the finset of 1-indexed generator indices of
negative-exponent entries in `bnCanonicalWord π`. -/
theorem symDes_perm_eq_toFinset_neg_bnCanonicalWord {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    symDes π.perm =
      (((bnCanonicalWord π).filter fun p ↦ decide (p.2 < 0)).map Prod.fst).toFinset := by
  conv_rhs => rw [← ofPerm_perm_of_mem_bnParabolicS hπ]
  exact symDes_eq_toFinset_neg_bnCanonicalWord π.perm

/-- Coordinatewise bridge between left descents in `S_n` and generalized standard OGS exponents in
$\dot{S}_n$: for every `k : Fin n`, `(k : ℕ) + 1 ∈ symDes σ` iff
`bnOGSExp (SignedPerm.permEmbedHom n σ) k < 0`. -/
theorem mem_symDes_iff_bnOGSExp_ofPerm_lt_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (k : ℕ) + 1 ∈ symDes σ ↔ bnOGSExp (SignedPerm.permEmbedHom n σ) k < 0 := by
  rw [symDes_eq_toFinset_neg_bnCanonicalWord, filter_neg_bnCanonicalWord, List.map_map,
    List.mem_toFinset, List.mem_map]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Function.comp_apply]
  refine ⟨fun ⟨j, hj_neg, hj_eq⟩ ↦ ?_, fun hk_neg ↦ ⟨k, hk_neg, rfl⟩⟩
  obtain rfl : j = k := Fin.ext (Nat.succ.inj hj_eq)
  exact hj_neg

/-- Worked parabolic factorization example in `SignedPerm 12`:
$\pi = \tau_5^{-3} \cdot \tau_7^2 \cdot \tau_8^{-4} \cdot \tau_9^4 \cdot \tau_{11}^{-3} \cdot
\tau_{12}^4$ belongs to $\dot{S}_{12}$, splits into the three elementary factors
$\pi_1 = \tau_5^{-3} \cdot \tau_7^2 \cdot \tau_8$,
$\pi_2 = \tau_8^{-5} \cdot \tau_9^4 \cdot \tau_{11}$, and
$\pi_3 = \tau_{11}^{-4} \cdot \tau_{12}^4$ satisfying $\pi_1 \cdot \pi_2 \cdot \pi_3 = \pi$, has
$z(\pi) = 3$, and induces the canonical standard OGS elementary factorization of $\pi$ in
$S_{12}$. -/
theorem bnParabolicS_factorization_example_twelve :
    let π : SignedPerm 12 :=
      bnGenTau 12 5 ^ (-3 : ℤ) * bnGenTau 12 7 ^ (2 : ℤ) * bnGenTau 12 8 ^ (-4 : ℤ) *
        bnGenTau 12 9 ^ (4 : ℤ) * bnGenTau 12 11 ^ (-3 : ℤ) * bnGenTau 12 12 ^ (4 : ℤ)
    let π₁ : SignedPerm 12 :=
      bnGenTau 12 5 ^ (-3 : ℤ) * bnGenTau 12 7 ^ (2 : ℤ) * bnGenTau 12 8
    let π₂ : SignedPerm 12 :=
      bnGenTau 12 8 ^ (-5 : ℤ) * bnGenTau 12 9 ^ (4 : ℤ) * bnGenTau 12 11
    let π₃ : SignedPerm 12 :=
      bnGenTau 12 11 ^ (-4 : ℤ) * bnGenTau 12 12 ^ (4 : ℤ)
    π ∈ bnParabolicS 12 ∧
      π₁ * π₂ * π₃ = π ∧
      symElemFactorCount π.perm = 3 ∧
      IsSymOGSElementaryFactorization π.perm
        [symCanonicalWord π₁.perm, symCanonicalWord π₂.perm, symCanonicalWord π₃.perm] := by
  let π : SignedPerm 12 :=
    bnGenTau 12 5 ^ (-3 : ℤ) * bnGenTau 12 7 ^ (2 : ℤ) * bnGenTau 12 8 ^ (-4 : ℤ) *
      bnGenTau 12 9 ^ (4 : ℤ) * bnGenTau 12 11 ^ (-3 : ℤ) * bnGenTau 12 12 ^ (4 : ℤ)
  let π₁ : SignedPerm 12 := bnGenTau 12 5 ^ (-3 : ℤ) * bnGenTau 12 7 ^ (2 : ℤ) * bnGenTau 12 8
  let π₂ : SignedPerm 12 := bnGenTau 12 8 ^ (-5 : ℤ) * bnGenTau 12 9 ^ (4 : ℤ) * bnGenTau 12 11
  let π₃ : SignedPerm 12 := bnGenTau 12 11 ^ (-4 : ℤ) * bnGenTau 12 12 ^ (4 : ℤ)
  set w : List (ℕ × ℤ) := [(5, -3), (7, 2), (8, -4), (9, 4), (11, -3), (12, 4)]
  have hw_can : IsBnCanonicalWord 12 w := by rw [isBnCanonicalWord_iff]; decide
  have hw_par : IsBnParabolicSWord 12 w := by
    rw [isBnParabolicSWord_iff]
    refine ⟨⟨hw_can, by simp [w]⟩, by simp [w], fun r hr1 hr ↦ ?_⟩
    rcases r with _ | _ | _ | _ | _ | _ | r <;> simp [w] at hr1 hr ⊢
  have heval : bnWordEval 12 w = π := by simp [bnWordEval_def, w, π, mul_assoc]
  have hmem : π ∈ bnParabolicS 12 :=
    heval ▸ bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hw_par
  have hword : bnCanonicalWord π = w := (eq_bnCanonicalWord_iff.mpr ⟨hw_can, heval⟩).symm
  have hsplit : splitBnParabolicWord w =
      [[(5, -3), (7, 2), (8, 1)], [(8, -5), (9, 4), (11, 1)], [(11, -4), (12, 4)]] := by decide
  have hev₁ : bnWordEval 12 [(5, -3), (7, 2), (8, 1)] = π₁ := by
    simp [bnWordEval_def, π₁, mul_assoc]
  have hev₂ : bnWordEval 12 [(8, -5), (9, 4), (11, 1)] = π₂ := by
    simp [bnWordEval_def, π₂, mul_assoc]
  have hev₃ : bnWordEval 12 [(11, -4), (12, 4)] = π₃ := by
    simp [bnWordEval_def, π₃]
  have hprod : π₁ * π₂ * π₃ = π := by
    have hp := bnWordEval_prod_splitBnParabolicWord hw_par
    rw [hsplit, heval] at hp
    simpa [hev₁, hev₂, hev₃, mul_assoc] using hp
  have hcount : symElemFactorCount π.perm = 3 := by
    rw [symElemFactorCount_perm_eq_length_neg_bnCanonicalWord hmem, hword]; decide
  have hfac : IsSymOGSElementaryFactorization π.perm
      [symCanonicalWord π₁.perm, symCanonicalWord π₂.perm, symCanonicalWord π₃.perm] := by
    have hf := isSymOGSElementaryFactorization_map_splitBnParabolicWord hw_par
    rw [heval, hsplit] at hf
    simpa [hev₁, hev₂, hev₃] using hf
  exact ⟨hmem, hprod, hcount, hfac⟩

end Papers.arxiv_2205_00596
