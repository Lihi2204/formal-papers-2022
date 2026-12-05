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

public import Papers.arxiv_2205_00596.SymmetricOGS

/-!
# Standard OGS Elementary Elements in the Symmetric Group

This module formalizes sparse standard OGS canonical presentations and standard OGS elementary
elements, together with their Coxeter length formula, subword strict subadditivity, and singleton
descent characterization for `Equiv.Perm (Fin n)` from Section 1 of Sawsan Khaskeia and Robert
Shwartz, *"Generalization of the basis theorem for the B-type Coxeter groups"*,
`arXiv:2205.00596v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.IsSymOGSCanonical`, `Papers.arxiv_2205_00596.symOGSWordProd`,
  `Papers.arxiv_2205_00596.symCanonicalWord`: sparse canonical OGS presentation of permutations.
* `Papers.arxiv_2205_00596.IsSymOGSElementaryWord`,
  `Papers.arxiv_2205_00596.IsSymOGSElementary`: standard OGS elementary words and permutations.
* `Papers.arxiv_2205_00596.length_eq_weighted_sum_sub_sq_of_isSymOGSElementary`,
  `Papers.arxiv_2205_00596.IsSymOGSElementaryWord.sublist`,
  `Papers.arxiv_2205_00596.length_lt_add_of_split_symCanonicalWord`,
  `Papers.arxiv_2205_00596.symDes_eq_singleton_symMaj_of_isSymOGSElementary`,
  `Papers.arxiv_2205_00596.length_symSimple_mul_of_isSymOGSElementary`: Coxeter length,
  subword strict subadditivity, and singleton descent set of standard OGS elementary elements.

## Source correspondence

*  (`main.tex:161-164`): `IsSymOGSCanonical`, `symCanonicalWord`,
  `IsSymOGSElementaryWord`, `IsSymOGSElementary`.
*  (`main.tex:166-175`):
  `length_eq_weighted_sum_sub_sq_of_isSymOGSElementary`, `IsSymOGSElementaryWord.sublist`,
  `length_lt_add_of_split_symCanonicalWord`, `symDes_eq_singleton_symMaj_of_isSymOGSElementary`,
  `length_symSimple_mul_of_isSymOGSElementary`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2205_00596

/-! ### Sparse standard OGS canonical presentations and elementary elements -/

/-- Predicate asserting that `w : List (ℕ × ℕ)` is a sparse standard OGS canonical word in `S_n`:
cycle indices `2 ≤ k_1 < ⋯ < k_m ≤ n` are strictly increasing and exponents satisfy `0 < i_j < k_j`
for every `(k_j, i_j) ∈ w`. -/
@[expose] def IsSymOGSCanonical (n : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  w.Pairwise (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ w, 2 ≤ p.1 ∧ p.1 ≤ n ∧ 0 < p.2 ∧ p.2 < p.1

theorem isSymOGSCanonical_iff (n : ℕ) (w : List (ℕ × ℕ)) :
    IsSymOGSCanonical n w ↔
      w.Pairwise (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ w, 2 ≤ p.1 ∧ p.1 ≤ n ∧ 0 < p.2 ∧ p.2 < p.1 :=
  Iff.rfl

@[simp] theorem isSymOGSCanonical_nil (n : ℕ) : IsSymOGSCanonical n [] := by
  simp [IsSymOGSCanonical]

/-- Evaluates a sparse OGS word `[(k_1, i_1), ..., (k_m, i_m)]` to `∏_{j=1}^m t_{k_j}^{i_j}`. -/
noncomputable def symOGSWordProd (n : ℕ) (w : List (ℕ × ℕ)) : Equiv.Perm (Fin n) :=
  (w.map fun p ↦ symGenT n p.1 ^ p.2).prod

theorem symOGSWordProd_def (n : ℕ) (w : List (ℕ × ℕ)) :
    symOGSWordProd n w = (w.map fun p ↦ symGenT n p.1 ^ p.2).prod := (rfl)

@[simp] theorem symOGSWordProd_nil (n : ℕ) : symOGSWordProd n [] = 1 := (rfl)

@[simp] theorem symOGSWordProd_cons (n : ℕ) (p : ℕ × ℕ) (w : List (ℕ × ℕ)) :
    symOGSWordProd n (p :: w) = symGenT n p.1 ^ p.2 * symOGSWordProd n w := by
  simp [symOGSWordProd_def]

@[simp] theorem symOGSWordProd_append (n : ℕ) (w₁ w₂ : List (ℕ × ℕ)) :
    symOGSWordProd n (w₁ ++ w₂) = symOGSWordProd n w₁ * symOGSWordProd n w₂ := by
  simp [symOGSWordProd_def]

/-- `symOGSWordProd n w` fixes every index `x ≥ K` when all cycle indices in `w` are `≤ K`. -/
theorem symOneLine_symOGSWordProd_of_ge {n K : ℕ} {w : List (ℕ × ℕ)}
    (hw : ∀ p ∈ w, 1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 ≤ p.1 ∧ p.1 ≤ K) {x : Fin n} (hx : K ≤ (x : ℕ)) :
    symOneLine (symOGSWordProd n w) x = x := by
  induction w generalizing x with
  | nil => simp
  | cons p w' ih =>
    obtain ⟨hp₁, hpn, hp₂, hpK⟩ := hw p List.mem_cons_self
    have hpx : symOneLine (symGenT n p.1 ^ p.2) x = x := by
      ext; rw [symOneLine_symGenT_pow hp₁ hpn hp₂]; split_ifs <;> omega
    rw [symOGSWordProd_cons, symOneLine_mul, hpx]
    exact ih (fun q hq ↦ hw q (List.mem_cons_of_mem p hq)) hx

/-- A permutation fixing every `z ≥ D` in one-line notation maps `[0, D)` into `[0, D)`. -/
theorem symOneLine_lt_of_fix_ge {n D : ℕ} {π : Equiv.Perm (Fin n)}
    (hfix : ∀ z : Fin n, D ≤ (z : ℕ) → symOneLine π z = z) {x : Fin n} (hx : (x : ℕ) < D) :
    (symOneLine π x : ℕ) < D := by
  by_contra hge
  have hz := hfix (symOneLine π x) (Nat.le_of_not_lt hge)
  have heq : symOneLine π x = x := symOneLine_injective π hz
  omega

/-- Every first coordinate in a first-coordinate strictly increasing list is at most the last. -/
theorem fst_le_getLast_of_pairwise {w : List (ℕ × ℕ)} (hpw : w.Pairwise (fun p q ↦ p.1 < q.1))
    (hne : w ≠ []) {p : ℕ × ℕ} (hp : p ∈ w) : p.1 ≤ (w.getLast hne).1 := by
  rw [← List.dropLast_append_getLast hne] at hpw hp
  rw [List.pairwise_append] at hpw
  rcases List.mem_append.mp hp with hp₀ | hp₁
  · exact Nat.le_of_lt (hpw.2.2 p hp₀ _ (List.mem_singleton_self _))
  · rw [List.mem_singleton.mp hp₁]

/-- The head first coordinate of a first-coordinate strictly increasing list is at most any
entry's first coordinate. -/
theorem head_fst_le_of_pairwise {w : List (ℕ × ℕ)} (hpw : w.Pairwise (fun p q ↦ p.1 < q.1))
    (hne : w ≠ []) {p : ℕ × ℕ} (hp : p ∈ w) : (w.head hne).1 ≤ p.1 := by
  cases w with
  | nil => contradiction
  | cons q rest =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_rfl
    · exact Nat.le_of_lt (hpw.1 p hp')

/-- One-line action of `symOGSWordProd n w` at `k_m - 1`, where `(k_m, i_m)` is the last pair of a
nonempty canonical word `w`. -/
theorem val_symOneLine_symOGSWordProd_getLast {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSCanonical n w) (hne : w ≠ []) {x : Fin n}
    (hx : (x : ℕ) = (w.getLast hne).1 - 1) :
    (symOneLine (symOGSWordProd n w) x : ℕ) = (w.getLast hne).1 - 1 - (w.getLast hne).2 := by
  obtain ⟨hpw_orig, hbounds⟩ := hw
  set p := w.getLast hne
  obtain ⟨hp₂, hpn, hpos, hplt⟩ := hbounds p (List.getLast_mem hne)
  have hsplit : w = w.dropLast ++ [p] := (List.dropLast_append_getLast hne).symm
  have hpw := hsplit ▸ hpw_orig
  rw [List.pairwise_append] at hpw
  have hfix : symOneLine (symOGSWordProd n w.dropLast) x = x := by
    refine symOneLine_symOGSWordProd_of_ge (K := p.1 - 1) (fun q hq ↦ ?_) (by omega)
    have hqb := hbounds q (hsplit ▸ List.mem_append_left _ hq)
    have hqp : q.1 < p.1 := hpw.2.2 q hq p (List.mem_singleton_self p)
    omega
  conv_lhs => rw [hsplit, symOGSWordProd_append, symOGSWordProd_cons, symOGSWordProd_nil, mul_one]
  rw [symOneLine_mul, hfix, symOneLine_symGenT_pow (by omega) hpn (by omega)]
  split_ifs <;> omega

private lemma eq_of_isSymOGSCanonical_eq_prod {n : ℕ} {w₁ w₂ : List (ℕ × ℕ)}
    (h₁ : IsSymOGSCanonical n w₁) (h₂ : IsSymOGSCanonical n w₂)
    (heq : symOGSWordProd n w₁ = symOGSWordProd n w₂) : w₁ = w₂ := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons q qs =>
      have hne₂ : q :: qs ≠ [] := List.cons_ne_nil _ _
      let p₂ := (q :: qs).getLast hne₂
      have hb₂ := h₂.2 p₂ (List.getLast_mem hne₂)
      let x : Fin n := ⟨p₂.1 - 1, by omega⟩
      have hx : (x : ℕ) = ((q :: qs).getLast hne₂).1 - 1 := rfl
      have hval := val_symOneLine_symOGSWordProd_getLast h₂ hne₂ hx
      rw [← heq, symOGSWordProd_nil, symOneLine_one] at hval
      dsimp only [x] at hval
      change p₂.1 - 1 = p₂.1 - 1 - p₂.2 at hval
      omega
  | append_singleton w₁' p₁ ih =>
    have hne₁ : w₁' ++ [p₁] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast₁ : (w₁' ++ [p₁]).getLast hne₁ = p₁ := by simp
    have hb₁ := h₁.2 p₁ (by simp)
    let x₁ : Fin n := ⟨p₁.1 - 1, by omega⟩
    have hx₁ : (x₁ : ℕ) = ((w₁' ++ [p₁]).getLast hne₁).1 - 1 := by dsimp [x₁]; rw [hlast₁]
    have hval₁ := val_symOneLine_symOGSWordProd_getLast h₁ hne₁ hx₁
    rw [hlast₁] at hval₁
    cases w₂ with
    | nil =>
      rw [heq, symOGSWordProd_nil, symOneLine_one] at hval₁
      dsimp only [x₁] at hval₁; omega
    | cons q₂ qs₂ =>
      set w₂ := q₂ :: qs₂
      have hne₂ : w₂ ≠ [] := List.cons_ne_nil _ _
      let p₂ := w₂.getLast hne₂
      have hb₂ := h₂.2 p₂ (List.getLast_mem hne₂)
      let x₂ : Fin n := ⟨p₂.1 - 1, by omega⟩
      have hx₂ : (x₂ : ℕ) = (w₂.getLast hne₂).1 - 1 := rfl
      have hval₂ := val_symOneLine_symOGSWordProd_getLast h₂ hne₂ hx₂
      change (symOneLine (symOGSWordProd n w₂) x₂ : ℕ) = p₂.1 - 1 - p₂.2 at hval₂
      have hk_eq : p₁.1 = p₂.1 := by
        rcases lt_trichotomy p₁.1 p₂.1 with hlt | heqk | hgt
        · have hfix₁ : symOneLine (symOGSWordProd n (w₁' ++ [p₁])) x₂ = x₂ := by
            refine symOneLine_symOGSWordProd_of_ge (K := p₂.1 - 1) (fun q hq ↦ ?_) le_rfl
            have hqb := h₁.2 q hq
            have hqp : q.1 ≤ p₁.1 := hlast₁ ▸ fst_le_getLast_of_pairwise h₁.1 hne₁ hq
            omega
          rw [← heq, hfix₁] at hval₂; dsimp only [x₂] at hval₂; omega
        · exact heqk
        · have hfix₂ : symOneLine (symOGSWordProd n w₂) x₁ = x₁ := by
            refine symOneLine_symOGSWordProd_of_ge (K := p₁.1 - 1) (fun q hq ↦ ?_) le_rfl
            have hqb := h₂.2 q hq
            have hqp : q.1 ≤ p₂.1 := fst_le_getLast_of_pairwise h₂.1 hne₂ hq
            omega
          rw [heq, hfix₂] at hval₁; dsimp only [x₁] at hval₁; omega
      have hx_eq : x₁ = x₂ := by ext; dsimp [x₁, x₂]; rw [hk_eq]
      rw [hx_eq, heq] at hval₁
      have hp_eq : p₁ = p₂ := Prod.ext hk_eq (by omega)
      have hw₂_split : w₂ = w₂.dropLast ++ [p₂] := (List.dropLast_append_getLast hne₂).symm
      have heq_prod :
          symOGSWordProd n (w₁' ++ [p₁]) = symOGSWordProd n (w₂.dropLast ++ [p₁]) := by
        conv_rhs => rw [hp_eq, ← hw₂_split]
        exact heq
      simp only [symOGSWordProd_append, symOGSWordProd_cons, symOGSWordProd_nil, mul_one]
        at heq_prod
      have h₁' : IsSymOGSCanonical n w₁' :=
        ⟨h₁.1.sublist (List.sublist_append_left _ _),
          fun q hq ↦ h₁.2 q (List.mem_append_left _ hq)⟩
      have hsub₂ : w₂.dropLast.Sublist w₂ := by
        conv_rhs => rw [hw₂_split]
        exact List.sublist_append_left _ _
      have h₂' : IsSymOGSCanonical n w₂.dropLast :=
        ⟨h₂.1.sublist hsub₂, fun q hq ↦ h₂.2 q (hsub₂.subset hq)⟩
      rw [hw₂_split, ← hp_eq, ih h₁' h₂' (mul_right_cancel heq_prod)]

/-- The unique sparse standard OGS canonical word `[(k_1, i_1), ..., (k_m, i_m)]` (`i_j > 0`)
presenting `π : Equiv.Perm (Fin n)`. -/
noncomputable def symCanonicalWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List (ℕ × ℕ) :=
  let i := ((symOGSEquiv n).symm π).1
  ((List.finRange (n - 1)).filter fun k : Fin (n - 1) ↦ decide (0 < i k)).map
    fun k : Fin (n - 1) ↦ ((k : ℕ) + 2, i k)

/-- `symCanonicalWord π` satisfies `IsSymOGSCanonical n`. -/
theorem isSymOGSCanonical_symCanonicalWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSymOGSCanonical n (symCanonicalWord π) := by
  dsimp only [IsSymOGSCanonical, symCanonicalWord]
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange (n - 1)).filter _).imp fun {a b} hab ↦ by
      change (a : ℕ) < (b : ℕ) at hab; omega
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    rw [List.mem_filter] at hk
    have hik : 0 < ((symOGSEquiv n).symm π).1 k := of_decide_eq_true hk.2
    have hlt := ((symOGSEquiv n).symm π).2 k
    have hkn := k.isLt
    exact ⟨by omega, by omega, hik, hlt⟩

/-- Evaluating `symCanonicalWord π` recovers `π`. -/
@[simp] theorem symOGSWordProd_symCanonicalWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    symOGSWordProd n (symCanonicalWord π) = π := by
  set e := (symOGSEquiv n).symm π
  set L := (List.finRange (n - 1)).filter fun k : Fin (n - 1) ↦ decide (0 < e.1 k)
  have hdef : symCanonicalWord π = L.map fun k : Fin (n - 1) ↦ ((k : ℕ) + 2, e.1 k) := rfl
  rw [symOGSWordProd_def, hdef, List.map_map]
  have hL : L.Pairwise (· < ·) := (List.pairwise_lt_finRange (n - 1)).filter _
  have hzero : ∀ k : Fin (n - 1), k ∉ L → e.1 k = 0 := fun k hk ↦ by
    have hnot : ¬ (0 < e.1 k) := fun hpos ↦
      hk (List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hpos⟩)
    omega
  change (L.map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ e.1 k).prod = π
  rw [← symOGSEval_eq_prod_of_pairwise_lt hL hzero, ← symOGSEquiv_apply]
  exact (symOGSEquiv n).apply_symm_apply π

/-- Uniqueness of the sparse standard OGS canonical word presenting `π`. -/
theorem eq_symCanonicalWord_of_isSymOGSCanonical {n : ℕ} {π : Equiv.Perm (Fin n)}
    {w : List (ℕ × ℕ)} (hw : IsSymOGSCanonical n w) (hprod : symOGSWordProd n w = π) :
    w = symCanonicalWord π :=
  eq_of_isSymOGSCanonical_eq_prod hw (isSymOGSCanonical_symCanonicalWord π)
    (hprod.trans (symOGSWordProd_symCanonicalWord π).symm)

theorem symCanonicalWord_symOGSWordProd {n : ℕ} {w : List (ℕ × ℕ)} (hw : IsSymOGSCanonical n w) :
    symCanonicalWord (symOGSWordProd n w) = w :=
  (eq_symCanonicalWord_of_isSymOGSCanonical hw rfl).symm

/-- Every permutation `π : Equiv.Perm (Fin n)` admits a unique sparse standard OGS canonical
word. -/
theorem existsUnique_symOGSCanonical {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃! w : List (ℕ × ℕ), IsSymOGSCanonical n w ∧ symOGSWordProd n w = π :=
  ⟨symCanonicalWord π, ⟨isSymOGSCanonical_symCanonicalWord π, symOGSWordProd_symCanonicalWord π⟩,
    fun _ ⟨hw, hp⟩ ↦ eq_symCanonicalWord_of_isSymOGSCanonical hw hp⟩

@[simp] theorem symCanonicalWord_one (n : ℕ) : symCanonicalWord (1 : Equiv.Perm (Fin n)) = [] :=
  (eq_symCanonicalWord_of_isSymOGSCanonical (isSymOGSCanonical_nil n) (symOGSWordProd_nil n)).symm

@[simp] theorem symCanonicalWord_eq_nil_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    symCanonicalWord π = [] ↔ π = 1 :=
  ⟨fun h ↦ by rw [← symOGSWordProd_symCanonicalWord π, h, symOGSWordProd_nil],
    fun h ↦ h ▸ symCanonicalWord_one n⟩

/-- Word-level predicate for a standard OGS elementary word `[(k_1, i_1), ..., (k_m, i_m)]` in
`S_n`: a nonempty canonical OGS word satisfying `∑_{j=1}^m i_j ≤ k_1`. -/
@[expose] def IsSymOGSElementaryWord (n : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  ∃ hw : w ≠ [], IsSymOGSCanonical n w ∧ (w.map Prod.snd).sum ≤ (w.head hw).1

theorem isSymOGSElementaryWord_iff (n : ℕ) (w : List (ℕ × ℕ)) :
    IsSymOGSElementaryWord n w ↔
      ∃ hw : w ≠ [], IsSymOGSCanonical n w ∧ (w.map Prod.snd).sum ≤ (w.head hw).1 :=
  Iff.rfl

/-- A permutation `π : Equiv.Perm (Fin n)` is a standard OGS elementary element of `S_n` if its
sparse standard OGS canonical word `[(k_1, i_1), ..., (k_m, i_m)]` (`i_j > 0`) is nonempty and
satisfies `∑_{j=1}^m i_j ≤ k_1`. -/
@[expose] def IsSymOGSElementary {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  IsSymOGSElementaryWord n (symCanonicalWord π)

theorem isSymOGSElementary_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSymOGSElementary π ↔ IsSymOGSElementaryWord n (symCanonicalWord π) := Iff.rfl

theorem isSymOGSElementary_symOGSWordProd {n : ℕ} {w : List (ℕ × ℕ)} (hw : IsSymOGSCanonical n w) :
    IsSymOGSElementary (symOGSWordProd n w) ↔ IsSymOGSElementaryWord n w := by
  rw [IsSymOGSElementary, symCanonicalWord_symOGSWordProd hw]

/-- Every standard OGS elementary element of `S_n` is nontrivial (`π ≠ 1`). -/
theorem ne_one_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsSymOGSElementary π) :
    π ≠ 1 := by
  obtain ⟨hne, -⟩ := hπ
  exact mt symCanonicalWord_eq_nil_iff.mpr hne

/-! ### Coxeter length, subwords, and descents of standard OGS elementary elements -/

/-- For every standard OGS elementary word `w` in `S_n`, the exponent sum `(w.map Prod.snd).sum`
is positive, strictly less than `n`, and strictly less than the last cycle index of `w`. -/
theorem sum_pos_and_lt_of_isSymOGSElementaryWord {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) :
    0 < (w.map Prod.snd).sum ∧ (w.map Prod.snd).sum < n ∧
      ∀ hne : w ≠ [], (w.map Prod.snd).sum < (w.getLast hne).1 := by
  obtain ⟨hne, hcan, hsum⟩ := hw
  cases w with
  | nil => contradiction
  | cons p₁ rest =>
    have hp₁ := hcan.2 p₁ List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.head_cons] at hsum ⊢
    cases rest with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero, List.getLast_singleton]
      exact ⟨hp₁.2.2.1, by omega, fun _ ↦ hp₁.2.2.2⟩
    | cons p₂ rest' =>
      have hlt₁₂ : p₁.1 < p₂.1 := (List.pairwise_cons.mp hcan.1).1 p₂ List.mem_cons_self
      have hlast_mem : (p₁ :: p₂ :: rest').getLast hne ∈ p₁ :: p₂ :: rest' := List.getLast_mem hne
      have hlast_le_n := (hcan.2 _ hlast_mem).2.1
      have hp₂_le_last : p₂.1 ≤ ((p₁ :: p₂ :: rest').getLast hne).1 :=
        fst_le_getLast_of_pairwise hcan.1 hne (List.mem_cons_of_mem p₁ List.mem_cons_self)
      exact ⟨by omega, by omega, fun _ ↦ by omega⟩

/-- Simultaneous one-line monotonicity and boundary order properties of `symOGSWordProd n w` for a
standard OGS elementary word `w`. -/
theorem elementaryWord_symOneLine_props {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) (hne : w ≠ []) (h0n : 0 < n) :
    (∀ x y : Fin n, (x : ℕ) < (y : ℕ) → (y : ℕ) < (w.map Prod.snd).sum →
      symOneLine (symOGSWordProd n w) x < symOneLine (symOGSWordProd n w) y) ∧
    (∀ x y : Fin n, (w.map Prod.snd).sum ≤ (x : ℕ) → (x : ℕ) < (y : ℕ) →
      symOneLine (symOGSWordProd n w) x < symOneLine (symOGSWordProd n w) y) ∧
    (∀ z : Fin n, (w.map Prod.snd).sum ≤ (z : ℕ) → (z : ℕ) < (w.head hne).1 →
      symOneLine (symOGSWordProd n w) z < symOneLine (symOGSWordProd n w) ⟨0, h0n⟩) ∧
    (∀ m_idx y : Fin n, (m_idx : ℕ) = (w.map Prod.snd).sum → (y : ℕ) < (w.map Prod.snd).sum →
      (symOneLine (symOGSWordProd n w) m_idx < symOneLine (symOGSWordProd n w) y ↔
        (if (w.map Prod.snd).sum = (w.head hne).1 then (w.head hne).2 else 0) ≤ (y : ℕ))) := by
  induction w with
  | nil => contradiction
  | cons p₁ rest ih =>
    obtain ⟨_, hcan, hsum⟩ := hw
    have hp₁ := hcan.2 p₁ List.mem_cons_self
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.head_cons, symOGSWordProd_cons, symOGSWordProd_nil, mul_one] at hsum ⊢
      have hne_mk : p₁.2 ≠ p₁.1 := ne_of_lt hp₁.2.2.2
      simp only [hne_mk, ↓reduceIte, zero_le, iff_true]
      refine ⟨fun x y hxy hy ↦ ?_, fun x y hx hxy ↦ ?_, fun z hz hzk ↦ ?_,
        fun m_idx y hm hy ↦ ?_⟩ <;>
        (rw [Fin.lt_def, symOneLine_symGenT_pow (by omega) hp₁.2.1 (by omega),
          symOneLine_symGenT_pow (by omega) hp₁.2.1 (by omega)];
          (try dsimp only); split_ifs <;> omega)
    | cons p₂ rest' =>
      have htail_ne : p₂ :: rest' ≠ [] := List.cons_ne_nil _ _
      have hpw_cons := List.pairwise_cons.mp hcan.1
      have hlt₁₂ : p₁.1 < p₂.1 := hpw_cons.1 p₂ List.mem_cons_self
      have htail_can : IsSymOGSCanonical n (p₂ :: rest') :=
        ⟨hpw_cons.2, fun q hq ↦ hcan.2 q (List.mem_cons_of_mem p₁ hq)⟩
      have hsum_step : p₁.2 + ((p₂ :: rest').map Prod.snd).sum ≤ p₁.1 := by
        simpa only [List.map_cons, List.sum_cons, List.head_cons] using hsum
      set M' := ((p₂ :: rest').map Prod.snd).sum with hM'_def
      have htail_elem : IsSymOGSElementaryWord n (p₂ :: rest') :=
        ⟨htail_ne, htail_can, by simp only [List.head_cons, ← hM'_def]; omega⟩
      obtain ⟨ih₁, ih₂, ih₃, -⟩ := ih htail_elem htail_ne
      set τ := symGenT n p₁.1 ^ p₁.2
      set σ := symOGSWordProd n (p₂ :: rest')
      have hτ : ∀ j : Fin n, (symOneLine τ j : ℕ) =
          if (j : ℕ) < p₁.2 then (j : ℕ) + p₁.1 - p₁.2
          else if (j : ℕ) < p₁.1 then (j : ℕ) - p₁.2 else (j : ℕ) :=
        symOneLine_symGenT_pow (by omega) hp₁.2.1 (by omega)
      have hσ0_le : ∀ w₀ : Fin n, (w₀ : ℕ) < M' → symOneLine σ ⟨0, h0n⟩ ≤ symOneLine σ w₀ := by
        intro w₀ hw₀
        rcases Nat.eq_zero_or_pos (w₀ : ℕ) with hw0 | hwpos
        · have heq : w₀ = ⟨0, h0n⟩ := Fin.ext hw0; rw [heq]
        · exact le_of_lt (ih₁ ⟨0, h0n⟩ w₀ hwpos hw₀)
      have hsum_eq : ((p₁ :: p₂ :: rest').map Prod.snd).sum = p₁.2 + M' := by
        simp [hM'_def]
      have hprod_eq : symOGSWordProd n (p₁ :: p₂ :: rest') = τ * σ := rfl
      simp only [hsum_eq, List.head_cons, hprod_eq, symOneLine_mul]
      have hp1 : ∀ x y : Fin n, (x : ℕ) < (y : ℕ) → (y : ℕ) < p₁.2 + M' →
          symOneLine σ (symOneLine τ x) < symOneLine σ (symOneLine τ y) := by
        intro x y hxy hy
        rcases lt_or_ge (y : ℕ) p₁.2 with hy₁ | hy₁
        · refine ih₂ _ _ ?_ ?_ <;> rw [hτ] <;> (try rw [hτ]) <;> split_ifs <;> omega
        · rcases lt_or_ge (x : ℕ) p₁.2 with hx₁ | hx₁
          · have hz : symOneLine σ (symOneLine τ x) < symOneLine σ ⟨0, h0n⟩ := by
              refine ih₃ (symOneLine τ x) ?_ ?_ <;> rw [hτ] <;>
                (try simp only [List.head_cons]) <;> split_ifs <;> omega
            have hw₀ : symOneLine σ ⟨0, h0n⟩ ≤ symOneLine σ (symOneLine τ y) := by
              refine hσ0_le (symOneLine τ y) ?_; rw [hτ]; split_ifs <;> omega
            exact lt_of_lt_of_le hz hw₀
          · refine ih₁ _ _ ?_ ?_ <;> rw [hτ] <;> (try rw [hτ]) <;> split_ifs <;> omega
      have hp2 : ∀ x y : Fin n, p₁.2 + M' ≤ (x : ℕ) → (x : ℕ) < (y : ℕ) →
          symOneLine σ (symOneLine τ x) < symOneLine σ (symOneLine τ y) := by
        intro x y hx hxy
        refine ih₂ _ _ ?_ ?_ <;> rw [hτ] <;> (try rw [hτ]) <;> split_ifs <;> omega
      have hp3 : ∀ z : Fin n, p₁.2 + M' ≤ (z : ℕ) → (z : ℕ) < p₁.1 →
          symOneLine σ (symOneLine τ z) < symOneLine σ (symOneLine τ ⟨0, h0n⟩) := by
        intro z hz hzk
        refine ih₂ _ _ ?_ ?_ <;> rw [hτ] <;>
          (try rw [hτ]) <;> (try dsimp only) <;> split_ifs <;> omega
      refine ⟨hp1, hp2, hp3, fun m_idx y hm hy ↦ ?_⟩
      split_ifs with heqM
      · rcases lt_or_ge (y : ℕ) p₁.2 with hy₁ | hy₁
        · have hgt : symOneLine σ (symOneLine τ y) < symOneLine σ (symOneLine τ m_idx) := by
            refine ih₂ _ _ ?_ ?_ <;> rw [hτ] <;> (try rw [hτ]) <;> split_ifs <;> omega
          exact ⟨fun hlt ↦ absurd (lt_trans hlt hgt) (lt_irrefl _), fun hle ↦ by omega⟩
        · have hltM : symOneLine σ (symOneLine τ m_idx) < symOneLine σ ⟨0, h0n⟩ := by
            refine ih₃ _ ?_ ?_ <;> rw [hτ] <;>
              (try simp only [List.head_cons]) <;> split_ifs <;> omega
          have hle_y : symOneLine σ ⟨0, h0n⟩ ≤ symOneLine σ (symOneLine τ y) := by
            refine hσ0_le _ ?_; rw [hτ]; split_ifs <;> omega
          exact ⟨fun _ ↦ hy₁, fun _ ↦ lt_of_lt_of_le hltM hle_y⟩
      · have hlt0 : symOneLine σ (symOneLine τ m_idx) <
            symOneLine σ (symOneLine τ ⟨0, h0n⟩) := hp3 m_idx (by omega) (by omega)
        have hle0 : symOneLine σ (symOneLine τ ⟨0, h0n⟩) ≤ symOneLine σ (symOneLine τ y) := by
          rcases Nat.eq_zero_or_pos (y : ℕ) with hy0 | hypos
          · have heqy : y = ⟨0, h0n⟩ := Fin.ext hy0; rw [heqy]
          · exact le_of_lt (hp1 ⟨0, h0n⟩ y hypos hy)
        simp only [zero_le, iff_true]; exact lt_of_lt_of_le hlt0 hle0

/-- On `[0, M)`, `symOneLine (symOGSWordProd n w)` is strictly increasing for every elementary word
`w` with exponent sum `M = (w.map Prod.snd).sum`. -/
theorem symOneLine_lt_of_lt_sum_of_isSymOGSElementaryWord {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) {x y : Fin n} (hxy : (x : ℕ) < (y : ℕ))
    (hy : (y : ℕ) < (w.map Prod.snd).sum) :
    symOneLine (symOGSWordProd n w) x < symOneLine (symOGSWordProd n w) y := by
  obtain ⟨hM0, hMn, -⟩ := sum_pos_and_lt_of_isSymOGSElementaryWord hw
  exact (elementaryWord_symOneLine_props hw hw.choose (by omega)).1 x y hxy hy

/-- On `[M, n)`, `symOneLine (symOGSWordProd n w)` is strictly increasing for every elementary word
`w` with exponent sum `M = (w.map Prod.snd).sum`. -/
theorem symOneLine_lt_of_sum_le_of_isSymOGSElementaryWord {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) {x y : Fin n} (hx : (w.map Prod.snd).sum ≤ (x : ℕ))
    (hxy : (x : ℕ) < (y : ℕ)) :
    symOneLine (symOGSWordProd n w) x < symOneLine (symOGSWordProd n w) y := by
  obtain ⟨hM0, hMn, -⟩ := sum_pos_and_lt_of_isSymOGSElementaryWord hw
  exact (elementaryWord_symOneLine_props hw hw.choose (by omega)).2.1 x y hx hxy

/-- The descent finset `symDes` of `symOGSWordProd n w` for an elementary word `w` is the singleton
`{(w.map Prod.snd).sum}`. -/
theorem symDes_eq_singleton_of_isSymOGSElementaryWord {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) :
    symDes (symOGSWordProd n w) = {(w.map Prod.snd).sum} := by
  set M := (w.map Prod.snd).sum
  obtain ⟨hM0, hMn, -⟩ := sum_pos_and_lt_of_isSymOGSElementaryWord hw
  obtain ⟨hp1, hp2, -, hp4⟩ := elementaryWord_symOneLine_props hw hw.choose (by omega)
  ext i
  rw [mem_symDes_iff_symOneLine, Finset.mem_singleton]
  refine ⟨fun ⟨hi0, hi, hlt⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · rcases lt_trichotomy i M with hltM | rfl | hgtM
    · exact absurd (hp1 ⟨i - 1, by omega⟩ ⟨i, hi⟩ (by dsimp; omega) hltM) (not_lt_of_gt hlt)
    · rfl
    · exact absurd (hp2 ⟨i - 1, by omega⟩ ⟨i, hi⟩ (by dsimp; omega) (by dsimp; omega))
        (not_lt_of_gt hlt)
  · subst hEq
    refine ⟨hM0, hMn, (hp4 ⟨M, hMn⟩ ⟨M - 1, by omega⟩ rfl (by dsimp; omega)).mpr ?_⟩
    have hp_head := hw.choose_spec.1.2 (w.head hw.choose) (List.head_mem hw.choose)
    change (if M = (w.head hw.choose).1 then (w.head hw.choose).2 else 0) ≤ M - 1
    split_ifs with heq <;> omega

/-- The major index `symMaj` of `symOGSWordProd n w` for an elementary word `w` equals the exponent
sum `(w.map Prod.snd).sum`. -/
theorem symMaj_eq_sum_of_isSymOGSElementaryWord {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) :
    symMaj (symOGSWordProd n w) = (w.map Prod.snd).sum := by
  rw [symMaj_eq_sum_symDes, symDes_eq_singleton_of_isSymOGSElementaryWord hw, Finset.sum_singleton]

/-- Every standard OGS elementary permutation `π` has major index equal to the sum of its canonical
OGS exponents. -/
theorem symMaj_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsSymOGSElementary π) :
    symMaj π = ((symCanonicalWord π).map Prod.snd).sum := by
  have h := symMaj_eq_sum_of_isSymOGSElementaryWord hπ
  rwa [symOGSWordProd_symCanonicalWord] at h

/-- Every standard OGS elementary permutation `π` has singleton descent set `{symMaj π}`. -/
theorem symDes_eq_singleton_symMaj_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSymOGSElementary π) : symDes π = {symMaj π} := by
  have h := symDes_eq_singleton_of_isSymOGSElementaryWord hπ
  rw [symOGSWordProd_symCanonicalWord, ← symMaj_of_isSymOGSElementary hπ] at h
  exact h

/-- Left-multiplying a standard OGS elementary permutation `π` by `s_{r+1}` shortens `π` by `1`
when `r + 1 = ∑ i_{k_j}` and lengthens `π` by `1` otherwise. -/
theorem length_symSimple_mul_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSymOGSElementary π) (r : Fin (n - 1)) :
    (TauCeti.permCoxeterSystem n).length (symSimple n r * π) =
      if (r : ℕ) + 1 = ((symCanonicalWord π).map Prod.snd).sum then
        (TauCeti.permCoxeterSystem n).length π - 1
      else (TauCeti.permCoxeterSystem n).length π + 1 := by
  have hdes : (r : ℕ) + 1 ∈ symDes π ↔ (r : ℕ) + 1 = ((symCanonicalWord π).map Prod.snd).sum := by
    rw [symDes_eq_singleton_symMaj_of_isSymOGSElementary hπ, symMaj_of_isSymOGSElementary hπ,
      Finset.mem_singleton]
  rw [mem_symDes_iff_isLeftDescent] at hdes
  rw [symSimple_def]
  split_ifs with heq
  · have hld := hdes.mpr heq
    rw [CoxeterSystem.isLeftDescent_iff] at hld
    omega
  · have hnld : ¬ (TauCeti.permCoxeterSystem n).IsLeftDescent π r := mt hdes.mp heq
    exact (TauCeti.permCoxeterSystem n).not_isLeftDescent_iff.mp hnld

private lemma wordProd_symNormBlock_eq_symGenT {n u r : ℕ} (hu₁ : 1 ≤ u) (hun : u ≤ n - 1)
    (hr : r ≤ u) :
    (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n u r) =
      symGenT n u ^ (u - r) * symGenT n (u + 1) ^ r := by
  induction r with
  | zero => simp [symGenT_pow_self]
  | succ r ih =>
    have hsucc : symNormBlock n u (r + 1) = symNormBlock n u r ++ [⟨u - 1 - r, by omega⟩] := by
      rw [symNormBlock_of_le hun hr, symNormBlock_of_le hun (by omega),
        List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]; rfl
    rw [hsucc, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ih (by omega),
      ← symSimple_def, eq_iff_forall_symOneLine]
    intro x; ext
    simp only [symOneLine_mul]
    rw [val_symOneLine_symSimple, symOneLine_symGenT_pow (by omega) (by omega) (by omega),
      symOneLine_symGenT_pow hu₁ (by omega) (by omega),
      symOneLine_symGenT_pow (by omega) (by omega) (by omega),
      symOneLine_symGenT_pow hu₁ (by omega) (by omega)]
    dsimp only; split_ifs <;> omega

private lemma prod_range_wordProd_symNormBlock {n a m r : ℕ} (ha₁ : 1 ≤ a) (ham : a + m ≤ n)
    (hr : r ≤ a) :
    (((List.range m).map fun d ↦
        (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n (a + d) r)).prod) =
      symGenT n a ^ (a - r) * symGenT n (a + m) ^ r := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil, add_zero]
    rw [← pow_add, Nat.sub_add_cancel hr, symGenT_pow_self]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih (by omega),
      wordProd_symNormBlock_eq_symGenT (by omega) (by omega) (by omega)]
    calc symGenT n a ^ (a - r) * symGenT n (a + m) ^ r *
          (symGenT n (a + m) ^ (a + m - r) * symGenT n (a + m + 1) ^ r)
        = symGenT n a ^ (a - r) * (symGenT n (a + m) ^ r * symGenT n (a + m) ^ (a + m - r)) *
            symGenT n (a + (m + 1)) ^ r := by simp only [mul_assoc, Nat.add_assoc]
      _ = symGenT n a ^ (a - r) * symGenT n (a + (m + 1)) ^ r := by
          rw [← pow_add, show r + (a + m - r) = a + m by omega, symGenT_pow_self, mul_one]

private def symElemSuffixSum (w : List (ℕ × ℕ)) (u₁ : ℕ) : ℕ :=
  ((w.filter fun p ↦ decide (u₁ < p.1)).map Prod.snd).sum

private lemma symElemSuffixSum_le_sum (w : List (ℕ × ℕ)) (u₁ : ℕ) :
    symElemSuffixSum w u₁ ≤ (w.map Prod.snd).sum := by
  induction w with
  | nil => simp [symElemSuffixSum]
  | cons p rest ih =>
    simp only [symElemSuffixSum, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

private lemma prod_range_symNormBlock_suffixSum {n a : ℕ} {w : List (ℕ × ℕ)} (ha₁ : 1 ≤ a)
    (han : a ≤ n) (hcan : IsSymOGSCanonical n w) (hM : (w.map Prod.snd).sum ≤ a)
    (hge : ∀ p ∈ w, a ≤ p.1) :
    (((List.range (n - a)).map fun d ↦
        (TauCeti.permCoxeterSystem n).wordProd
          (symNormBlock n (a + d) (symElemSuffixSum w (a + d)))).prod) =
      symGenT n a ^ (a - (w.map Prod.snd).sum) * symOGSWordProd n w := by
  induction w generalizing a with
  | nil =>
    have h1 : ∀ d ∈ List.range (n - a),
        (TauCeti.permCoxeterSystem n).wordProd
          (symNormBlock n (a + d) (symElemSuffixSum [] (a + d))) = 1 := fun _ _ ↦ by
      simp [symElemSuffixSum]
    rw [List.map_congr_left h1, List.map_const', List.prod_replicate, one_pow]
    simp [symGenT_pow_self]
  | cons p rest ih =>
    obtain ⟨hpw, hbounds⟩ := hcan
    rw [List.pairwise_cons] at hpw
    obtain ⟨hp₂, hpn, hpos, hplt⟩ := hbounds p List.mem_cons_self
    have hap : a ≤ p.1 := hge p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hM ⊢
    set M' := (rest.map Prod.snd).sum
    have hsplit : List.range (n - a) = List.range ((p.1 - a) + (n - p.1)) := by
      congr 1; omega
    rw [hsplit, List.range_add, List.map_append, List.prod_append, List.map_map]
    have hleft : (((List.range (p.1 - a)).map fun d ↦
          (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (a + d) (symElemSuffixSum (p :: rest) (a + d)))).prod) =
        symGenT n a ^ (a - (p.2 + M')) * symGenT n p.1 ^ (p.2 + M') := by
      have hconst : ∀ d ∈ List.range (p.1 - a),
          symElemSuffixSum (p :: rest) (a + d) = p.2 + M' := by
        intro d hd
        rw [List.mem_range] at hd
        have hdlt : a + d < p.1 := by omega
        have hall : rest.filter (fun q ↦ decide (a + d < q.1)) = rest :=
          List.filter_eq_self.mpr fun q hq ↦ decide_eq_true (lt_trans hdlt (hpw.1 q hq))
        simp [symElemSuffixSum, hdlt, hall, M']
      rw [List.map_congr_left fun d hd ↦ by rw [hconst d hd]]
      have hpr := prod_range_wordProd_symNormBlock (n := n) ha₁ (m := p.1 - a) (by omega) hM
      rwa [show a + (p.1 - a) = p.1 by omega] at hpr
    have hright : (((List.range (n - p.1)).map
          ((fun d ↦ (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (a + d) (symElemSuffixSum (p :: rest) (a + d)))) ∘
            (p.1 - a + ·))).prod) =
        symGenT n p.1 ^ (p.1 - M') * symOGSWordProd n rest := by
      have hcongr : ∀ d ∈ List.range (n - p.1),
          a + (p.1 - a + d) = p.1 + d ∧
            symElemSuffixSum (p :: rest) (p.1 + d) = symElemSuffixSum rest (p.1 + d) := by
        intro d _; refine ⟨by omega, ?_⟩
        have hnlt : ¬ (p.1 + d < p.1) := by omega
        simp [symElemSuffixSum, hnlt]
      rw [show ((List.range (n - p.1)).map _) = ((List.range (n - p.1)).map fun d ↦
          (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (p.1 + d) (symElemSuffixSum rest (p.1 + d)))) from
        List.map_congr_left fun d hd ↦ by
          obtain ⟨h1, h2⟩ := hcongr d hd; dsimp only [Function.comp_apply]; rw [h1, h2]]
      exact ih (by omega) hpn ⟨hpw.2, fun q hq ↦ hbounds q (List.mem_cons_of_mem p hq)⟩
        (by omega) (fun q hq ↦ Nat.le_of_lt (hpw.1 q hq))
    rw [hleft, hright, symOGSWordProd_cons]
    calc symGenT n a ^ (a - (p.2 + M')) * symGenT n p.1 ^ (p.2 + M') *
          (symGenT n p.1 ^ (p.1 - M') * symOGSWordProd n rest)
        = symGenT n a ^ (a - (p.2 + M')) *
            (symGenT n p.1 ^ (p.2 + M') * symGenT n p.1 ^ (p.1 - M')) *
            symOGSWordProd n rest := by simp only [mul_assoc]
      _ = symGenT n a ^ (a - (p.2 + M')) * (symGenT n p.1 ^ p.2 * symOGSWordProd n rest) := by
          rw [← pow_add, show p.2 + M' + (p.1 - M') = p.1 + p.2 by omega, pow_add,
            symGenT_pow_self, one_mul, mul_assoc]

private lemma sum_univ_symElemSuffixSum {n M : ℕ} (hM₁ : 1 ≤ M) {w : List (ℕ × ℕ)}
    (hw : ∀ p ∈ w, M ≤ p.1 ∧ p.1 ≤ n) :
    (∑ u : Fin (n - 1), if M ≤ (u : ℕ) + 1 then symElemSuffixSum w ((u : ℕ) + 1) else 0) =
      (w.map fun p ↦ (p.1 - M) * p.2).sum := by
  induction w with
  | nil => simp [symElemSuffixSum]
  | cons p rest ih =>
    obtain ⟨hpM, hpn⟩ := hw p List.mem_cons_self
    have hsplit : ∀ u : Fin (n - 1),
        (if M ≤ (u : ℕ) + 1 then symElemSuffixSum (p :: rest) ((u : ℕ) + 1) else 0) =
          (if M ≤ (u : ℕ) + 1 ∧ (u : ℕ) + 1 < p.1 then p.2 else 0) +
            (if M ≤ (u : ℕ) + 1 then symElemSuffixSum rest ((u : ℕ) + 1) else 0) := by
      intro u
      by_cases h1 : M ≤ (u : ℕ) + 1 <;> by_cases h2 : (u : ℕ) + 1 < p.1 <;>
        simp [symElemSuffixSum, h1, h2]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih (fun q hq ↦ hw q (List.mem_cons_of_mem p hq)),
      List.map_cons, List.sum_cons]
    simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 2
    have hcard : (Finset.univ.filter fun u : Fin (n - 1) ↦
          M ≤ (u : ℕ) + 1 ∧ (u : ℕ) + 1 < p.1).card =
        (Finset.univ : Finset (Fin (p.1 - M))).card := by
      refine Finset.card_bij (fun u hu ↦ ⟨(u : ℕ) + 1 - M, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun j _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have hv := congrArg Fin.val heq; dsimp only at hv; ext; omega
      · refine ⟨⟨M - 1 + (j : ℕ), by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp only; omega
    rw [hcard, Finset.card_fin]

/-- Truncation-free Coxeter length identity for an elementary word `w` with exponent sum `M`:
`ℓ(symOGSWordProd n w) + M ^ 2 = ∑_{(k, i) ∈ w} k * i`. -/
theorem length_add_sq_sum_of_isSymOGSElementaryWord {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) :
    (TauCeti.permCoxeterSystem n).length (symOGSWordProd n w) + (w.map Prod.snd).sum ^ 2 =
      (w.map fun p ↦ p.1 * p.2).sum := by
  set M := (w.map Prod.snd).sum
  obtain ⟨hM0, hMn, -⟩ := sum_pos_and_lt_of_isSymOGSElementaryWord hw
  obtain ⟨hne, hcan, hsum⟩ := hw
  let y : Fin (n - 1) → ℕ := fun u ↦
    if M ≤ (u : ℕ) + 1 then symElemSuffixSum w ((u : ℕ) + 1) else 0
  have hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1 := fun u ↦ by
    dsimp only [y]; split_ifs with hMu
    · exact le_trans (symElemSuffixSum_le_sum w ((u : ℕ) + 1)) hMu
    · exact Nat.zero_le _
  have hw_ge : ∀ p ∈ w, M ≤ p.1 := fun p hp ↦
    le_trans hsum (head_fst_le_of_pairwise hcan.1 hne hp)
  have hword : (TauCeti.permCoxeterSystem n).wordProd (symNormWord n y) = symOGSWordProd n w := by
    rw [symNormWord_def]
    have hflat : ∀ l : List (Fin (n - 1)),
        (TauCeti.permCoxeterSystem n).wordProd
          (l.flatMap fun u : Fin (n - 1) ↦ symNormBlock n ((u : ℕ) + 1) (y u)) =
        (l.map fun u : Fin (n - 1) ↦
          (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n ((u : ℕ) + 1) (y u))).prod := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih =>
        rw [List.flatMap_cons, CoxeterSystem.wordProd_append, List.map_cons, List.prod_cons, ih]
    rw [hflat]
    have hfin : (List.finRange (n - 1)).map
          (fun u : Fin (n - 1) ↦
            (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n ((u : ℕ) + 1) (y u))) =
        ((List.range (n - 1)).map fun k ↦
          (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (k + 1) (if M ≤ k + 1 then symElemSuffixSum w (k + 1) else 0))) := by
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂; simp [y]
    have hrng : List.range (n - 1) = List.range ((M - 1) + (n - M)) := by congr 1; omega
    rw [hfin, hrng, List.range_add, List.map_append, List.prod_append, List.map_map]
    have hpre : (((List.range (M - 1)).map fun k ↦
          (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (k + 1)
              (if M ≤ k + 1 then symElemSuffixSum w (k + 1) else 0))).prod) = 1 := by
      have h1 : ∀ k ∈ List.range (M - 1),
          (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (k + 1) (if M ≤ k + 1 then symElemSuffixSum w (k + 1) else 0)) = 1 := by
        intro k hk; rw [List.mem_range] at hk
        have hnle : ¬ (M ≤ k + 1) := by omega
        simp [hnle]
      rw [List.map_congr_left h1, List.map_const', List.prod_replicate, one_pow]
    have hsuf : (((List.range (n - M)).map
          ((fun k ↦ (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (k + 1) (if M ≤ k + 1 then symElemSuffixSum w (k + 1) else 0))) ∘
            (M - 1 + ·))).prod) =
        (((List.range (n - M)).map fun d ↦
          (TauCeti.permCoxeterSystem n).wordProd
            (symNormBlock n (M + d) (symElemSuffixSum w (M + d)))).prod) := by
      refine congrArg List.prod (List.map_congr_left fun d _ ↦ ?_)
      dsimp only [Function.comp_apply]
      have hMd : M - 1 + d + 1 = M + d := by omega
      have hle : M ≤ M + d := by omega
      simp only [hMd, hle, ↓reduceIte]
    rw [hpre, one_mul, hsuf,
      prod_range_symNormBlock_suffixSum hM0 (Nat.le_of_lt hMn) hcan le_rfl hw_ge,
      Nat.sub_self, pow_zero, one_mul]
  rw [← hword, length_wordProd_symNormWord hy,
    sum_univ_symElemSuffixSum hM0 (fun p hp ↦ ⟨hw_ge p hp, (hcan.2 p hp).2.1⟩)]
  have hadd : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, M ≤ p.1) →
      (l.map fun p ↦ (p.1 - M) * p.2).sum + M * (l.map Prod.snd).sum =
        (l.map fun p ↦ p.1 * p.2).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      have hpM := hl p List.mem_cons_self
      have hmul : (p.1 - M) * p.2 + M * p.2 = p.1 * p.2 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpM]
      have hrest := ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
      omega
  rw [sq]; exact hadd w hw_ge

/-- Truncation-free Coxeter length identity for a standard OGS elementary permutation `π`. -/
theorem length_add_sq_symMaj_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSymOGSElementary π) :
    (TauCeti.permCoxeterSystem n).length π + symMaj π ^ 2 =
      ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum := by
  have h := length_add_sq_sum_of_isSymOGSElementaryWord hπ
  rwa [symOGSWordProd_symCanonicalWord, ← symMaj_of_isSymOGSElementary hπ] at h

/-- For a standard OGS elementary permutation `π`, `symMaj π ^ 2 ≤ ∑_{(k, i) ∈ w} k * i`. -/
theorem sq_symMaj_le_weighted_sum_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSymOGSElementary π) :
    symMaj π ^ 2 ≤ ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum := by
  have h := length_add_sq_symMaj_of_isSymOGSElementary hπ; omega

/-- Coxeter length formula `ℓ(π) = ∑ k_j i_j - (∑ i_j)^2 = ∑ k_j i_j - maj(π)^2` for a standard
OGS elementary permutation `π`. -/
theorem length_eq_weighted_sum_sub_sq_of_isSymOGSElementary {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSymOGSElementary π) :
    (TauCeti.permCoxeterSystem n).length π =
        ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum -
          ((symCanonicalWord π).map Prod.snd).sum ^ 2 ∧
      (TauCeti.permCoxeterSystem n).length π =
        ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum - symMaj π ^ 2 := by
  have h := length_add_sq_symMaj_of_isSymOGSElementary hπ
  have h₂ : (TauCeti.permCoxeterSystem n).length π =
      ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum - symMaj π ^ 2 := by omega
  refine ⟨?_, h₂⟩
  rwa [symMaj_of_isSymOGSElementary hπ] at h₂

private lemma sublist_map_snd_sum_le {w₁ w₂ : List (ℕ × ℕ)} (hsub : w₁.Sublist w₂) :
    (w₁.map Prod.snd).sum ≤ (w₂.map Prod.snd).sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Every nonempty sublist `w'` of a standard OGS elementary word `w` is itself a standard OGS
elementary word (and evaluates to a standard OGS elementary permutation). -/
theorem IsSymOGSElementaryWord.sublist {n : ℕ} {w' w : List (ℕ × ℕ)}
    (hw : IsSymOGSElementaryWord n w) (hsub : w'.Sublist w) (hne' : w' ≠ []) :
    IsSymOGSElementaryWord n w' ∧ IsSymOGSElementary (symOGSWordProd n w') := by
  obtain ⟨hne, hcan, hsum⟩ := hw
  have hcan' : IsSymOGSCanonical n w' :=
    ⟨hcan.1.sublist hsub, fun p hp ↦ hcan.2 p (hsub.subset hp)⟩
  have hhead_le : (w.head hne).1 ≤ (w'.head hne').1 :=
    head_fst_le_of_pairwise hcan.1 hne (hsub.subset (List.head_mem hne'))
  have hsum' : (w'.map Prod.snd).sum ≤ (w'.head hne').1 :=
    le_trans (sublist_map_snd_sum_le hsub) (le_trans hsum hhead_le)
  have helem' : IsSymOGSElementaryWord n w' := ⟨hne', hcan', hsum'⟩
  exact ⟨helem', (isSymOGSElementary_symOGSWordProd hcan').mpr helem'⟩

/-- Splitting a standard OGS elementary word `w = w₁ ++ w₂` into nonempty subwords `w₁, w₂` yields
standard OGS elementary elements `π₁, π₂` satisfying `ℓ(π₁ · π₂) < ℓ(π₁) + ℓ(π₂)`. -/
theorem length_lt_add_of_split_symCanonicalWord {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSymOGSElementary π) {w₁ w₂ : List (ℕ × ℕ)}
    (hsplit : symCanonicalWord π = w₁ ++ w₂) (hw₁ : w₁ ≠ []) (hw₂ : w₂ ≠ []) :
    IsSymOGSElementary (symOGSWordProd n w₁) ∧ IsSymOGSElementary (symOGSWordProd n w₂) ∧
      (TauCeti.permCoxeterSystem n).length (symOGSWordProd n w₁ * symOGSWordProd n w₂) <
        (TauCeti.permCoxeterSystem n).length (symOGSWordProd n w₁) +
          (TauCeti.permCoxeterSystem n).length (symOGSWordProd n w₂) := by
  have he₁ := hπ.sublist (hsplit ▸ List.sublist_append_left w₁ w₂) hw₁
  have he₂ := hπ.sublist (hsplit ▸ List.sublist_append_right w₁ w₂) hw₂
  have hprod : symOGSWordProd n w₁ * symOGSWordProd n w₂ = π := by
    rw [← symOGSWordProd_append, ← hsplit, symOGSWordProd_symCanonicalWord]
  have hl := length_add_sq_sum_of_isSymOGSElementaryWord hπ
  have hl₁ := length_add_sq_sum_of_isSymOGSElementaryWord he₁.1
  have hl₂ := length_add_sq_sum_of_isSymOGSElementaryWord he₂.1
  have hm₁ : 0 < (w₁.map Prod.snd).sum := (sum_pos_and_lt_of_isSymOGSElementaryWord he₁.1).1
  have hm₂ : 0 < (w₂.map Prod.snd).sum := (sum_pos_and_lt_of_isSymOGSElementaryWord he₂.1).1
  rw [symOGSWordProd_symCanonicalWord, hsplit, List.map_append, List.sum_append,
    List.map_append, List.sum_append] at hl
  rw [hprod]
  refine ⟨he₁.2, he₂.2, ?_⟩
  have hsq : ((w₁.map Prod.snd).sum + (w₂.map Prod.snd).sum) ^ 2 =
      (w₁.map Prod.snd).sum ^ 2 + (w₂.map Prod.snd).sum ^ 2 +
        2 * (w₁.map Prod.snd).sum * (w₂.map Prod.snd).sum := by ring
  have hpos : 0 < 2 * (w₁.map Prod.snd).sum * (w₂.map Prod.snd).sum := by positivity
  omega

end Papers.arxiv_2205_00596
