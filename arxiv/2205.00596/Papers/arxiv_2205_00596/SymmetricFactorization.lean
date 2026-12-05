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

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2205_00596.SymmetricElementary

/-!
# Standard OGS Elementary Factorization in the Symmetric Group

This module formalizes the unique minimal standard OGS elementary factorization for permutations
`Equiv.Perm (Fin n)` together with its boundary sharing laws, descent decomposition, and four-form
Coxeter length identities from Section 1 of Sawsan Khaskeia and Robert Shwartz,
*"Generalization of the basis theorem for the B-type Coxeter groups"*, `arXiv:2205.00596v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.IsValidSymElemChain`,
  `Papers.arxiv_2205_00596.IsCanonicalSymElemChain`,
  `Papers.arxiv_2205_00596.symElemFactorCount`,
  `Papers.arxiv_2205_00596.IsSymOGSElementaryFactorization`,
  `Papers.arxiv_2205_00596.splitSymOGSWord`,
  `Papers.arxiv_2205_00596.symCanonicalElemFactors`: standard OGS elementary factorization.
* `Papers.arxiv_2205_00596.existsUnique_symOGSElementaryFactorization`,
  `Papers.arxiv_2205_00596.symElemFactorCount_eq_card_symDes`,
  `Papers.arxiv_2205_00596.existsUnique_symCanonicalWord_index_of_factorization`,
  `Papers.arxiv_2205_00596.snd_eq_of_interior_factorization`,
  `Papers.arxiv_2205_00596.shared_gen_of_factorization`,
  `Papers.arxiv_2205_00596.symDes_eq_biUnion_of_factorization`,
  `Papers.arxiv_2205_00596.symDes_eq_toFinset_symMaj_of_factorization`,
  `Papers.arxiv_2205_00596.length_symSimple_mul_of_factorization`,
  `Papers.arxiv_2205_00596.length_eq_factorization_formulas`: uniqueness, structural boundary
  laws, descent decomposition, and Coxeter length formulas for elementary factorizations.

## Source correspondence

*  (`main.tex:178-192`): `IsValidSymElemChain`,
  `symElemFactorCount`, `IsSymOGSElementaryFactorization`, `symCanonicalElemFactors`.
*  (`main.tex:194-214`):
  `existsUnique_symOGSElementaryFactorization`,
  `existsUnique_symCanonicalWord_index_of_factorization`,
  `snd_eq_of_interior_factorization`, `shared_gen_of_factorization`,
  `length_symSimple_mul_of_factorization`, `symDes_eq_biUnion_of_factorization`,
  `symDes_eq_toFinset_symMaj_of_factorization`, `length_eq_factorization_formulas`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2205_00596

/-! ### Standard OGS elementary factorization -/

/-- A list of standard OGS elementary words `factors = [f_1, ..., f_r]` in `S_n` satisfying the
ordered boundary condition `h_{m^{(v-1)}}^{(v-1)} ≤ ∑_{j=1}^{m^{(v)}} i_j^{(v)}` for `2 ≤ v ≤ r`. -/
@[expose] def IsValidSymElemChain (n : ℕ) (factors : List (List (ℕ × ℕ))) : Prop :=
  (∀ f ∈ factors, IsSymOGSElementaryWord n f) ∧
    factors.IsChain fun f₁ f₂ ↦ ∀ h₁ : f₁ ≠ [], (f₁.getLast h₁).1 ≤ (f₂.map Prod.snd).sum

theorem isValidSymElemChain_iff (n : ℕ) (factors : List (List (ℕ × ℕ))) :
    IsValidSymElemChain n factors ↔
      (∀ f ∈ factors, IsSymOGSElementaryWord n f) ∧
        factors.IsChain fun f₁ f₂ ↦ ∀ h₁ : f₁ ≠ [], (f₁.getLast h₁).1 ≤ (f₂.map Prod.snd).sum :=
  Iff.rfl

@[simp] theorem isValidSymElemChain_nil (n : ℕ) : IsValidSymElemChain n [] := by
  simp [IsValidSymElemChain]

/-- No-wrap boundary condition on an elementary chain: whenever consecutive factors share a
boundary cycle index `k`, the sum of the two boundary exponents stays strictly below `k`. -/
@[expose] def IsCanonicalSymElemChain (factors : List (List (ℕ × ℕ))) : Prop :=
  factors.IsChain fun f₁ f₂ ↦ ∀ (h₁ : f₁ ≠ []) (h₂ : f₂ ≠ []),
    (f₁.getLast h₁).1 = (f₂.head h₂).1 →
      (f₁.getLast h₁).2 + (f₂.head h₂).2 < (f₁.getLast h₁).1

theorem isCanonicalSymElemChain_iff (factors : List (List (ℕ × ℕ))) :
    IsCanonicalSymElemChain factors ↔
      factors.IsChain fun f₁ f₂ ↦ ∀ (h₁ : f₁ ≠ []) (h₂ : f₂ ≠ []),
        (f₁.getLast h₁).1 = (f₂.head h₂).1 →
          (f₁.getLast h₁).2 + (f₂.head h₂).2 < (f₁.getLast h₁).1 :=
  Iff.rfl

@[simp] theorem isCanonicalSymElemChain_nil : IsCanonicalSymElemChain [] := by
  simp [IsCanonicalSymElemChain]

/-- The minimal number `z(π)` of standard OGS elementary factors in a valid ordered elementary
chain evaluating to `π : Equiv.Perm (Fin n)`. -/
noncomputable def symElemFactorCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {r : ℕ | ∃ factors : List (List (ℕ × ℕ)),
    IsValidSymElemChain n factors ∧ (factors.map (symOGSWordProd n)).prod = π ∧
      factors.length = r}

theorem symElemFactorCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    symElemFactorCount π =
      sInf {r : ℕ | ∃ factors : List (List (ℕ × ℕ)),
        IsValidSymElemChain n factors ∧ (factors.map (symOGSWordProd n)).prod = π ∧
          factors.length = r} := (rfl)

/-- Predicate asserting that `factors` is a standard OGS elementary factorization of `π` of minimal
length `z(π) = symElemFactorCount π`. -/
@[expose] def IsSymOGSElementaryFactorization {n : ℕ} (π : Equiv.Perm (Fin n))
    (factors : List (List (ℕ × ℕ))) : Prop :=
  IsValidSymElemChain n factors ∧ (factors.map (symOGSWordProd n)).prod = π ∧
    factors.length = symElemFactorCount π

theorem isSymOGSElementaryFactorization_def {n : ℕ} (π : Equiv.Perm (Fin n))
    (factors : List (List (ℕ × ℕ))) :
    IsSymOGSElementaryFactorization π factors ↔
      IsValidSymElemChain n factors ∧ (factors.map (symOGSWordProd n)).prod = π ∧
        factors.length = symElemFactorCount π :=
  Iff.rfl

/-- Greedy right-to-left splitting of a sparse canonical OGS word into standard OGS elementary
factor words. -/
def splitSymOGSWord : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (k, i) :: rest =>
    match splitSymOGSWord rest with
    | [] => [[(k, i)]]
    | f₁ :: fs =>
      let S := (f₁.map Prod.snd).sum
      if i + S ≤ k then ((k, i) :: f₁) :: fs
      else if k ≤ S then [(k, i)] :: f₁ :: fs
      else [(k, i + S - k)] :: ((k, k - S) :: f₁) :: fs

/-- The explicit canonical standard OGS elementary factorization of `π : Equiv.Perm (Fin n)`. -/
noncomputable def symCanonicalElemFactors {n : ℕ} (π : Equiv.Perm (Fin n)) :
    List (List (ℕ × ℕ)) :=
  splitSymOGSWord (symCanonicalWord π)

theorem symCanonicalElemFactors_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    symCanonicalElemFactors π = splitSymOGSWord (symCanonicalWord π) := (rfl)

private lemma pairwise_lt_of_isChain_lt : ∀ l : List ℕ, l.IsChain (· < ·) → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons] at h
    have hp := pairwise_lt_of_isChain_lt (b :: rest) h.2
    rw [List.pairwise_cons] at hp ⊢
    exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun hxb ↦ hxb ▸ h.1)
      (fun hxr ↦ lt_trans h.1 (hp.1 x hxr)), List.pairwise_cons.mpr hp⟩

/-- Along any valid ordered elementary chain, the factor exponent sums `maj(π^{(v)})` are strictly
increasing. -/
theorem pairwise_lt_sum_of_isValidSymElemChain {n : ℕ} {factors : List (List (ℕ × ℕ))}
    (hvalid : IsValidSymElemChain n factors) :
    (factors.map fun f ↦ (f.map Prod.snd).sum).Pairwise (· < ·) := by
  refine pairwise_lt_of_isChain_lt _ ?_
  rw [List.isChain_map]
  obtain ⟨helem, hch⟩ := hvalid
  have hmem_ch : ∀ fs : List (List (ℕ × ℕ)),
      (∀ f ∈ fs, IsSymOGSElementaryWord n f) →
      fs.IsChain (fun f₁ f₂ ↦ ∀ h₁ : f₁ ≠ [], (f₁.getLast h₁).1 ≤ (f₂.map Prod.snd).sum) →
      fs.IsChain (fun f₁ f₂ ↦ (f₁.map Prod.snd).sum < (f₂.map Prod.snd).sum) := by
    intro fs hall hc
    induction fs with
    | nil => simp
    | cons f₁ rest ih =>
      cases rest with
      | nil => exact List.isChain_singleton _
      | cons f₂ rs =>
        rw [List.isChain_cons_cons] at hc ⊢
        have hf₁ := hall f₁ List.mem_cons_self
        have hlt := (sum_pos_and_lt_of_isSymOGSElementaryWord hf₁).2.2 hf₁.choose
        exact ⟨lt_of_lt_of_le hlt (hc.1 hf₁.choose),
          ih (fun f hf ↦ hall f (List.mem_cons_of_mem f₁ hf)) hc.2⟩
  exact hmem_ch factors helem hch

private lemma getLast_fst_le_sum_of_isValid_append {n : ℕ} {pre : List (List (ℕ × ℕ))}
    {last_f : List (ℕ × ℕ)} (hval : IsValidSymElemChain n (pre ++ [last_f]))
    {g : List (ℕ × ℕ)} (hg : g ∈ pre) (hg_ne : g ≠ []) :
    (g.getLast hg_ne).1 ≤ (last_f.map Prod.snd).sum := by
  induction pre generalizing g with
  | nil => simp at hg
  | cons g₀ rest ih =>
    have htail_val : IsValidSymElemChain n (rest ++ [last_f]) :=
      ⟨fun h hh ↦ hval.1 h (List.mem_cons_of_mem _ hh), hval.2.tail⟩
    rcases List.mem_cons.mp hg with rfl | hg_rest
    · cases rest with
      | nil => exact (List.isChain_cons_cons.mp hval.2).1 hg_ne
      | cons g₁ rest' =>
        have hg₀_g₁ : (g.getLast hg_ne).1 ≤ (g₁.map Prod.snd).sum :=
          (List.isChain_cons_cons.mp hval.2).1 hg_ne
        have hg₁_el : IsSymOGSElementaryWord n g₁ :=
          hval.1 g₁ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
        have hg₁_lt := (sum_pos_and_lt_of_isSymOGSElementaryWord hg₁_el).2.2 hg₁_el.choose
        have hg₁_last := ih htail_val List.mem_cons_self hg₁_el.choose
        omega
    · exact ih htail_val hg_rest hg_ne

private lemma symOneLine_prod_factors_of_ge {n K : ℕ} {factors : List (List (ℕ × ℕ))}
    (helem : ∀ f ∈ factors, IsSymOGSElementaryWord n f)
    (hbound : ∀ f ∈ factors, ∀ p ∈ f, p.1 ≤ K) {z : Fin n} (hz : K ≤ (z : ℕ)) :
    symOneLine ((factors.map (symOGSWordProd n)).prod) z = z := by
  induction factors generalizing z with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, symOneLine_mul]
    have hcan := (helem f List.mem_cons_self).choose_spec.1
    have hfz : symOneLine (symOGSWordProd n f) z = z := by
      refine symOneLine_symOGSWordProd_of_ge (K := K) (fun p hp ↦ ?_) hz
      have hpb := hcan.2 p hp; have hpK := hbound f List.mem_cons_self p hp; omega
    rw [hfz]
    exact ih (fun g hg ↦ helem g (List.mem_cons_of_mem f hg))
      (fun g hg ↦ hbound g (List.mem_cons_of_mem f hg)) hz

private lemma length_mul_of_fix_ge_of_monotone {n D : ℕ} {P σ : Equiv.Perm (Fin n)}
    (hfix : ∀ z : Fin n, D ≤ (z : ℕ) → symOneLine P z = z)
    (hσ₁ : ∀ x y : Fin n, (x : ℕ) < (y : ℕ) → (y : ℕ) < D → symOneLine σ x < symOneLine σ y)
    (hσ₂ : ∀ x y : Fin n, D ≤ (x : ℕ) → (x : ℕ) < (y : ℕ) → symOneLine σ x < symOneLine σ y) :
    (TauCeti.permCoxeterSystem n).length (P * σ) =
      (TauCeti.permCoxeterSystem n).length P + (TauCeti.permCoxeterSystem n).length σ := by
  rw [permCoxeterSystem_length_eq_card_symOneLine_inversion,
    permCoxeterSystem_length_eq_card_symOneLine_inversion,
    permCoxeterSystem_length_eq_card_symOneLine_inversion]
  let inv := fun τ : Equiv.Perm (Fin n) ↦
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ symOneLine τ p.2 < symOneLine τ p.1
  change (inv (P * σ)).card = (inv P).card + (inv σ).card
  have hsplit : inv (P * σ) =
      (inv (P * σ)).filter (fun p ↦ (p.2 : ℕ) < D) ∪
        (inv (P * σ)).filter (fun p ↦ D ≤ (p.2 : ℕ)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (lt_or_ge (p.2 : ℕ) D).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint ((inv (P * σ)).filter fun p ↦ (p.2 : ℕ) < D)
      ((inv (P * σ)).filter fun p ↦ D ≤ (p.2 : ℕ)) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ absurd h₁ (not_lt_of_ge h₂)
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, symOneLine_mul, inv]
    refine ⟨fun ⟨⟨hp12, hlt⟩, hp2D⟩ ↦ ⟨hp12, ?_⟩, fun ⟨hp12, hlt⟩ ↦ ?_⟩
    · have hvD := symOneLine_lt_of_fix_ge hfix hp2D
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
      · rw [heq] at hlt; exact lt_irrefl _ hlt
      · exact lt_irrefl _ (lt_trans hlt (hσ₁ _ _ hgt hvD))
    · have hp2D : (p.2 : ℕ) < D := by
        by_contra hge
        have hy := hfix p.2 (Nat.le_of_not_lt hge)
        rcases lt_or_ge (p.1 : ℕ) D with hxD | hxD
        · have hx := symOneLine_lt_of_fix_ge hfix hxD
          rw [hy] at hlt; exact absurd (Fin.lt_def.mp hlt) (by omega)
        · rw [hy, hfix p.1 hxD] at hlt; exact lt_asymm hp12 hlt
      have huD := symOneLine_lt_of_fix_ge hfix (lt_trans (Fin.lt_def.mp hp12) hp2D)
      exact ⟨⟨hp12, hσ₁ _ _ hlt huD⟩, hp2D⟩
  · have hinv_cancel₁ : ∀ x : Fin n, symOneLine P (symOneLine P⁻¹ x) = x := fun x ↦ by
      rw [← symOneLine_mul, inv_mul_cancel, symOneLine_one]
    have hinv_cancel₂ : ∀ x : Fin n, symOneLine P⁻¹ (symOneLine P x) = x := fun x ↦ by
      rw [← symOneLine_mul, mul_inv_cancel, symOneLine_one]
    have hfix_inv : ∀ z : Fin n, D ≤ (z : ℕ) → symOneLine P⁻¹ z = z := fun z hz ↦ by
      calc symOneLine P⁻¹ z = symOneLine P⁻¹ (symOneLine P z) := by rw [hfix z hz]
        _ = z := hinv_cancel₂ z
    refine Finset.card_bij (fun p _ ↦ (symOneLine P p.1, p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, symOneLine_mul, inv] at hp ⊢
      obtain ⟨⟨hp12, hlt⟩, hp2D⟩ := hp; rw [hfix p.2 hp2D] at hlt
      have hp1D : (p.1 : ℕ) < D := by
        by_contra hge; rw [hfix p.1 (Nat.le_of_not_lt hge)] at hlt
        exact lt_irrefl _ (lt_trans hlt (hσ₂ _ _ (Nat.le_of_not_lt hge) hp12))
      exact ⟨Fin.lt_def.mpr (lt_of_lt_of_le (symOneLine_lt_of_fix_ge hfix hp1D) hp2D), hlt⟩
    · injection heq with h1 h2; exact Prod.ext (symOneLine_injective P h1) h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv] at hq
      obtain ⟨hq12, hlt⟩ := hq
      have hq1D : (q.1 : ℕ) < D := by
        by_contra hge; exact lt_irrefl _ (lt_trans hlt (hσ₂ _ _ (Nat.le_of_not_lt hge) hq12))
      have hq2D : D ≤ (q.2 : ℕ) := by
        by_contra hltD; exact lt_irrefl _ (lt_trans hlt (hσ₁ _ _ hq12 (Nat.lt_of_not_le hltD)))
      have huD := symOneLine_lt_of_fix_ge hfix_inv hq1D
      refine ⟨(symOneLine P⁻¹ q.1, q.2), ?_, Prod.ext (hinv_cancel₁ q.1) rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, symOneLine_mul, inv]
      rw [hinv_cancel₁, hfix q.2 hq2D]
      exact ⟨⟨Fin.lt_def.mpr (lt_of_lt_of_le huD hq2D), hlt⟩, hq2D⟩

private lemma symDes_mul_elementaryWord {n : ℕ} {P : Equiv.Perm (Fin n)} {f : List (ℕ × ℕ)}
    (hf : IsSymOGSElementaryWord n f)
    (hfix : ∀ z : Fin n, (f.map Prod.snd).sum ≤ (z : ℕ) → symOneLine P z = z)
    {a : ℕ} (ha : a < (f.map Prod.snd).sum)
    (hlast : ∀ x : Fin n, (x : ℕ) = (f.map Prod.snd).sum - 1 →
      (symOneLine P x : ℕ) = (f.map Prod.snd).sum - 1 - a) :
    (f.map Prod.snd).sum ∉ symDes P ∧
      symDes (P * symOGSWordProd n f) =
        if a + (if (f.map Prod.snd).sum = (f.head hf.choose).1 then (f.head hf.choose).2 else 0) <
            (f.map Prod.snd).sum then
          insert (f.map Prod.snd).sum (symDes P)
        else symDes P := by
  set D := (f.map Prod.snd).sum
  set b := if D = (f.head hf.choose).1 then (f.head hf.choose).2 else 0
  obtain ⟨hD0, hDn, -⟩ := sum_pos_and_lt_of_isSymOGSElementaryWord hf
  obtain ⟨hp1, hp2, -, hp4⟩ := elementaryWord_symOneLine_props hf hf.choose (by omega)
  have hnot_ge : ∀ i ∈ symDes P, i < D := by
    intro i hi; rw [mem_symDes_iff_symOneLine] at hi; obtain ⟨hi0, hin, hlt⟩ := hi
    by_contra hge
    have hDi : D ≤ i := Nat.le_of_not_lt hge
    rw [hfix ⟨i, hin⟩ hDi] at hlt
    rcases eq_or_lt_of_le hDi with heqD | hgt
    · subst heqD
      have hu := symOneLine_lt_of_fix_ge hfix (x := ⟨D - 1, by omega⟩) (by dsimp; omega)
      exact absurd (Fin.lt_def.mp hlt) (by dsimp; omega)
    · rw [hfix ⟨i - 1, by omega⟩ (by dsimp; omega)] at hlt
      exact absurd (Fin.lt_def.mp hlt) (by dsimp; omega)
  refine ⟨fun hD ↦ lt_irrefl _ (hnot_ge D hD), ?_⟩
  ext i
  have hb_lt : b < D := by
    dsimp only [b]
    have hp := hf.choose_spec.1.2 (f.head hf.choose) (List.head_mem hf.choose)
    split_ifs with heq <;> omega
  rcases lt_trichotomy i D with hiD | hiD_eq | hDi
  · have hni : i ≠ D := ne_of_lt hiD
    have hmem_rhs : (i ∈ if a + b < D then insert D (symDes P) else symDes P) ↔ i ∈ symDes P := by
      split_ifs <;> simp [hni]
    rw [hmem_rhs, mem_symDes_iff_symOneLine, mem_symDes_iff_symOneLine]
    refine ⟨fun ⟨hi0, hin, hlt⟩ ↦ ⟨hi0, hin, ?_⟩, fun ⟨hi0, hin, hlt⟩ ↦ ⟨hi0, hin, ?_⟩⟩
    · simp only [symOneLine_mul] at hlt
      have hv := symOneLine_lt_of_fix_ge hfix (x := ⟨i, hin⟩) hiD
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
      · rw [heq] at hlt; exact lt_irrefl _ hlt
      · exact lt_irrefl _ (lt_trans hlt (hp1 _ _ hgt hv))
    · simp only [symOneLine_mul]
      have hu := symOneLine_lt_of_fix_ge hfix (x := ⟨i - 1, by omega⟩) (by dsimp; omega)
      exact hp1 _ _ hlt hu
  · subst hiD_eq
    have hmem_rhs : (D ∈ if a + b < D then insert D (symDes P) else symDes P) ↔ a + b < D := by
      split_ifs with hab
      · simp [hab]
      · exact iff_of_false (fun h ↦ lt_irrefl _ (hnot_ge D h)) hab
    rw [hmem_rhs, mem_symDes_iff_symOneLine]
    refine ⟨fun ⟨_, hin, hlt⟩ ↦ ?_, fun hab ↦ ⟨hD0, hDn, ?_⟩⟩
    · simp only [symOneLine_mul, hfix ⟨D, hin⟩ le_rfl] at hlt
      have hu := symOneLine_lt_of_fix_ge hfix (x := ⟨D - 1, by omega⟩) (by dsimp; omega)
      have hle_b := (hp4 ⟨D, hin⟩ _ rfl hu).mp hlt
      have hval := hlast ⟨D - 1, by omega⟩ rfl
      change b ≤ _ at hle_b; omega
    · simp only [symOneLine_mul, hfix ⟨D, hDn⟩ le_rfl]
      have hu := symOneLine_lt_of_fix_ge hfix (x := ⟨D - 1, by omega⟩) (by dsimp; omega)
      refine (hp4 ⟨D, hDn⟩ _ rfl hu).mpr ?_
      have hval := hlast ⟨D - 1, by omega⟩ rfl
      change b ≤ _; omega
  · have hni : i ≠ D := ne_of_gt hDi
    have hnmem_P : i ∉ symDes P := fun h ↦ not_lt_of_gt hDi (hnot_ge i h)
    have hmem_rhs : ¬ (i ∈ if a + b < D then insert D (symDes P) else symDes P) := by
      split_ifs <;> simp [hni, hnmem_P]
    refine iff_of_false ?_ hmem_rhs
    rw [mem_symDes_iff_symOneLine]
    rintro ⟨hi0, hin, hlt⟩
    simp only [symOneLine_mul, hfix ⟨i, hin⟩ (by dsimp; omega),
      hfix ⟨i - 1, by omega⟩ (by dsimp; omega)] at hlt
    exact lt_irrefl _ (lt_trans hlt (hp2 ⟨i - 1, by omega⟩ ⟨i, hin⟩
      (by dsimp; omega) (by dsimp; omega)))

private lemma validChain_props {n : ℕ} {factors : List (List (ℕ × ℕ))}
    (hvalid : IsValidSymElemChain n factors) :
    symDes ((factors.map (symOGSWordProd n)).prod) ⊆
        (factors.map fun f ↦ (f.map Prod.snd).sum).toFinset ∧
      (symDes ((factors.map (symOGSWordProd n)).prod)).card ≤ factors.length ∧
      ((symDes ((factors.map (symOGSWordProd n)).prod)).card = factors.length ↔
        IsCanonicalSymElemChain factors) ∧
      (IsCanonicalSymElemChain factors →
        symDes ((factors.map (symOGSWordProd n)).prod) =
          (factors.map fun f ↦ (f.map Prod.snd).sum).toFinset) ∧
      (TauCeti.permCoxeterSystem n).length ((factors.map (symOGSWordProd n)).prod) =
        (factors.map fun f ↦ (TauCeti.permCoxeterSystem n).length (symOGSWordProd n f)).sum := by
  induction factors using List.reverseRecOn with
  | nil =>
    have hdes1 : symDes (1 : Equiv.Perm (Fin n)) = ∅ := by
      ext i; simp [mem_symDes_iff_symOneLine]
    simp [hdes1]
  | append_singleton fs f ih =>
    obtain ⟨helem_all, hch_all⟩ := hvalid
    have hf : IsSymOGSElementaryWord n f := helem_all f (by simp)
    have hfs_valid : IsValidSymElemChain n fs :=
      ⟨fun g hg ↦ helem_all g (List.mem_append_left _ hg), hch_all.left_of_append⟩
    obtain ⟨ih_sub, ih_le, ih_eq_iff, ih_des_eq, ih_len⟩ := ih hfs_valid
    set P₀ := (fs.map (symOGSWordProd n)).prod
    set σ := symOGSWordProd n f
    set D := (f.map Prod.snd).sum
    obtain ⟨hD0, hDn, -⟩ := sum_pos_and_lt_of_isSymOGSElementaryWord hf
    obtain ⟨hp1, hp2, -, -⟩ := elementaryWord_symOneLine_props hf hf.choose (by omega)
    have hfs_bound : ∀ g ∈ fs, ∀ p ∈ g, p.1 ≤ D := by
      intro g hg p hp
      have hg_el := helem_all g (List.mem_append_left _ hg)
      have hp_last := fst_le_getLast_of_pairwise hg_el.choose_spec.1.1 hg_el.choose hp
      rcases List.eq_nil_or_concat fs with rfl | ⟨fs₀, f_prev, hfs_eq⟩
      · simp at hg
      · rw [List.concat_eq_append] at hfs_eq; subst hfs_eq
        have hch_end : ∀ h₁ : f_prev ≠ [], (f_prev.getLast h₁).1 ≤ D := by
          rw [List.append_assoc, List.cons_append, List.nil_append] at hch_all
          exact (List.isChain_append_cons_cons.mp hch_all).2.1
        have hf_prev_el := helem_all f_prev (by simp)
        rcases List.mem_append.mp hg with hg₀ | hg₁
        · have hgc := getLast_fst_le_sum_of_isValid_append hfs_valid hg₀ hg_el.choose
          have hlast_prev := (sum_pos_and_lt_of_isSymOGSElementaryWord hf_prev_el).2.2
            hf_prev_el.choose
          have := hch_end hf_prev_el.choose
          omega
        · rcases List.mem_singleton.mp hg₁ with rfl
          exact le_trans hp_last (hch_end _)
    have hfix₀ : ∀ z : Fin n, D ≤ (z : ℕ) → symOneLine P₀ z = z := fun _ hz ↦
      symOneLine_prod_factors_of_ge hfs_valid.1 hfs_bound hz
    have hlen_step : (TauCeti.permCoxeterSystem n).length (P₀ * σ) =
        (TauCeti.permCoxeterSystem n).length P₀ + (TauCeti.permCoxeterSystem n).length σ :=
      length_mul_of_fix_ge_of_monotone hfix₀ hp1 hp2
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton, List.sum_append, List.sum_singleton]
    rcases List.eq_nil_or_concat fs with rfl | ⟨fs₀, f_prev, hfs_eq⟩
    · refine ⟨by simp [symDes_eq_singleton_of_isSymOGSElementaryWord hf],
        by simp [symDes_eq_singleton_of_isSymOGSElementaryWord hf],
        by simp [symDes_eq_singleton_of_isSymOGSElementaryWord hf, IsCanonicalSymElemChain],
        fun _ ↦ by simp [symDes_eq_singleton_of_isSymOGSElementaryWord hf], by simp⟩
    · rw [List.concat_eq_append] at hfs_eq; subst hfs_eq
      set P₀₀ := (fs₀.map (symOGSWordProd n)).prod
      have hf_prev : IsSymOGSElementaryWord n f_prev := helem_all f_prev (by simp)
      have hch_pair : (f_prev.getLast hf_prev.choose).1 ≤ D := by
        have hch' := hch_all
        rw [List.append_assoc, List.cons_append, List.nil_append] at hch'
        exact (List.isChain_append_cons_cons.mp hch').2.1 hf_prev.choose
      have hfs₀_bound : ∀ g ∈ fs₀, ∀ p ∈ g, p.1 ≤ D - 1 := by
        intro g hg p hp
        have hg_el := helem_all g (by simp [hg])
        have hp_last := fst_le_getLast_of_pairwise hg_el.choose_spec.1.1 hg_el.choose hp
        have hgc := getLast_fst_le_sum_of_isValid_append hfs_valid hg hg_el.choose
        have hlt_p := (sum_pos_and_lt_of_isSymOGSElementaryWord hf_prev).2.2 hf_prev.choose
        omega
      let a_prev := if (f_prev.getLast hf_prev.choose).1 = D then
        (f_prev.getLast hf_prev.choose).2 else 0
      have ha_lt : a_prev < D := by
        dsimp only [a_prev]
        have hp := hf_prev.choose_spec.1.2 _ (List.getLast_mem hf_prev.choose)
        split_ifs with heq <;> omega
      have hlast_val : ∀ x : Fin n, (x : ℕ) = D - 1 → (symOneLine P₀ x : ℕ) = D - 1 - a_prev := by
        intro x hx; have hP₀_eq : P₀ = P₀₀ * symOGSWordProd n f_prev := by simp [P₀, P₀₀]
        rw [hP₀_eq, symOneLine_mul,
          symOneLine_prod_factors_of_ge (fun g hg ↦ hfs_valid.1 g (List.mem_append_left _ hg))
            hfs₀_bound (by omega)]
        dsimp only [a_prev]; split_ifs with heqD
        · rw [← heqD] at hx ⊢
          exact val_symOneLine_symOGSWordProd_getLast hf_prev.choose_spec.1 hf_prev.choose hx
        · have hfix_p : symOneLine (symOGSWordProd n f_prev) x = x := by
            refine symOneLine_symOGSWordProd_of_ge (K := D - 1) (fun p hp ↦ ?_) (by omega)
            have hpb := hf_prev.choose_spec.1.2 p hp
            have := fst_le_getLast_of_pairwise hf_prev.choose_spec.1.1 hf_prev.choose hp; omega
          rw [hfix_p, hx, Nat.sub_zero]
      obtain ⟨hD_not_mem, hdes_step⟩ := symDes_mul_elementaryWord hf hfix₀ ha_lt hlast_val
      set b := if D = (f.head hf.choose).1 then (f.head hf.choose).2 else 0
      change D ∉ symDes P₀ at hD_not_mem
      change symDes (P₀ * σ) = if a_prev + b < D then insert D (symDes P₀) else symDes P₀
        at hdes_step
      have hcan_iff : IsCanonicalSymElemChain ((fs₀ ++ [f_prev]) ++ [f]) ↔
          IsCanonicalSymElemChain (fs₀ ++ [f_prev]) ∧ a_prev + b < D := by
        rw [isCanonicalSymElemChain_iff, isCanonicalSymElemChain_iff, List.append_assoc,
          List.cons_append, List.nil_append, List.isChain_append_cons_cons]
        simp only [List.IsChain.singleton, and_true, and_congr_right_iff]
        intro _
        have hhead_ge : D ≤ (f.head hf.choose).1 := hf.choose_spec.2
        have hb_head := hf.choose_spec.1.2 _ (List.head_mem hf.choose)
        have hb_last := hf_prev.choose_spec.1.2 _ (List.getLast_mem hf_prev.choose)
        dsimp only [a_prev, b]
        refine ⟨fun h ↦ ?_, fun h h₁ h₂ heq ↦ ?_⟩
        · split_ifs with h1 h2
          · rw [← h1]; exact h hf_prev.choose hf.choose (h1.trans h2)
          · omega
          · omega
          · omega
        · have h1 : (f_prev.getLast hf_prev.choose).1 = D := by omega
          have h2 : D = (f.head hf.choose).1 := by omega
          simp only [h1, h2, ↓reduceIte] at h; omega
      have hrhs_finset : (((fs₀ ++ [f_prev]).map fun g ↦ (g.map Prod.snd).sum) ++ [D]).toFinset =
          insert D (((fs₀ ++ [f_prev]).map fun g ↦ (g.map Prod.snd).sum).toFinset) := by
        ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim Or.inr Or.inl, fun h ↦ h.elim Or.inr Or.inl⟩
      have hP₀_def : (List.map (symOGSWordProd n) (fs₀ ++ [f_prev])).prod = P₀ := rfl
      have hσ_def : symOGSWordProd n f = σ := rfl
      rw [hrhs_finset, hP₀_def, hσ_def, hdes_step, hlen_step, ih_len]
      simp only [List.length_append, List.length_singleton] at ih_le ih_eq_iff ⊢
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · split_ifs
        · exact Finset.insert_subset_insert D ih_sub
        · exact Finset.Subset.trans ih_sub (Finset.subset_insert _ _)
      · split_ifs
        · rw [Finset.card_insert_of_notMem hD_not_mem]; omega
        · omega
      · rw [hcan_iff]
        split_ifs with hab
        · rw [Finset.card_insert_of_notMem hD_not_mem]
          exact ⟨fun h ↦ ⟨ih_eq_iff.mp (by omega), hab⟩,
            fun ⟨hc, _⟩ ↦ by rw [ih_eq_iff.mpr hc]⟩
        · exact ⟨fun h ↦ by omega, fun ⟨_, hc⟩ ↦ absurd hc hab⟩
      · intro hcan_full
        obtain ⟨hcan₀, hab⟩ := hcan_iff.mp hcan_full
        simp only [hab, ↓reduceIte, ih_des_eq hcan₀]

private lemma splitSymOGSWord_props {n : ℕ} {w : List (ℕ × ℕ)} (hw : IsSymOGSCanonical n w) :
    IsValidSymElemChain n (splitSymOGSWord w) ∧
      IsCanonicalSymElemChain (splitSymOGSWord w) ∧
      ((splitSymOGSWord w).map (symOGSWordProd n)).prod = symOGSWordProd n w ∧
      (splitSymOGSWord w = [] ↔ w = []) ∧
      ∀ f₁ fs, splitSymOGSWord w = f₁ :: fs →
        ∀ (hw_ne : w ≠ []) (hf_ne : f₁ ≠ []), (f₁.head hf_ne).1 = (w.head hw_ne).1 := by
  induction w with
  | nil => simp [splitSymOGSWord]
  | cons p rest ih =>
    rcases p with ⟨k, i⟩
    have ⟨hpw, hbounds⟩ := hw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hk₂, hkn, hi₀, hik⟩ := hbounds (k, i) List.mem_cons_self
    have hrest_can : IsSymOGSCanonical n rest :=
      ⟨hpw.2, fun q hq ↦ hbounds q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨ih_val, ih_can, ih_prod, ih_nil, ih_head⟩ := ih hrest_can
    simp only [splitSymOGSWord]
    rcases hsp : splitSymOGSWord rest with _ | ⟨f₁, fs⟩
    · have hrest_nil : rest = [] := ih_nil.mp hsp
      subst hrest_nil
      have helem_single : IsSymOGSElementaryWord n [(k, i)] :=
        ⟨List.cons_ne_nil _ _, hw, by simp [Nat.le_of_lt hik]⟩
      refine ⟨?_, ?_, ?_, by simp, fun g gs hgs _ _ ↦ ?_⟩
      · exact ⟨fun f hf ↦ (List.mem_singleton.mp hf) ▸ helem_single, List.isChain_singleton _⟩
      · exact List.isChain_singleton _
      · simp
      · injection hgs with hg_eq; subst hg_eq; rfl
    · have hsp_ne : f₁ :: fs ≠ [] := List.cons_ne_nil _ _
      have hrest_ne : rest ≠ [] := mt ih_nil.mpr (hsp ▸ hsp_ne)
      rw [hsp] at ih_val ih_can ih_prod
      have hf₁_el : IsSymOGSElementaryWord n f₁ := ih_val.1 f₁ List.mem_cons_self
      have hf₁_ne : f₁ ≠ [] := hf₁_el.choose
      have hf₁_head_eq : (f₁.head hf₁_ne).1 = (rest.head hrest_ne).1 :=
        ih_head f₁ fs hsp hrest_ne hf₁_ne
      have hk_lt_f₁ : k < (f₁.head hf₁_ne).1 := by
        rw [hf₁_head_eq]; exact hpw.1 (rest.head hrest_ne) (List.head_mem hrest_ne)
      have hk_lt_all : ∀ q ∈ f₁, k < q.1 := fun q hq ↦
        lt_of_lt_of_le hk_lt_f₁ (head_fst_le_of_pairwise hf₁_el.choose_spec.1.1 hf₁_ne hq)
      set S := (f₁.map Prod.snd).sum; dsimp only
      split_ifs with h_le_k h_k_le_S
      · set g₁ := (k, i) :: f₁
        have hg₁_ne : g₁ ≠ [] := List.cons_ne_nil _ _
        have hg₁_can : IsSymOGSCanonical n g₁ :=
          ⟨List.pairwise_cons.mpr ⟨hk_lt_all, hf₁_el.choose_spec.1.1⟩,
            fun q hq ↦ (List.mem_cons.mp hq).elim
              (fun hqk ↦ hqk ▸ ⟨hk₂, hkn, hi₀, hik⟩) (hf₁_el.choose_spec.1.2 q)⟩
        have hg₁_el : IsSymOGSElementaryWord n g₁ := ⟨hg₁_ne, hg₁_can,
          by simp only [g₁, List.map_cons, List.sum_cons, List.head_cons]; exact h_le_k⟩
        have hlast_eq : g₁.getLast hg₁_ne = f₁.getLast hf₁_ne := List.getLast_cons hf₁_ne
        refine ⟨⟨fun f hf ↦ (List.mem_cons.mp hf).elim (fun h ↦ h ▸ hg₁_el)
            (fun h ↦ ih_val.1 f (List.mem_cons_of_mem _ h)), ?_⟩, ?_, ?_, by simp,
          fun g gs hgs _ _ ↦ ?_⟩
        · cases fs with
          | nil => exact List.isChain_singleton _
          | cons f₂ fs' =>
            have hprev := List.isChain_cons_cons.mp ih_val.2
            exact List.isChain_cons_cons.mpr ⟨fun _ ↦ hlast_eq ▸ hprev.1 hf₁_ne, hprev.2⟩
        · unfold IsCanonicalSymElemChain at ih_can ⊢
          cases fs with
          | nil => exact List.isChain_singleton _
          | cons f₂ fs' =>
            rw [List.isChain_cons_cons] at ih_can ⊢
            exact ⟨fun _ h₂ heq ↦ by rw [hlast_eq] at heq ⊢; exact ih_can.1 hf₁_ne h₂ heq, ih_can.2⟩
        · simp only [List.map_cons, List.prod_cons, g₁, symOGSWordProd_cons, mul_assoc]
            at ih_prod ⊢; rw [ih_prod]
        · injection hgs with hg_eq; subst hg_eq; rfl
      · set g₀ : List (ℕ × ℕ) := [(k, i)]
        have hg₀_ne : g₀ ≠ [] := List.cons_ne_nil _ _
        have hg₀_el : IsSymOGSElementaryWord n g₀ :=
          ⟨hg₀_ne, ⟨List.pairwise_singleton _ _, fun q hq ↦ by
              rw [List.mem_singleton.mp hq]; exact ⟨hk₂, hkn, hi₀, hik⟩⟩,
            by simp [g₀, Nat.le_of_lt hik]⟩
        refine ⟨⟨fun f hf ↦ (List.mem_cons.mp hf).elim (· ▸ hg₀_el) (ih_val.1 f), ?_⟩,
          ?_, ?_, by simp, fun g gs hgs _ _ ↦ ?_⟩
        · exact List.isChain_cons_cons.mpr ⟨fun _ ↦ by simpa [g₀] using h_k_le_S, ih_val.2⟩
        · unfold IsCanonicalSymElemChain at ih_can ⊢
          refine List.isChain_cons_cons.mpr ⟨fun _ _ heq ↦ ?_, ih_can⟩
          simp only [g₀, List.getLast_singleton] at heq; omega
        · simp only [List.map_cons, List.prod_cons, g₀, symOGSWordProd_cons, symOGSWordProd_nil,
            mul_one] at ih_prod ⊢; rw [ih_prod]
        · injection hgs with hg_eq; subst hg_eq; rfl
      · set a := i + S - k; set b := k - S
        set g₀ : List (ℕ × ℕ) := [(k, a)]; set g₁ : List (ℕ × ℕ) := (k, b) :: f₁
        have hg₀_ne : g₀ ≠ [] := List.cons_ne_nil _ _
        have hg₁_ne : g₁ ≠ [] := List.cons_ne_nil _ _
        have hg₀_el : IsSymOGSElementaryWord n g₀ :=
          ⟨hg₀_ne, ⟨List.pairwise_singleton _ _, fun q hq ↦ by
              rw [List.mem_singleton.mp hq]; exact ⟨hk₂, hkn, by omega, by omega⟩⟩,
            by simp [g₀]; omega⟩
        have hg₁_can : IsSymOGSCanonical n g₁ :=
          ⟨List.pairwise_cons.mpr ⟨hk_lt_all, hf₁_el.choose_spec.1.1⟩,
            fun q hq ↦ (List.mem_cons.mp hq).elim
              (fun hqk ↦ hqk ▸ ⟨hk₂, hkn, by omega, by omega⟩) (hf₁_el.choose_spec.1.2 q)⟩
        have hg₁_sum : (g₁.map Prod.snd).sum = k := by
          simp only [g₁, List.map_cons, List.sum_cons]; omega
        have hg₁_el : IsSymOGSElementaryWord n g₁ :=
          ⟨hg₁_ne, hg₁_can, by simp only [hg₁_sum, g₁, List.head_cons]; exact le_rfl⟩
        have hlast_eq : g₁.getLast hg₁_ne = f₁.getLast hf₁_ne := List.getLast_cons hf₁_ne
        refine ⟨⟨fun f hf ↦ ?_, ?_⟩, ?_, ?_, by simp, fun g gs hgs _ _ ↦ ?_⟩
        · simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf''
          · exact hg₀_el
          · exact hg₁_el
          · exact ih_val.1 f (List.mem_cons_of_mem _ hf'')
        · refine List.isChain_cons_cons.mpr ⟨fun _ ↦ by simp [g₀, hg₁_sum], ?_⟩
          cases fs with
          | nil => exact List.isChain_singleton _
          | cons f₂ fs' =>
            have hprev := List.isChain_cons_cons.mp ih_val.2
            exact List.isChain_cons_cons.mpr ⟨fun _ ↦ hlast_eq ▸ hprev.1 hf₁_ne, hprev.2⟩
        · unfold IsCanonicalSymElemChain at ih_can ⊢
          refine List.isChain_cons_cons.mpr ⟨fun _ _ _ ↦
            by simp only [g₀, g₁, List.getLast_singleton, List.head_cons]; omega, ?_⟩
          cases fs with
          | nil => exact List.isChain_singleton _
          | cons f₂ fs' =>
            rw [List.isChain_cons_cons] at ih_can ⊢
            exact ⟨fun _ h₂ heq ↦ by rw [hlast_eq] at heq ⊢; exact ih_can.1 hf₁_ne h₂ heq, ih_can.2⟩
        · simp only [List.map_cons, List.prod_cons, g₀, g₁, symOGSWordProd_cons,
            symOGSWordProd_nil, mul_one] at ih_prod ⊢
          calc symGenT n k ^ a * (symGenT n k ^ b * symOGSWordProd n f₁) *
                (List.map (symOGSWordProd n) fs).prod
              = (symGenT n k ^ a * symGenT n k ^ b) *
                  (symOGSWordProd n f₁ * (List.map (symOGSWordProd n) fs).prod) := by
                simp only [mul_assoc]
            _ = symGenT n k ^ i * symOGSWordProd n rest := by
                rw [← pow_add, show a + b = i by omega, ih_prod]
        · injection hgs with hg_eq; subst hg_eq; rfl

private def prependSymElemFactor (f w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if hf : f = [] then w
  else
    let last := f.getLast hf
    match w with
    | [] => f
    | p :: tail =>
      if last.1 = p.1 then f.dropLast ++ (last.1, last.2 + p.2) :: tail
      else f ++ (p :: tail)

private def mergeSymElemChain : List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | [] => []
  | f :: fs => prependSymElemFactor f (mergeSymElemChain fs)

private lemma prependSymElemFactor_cons_of_ne_nil (p : ℕ × ℕ) {f : List (ℕ × ℕ)} (hf : f ≠ [])
    (w : List (ℕ × ℕ)) :
    prependSymElemFactor (p :: f) w = p :: prependSymElemFactor f w := by
  have hpf : p :: f ≠ [] := List.cons_ne_nil _ _
  have hlast : (p :: f).getLast hpf = f.getLast hf := List.getLast_cons hf
  have hdrop : (p :: f).dropLast = p :: f.dropLast := List.dropLast_cons_of_ne_nil hf
  cases w with
  | nil => simp [prependSymElemFactor, hpf, hf]
  | cons q tail =>
    simp only [prependSymElemFactor, hpf, hf, ↓reduceDIte, hlast, hdrop]
    split_ifs <;> rfl

private lemma two_le_length_of_sum_eq_head {n : ℕ} {f : List (ℕ × ℕ)}
    (hf : IsSymOGSElementaryWord n f) (heq : (f.map Prod.snd).sum = (f.head hf.choose).1) :
    ∃ p₁ p₂ : ℕ × ℕ, ∃ rest : List (ℕ × ℕ), f = p₁ :: p₂ :: rest := by
  have ⟨hne, hcan, _⟩ := hf
  have heq' : (f.map Prod.snd).sum = (f.head hne).1 := heq
  cases f with
  | nil => contradiction
  | cons p₁ tail =>
    cases tail with
    | nil =>
      have hp₁ := hcan.2 p₁ List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.head_cons] at heq'; omega
    | cons p₂ rest => exact ⟨p₁, p₂, rest, rfl⟩

private lemma mergeSymElemChain_props {n : ℕ} {factors : List (List (ℕ × ℕ))}
    (hvalid : IsValidSymElemChain n factors) (hcan : IsCanonicalSymElemChain factors) :
    IsSymOGSCanonical n (mergeSymElemChain factors) ∧
      symOGSWordProd n (mergeSymElemChain factors) = (factors.map (symOGSWordProd n)).prod ∧
      (mergeSymElemChain factors = [] ↔ factors = []) ∧
      (∀ q₀ utail, mergeSymElemChain factors = q₀ :: utail →
        ∀ (hs : factors ≠ []) (hf : factors.head hs ≠ []),
          q₀.1 = ((factors.head hs).head hf).1) ∧
      (factors.map fun f ↦ (f.map fun p ↦ p.1 * p.2).sum).sum =
        ((mergeSymElemChain factors).map fun p ↦ p.1 * p.2).sum ∧
      (∀ k : ℕ, (∃ f ∈ factors, ∃ p ∈ f, p.1 = k) ↔ ∃ q ∈ mergeSymElemChain factors, q.1 = k) := by
  induction factors with
  | nil => simp [mergeSymElemChain]
  | cons f₁ rest ih =>
    have hf₁_el : IsSymOGSElementaryWord n f₁ := hvalid.1 f₁ List.mem_cons_self
    have hf₁_ne : f₁ ≠ [] := hf₁_el.choose
    have hf₁_can : IsSymOGSCanonical n f₁ := hf₁_el.choose_spec.1
    cases rest with
    | nil =>
      have hm_eq : mergeSymElemChain [f₁] = f₁ := by
        simp [mergeSymElemChain, prependSymElemFactor, hf₁_ne]
      rw [hm_eq]
      refine ⟨hf₁_can, by simp, by simp [hf₁_ne], fun q₀ utail hqu _ _ ↦ ?_, by simp,
        fun k ↦ by simp⟩
      simp [hqu]
    | cons f₂ fs =>
      have hrest_valid : IsValidSymElemChain n (f₂ :: fs) :=
        ⟨fun g hg ↦ hvalid.1 g (List.mem_cons_of_mem _ hg),
          (List.isChain_cons_cons.mp hvalid.2).2⟩
      have hrest_can : IsCanonicalSymElemChain (f₂ :: fs) :=
        (List.isChain_cons_cons.mp hcan).2
      obtain ⟨ih_c, ih_prod, ih_nil, ih_head, ih_wsum, ih_mem⟩ := ih hrest_valid hrest_can
      have hch₁₂ := (List.isChain_cons_cons.mp hvalid.2).1 hf₁_ne
      have hnw₁₂ := (List.isChain_cons_cons.mp hcan).1
      have hf₂_el : IsSymOGSElementaryWord n f₂ := hvalid.1 f₂ (by simp)
      have hf₂_ne : f₂ ≠ [] := hf₂_el.choose
      have hu_ne : mergeSymElemChain (f₂ :: fs) ≠ [] := mt ih_nil.mp (List.cons_ne_nil _ _)
      set last₁ := f₁.getLast hf₁_ne
      have hlast₁_b := hf₁_can.2 last₁ (List.getLast_mem hf₁_ne)
      have hf₁_split : f₁ = f₁.dropLast ++ [last₁] := (List.dropLast_append_getLast hf₁_ne).symm
      have hf₁_pw := hf₁_split ▸ hf₁_can.1
      rw [List.pairwise_append] at hf₁_pw
      rcases hu_eq : mergeSymElemChain (f₂ :: fs) with _ | ⟨q₀, utail⟩
      · exact absurd hu_eq hu_ne
      · have hq₀_eq : q₀.1 = (f₂.head hf₂_ne).1 :=
          ih_head q₀ utail hu_eq (List.cons_ne_nil _ _) hf₂_ne
        have hlast_le_q₀ : last₁.1 ≤ q₀.1 := by
          rw [hq₀_eq]; exact le_trans hch₁₂ hf₂_el.choose_spec.2
        rw [hu_eq] at ih_c ih_prod ih_wsum ih_mem
        have hpw_u := List.pairwise_cons.mp ih_c.1
        have hq₀_b := ih_c.2 q₀ List.mem_cons_self
        have hlast₁_def : f₁.getLast hf₁_ne = last₁ := rfl
        rw [mergeSymElemChain, hu_eq]
        simp only [prependSymElemFactor, hf₁_ne, ↓reduceDIte, hlast₁_def]
        split_ifs with heq_k
        · have hsum_f₂ : (f₂.map Prod.snd).sum = (f₂.head hf₂_ne).1 :=
            le_antisymm hf₂_el.choose_spec.2 (by omega)
          obtain ⟨r₁, r₂, rtail, hf₂_two⟩ := two_le_length_of_sum_eq_head hf₂_el hsum_f₂
          have hq₀_full : q₀ = f₂.head hf₂_ne := by
            have hm₂ : mergeSymElemChain (f₂ :: fs) =
                r₁ :: prependSymElemFactor (r₂ :: rtail) (mergeSymElemChain fs) := by
              rw [hf₂_two]; exact prependSymElemFactor_cons_of_ne_nil r₁ (List.cons_ne_nil _ _) _
            rw [hu_eq] at hm₂; injection hm₂ with hqr; rw [hqr]; simp [hf₂_two]
          have hsum_lt_k : last₁.2 + q₀.2 < last₁.1 := by
            rw [hq₀_full]; exact hnw₁₂ hf₁_ne hf₂_ne (heq_k.trans hq₀_eq)
          set pm : ℕ × ℕ := (last₁.1, last₁.2 + q₀.2)
          refine ⟨⟨?_, ?_⟩, ?_, by simp, ?_, ?_, ?_⟩
          · rw [List.pairwise_append, List.pairwise_cons]
            refine ⟨hf₁_pw.1, ⟨fun y hy ↦ by rw [heq_k]; exact hpw_u.1 y hy, hpw_u.2⟩,
              fun x hx y hy ↦ ?_⟩
            have hxl : x.1 < last₁.1 := hf₁_pw.2.2 x hx last₁ (List.mem_singleton_self _)
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hxl
            · exact lt_trans hxl (heq_k ▸ hpw_u.1 y hy')
          · intro x hx
            rcases List.mem_append.mp hx with hx₀ | hx₁
            · exact hf₁_can.2 x (hf₁_split ▸ List.mem_append_left _ hx₀)
            · rcases List.mem_cons.mp hx₁ with rfl | hx₂
              · exact ⟨hlast₁_b.1, hlast₁_b.2.1, Nat.add_pos_left hlast₁_b.2.2.1 _, hsum_lt_k⟩
              · exact ih_c.2 x (List.mem_cons_of_mem _ hx₂)
          · conv_rhs =>
              rw [List.map_cons, List.prod_cons, ← ih_prod, symOGSWordProd_cons, hf₁_split]
            simp only [symOGSWordProd_append, symOGSWordProd_cons, symOGSWordProd_nil, mul_one, pm]
            rw [heq_k, pow_add]; simp only [mul_assoc]
          · intro q₁ ut₁ hq₁ _ _
            cases hdl : f₁.dropLast with
            | nil =>
              have hf₁_single : f₁ = [last₁] := by rw [hf₁_split, hdl]; rfl
              rw [hdl] at hq₁; simp only [List.nil_append, List.cons.injEq] at hq₁
              rw [← hq₁.1]; simp [hf₁_single, pm]
            | cons d₀ ds =>
              have hf₁_cons : f₁ = d₀ :: (ds ++ [last₁]) := by rw [hf₁_split, hdl]; rfl
              rw [hdl] at hq₁; simp only [List.cons_append, List.cons.injEq] at hq₁
              rw [← hq₁.1]; simp [hf₁_cons]
          · rw [List.map_cons, List.sum_cons, ih_wsum]
            simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, pm]
            have hf₁_w : (f₁.map fun p ↦ p.1 * p.2).sum =
                (f₁.dropLast.map fun p ↦ p.1 * p.2).sum + last₁.1 * last₁.2 := by
              conv_lhs => rw [hf₁_split]
              simp
            rw [hf₁_w, heq_k]; ring
          · intro k
            have hlhs : (∃ f ∈ f₁ :: f₂ :: fs, ∃ p ∈ f, p.1 = k) ↔
                (∃ p ∈ f₁, p.1 = k) ∨ ∃ q ∈ q₀ :: utail, q.1 = k := by
              rw [← ih_mem k]
              exact ⟨fun ⟨f, hf, hp⟩ ↦ (List.mem_cons.mp hf).elim (fun h ↦ Or.inl (h ▸ hp))
                  (fun h ↦ Or.inr ⟨f, h, hp⟩),
                fun h ↦ h.elim (fun hp ↦ ⟨f₁, List.mem_cons_self, hp⟩)
                  (fun ⟨f, hf, hp⟩ ↦ ⟨f, List.mem_cons_of_mem _ hf, hp⟩)⟩
            rw [hlhs]; simp only [List.mem_append, List.mem_cons, pm]
            refine ⟨?_, ?_⟩
            · rintro (⟨p, hp, rfl⟩ | ⟨q, rfl | hq, rfl⟩)
              · rcases List.mem_append.mp (hf₁_split ▸ hp) with hp₀ | hp₁
                · exact ⟨p, Or.inl hp₀, rfl⟩
                · rw [List.mem_singleton.mp hp₁]; exact ⟨pm, Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨pm, Or.inr (Or.inl rfl), heq_k⟩
              · exact ⟨q, Or.inr (Or.inr hq), rfl⟩
            · rintro ⟨q, hq₀ | rfl | hq₂, rfl⟩
              · exact Or.inl ⟨q, hf₁_split ▸ List.mem_append_left _ hq₀, rfl⟩
              · exact Or.inl ⟨last₁, List.getLast_mem hf₁_ne, rfl⟩
              · exact Or.inr ⟨q, Or.inr hq₂, rfl⟩
        · have hlt_k : last₁.1 < q₀.1 := lt_of_le_of_ne hlast_le_q₀ heq_k
          refine ⟨⟨?_, ?_⟩, ?_, by simp [hf₁_ne], ?_, ?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨hf₁_can.1, ih_c.1, fun x hx y hy ↦ ?_⟩
            have hxl : x.1 ≤ last₁.1 := fst_le_getLast_of_pairwise hf₁_can.1 hf₁_ne hx
            have hyq : q₀.1 ≤ y.1 := head_fst_le_of_pairwise ih_c.1 (List.cons_ne_nil _ _) hy
            exact lt_of_le_of_lt hxl (lt_of_lt_of_le hlt_k hyq)
          · exact fun x hx ↦ (List.mem_append.mp hx).elim (hf₁_can.2 x) (ih_c.2 x)
          · simp only [symOGSWordProd_append, ih_prod, List.map_cons, List.prod_cons]
          · intro q₁ ut₁ hq₁ _ _
            cases f₁ with
            | nil => contradiction
            | cons d₀ ds => simp only [List.cons_append, List.cons.injEq] at hq₁; rw [← hq₁.1]; rfl
          · rw [List.map_cons, List.sum_cons, ih_wsum]; simp [List.sum_append]
          · intro k; refine ⟨?_, ?_⟩
            · rintro ⟨f, hf, p, hp, rfl⟩
              rcases List.mem_cons.mp hf with rfl | hf'
              · exact ⟨p, List.mem_append_left _ hp, rfl⟩
              · obtain ⟨q, hq, hqk⟩ := (ih_mem p.1).mp ⟨f, hf', p, hp, rfl⟩
                exact ⟨q, List.mem_append_right _ hq, hqk⟩
            · rintro ⟨q, hq, rfl⟩
              rcases List.mem_append.mp hq with hq₁ | hq₂
              · exact ⟨f₁, List.mem_cons_self, q, hq₁, rfl⟩
              · obtain ⟨f, hf, p, hp, hpk⟩ := (ih_mem q.1).mpr ⟨q, hq₂, rfl⟩
                exact ⟨f, List.mem_cons_of_mem _ hf, p, hp, hpk⟩

private lemma splitSymOGSWord_mergeSymElemChain {n : ℕ} :
    ∀ {factors : List (List (ℕ × ℕ))},
      IsValidSymElemChain n factors → IsCanonicalSymElemChain factors →
        splitSymOGSWord (mergeSymElemChain factors) = factors := by
  intro factors
  suffices h : ∀ N : ℕ, ∀ {fs : List (List (ℕ × ℕ))},
      (fs.map List.length).sum ≤ N → IsValidSymElemChain n fs → IsCanonicalSymElemChain fs →
        splitSymOGSWord (mergeSymElemChain fs) = fs from
    h _ le_rfl
  intro N
  induction N with
  | zero =>
    intro fs hN hval _
    cases fs with
    | nil => rfl
    | cons f rest =>
      have hf_ne := (hval.1 f List.mem_cons_self).choose
      have hpos : 0 < f.length := List.length_pos_iff.mpr hf_ne
      simp only [List.map_cons, List.sum_cons] at hN; omega
  | succ N ih =>
    intro fs hN hval hcan
    cases fs with
    | nil => rfl
    | cons f₁ rest =>
      have hf₁_el : IsSymOGSElementaryWord n f₁ := hval.1 f₁ List.mem_cons_self
      cases f₁ with
      | nil => exact absurd rfl hf₁_el.choose
      | cons p₁ f₁_tail =>
        cases f₁_tail with
        | nil =>
          rcases p₁ with ⟨k₁, i₁⟩
          have hk₁_b := hf₁_el.choose_spec.1.2 (k₁, i₁) List.mem_cons_self
          cases rest with
          | nil =>
            simp [mergeSymElemChain, prependSymElemFactor, splitSymOGSWord]
          | cons f₂ fs' =>
            have hrest_val : IsValidSymElemChain n (f₂ :: fs') :=
              ⟨fun g hg ↦ hval.1 g (List.mem_cons_of_mem _ hg),
                (List.isChain_cons_cons.mp hval.2).2⟩
            have hrest_can : IsCanonicalSymElemChain (f₂ :: fs') :=
              (List.isChain_cons_cons.mp hcan).2
            have hf₂_el : IsSymOGSElementaryWord n f₂ := hval.1 f₂ (by simp)
            have hf₂_ne : f₂ ≠ [] := hf₂_el.choose
            have hk₁_le_S : k₁ ≤ (f₂.map Prod.snd).sum :=
              by simpa using (List.isChain_cons_cons.mp hval.2).1 (List.cons_ne_nil _ _)
            have hS_le_h₂ : (f₂.map Prod.snd).sum ≤ (f₂.head hf₂_ne).1 := hf₂_el.choose_spec.2
            obtain ⟨_, _, hm_nil, hm_head, -, -⟩ := mergeSymElemChain_props hrest_val hrest_can
            have hu_ne : mergeSymElemChain (f₂ :: fs') ≠ [] := mt hm_nil.mp (List.cons_ne_nil _ _)
            rcases eq_or_lt_of_le (le_trans hk₁_le_S hS_le_h₂) with heq_k | hlt_k
            · have hsum_f₂ : (f₂.map Prod.snd).sum = (f₂.head hf₂_ne).1 := by omega
              obtain ⟨r₁, r₂, rtail, hf₂_two⟩ := two_le_length_of_sum_eq_head hf₂_el hsum_f₂
              have hr₁_fst : r₁.1 = k₁ := by
                have : (f₂.head hf₂_ne).1 = r₁.1 := by simp [hf₂_two]
                omega
              have hnw : i₁ + r₁.2 < k₁ := by
                have h := (List.isChain_cons_cons.mp hcan).1 (List.cons_ne_nil _ _) hf₂_ne
                  (by simp [hf₂_two, hr₁_fst])
                simpa [hf₂_two] using h
              set f₂' := r₂ :: rtail
              have hf₂'_ne : f₂' ≠ [] := List.cons_ne_nil _ _
              have hf₂'_el : IsSymOGSElementaryWord n f₂' :=
                (hf₂_el.sublist (by rw [hf₂_two]; exact List.sublist_cons_self _ _) hf₂'_ne).1
              have hlast_eq : f₂.getLast hf₂_ne = f₂'.getLast hf₂'_ne := by
                simp [hf₂_two, f₂', List.getLast_cons hf₂'_ne]
              have hf₂'_val : IsValidSymElemChain n (f₂' :: fs') := by
                refine ⟨fun g hg ↦ (List.mem_cons.mp hg).elim (· ▸ hf₂'_el)
                  (fun h ↦ hrest_val.1 g (List.mem_cons_of_mem _ h)), ?_⟩
                cases fs' with
                | nil => exact List.isChain_singleton _
                | cons f₃ fs'' =>
                  have hprev := List.isChain_cons_cons.mp hrest_val.2
                  exact List.isChain_cons_cons.mpr ⟨fun _ ↦ hlast_eq ▸ hprev.1 hf₂_ne, hprev.2⟩
              have hf₂'_can : IsCanonicalSymElemChain (f₂' :: fs') := by
                unfold IsCanonicalSymElemChain at hrest_can ⊢
                cases fs' with
                | nil => exact List.isChain_singleton _
                | cons f₃ fs'' =>
                  rw [List.isChain_cons_cons] at hrest_can ⊢
                  exact ⟨fun _ h₃ heq ↦
                      by rw [← hlast_eq] at heq ⊢; exact hrest_can.1 hf₂_ne h₃ heq, hrest_can.2⟩
              have hlen_sub : ((f₂' :: fs').map List.length).sum ≤ N := by
                simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil,
                  hf₂_two, f₂'] at hN ⊢; omega
              have ih_eq := ih hlen_sub hf₂'_val hf₂'_can
              have hm_step : mergeSymElemChain ([(k₁, i₁)] :: f₂ :: fs') =
                  (k₁, i₁ + r₁.2) :: mergeSymElemChain (f₂' :: fs') := by
                have hm₂ : mergeSymElemChain (f₂ :: fs') = r₁ :: mergeSymElemChain (f₂' :: fs') :=
                  by simp only [mergeSymElemChain, hf₂_two, f₂']
                     exact prependSymElemFactor_cons_of_ne_nil r₁ hf₂'_ne _
                rw [mergeSymElemChain, hm₂]; simp [prependSymElemFactor, hr₁_fst.symm]
              rw [hm_step, splitSymOGSWord, ih_eq]
              have hS'_eq : r₁.2 + (f₂'.map Prod.snd).sum = k₁ := by
                have : (f₂.map Prod.snd).sum = r₁.2 + (f₂'.map Prod.snd).sum := by
                  simp [hf₂_two, f₂']
                omega
              have hr₁_b := hf₂_el.choose_spec.1.2 r₁ (by simp [hf₂_two])
              dsimp only; split_ifs with c1 c2
              · omega
              · omega
              · have ha : i₁ + r₁.2 + (f₂'.map Prod.snd).sum - k₁ = i₁ := by omega
                have hb : k₁ - (f₂'.map Prod.snd).sum = r₁.2 := by omega
                have hr₁_pair : (k₁, r₁.2) = r₁ := Prod.ext hr₁_fst.symm rfl
                rw [ha, hb, hr₁_pair, hf₂_two]
            · have hm_step : mergeSymElemChain ([(k₁, i₁)] :: f₂ :: fs') =
                  (k₁, i₁) :: mergeSymElemChain (f₂ :: fs') := by
                rcases hm_u : mergeSymElemChain (f₂ :: fs') with _ | ⟨q₀, utail⟩
                · exact absurd hm_u hu_ne
                · have hne_k : k₁ ≠ q₀.1 := by
                    have hq₀ := hm_head q₀ utail hm_u (List.cons_ne_nil _ _) hf₂_ne
                    simp only [List.head_cons] at hq₀; omega
                  rw [mergeSymElemChain, hm_u]; simp [prependSymElemFactor, hne_k]
              have hlen_sub : ((f₂ :: fs').map List.length).sum ≤ N := by
                simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hN ⊢
                omega
              rw [hm_step, splitSymOGSWord, ih hlen_sub hrest_val hrest_can]
              dsimp only; split_ifs with c1
              · omega
              · rfl
        | cons p₂ tail' =>
          set f₁' := p₂ :: tail'
          have hf₁'_ne : f₁' ≠ [] := List.cons_ne_nil _ _
          have hf₁'_el : IsSymOGSElementaryWord n f₁' :=
            (hf₁_el.sublist (List.sublist_cons_self _ _) hf₁'_ne).1
          have hlast_eq : (p₁ :: f₁').getLast (List.cons_ne_nil _ _) = f₁'.getLast hf₁'_ne :=
            List.getLast_cons hf₁'_ne
          have hsub_val : IsValidSymElemChain n (f₁' :: rest) := by
            refine ⟨fun g hg ↦ (List.mem_cons.mp hg).elim (· ▸ hf₁'_el)
              (fun h ↦ hval.1 g (List.mem_cons_of_mem _ h)), ?_⟩
            cases rest with
            | nil => exact List.isChain_singleton _
            | cons f₂ fs' =>
              have hprev := List.isChain_cons_cons.mp hval.2
              exact List.isChain_cons_cons.mpr ⟨fun _ ↦ hlast_eq ▸ hprev.1 (List.cons_ne_nil _ _),
                hprev.2⟩
          have hsub_can : IsCanonicalSymElemChain (f₁' :: rest) := by
            unfold IsCanonicalSymElemChain at hcan ⊢
            cases rest with
            | nil => exact List.isChain_singleton _
            | cons f₂ fs' =>
              rw [List.isChain_cons_cons] at hcan ⊢
              exact ⟨fun _ h₂ heq ↦ by
                  rw [← hlast_eq] at heq ⊢; exact hcan.1 (List.cons_ne_nil _ _) h₂ heq, hcan.2⟩
          have hlen_sub : ((f₁' :: rest).map List.length).sum ≤ N := by
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hN ⊢; omega
          have hm_step : mergeSymElemChain ((p₁ :: f₁') :: rest) =
              p₁ :: mergeSymElemChain (f₁' :: rest) := by
            simp only [mergeSymElemChain]; exact prependSymElemFactor_cons_of_ne_nil p₁ hf₁'_ne _
          rcases p₁ with ⟨k₁, i₁⟩
          have hsum_le : i₁ + (f₁'.map Prod.snd).sum ≤ k₁ := by
            simpa only [List.map_cons, List.sum_cons, List.head_cons] using hf₁_el.choose_spec.2
          rw [hm_step, splitSymOGSWord, ih hlen_sub hsub_val hsub_can]
          simp only [hsum_le, ↓reduceIte]

private lemma mem_mergeSymElemChain_of_interior {n : ℕ} {factors : List (List (ℕ × ℕ))}
    (hvalid : IsValidSymElemChain n factors) (hcan : IsCanonicalSymElemChain factors)
    {f : List (ℕ × ℕ)} (hf_mem : f ∈ factors) (hf_ne : f ≠ []) {p : ℕ × ℕ} (hp : p ∈ f)
    (hgt_head : (f.head hf_ne).1 < p.1) (hlt_last : p.1 < (f.getLast hf_ne).1) :
    p ∈ mergeSymElemChain factors := by
  induction factors with
  | nil => simp at hf_mem
  | cons f₁ rest ih =>
    have hf₁_ne := (hvalid.1 f₁ List.mem_cons_self).choose
    rcases List.mem_cons.mp hf_mem with rfl | hf_rest
    · have hp_dl : p ∈ f.dropLast := by
        have hsplit := (List.dropLast_append_getLast hf_ne).symm
        rcases List.mem_append.mp (hsplit ▸ hp) with hp₀ | hp₁
        · exact hp₀
        · rw [List.mem_singleton.mp hp₁] at hlt_last; exact absurd hlt_last (lt_irrefl _)
      rw [mergeSymElemChain]; simp only [prependSymElemFactor, hf_ne, ↓reduceDIte]
      cases mergeSymElemChain rest with
      | nil => exact hp
      | cons q₀ utail =>
        dsimp only; split_ifs
        · exact List.mem_append_left _ hp_dl
        · exact List.mem_append_left _ hp
    · cases rest with
      | nil => simp at hf_rest
      | cons f₂ fs =>
        have hrest_val : IsValidSymElemChain n (f₂ :: fs) :=
          ⟨fun g hg ↦ hvalid.1 g (List.mem_cons_of_mem _ hg),
            (List.isChain_cons_cons.mp hvalid.2).2⟩
        have hrest_can : IsCanonicalSymElemChain (f₂ :: fs) :=
          (List.isChain_cons_cons.mp hcan).2
        have hpu := ih hrest_val hrest_can hf_rest
        obtain ⟨_, _, hm_nil, hm_head, -, -⟩ := mergeSymElemChain_props hrest_val hrest_can
        have hu_ne : mergeSymElemChain (f₂ :: fs) ≠ [] := mt hm_nil.mp (List.cons_ne_nil _ _)
        have hf₂_ne := (hvalid.1 f₂ (by simp)).choose
        have hf₂_le_f : (f₂.head hf₂_ne).1 ≤ (f.head hf_ne).1 := by
          rcases List.mem_cons.mp hf_rest with rfl | hfs
          · exact le_rfl
          · obtain ⟨as, bs, hfs_split⟩ := List.append_of_mem hfs
            have hpre_eq : f₂ :: fs = ((f₂ :: as) ++ [f]) ++ bs := by simp [hfs_split]
            have hpre_val : IsValidSymElemChain n ((f₂ :: as) ++ [f]) :=
              ⟨fun g hg ↦ hrest_val.1 g (by rw [hpre_eq]; exact List.mem_append_left _ hg),
                (hpre_eq ▸ hrest_val.2).left_of_append⟩
            have hch_f := getLast_fst_le_sum_of_isValid_append hpre_val List.mem_cons_self hf₂_ne
            have h1 := head_fst_le_of_pairwise (hvalid.1 f₂ (by simp)).choose_spec.1.1 hf₂_ne
              (List.getLast_mem hf₂_ne)
            have h2 := (hvalid.1 f hf_mem).choose_spec.2
            omega
        rcases hm_eq : mergeSymElemChain (f₂ :: fs) with _ | ⟨q₀, utail⟩
        · exact absurd hm_eq hu_ne
        · rw [hm_eq] at hpu
          have hq₀_fst : q₀.1 = (f₂.head hf₂_ne).1 := by
            have h := hm_head q₀ utail hm_eq (List.cons_ne_nil _ _) hf₂_ne
            simpa only [List.head_cons] using h
          rcases List.mem_cons.mp hpu with rfl | hptail
          · omega
          · rw [mergeSymElemChain, hm_eq]; simp only [prependSymElemFactor, hf₁_ne, ↓reduceDIte]
            split_ifs <;> exact List.mem_append_right _ (List.mem_cons_of_mem _ hptail)

private lemma mem_mergeSymElemChain_of_shared {n : ℕ} {factors : List (List (ℕ × ℕ))}
    (hvalid : IsValidSymElemChain n factors) (hcan : IsCanonicalSymElemChain factors) :
    ∀ {v : ℕ} (hv : v + 1 < factors.length) (h₁ : factors[v] ≠ []) (h₂ : factors[v + 1] ≠ []),
      (factors[v].getLast h₁).1 = (factors[v + 1].head h₂).1 →
        ((factors[v + 1].head h₂).1, (factors[v].getLast h₁).2 + (factors[v + 1].head h₂).2) ∈
          mergeSymElemChain factors := by
  induction factors with
  | nil => intro v hv; simp at hv
  | cons f₀ rest ih =>
    intro v hv h₁ h₂ heq
    cases rest with
    | nil => simp at hv
    | cons f₁ fs =>
      have hrest_val : IsValidSymElemChain n (f₁ :: fs) :=
        ⟨fun g hg ↦ hvalid.1 g (List.mem_cons_of_mem _ hg),
          (List.isChain_cons_cons.mp hvalid.2).2⟩
      have hrest_can : IsCanonicalSymElemChain (f₁ :: fs) :=
        (List.isChain_cons_cons.mp hcan).2
      have hf₀_ne := (hvalid.1 f₀ List.mem_cons_self).choose
      have hf₁_el := hvalid.1 f₁ (by simp)
      have hf₁_ne := hf₁_el.choose
      cases v with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂ heq ⊢
        have hch₀₁ := (List.isChain_cons_cons.mp hvalid.2).1 hf₀_ne
        have hsum_f₁ : (f₁.map Prod.snd).sum = (f₁.head hf₁_ne).1 := by
          have := hf₁_el.choose_spec.2; omega
        obtain ⟨r₁, r₂, rtail, hf₁_two⟩ := two_le_length_of_sum_eq_head hf₁_el hsum_f₁
        have hm₁ : mergeSymElemChain (f₁ :: fs) =
            r₁ :: prependSymElemFactor (r₂ :: rtail) (mergeSymElemChain fs) := by
          simp only [mergeSymElemChain, hf₁_two]
          exact prependSymElemFactor_cons_of_ne_nil r₁ (List.cons_ne_nil _ _) _
        have hr₁_eq : r₁ = f₁.head h₂ := by simp [hf₁_two]
        have hk_eq : (f₀.getLast hf₀_ne).1 = r₁.1 := by rw [hr₁_eq]; exact heq
        rw [mergeSymElemChain, hm₁]
        simp only [prependSymElemFactor, hf₀_ne, ↓reduceDIte, hk_eq, ↓reduceIte]
        rw [hr₁_eq]; exact List.mem_append_right _ List.mem_cons_self
      | succ v' =>
        have hv' : v' + 1 < (f₁ :: fs).length := by simp at hv ⊢; omega
        have h₁' : (f₁ :: fs)[v'] ≠ [] := by simpa only [List.getElem_cons_succ] using h₁
        have h₂' : (f₁ :: fs)[v' + 1] ≠ [] := by simpa only [List.getElem_cons_succ] using h₂
        have heq' : ((f₁ :: fs)[v'].getLast h₁').1 = ((f₁ :: fs)[v' + 1].head h₂').1 := by
          simpa only [List.getElem_cons_succ] using heq
        have hmem_rest := ih hrest_val hrest_can hv' h₁' h₂' heq'
        have hlast₀_lt : (f₀.getLast hf₀_ne).1 < ((f₁ :: fs)[v' + 1].head h₂').1 := by
          have hch₀₁ := (List.isChain_cons_cons.mp hvalid.2).1 hf₀_ne
          have hlt₁ := (sum_pos_and_lt_of_isSymOGSElementaryWord hf₁_el).2.2 hf₁_ne
          have hv'_el := hrest_val.1 (f₁ :: fs)[v'] (List.getElem_mem _)
          have hle_v' : (f₁.getLast hf₁_ne).1 ≤ ((f₁ :: fs)[v'].getLast h₁').1 := by
            cases v' with
            | zero => simp
            | succ v'' =>
              have htake_eq : (f₁ :: fs).take (v'' + 2) =
                  (f₁ :: fs).take (v'' + 1) ++ [(f₁ :: fs)[v'' + 1]] := by
                rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
              have htake_val :
                  IsValidSymElemChain n ((f₁ :: fs).take (v'' + 1) ++ [(f₁ :: fs)[v'' + 1]]) :=
                ⟨fun g hg ↦ hrest_val.1 g (List.mem_of_mem_take (htake_eq ▸ hg)),
                  htake_eq ▸ hrest_val.2.take (v'' + 2)⟩
              have hgc := getLast_fst_le_sum_of_isValid_append htake_val (by simp) hf₁_ne
              have hlt_v := (sum_pos_and_lt_of_isSymOGSElementaryWord hv'_el).2.2 h₁'
              omega
          omega
        obtain ⟨_, _, hm_nil, -, -, -⟩ := mergeSymElemChain_props hrest_val hrest_can
        have hu_ne : mergeSymElemChain (f₁ :: fs) ≠ [] := mt hm_nil.mp (List.cons_ne_nil _ _)
        rcases hm_eq : mergeSymElemChain (f₁ :: fs) with _ | ⟨q₀, utail⟩
        · exact absurd hm_eq hu_ne
        · rw [hm_eq] at hmem_rest
          rw [mergeSymElemChain, hm_eq]
          simp only [prependSymElemFactor, hf₀_ne, ↓reduceDIte]
          rcases List.mem_cons.mp hmem_rest with hq_eq | htail
          · have hne_k : (f₀.getLast hf₀_ne).1 ≠ q₀.1 := by
              rw [← hq_eq]; exact ne_of_lt hlast₀_lt
            simp only [hne_k, ↓reduceIte, List.getElem_cons_succ] at hq_eq ⊢
            rw [← hq_eq]
            exact List.mem_append_right _ List.mem_cons_self
          · split_ifs <;>
              (simp only [List.getElem_cons_succ] at htail ⊢;
                exact List.mem_append_right _ (List.mem_cons_of_mem _ htail))

/-- The canonical split `symCanonicalElemFactors π` is a valid canonical elementary chain whose
product equals `π`. -/
theorem isValidSymElemChain_symCanonicalElemFactors {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsValidSymElemChain n (symCanonicalElemFactors π) ∧
      IsCanonicalSymElemChain (symCanonicalElemFactors π) ∧
      ((symCanonicalElemFactors π).map (symOGSWordProd n)).prod = π := by
  obtain ⟨hv, hc, hp, -⟩ := splitSymOGSWord_props (isSymOGSCanonical_symCanonicalWord π)
  rw [symOGSWordProd_symCanonicalWord] at hp
  exact ⟨hv, hc, hp⟩

/-- The minimal elementary factor count `z(π) = symElemFactorCount π` equals `(symDes π).card`. -/
theorem symElemFactorCount_eq_card_symDes {n : ℕ} (π : Equiv.Perm (Fin n)) :
    symElemFactorCount π = (symDes π).card := by
  obtain ⟨hv₀, hc₀, hp₀⟩ := isValidSymElemChain_symCanonicalElemFactors π
  have hcard₀ : (symCanonicalElemFactors π).length = (symDes π).card := by
    have h := (validChain_props hv₀).2.2.1.mpr hc₀
    rwa [hp₀, eq_comm] at h
  unfold symElemFactorCount
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨symCanonicalElemFactors π, hv₀, hp₀, hcard₀⟩
  · refine le_csInf ⟨(symDes π).card, symCanonicalElemFactors π, hv₀, hp₀, hcard₀⟩ ?_
    rintro r ⟨factors, hvf, hpf, rfl⟩
    have hle := (validChain_props hvf).2.1
    rwa [hpf] at hle

/-- `symCanonicalElemFactors π` is a standard OGS elementary factorization of `π`. -/
theorem isSymOGSElementaryFactorization_symCanonicalElemFactors {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSymOGSElementaryFactorization π (symCanonicalElemFactors π) := by
  obtain ⟨hv₀, hc₀, hp₀⟩ := isValidSymElemChain_symCanonicalElemFactors π
  have hcard₀ : (symCanonicalElemFactors π).length = (symDes π).card := by
    have h := (validChain_props hv₀).2.2.1.mpr hc₀
    rwa [hp₀, eq_comm] at h
  exact ⟨hv₀, hp₀, hcard₀.trans (symElemFactorCount_eq_card_symDes π).symm⟩

/-- Characterization of standard OGS elementary factorizations via the no-wrap boundary
property. -/
theorem isSymOGSElementaryFactorization_iff_canonicalChain {n : ℕ} (π : Equiv.Perm (Fin n))
    (factors : List (List (ℕ × ℕ))) :
    IsSymOGSElementaryFactorization π factors ↔
      IsValidSymElemChain n factors ∧ IsCanonicalSymElemChain factors ∧
        (factors.map (symOGSWordProd n)).prod = π := by
  unfold IsSymOGSElementaryFactorization
  rw [symElemFactorCount_eq_card_symDes]
  refine ⟨fun ⟨hv, hp, hlen⟩ ↦ ⟨hv, ?_, hp⟩, fun ⟨hv, hc, hp⟩ ↦ ⟨hv, hp, ?_⟩⟩
  · exact (validChain_props hv).2.2.1.mp (by rw [hp, hlen])
  · have h := (validChain_props hv).2.2.1.mpr hc
    rw [hp] at h; exact h.symm

/-- Uniqueness equivalence: `factors` is a standard OGS elementary factorization of `π` iff
`factors = symCanonicalElemFactors π`. -/
theorem isSymOGSElementaryFactorization_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (factors : List (List (ℕ × ℕ))) :
    IsSymOGSElementaryFactorization π factors ↔ factors = symCanonicalElemFactors π := by
  refine ⟨fun hfac ↦ ?_, fun hEq ↦ hEq ▸ isSymOGSElementaryFactorization_symCanonicalElemFactors π⟩
  obtain ⟨hv, hc, hp⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  obtain ⟨hm_can, hm_prod, -⟩ := mergeSymElemChain_props hv hc
  have hm_eq : mergeSymElemChain factors = symCanonicalWord π :=
    eq_symCanonicalWord_of_isSymOGSCanonical hm_can (hm_prod.trans hp)
  calc factors = splitSymOGSWord (mergeSymElemChain factors) :=
        (splitSymOGSWord_mergeSymElemChain hv hc).symm
    _ = symCanonicalElemFactors π := by rw [hm_eq]; rfl

/-- Every permutation `π : Equiv.Perm (Fin n)` admits a unique standard OGS elementary
factorization. -/
theorem existsUnique_symOGSElementaryFactorization {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃! factors : List (List (ℕ × ℕ)), IsSymOGSElementaryFactorization π factors :=
  ⟨symCanonicalElemFactors π, isSymOGSElementaryFactorization_symCanonicalElemFactors π,
    fun _ hf ↦ (isSymOGSElementaryFactorization_iff π _).mp hf⟩

/-- Every cycle index `h_j^{(v)}` occurring in the standard OGS elementary factorization of `π`
matches the cycle index `k_{j'}` at a unique position `j'` of `symCanonicalWord π`. -/
theorem existsUnique_symCanonicalWord_index_of_factorization {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors)
    {f : List (ℕ × ℕ)} (hf : f ∈ factors) {p : ℕ × ℕ} (hp : p ∈ f) :
    ∃! j' : Fin (symCanonicalWord π).length, ((symCanonicalWord π)[j']).1 = p.1 := by
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  obtain ⟨hm_can, hm_prod, -, -, -, hm_mem⟩ := mergeSymElemChain_props hv hc
  have hm_eq : mergeSymElemChain factors = symCanonicalWord π :=
    eq_symCanonicalWord_of_isSymOGSCanonical hm_can (hm_prod.trans hprod)
  obtain ⟨q, hqw, hqk⟩ := (hm_mem p.1).mp ⟨f, hf, p, hp, rfl⟩
  rw [hm_eq] at hqw
  obtain ⟨j', j'_lt, hj'_eq⟩ := List.mem_iff_getElem.mp hqw
  have hj'_fst : ((symCanonicalWord π)[j']).1 = p.1 := by rw [hj'_eq, hqk]
  refine ⟨⟨j', j'_lt⟩, hj'_fst, fun idx hidx ↦ ?_⟩
  ext
  have hpw := (isSymOGSCanonical_symCanonicalWord π).1
  rw [List.pairwise_iff_getElem] at hpw
  rcases lt_trichotomy (idx : ℕ) j' with hlt | heq | hgt
  · have := hpw (idx : ℕ) j' idx.isLt j'_lt hlt
    simp only [Fin.getElem_fin] at hidx; omega
  · exact heq
  · have := hpw j' (idx : ℕ) j'_lt idx.isLt hgt
    simp only [Fin.getElem_fin] at hidx; omega

/-- Every interior entry (`0 < j` and `j + 1 < m^{(v)}`) of a factor in the standard OGS elementary
factorization of `π` preserves its exact exponent from `symCanonicalWord π`. -/
theorem snd_eq_of_interior_factorization {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors)
    (v : Fin factors.length) (j : Fin (factors[v]).length) (hj₀ : 0 < (j : ℕ))
    (hj₁ : (j : ℕ) + 1 < (factors[v]).length) (j' : Fin (symCanonicalWord π).length)
    (hk : (factors[v][j]).1 = ((symCanonicalWord π)[j']).1) :
    (factors[v][j]).2 = ((symCanonicalWord π)[j']).2 := by
  rcases v with ⟨v, hv_lt⟩
  rcases j with ⟨j, hj_lt⟩
  rcases j' with ⟨j', hj'_lt⟩
  simp only [Fin.getElem_fin] at hj₀ hj₁ hj_lt hk ⊢
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  obtain ⟨hm_can, hm_prod, -⟩ := mergeSymElemChain_props hv hc
  have hm_eq : mergeSymElemChain factors = symCanonicalWord π :=
    eq_symCanonicalWord_of_isSymOGSCanonical hm_can (hm_prod.trans hprod)
  have hf_mem : factors[v] ∈ factors := List.getElem_mem _
  have hf_el := hv.1 factors[v] hf_mem
  have hf_ne := hf_el.choose
  have hpw_f := List.pairwise_iff_getElem.mp hf_el.choose_spec.1.1
  have hgt_head : (factors[v].head hf_ne).1 < (factors[v][j]).1 := by
    rw [List.head_eq_getElem_zero hf_ne]
    exact hpw_f 0 j (by omega) hj_lt hj₀
  have hlt_last : (factors[v][j]).1 < (factors[v].getLast hf_ne).1 := by
    rw [List.getLast_eq_getElem hf_ne]
    exact hpw_f j (factors[v].length - 1) hj_lt (by omega) (by omega)
  have hp_mem : factors[v][j] ∈ symCanonicalWord π :=
    hm_eq ▸ mem_mergeSymElemChain_of_interior hv hc hf_mem hf_ne (List.getElem_mem _)
      hgt_head hlt_last
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_mem
  have hpw_w := List.pairwise_iff_getElem.mp (isSymOGSCanonical_symCanonicalWord π).1
  have hidx_j' : idx = j' := by
    rcases lt_trichotomy idx j' with hlt | heq | hgt
    · have := hpw_w idx j' hidx_lt hj'_lt hlt
      rw [hidx_eq] at this; omega
    · exact heq
    · have := hpw_w j' idx hj'_lt hidx_lt hgt
      rw [hidx_eq] at this; omega
  subst hidx_j'
  exact congrArg Prod.snd hidx_eq.symm

/-- Whenever two distinct factors `v₁ < v₂` in the standard OGS elementary factorization of `π`
share a cycle index `h_{j_1}^{(v_1)} = h_{j_2}^{(v_2)}`, they are adjacent (`v₁ + 1 = v₂`) at the
boundary (`j₁ = m^{(v_1)} - 1`, `j₂ = 0`), their shared index equals `symMaj π^{(v_2)}`, and their
exponents sum to the corresponding exponent in `symCanonicalWord π`. -/
theorem shared_gen_of_factorization {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors)
    {v₁ v₂ : Fin factors.length} (hv₁₂ : v₁ < v₂) (j₁ : Fin (factors[v₁]).length)
    (j₂ : Fin (factors[v₂]).length) (heq_h : (factors[v₁][j₁]).1 = (factors[v₂][j₂]).1) :
    (v₁ : ℕ) + 1 = (v₂ : ℕ) ∧
      (j₁ : ℕ) + 1 = (factors[v₁]).length ∧
      (j₂ : ℕ) = 0 ∧
      (factors[v₁][j₁]).1 = symMaj (symOGSWordProd n factors[v₂]) ∧
      ∃ j' : Fin (symCanonicalWord π).length,
        ((symCanonicalWord π)[j']).1 = (factors[v₂][j₂]).1 ∧
          (factors[v₁][j₁]).2 + (factors[v₂][j₂]).2 = ((symCanonicalWord π)[j']).2 := by
  rcases v₁ with ⟨v₁, hv₁_lt⟩
  rcases v₂ with ⟨v₂, hv₂_lt⟩
  rcases j₁ with ⟨j₁, hj₁_lt⟩
  rcases j₂ with ⟨j₂, hj₂_lt⟩
  simp only [Fin.lt_def, Fin.getElem_fin] at hv₁₂ hj₁_lt hj₂_lt heq_h ⊢
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  obtain ⟨hm_can, hm_prod, -⟩ := mergeSymElemChain_props hv hc
  have hm_eq : mergeSymElemChain factors = symCanonicalWord π :=
    eq_symCanonicalWord_of_isSymOGSCanonical hm_can (hm_prod.trans hprod)
  have hf₁_el := hv.1 factors[v₁] (List.getElem_mem _)
  have hf₂_el := hv.1 factors[v₂] (List.getElem_mem _)
  have h₁_ne := hf₁_el.choose
  have h₂_ne := hf₂_el.choose
  have hj₁_le : (factors[v₁][j₁]).1 ≤ (factors[v₁].getLast h₁_ne).1 :=
    fst_le_getLast_of_pairwise hf₁_el.choose_spec.1.1 h₁_ne (List.getElem_mem _)
  have hj₂_ge : (factors[v₂].head h₂_ne).1 ≤ (factors[v₂][j₂]).1 :=
    head_fst_le_of_pairwise hf₂_el.choose_spec.1.1 h₂_ne (List.getElem_mem _)
  have hv_adj : v₁ + 1 = v₂ := by
    by_contra hne_adj
    have hlt_next : v₁ + 1 < v₂ := by omega
    have hch_get := List.isChain_iff_getElem.mp hv.2 v₁ (by omega) h₁_ne
    have hpw_s := List.pairwise_iff_getElem.mp (pairwise_lt_sum_of_isValidSymElemChain hv)
    have hlt_s := hpw_s (v₁ + 1) v₂ (by simp; omega) (by simp [hv₂_lt]) hlt_next
    simp only [List.getElem_map] at hlt_s
    have hsum_le₂ := hf₂_el.choose_spec.2
    omega
  subst hv_adj
  have hch_adj : (factors[v₁].getLast h₁_ne).1 ≤ (factors[v₁ + 1].map Prod.snd).sum :=
    List.isChain_iff_getElem.mp hv.2 v₁ hv₂_lt h₁_ne
  have hsum_le₂ := hf₂_el.choose_spec.2
  have hall_eq : (factors[v₁][j₁]).1 = (factors[v₁].getLast h₁_ne).1 ∧
      (factors[v₁ + 1].head h₂_ne).1 = (factors[v₁ + 1][j₂]).1 ∧
      (factors[v₁][j₁]).1 = (factors[v₁ + 1].map Prod.snd).sum := by omega
  have hj₁_end : j₁ + 1 = (factors[v₁]).length := by
    by_contra hne_j₁
    have hpw₁ := List.pairwise_iff_getElem.mp hf₁_el.choose_spec.1.1
    have hlt := hpw₁ j₁ ((factors[v₁]).length - 1) hj₁_lt (by omega) (by omega)
    rw [← List.getLast_eq_getElem h₁_ne] at hlt; omega
  have hj₂_zero : j₂ = 0 := by
    by_contra hne_j₂
    have hpw₂ := List.pairwise_iff_getElem.mp hf₂_el.choose_spec.1.1
    have hlt := hpw₂ 0 j₂ (by omega) hj₂_lt (by omega)
    rw [← List.head_eq_getElem_zero h₂_ne] at hlt; omega
  subst hj₂_zero
  have hmaj_eq : (factors[v₁][j₁]).1 = symMaj (symOGSWordProd n factors[v₁ + 1]) := by
    rw [symMaj_eq_sum_of_isSymOGSElementaryWord hf₂_el]; exact hall_eq.2.2
  refine ⟨rfl, hj₁_end, rfl, hmaj_eq, ?_⟩
  have hlast_j₁ : factors[v₁].getLast h₁_ne = factors[v₁][j₁] := by
    rw [List.getLast_eq_getElem h₁_ne]; congr 1; omega
  have hhead_j₂ : factors[v₁ + 1].head h₂_ne = factors[v₁ + 1][0] :=
    List.head_eq_getElem_zero h₂_ne
  have hmem_m := mem_mergeSymElemChain_of_shared hv hc hv₂_lt h₁_ne h₂_ne
    (by rw [hlast_j₁, hhead_j₂]; exact heq_h)
  rw [hlast_j₁, hhead_j₂, hm_eq] at hmem_m
  obtain ⟨j'_val, hj'_lt, hj'_eq⟩ := List.mem_iff_getElem.mp hmem_m
  exact ⟨⟨j'_val, hj'_lt⟩, by simp [hj'_eq], by simp [hj'_eq]⟩

/-- The descent set `symDes π` is the union of the factor descent sets along the standard OGS
elementary factorization of `π`. -/
theorem symDes_eq_biUnion_of_factorization {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors) :
    symDes π = factors.toFinset.biUnion fun f ↦ symDes (symOGSWordProd n f) := by
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  have hdes := (validChain_props hv).2.2.2.1 hc
  rw [hprod] at hdes
  rw [hdes]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_biUnion]
  refine ⟨fun ⟨f, hf, hsum⟩ ↦ ⟨f, hf, ?_⟩, fun ⟨f, hf, hx⟩ ↦ ⟨f, hf, ?_⟩⟩
  · rw [symDes_eq_singleton_of_isSymOGSElementaryWord (hv.1 f hf), Finset.mem_singleton]
    exact hsum.symm
  · rw [symDes_eq_singleton_of_isSymOGSElementaryWord (hv.1 f hf), Finset.mem_singleton] at hx
    exact hx.symm

/-- The descent set `symDes π` equals `{maj(π^{(v)}) | 1 ≤ v ≤ z(π)}` along the standard OGS
elementary factorization of `π`. -/
theorem symDes_eq_toFinset_symMaj_of_factorization {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors) :
    symDes π = (factors.map fun f ↦ symMaj (symOGSWordProd n f)).toFinset := by
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  have hdes := (validChain_props hv).2.2.2.1 hc
  rw [hprod] at hdes
  rw [hdes]; congr 1
  exact List.map_congr_left fun f hf ↦ (symMaj_eq_sum_of_isSymOGSElementaryWord (hv.1 f hf)).symm

/-- Left-multiplying `π` by `s_{r+1}` shortens `π` by `1` iff `r + 1 = ∑_{j=1}^{m^{(v)}} i_j^{(v)}`
for some factor `f` in the standard OGS elementary factorization of `π`, and lengthens `π` by `1`
otherwise. -/
theorem length_symSimple_mul_of_factorization {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors)
    (r : Fin (n - 1)) :
    (TauCeti.permCoxeterSystem n).length (symSimple n r * π) =
      if ∃ f ∈ factors, (r : ℕ) + 1 = (f.map Prod.snd).sum then
        (TauCeti.permCoxeterSystem n).length π - 1
      else (TauCeti.permCoxeterSystem n).length π + 1 := by
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  have hdes := (validChain_props hv).2.2.2.1 hc
  rw [hprod] at hdes
  have hmem : (r : ℕ) + 1 ∈ symDes π ↔ ∃ f ∈ factors, (r : ℕ) + 1 = (f.map Prod.snd).sum := by
    rw [hdes, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h.symm⟩, fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h.symm⟩⟩
  rw [mem_symDes_iff_isLeftDescent] at hmem
  rw [symSimple_def]
  split_ifs with hex
  · have hld := hmem.mpr hex
    rw [CoxeterSystem.isLeftDescent_iff] at hld; omega
  · exact (TauCeti.permCoxeterSystem n).not_isLeftDescent_iff.mp (mt hmem.mp hex)

/-- Truncation-free closed-form Coxeter length identity `ℓ(π) + ∑_{c ∈ symDes π} c^2 = ∑ k_x i_x`
for every permutation `π : Equiv.Perm (Fin n)`. -/
theorem length_add_sum_sq_symDes {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length π + ∑ c ∈ symDes π, c ^ 2 =
      ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum := by
  set factors := symCanonicalElemFactors π
  have hfac := isSymOGSElementaryFactorization_symCanonicalElemFactors π
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  obtain ⟨hm_can, hm_prod, -, -, hm_wsum, -⟩ := mergeSymElemChain_props hv hc
  have hm_eq : mergeSymElemChain factors = symCanonicalWord π :=
    eq_symCanonicalWord_of_isSymOGSCanonical hm_can (hm_prod.trans hprod)
  have hlen := (validChain_props hv).2.2.2.2
  have hdes := (validChain_props hv).2.2.2.1 hc
  rw [hprod] at hlen hdes
  have hnodup : (factors.map fun f ↦ (f.map Prod.snd).sum).Nodup :=
    (pairwise_lt_sum_of_isValidSymElemChain hv).imp ne_of_lt
  have hsum_des : (∑ c ∈ symDes π, c ^ 2) =
      ((factors.map fun f ↦ (f.map Prod.snd).sum).map (· ^ 2)).sum := by
    rw [hdes, List.sum_toFinset _ hnodup]
  rw [hlen, hsum_des, List.map_map, ← hm_eq, ← hm_wsum]
  have hlist : ∀ fs : List (List (ℕ × ℕ)), (∀ f ∈ fs, IsSymOGSElementaryWord n f) →
      (fs.map fun f ↦ (TauCeti.permCoxeterSystem n).length (symOGSWordProd n f)).sum +
        (fs.map ((· ^ 2) ∘ fun f ↦ (f.map Prod.snd).sum)).sum =
      (fs.map fun f ↦ (f.map fun p ↦ p.1 * p.2).sum).sum := by
    intro fs hall; induction fs with
    | nil => simp
    | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hf := length_add_sq_sum_of_isSymOGSElementaryWord (hall f List.mem_cons_self)
      have hr := ih (fun g hg ↦ hall g (List.mem_cons_of_mem _ hg))
      omega
  exact hlist factors hv.1

/-- Closed-form Coxeter length formula `ℓ(π) = ∑ k_x i_x - ∑_{c ∈ symDes π} c^2` for every
permutation `π : Equiv.Perm (Fin n)`. -/
theorem length_eq_weighted_sum_sub_sum_sq_symDes {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length π =
      ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum - ∑ c ∈ symDes π, c ^ 2 := by
  have h := length_add_sum_sq_symDes π; omega

/-- Complete four-form Coxeter length identities along the standard OGS elementary factorization
`factors` of `π : Equiv.Perm (Fin n)`. -/
theorem length_eq_factorization_formulas {n : ℕ} {π : Equiv.Perm (Fin n)}
    {factors : List (List (ℕ × ℕ))} (hfac : IsSymOGSElementaryFactorization π factors) :
    (TauCeti.permCoxeterSystem n).length π =
        (factors.map fun f ↦ (TauCeti.permCoxeterSystem n).length (symOGSWordProd n f)).sum ∧
      (TauCeti.permCoxeterSystem n).length π =
        (factors.map fun f ↦ (f.map fun p ↦ p.1 * p.2).sum).sum -
          (factors.map fun f ↦ symMaj (symOGSWordProd n f) ^ 2).sum ∧
      (TauCeti.permCoxeterSystem n).length π =
        ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum -
          (factors.map fun f ↦ symMaj (symOGSWordProd n f) ^ 2).sum ∧
      (TauCeti.permCoxeterSystem n).length π =
        ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum - ∑ c ∈ symDes π, c ^ 2 := by
  obtain ⟨hv, hc, hprod⟩ := (isSymOGSElementaryFactorization_iff_canonicalChain π factors).mp hfac
  obtain ⟨hm_can, hm_prod, -, -, hm_wsum, -⟩ := mergeSymElemChain_props hv hc
  have hm_eq : mergeSymElemChain factors = symCanonicalWord π :=
    eq_symCanonicalWord_of_isSymOGSCanonical hm_can (hm_prod.trans hprod)
  have hlen := (validChain_props hv).2.2.2.2
  rw [hprod] at hlen
  have hdes_maj := symDes_eq_toFinset_symMaj_of_factorization hfac
  have hmaj_eq_sum : (factors.map fun f ↦ symMaj (symOGSWordProd n f)) =
      factors.map fun f ↦ (f.map Prod.snd).sum :=
    List.map_congr_left fun f hf ↦ symMaj_eq_sum_of_isSymOGSElementaryWord (hv.1 f hf)
  have hnodup : (factors.map fun f ↦ symMaj (symOGSWordProd n f)).Nodup := by
    rw [hmaj_eq_sum]; exact (pairwise_lt_sum_of_isValidSymElemChain hv).imp ne_of_lt
  have hsq_eq : (∑ c ∈ symDes π, c ^ 2) =
      (factors.map fun f ↦ symMaj (symOGSWordProd n f) ^ 2).sum := by
    rw [hdes_maj, List.sum_toFinset _ hnodup, List.map_map]; rfl
  have hw_eq : (factors.map fun f ↦ (f.map fun p ↦ p.1 * p.2).sum).sum =
      ((symCanonicalWord π).map fun p ↦ p.1 * p.2).sum := by
    rw [hm_wsum, hm_eq]
  have hf₄ := length_eq_weighted_sum_sub_sum_sq_symDes π
  refine ⟨hlen, ?_, ?_, hf₄⟩
  · rw [hw_eq, ← hsq_eq]; exact hf₄
  · rw [← hsq_eq]; exact hf₄

end Papers.arxiv_2205_00596
