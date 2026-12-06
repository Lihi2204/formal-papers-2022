module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14586.GeneratingFunctions

/-!
# The Color-Conjugate Bijection and Li–Yee Theorem

Formalization of $\mathrm{C}_{t,r}$, the refined color-conjugate enumeration theorem, its $r = 1$
comparison corollaries, and the Li–Yee theorem for Hunter Waldron, *Bijective Approaches for
Schmidt-Type Theorems* (`arXiv:2207.14586v1`).

## Main declarations

- `colorDiffCount`, `colorConjugateEquiv`, `colorConjugateRestrictedEquiv`,
  `color_conjugate_card_eq`, `color_conjugate_card_eq_of_le`, `schmidt_t_colored_card_eq`,
  `color_conjugate_r_one_card_eq`: alternating row-difference counts, $\mathrm{C}_{t,r}$, and
  the refined color-conjugate theorem with its $r = 1$ specializations.
- `liYeeBlockEquiv`, `liYeeEquiv`, `li_yee_card_eq`, `li_yee_card_eq_int`: block-difference
  bijection and Li–Yee theorem via colorwise conjugation.
- `colorConjugate_unsized_erratum_counterexample`, `colorConjugateInv_erratum_counterexample`:
  genuine-carrier counterexamples for the omitted size condition and inverse append formula.

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (Theorem 1.7, Theorem 1.8, Remark lines 262–273) & Section 4
  (`\mathrm{C}_{t,r}`, `\mathrm{C}_{t,r}^{-1}`, worked example at lines 588–624).

## Formalization notes

- Section 1, Theorem 1.8 (`final_draft.tex`, line 257): RHS writes "$\mu$ is a
  $t$-colored partition with $k_r$ parts" omitting "of $n$" ($|\mu| = n$, cf. Remark line 264 and
  Section 4 line 584); without $|\mu| = n$, RHS is infinite at $t=1, r=1, k_1=k_r=1, n=1, c_1=1$
  (`colorConjugate_unsized_erratum_counterexample`).
- Section 4, line 630: prose for $\mathrm{C}_{t,r}^{-1}$ appends $(t - 1)\mu_i + c_i$ cells instead
  of $(\mu_i - 1)t + c_i$ (`colorConjugateInv_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

/-! ### Alternating row-difference counts -/

/-- Alternating row-difference count
$\sum_{k \ge 0} (\lambda_{kt + (r - 1) + c} - \lambda_{kt + (r - 1) + c + 1})$
corresponding to $c_{c+1}(\lambda)$ in $1$-based indexing (`0 ≤ c < t`). -/
def colorDiffCount (t r : ℕ) (lam : _root_.YoungDiagram) (c : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (lam.colLen 0),
    (lam.rowLen (k * t + (r - 1) + c) - lam.rowLen (k * t + (r - 1) + c + 1))

/-- Definitional unfolding of `colorDiffCount`. -/
theorem colorDiffCount_def (t r : ℕ) (lam : _root_.YoungDiagram) (c : ℕ) :
    colorDiffCount t r lam c = ∑ k ∈ Finset.range (lam.colLen 0),
      (lam.rowLen (k * t + (r - 1) + c) - lam.rowLen (k * t + (r - 1) + c + 1)) := by rfl

@[simp] theorem colorDiffCount_bot (t r c : ℕ) :
    colorDiffCount t r (⊥ : _root_.YoungDiagram) c = 0 := by simp [colorDiffCount_def]

/-- `colorDiffCount t r lam c` over any sufficient upper bound `K` when `1 ≤ t`. -/
theorem colorDiffCount_eq_sum_range_of_le {t r : ℕ} (ht : 1 ≤ t) (lam : _root_.YoungDiagram)
    (c : ℕ) {K : ℕ} (hK : lam.colLen 0 ≤ K * t + (r - 1) + c) :
    colorDiffCount t r lam c = ∑ k ∈ Finset.range K,
      (lam.rowLen (k * t + (r - 1) + c) - lam.rowLen (k * t + (r - 1) + c + 1)) := by
  rw [colorDiffCount_def]; rcases le_or_gt K (lam.colLen 0) with hle | hlt
  · refine (Finset.sum_subset (Finset.range_subset_range.mpr hle) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    have h0 := _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le
      (hK.trans (by gcongr : K * t + (r - 1) + c ≤ k * t + (r - 1) + c))
    omega
  · refine Finset.sum_subset (Finset.range_subset_range.mpr hlt.le) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have h0 := _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := lam) (i := k * t + (r - 1) + c)
      (hk.trans ((Nat.le_mul_of_pos_right k ht).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
    omega

/-- Dropping the top `r - 1` rows reduces `colorDiffCount t r` to `colorDiffCount t 1`. -/
theorem colorDiffCount_dropRows_sub_one {t : ℕ} (ht : 1 ≤ t) (r : ℕ)
    (lam : _root_.YoungDiagram) (c : ℕ) :
    colorDiffCount t 1 (_root_.YoungDiagram.dropRows (r - 1) lam) c = colorDiffCount t r lam c := by
  let K := lam.colLen 0
  have h1 : (_root_.YoungDiagram.dropRows (r - 1) lam).colLen 0 ≤ K * t + (1 - 1) + c := by
    rw [_root_.YoungDiagram.colLen_zero_dropRows]
    exact (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_right K ht).trans (Nat.le_add_right _ _))
  have h2 : lam.colLen 0 ≤ K * t + (r - 1) + c :=
    (Nat.le_mul_of_pos_right K ht).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [colorDiffCount_eq_sum_range_of_le ht _ c h1, colorDiffCount_eq_sum_range_of_le ht _ c h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [_root_.YoungDiagram.rowLen_dropRows]
  rw [show (r - 1) + (k * t + (1 - 1) + c) = k * t + (r - 1) + c from by omega,
    show (r - 1) + (k * t + (1 - 1) + c + 1) = k * t + (r - 1) + c + 1 from by omega]

/-! ### Column-height encoding and block-difference multiset -/

/-- Encoding a positive column height `H` as `(m, c)` with `H = (m - 1) * t + (c + 1)`. -/
def colToColoredPart (t H : ℕ) : ℕ × ℕ := ((H - 1) / t + 1, (H - 1) % t)

/-- Decoding a colored part `(m, c)` into column height `(m - 1) * t + (c + 1)`. -/
def coloredPartToCol (t : ℕ) (p : ℕ × ℕ) : ℕ := (p.1 - 1) * t + (p.2 + 1)

private lemma colToColoredPart_pos (t H : ℕ) : 0 < (colToColoredPart t H).1 := Nat.succ_pos _
private lemma colToColoredPart_color_lt {t : ℕ} (ht : 1 ≤ t) (H : ℕ) :
    (colToColoredPart t H).2 < t := Nat.mod_lt _ ht
private lemma coloredPartToCol_pos (t : ℕ) (p : ℕ × ℕ) : 0 < coloredPartToCol t p := by
  dsimp [coloredPartToCol]; omega

private lemma coloredPartToCol_colToColoredPart (t : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    coloredPartToCol t (colToColoredPart t H) = H := by
  dsimp [coloredPartToCol, colToColoredPart]
  have hdiv := Nat.div_add_mod (H - 1) t; rw [Nat.mul_comm] at hdiv; omega

private lemma colToColoredPart_coloredPartToCol {t : ℕ} {p : ℕ × ℕ} (hp1 : 1 ≤ p.1)
    (hp2 : p.2 < t) : colToColoredPart t (coloredPartToCol t p) = p := by
  have ht : 0 < t := by omega
  have hsub : coloredPartToCol t p - 1 = p.2 + t * (p.1 - 1) := by
    dsimp [coloredPartToCol]; rw [Nat.mul_comm]; omega
  ext
  · dsimp [colToColoredPart]; rw [hsub, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hp2]; omega
  · dsimp [colToColoredPart]; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]

private lemma coloredPartToCol_le_iff {t : ℕ} {p q : ℕ × ℕ} (hp1 : 1 ≤ p.1) (hp2 : p.2 < t)
    (hq1 : 1 ≤ q.1) (hq2 : q.2 < t) :
    coloredPartToCol t q ≤ coloredPartToCol t p ↔ q.1 < p.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2) := by
  dsimp [coloredPartToCol]; constructor
  · intro hle; rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq.symm, ?_⟩; rw [heq] at hle; omega
    · have hmul : p.1 * t ≤ (q.1 - 1) * t := Nat.mul_le_mul_right t (by omega)
      have hxp : (p.1 - 1) * t + t = p.1 * t := by rw [← Nat.succ_mul]; congr 1; omega
      omega
  · rintro (hlt | ⟨heq, hle⟩)
    · have hmul : q.1 * t ≤ (p.1 - 1) * t := Nat.mul_le_mul_right t (by omega)
      have hxq : (q.1 - 1) * t + t = q.1 * t := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    · rw [heq]; omega

private lemma sigma_coloredPartition_ext {α : ℕ → ℕ}
    {a b : Σ n : ℕ, Combinatorics.ColoredPartition α n} (hparts : a.2.parts = b.2.parts) :
    a = b := by
  rcases a with ⟨n₁, μ₁⟩; rcases b with ⟨n₂, μ₂⟩
  have hn : n₁ = n₂ := by rw [← μ₁.parts_sum, hparts, μ₂.parts_sum]
  subst hn; congr 1; ext1; exact hparts

/-- Ordered list of colored parts extracted from the first `lam.rowLen (r - 1)` columns of `lam`. -/
def colorConjugateParts (t r : ℕ) (lam : _root_.YoungDiagram) : List (ℕ × ℕ) :=
  (List.range (lam.rowLen (r - 1))).map fun j ↦ colToColoredPart t (lam.colLen j - (r - 1))

private lemma colorConjugateParts_dropRows_sub_one (t r : ℕ) (lam : _root_.YoungDiagram) :
    colorConjugateParts t 1 (_root_.YoungDiagram.dropRows (r - 1) lam) =
      colorConjugateParts t r lam := by
  simp [colorConjugateParts, _root_.YoungDiagram.rowLen_dropRows, YoungDiagram.colLen_dropRows]

/-- Multiset of `(b + 1, c)` parts with multiplicity
`lam.rowLen (b * t + c) - lam.rowLen (b * t + c + 1)`. -/
def liYeeBlockMultiset (t : ℕ) (lam : _root_.YoungDiagram) : Multiset (ℕ × ℕ) :=
  ∑ b ∈ Finset.range (lam.colLen 0), ∑ c ∈ Finset.range t,
    Multiset.replicate (lam.rowLen (b * t + c) - lam.rowLen (b * t + c + 1)) (b + 1, c)

private lemma count_liYeeBlockMultiset (t : ℕ) (lam : _root_.YoungDiagram) (p : ℕ × ℕ) :
    (liYeeBlockMultiset t lam).count p =
      if 1 ≤ p.1 ∧ p.2 < t then
        lam.rowLen ((p.1 - 1) * t + p.2) - lam.rowLen ((p.1 - 1) * t + p.2 + 1) else 0 := by
  rcases p with ⟨m, d⟩; rw [liYeeBlockMultiset, Multiset.count_sum']
  simp_rw [Multiset.count_sum', Multiset.count_replicate]; split_ifs with hp
  · obtain ⟨hp1, hp2⟩ := hp; by_cases hb : m - 1 < lam.colLen 0
    · rw [Finset.sum_eq_single (m - 1) (fun b _ hne ↦ Finset.sum_eq_zero fun c _ ↦ by
        split_ifs with h
        · exfalso; have := (Prod.mk.inj h).1; exact hne (by omega)
        · rfl) (fun hmem ↦ absurd (Finset.mem_range.mpr hb) hmem),
        Finset.sum_eq_single d (fun c _ hne ↦ by
          split_ifs with h
          · exfalso; exact hne (Prod.mk.inj h).2
          · rfl) (fun hmem ↦ absurd (Finset.mem_range.mpr hp2) hmem)]
      have heq : (m - 1 + 1, d) = (m, d) := Prod.ext (by omega) rfl
      split_ifs; rfl
    · rw [Finset.sum_eq_zero fun b hb_mem ↦ Finset.sum_eq_zero fun c _ ↦ by
        split_ifs with h
        · exfalso; have hbm : m - 1 = b := by have := (Prod.mk.inj h).1; omega
          exact hb (hbm ▸ Finset.mem_range.mp hb_mem)
        · rfl]
      have hge : lam.colLen 0 ≤ (m - 1) * t + d :=
        (not_lt.mp hb).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _))
      have h0 := _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le hge; omega
  · refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c hc ↦ ?_
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact absurd ⟨Nat.succ_pos b, Finset.mem_range.mp hc⟩ hp
    · rfl

private lemma coe_colorConjugateParts_one_eq_liYeeBlockMultiset {t : ℕ} (ht : 1 ≤ t)
    (lam : _root_.YoungDiagram) :
    (colorConjugateParts t 1 lam : Multiset (ℕ × ℕ)) = liYeeBlockMultiset t lam := by
  rw [Multiset.ext]; intro p; rw [count_liYeeBlockMultiset]
  have hval : (colorConjugateParts t 1 lam : Multiset (ℕ × ℕ)) =
      (Finset.range (lam.rowLen 0)).val.map (fun j ↦ colToColoredPart t (lam.colLen j)) := rfl
  rw [hval, Multiset.count_map]
  change ((Finset.range (lam.rowLen 0)).filter
    (fun j ↦ p = colToColoredPart t (lam.colLen j))).card = _
  split_ifs with hp
  · obtain ⟨hp1, hp2⟩ := hp
    have hset : (Finset.range (lam.rowLen 0)).filter
        (fun j ↦ p = colToColoredPart t (lam.colLen j)) =
        Finset.Ico (lam.rowLen ((p.1 - 1) * t + p.2 + 1)) (lam.rowLen ((p.1 - 1) * t + p.2)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; constructor
      · rintro ⟨hj0, rfl⟩
        have hpos : 1 ≤ lam.colLen j :=
          _root_.YoungDiagram.mem_iff_lt_colLen.mp (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj0)
        have hcol := coloredPartToCol_colToColoredPart t hpos
        dsimp [coloredPartToCol, colToColoredPart] at hcol ⊢
        have h1 : (lam.colLen j - 1) / t * t + (lam.colLen j - 1) % t < lam.colLen j := by omega
        have h2 : ¬ ((lam.colLen j - 1) / t * t + (lam.colLen j - 1) % t + 1 < lam.colLen j) := by
          omega
        exact ⟨not_lt.mp (mt (fun h ↦ _root_.YoungDiagram.mem_iff_lt_colLen.mp
          (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr h)) h2),
          _root_.YoungDiagram.mem_iff_lt_rowLen.mp (_root_.YoungDiagram.mem_iff_lt_colLen.mpr h1)⟩
      · rintro ⟨hge, hlt⟩
        have hj0 : j < lam.rowLen 0 := hlt.trans_le (lam.rowLen_anti 0 _ (Nat.zero_le _))
        have hc1 : (p.1 - 1) * t + p.2 < lam.colLen j :=
          _root_.YoungDiagram.mem_iff_lt_colLen.mp (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        have hc2 : ¬ ((p.1 - 1) * t + p.2 + 1 < lam.colLen j) := fun h ↦
          (not_lt.mpr hge) (_root_.YoungDiagram.mem_iff_lt_rowLen.mp
            (_root_.YoungDiagram.mem_iff_lt_colLen.mpr h))
        have hcol : lam.colLen j = coloredPartToCol t p := by dsimp [coloredPartToCol]; omega
        exact ⟨hj0, by rw [hcol, colToColoredPart_coloredPartToCol hp1 hp2]⟩
    rw [hset, Nat.card_Ico]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ heq; subst heq
    exact hp ⟨colToColoredPart_pos t (lam.colLen j), colToColoredPart_color_lt ht (lam.colLen j)⟩

private lemma sum_weighted_diff_antitone (f : ℕ → ℕ) (hf : Antitone f) :
    ∀ K : ℕ, (∑ b ∈ Finset.range K, (b + 1) * (f b - f (b + 1))) + K * f K =
      ∑ b ∈ Finset.range K, f b := by
  intro K; induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have hmul : (K + 1) * (f K - f (K + 1)) + (K + 1) * f (K + 1) = K * f K + f K := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (hf (Nat.le_succ K)), Nat.succ_mul]
    omega
private lemma sum_row_block_diff (lam : _root_.YoungDiagram) (a : ℕ) :
    ∀ m : ℕ, ∑ c ∈ Finset.range m, (lam.rowLen (a + c) - lam.rowLen (a + c + 1)) =
      lam.rowLen a - lam.rowLen (a + m) := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
    have h1 := lam.rowLen_anti a (a + m) (Nat.le_add_right a m)
    have h2 := lam.rowLen_anti (a + m) (a + m + 1) (Nat.le_succ _); omega
private lemma multiset_map_sum_finset {α β γ : Type*} (s : Finset α) (f : α → Multiset β)
    (g : β → γ) : (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
private lemma multiset_filter_sum_finset {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (p : β → Prop) [DecidablePred p] : (∑ x ∈ s, f x).filter p = ∑ x ∈ s, (f x).filter p := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

/-- The first-coordinate sum of `liYeeBlockMultiset t lam` equals `schmidtWeight t 1 lam`. -/
theorem sum_liYeeBlockMultiset_fst {t : ℕ} (ht : 1 ≤ t) (lam : _root_.YoungDiagram) :
    ((liYeeBlockMultiset t lam).map Prod.fst).sum = YoungDiagram.schmidtWeight t 1 lam := by
  rw [liYeeBlockMultiset, multiset_map_sum_finset, Multiset.sum_sum]
  have hinner : ∀ b ∈ Finset.range (lam.colLen 0),
      ((∑ c ∈ Finset.range t, Multiset.replicate (lam.rowLen (b * t + c) -
        lam.rowLen (b * t + c + 1)) (b + 1, c)).map Prod.fst).sum =
        (b + 1) * (lam.rowLen (b * t) - lam.rowLen ((b + 1) * t)) := fun b _ ↦ by
    rw [multiset_map_sum_finset, Multiset.sum_sum]
    simp_rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm _ (b + 1),
      ← Finset.mul_sum, sum_row_block_diff lam (b * t) t, Nat.add_one_mul]
  rw [Finset.sum_congr rfl hinner]
  let f : ℕ → ℕ := fun b ↦ lam.rowLen (b * t)
  have hf : Antitone f := fun a b hab ↦ lam.rowLen_anti _ _ (Nat.mul_le_mul_right t hab)
  have hsum := sum_weighted_diff_antitone f hf (lam.colLen 0)
  have h0 : f (lam.colLen 0) = 0 :=
    _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_mul_of_pos_right _ ht)
  rw [h0, mul_zero, add_zero] at hsum; rw [hsum, YoungDiagram.schmidtWeight_def]; simp [f]
private lemma card_filter_liYeeBlockMultiset_snd (t : ℕ) (lam : _root_.YoungDiagram)
    {c : ℕ} (hc : c < t) :
    ((liYeeBlockMultiset t lam).filter (·.2 = c)).card = colorDiffCount t 1 lam c := by
  rw [liYeeBlockMultiset, multiset_filter_sum_finset, Multiset.card_sum, colorDiffCount_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [multiset_filter_sum_finset, Multiset.card_sum, Finset.sum_eq_single c (fun d _ hdc ↦ by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro p hp heq; rw [(Multiset.mem_replicate.mp hp).2] at heq; exact hdc heq)
    (fun hmem ↦ absurd (Finset.mem_range.mpr hc) hmem),
    Multiset.filter_eq_self.mpr fun p hp ↦ by rw [(Multiset.mem_replicate.mp hp).2],
    Multiset.card_replicate]; simp

/-! ### The color-conjugate bijection $\mathrm{C}_{t,r}$ -/

private lemma pairwise_colorConjugateParts {t : ℕ} (ht : 1 ≤ t) (r : ℕ)
    (lam : _root_.YoungDiagram) :
    (colorConjugateParts t r lam).Pairwise
      (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  simp only [colorConjugateParts, List.length_map, List.length_range] at hi hj
  simp only [colorConjugateParts, List.getElem_map, List.getElem_range]
  have hpos_i : 1 ≤ lam.colLen i - (r - 1) := by
    have := _root_.YoungDiagram.mem_iff_lt_colLen.mp (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hi)
    omega
  have hpos_j : 1 ≤ lam.colLen j - (r - 1) := by
    have := _root_.YoungDiagram.mem_iff_lt_colLen.mp (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj)
    omega
  rw [← coloredPartToCol_le_iff (colToColoredPart_pos _ _) (colToColoredPart_color_lt ht _)
    (colToColoredPart_pos _ _) (colToColoredPart_color_lt ht _),
    coloredPartToCol_colToColoredPart t hpos_j, coloredPartToCol_colToColoredPart t hpos_i]
  exact Nat.sub_le_sub_right (lam.colLen_anti i j hij.le) (r - 1)
private lemma sum_colorConjugateParts_fst {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    ((colorConjugateParts t r lam).map Prod.fst).sum = YoungDiagram.schmidtWeight t r lam := by
  rw [← colorConjugateParts_dropRows_sub_one, ← Multiset.sum_coe, ← Multiset.map_coe,
    coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht, sum_liYeeBlockMultiset_fst ht,
    YoungDiagram.schmidtWeight_dropRows_sub_one ht hr]

/-- The $t$-colored partition component $\mu$ of $\mathrm{C}_{t,r}(\lambda)$. -/
def colorConjugatePartition (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r) (lam : _root_.YoungDiagram) :
    Combinatorics.ColoredPartition (fun _ ↦ t) (YoungDiagram.schmidtWeight t r lam) where
  parts := colorConjugateParts t r lam
  parts_pos hp := by
    rw [Multiset.mem_coe, colorConjugateParts, List.mem_map] at hp
    obtain ⟨j, _, rfl⟩ := hp; exact colToColoredPart_pos _ _
  parts_color hp := by
    rw [Multiset.mem_coe, colorConjugateParts, List.mem_map] at hp
    obtain ⟨j, _, rfl⟩ := hp; exact colToColoredPart_color_lt ht _
  parts_sum := by rw [Multiset.map_coe, Multiset.sum_coe]; exact sum_colorConjugateParts_fst ht hr _

private lemma sortedParts_colorConjugatePartition {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    ColoredPartition.sortedParts (colorConjugatePartition t r ht hr lam) =
      colorConjugateParts t r lam := by
  let Lsub : { L : List (ℕ × ℕ) //
      L.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) ∧
        (∀ p ∈ L, 0 < p.1 ∧ p.2 < t) ∧
        (L.map Prod.fst).sum = YoungDiagram.schmidtWeight t r lam } :=
    ⟨colorConjugateParts t r lam, pairwise_colorConjugateParts ht r lam,
      fun p hp ↦ by
        rw [colorConjugateParts, List.mem_map] at hp; obtain ⟨j, _, rfl⟩ := hp
        exact ⟨colToColoredPart_pos _ _, colToColoredPart_color_lt ht _⟩,
      sum_colorConjugateParts_fst ht hr lam⟩
  have hμ : colorConjugatePartition t r ht hr lam =
      (ColoredPartition.equivSortedList t (YoungDiagram.schmidtWeight t r lam)).symm Lsub := by
    ext1; rw [ColoredPartition.equivSortedList_symm_apply_parts]; rfl
  rw [hμ, ← ColoredPartition.equivSortedList_apply_coe]
  exact congrArg Subtype.val
    ((ColoredPartition.equivSortedList t (YoungDiagram.schmidtWeight t r lam)).right_inv Lsub)

/-- Forward color-conjugate map $\mathrm{C}_{t,r}$. -/
def colorConjugateMap (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r) (lam : _root_.YoungDiagram) :
    { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
      Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n :=
  (⟨YoungDiagram.splitUpper (r - 1) (lam.rowLen (r - 1)) lam,
      YoungDiagram.colLen_zero_splitUpper_le _ _ _⟩,
    ⟨YoungDiagram.schmidtWeight t r lam, colorConjugatePartition t r ht hr lam⟩)

/-- Column heights decoded from `ColoredPartition.sortedParts μ` are antitone. -/
theorem colorConjugateLower_anti (t : ℕ) {n : ℕ}
    (μ : Combinatorics.ColoredPartition (fun _ ↦ t) n) :
    Antitone (fun j : Fin (ColoredPartition.sortedParts μ).length ↦
      coloredPartToCol t (ColoredPartition.sortedParts μ)[j.1]) := by
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpair := List.pairwise_iff_getElem.mp (ColoredPartition.pairwise_sortedParts μ)
      i.1 j.1 i.2 j.2 hlt
    have hi_mem := (ColoredPartition.mem_sortedParts μ).mp (List.getElem_mem i.2)
    have hj_mem := (ColoredPartition.mem_sortedParts μ).mp (List.getElem_mem j.2)
    exact (coloredPartToCol_le_iff (μ.parts_pos hi_mem) (μ.parts_color hi_mem)
      (μ.parts_pos hj_mem) (μ.parts_color hj_mem)).mpr hpair

/-- Lower Young diagram reconstructed by decoding the sorted parts of `μ` into column heights. -/
def colorConjugateLower (t : ℕ) {n : ℕ}
    (μ : Combinatorics.ColoredPartition (fun _ ↦ t) n) : _root_.YoungDiagram :=
  (_root_.YoungDiagram.ofRowLensFin
    (fun j : Fin (ColoredPartition.sortedParts μ).length ↦
      coloredPartToCol t (ColoredPartition.sortedParts μ)[j.1])
    (colorConjugateLower_anti t μ)).transpose

private lemma colLen_colorConjugateLower (t : ℕ) {n : ℕ}
    (μ : Combinatorics.ColoredPartition (fun _ ↦ t) n) (j : ℕ) :
    (colorConjugateLower t μ).colLen j =
      if hj : j < (ColoredPartition.sortedParts μ).length then
        coloredPartToCol t (ColoredPartition.sortedParts μ)[j] else 0 := by
  rw [colorConjugateLower, _root_.YoungDiagram.colLen_transpose]; split_ifs with hj
  · exact _root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩
  · exact _root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hj)

/-- The first row length of `colorConjugateLower t μ` equals the number of parts of `μ`. -/
theorem rowLen_zero_colorConjugateLower (t : ℕ) {n : ℕ}
    (μ : Combinatorics.ColoredPartition (fun _ ↦ t) n) :
    (colorConjugateLower t μ).rowLen 0 = μ.parts.card := by
  rw [colorConjugateLower, _root_.YoungDiagram.rowLen_transpose,
    ← ColoredPartition.length_sortedParts μ]
  refine le_antisymm (_root_.YoungDiagram.colLen_zero_ofRowLensFin_le _ _) ?_
  rcases Nat.eq_zero_or_pos (ColoredPartition.sortedParts μ).length with h0 | hpos
  · omega
  · let j₀ : Fin (ColoredPartition.sortedParts μ).length :=
      ⟨(ColoredPartition.sortedParts μ).length - 1, by omega⟩
    have hrow : 0 < (_root_.YoungDiagram.ofRowLensFin _ (colorConjugateLower_anti t μ)).rowLen
        j₀.1 := by
      rw [_root_.YoungDiagram.rowLen_ofRowLensFin _ _ j₀]; exact coloredPartToCol_pos t _
    have hlt := _root_.YoungDiagram.mem_iff_lt_colLen.mp
      (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hrow)
    dsimp [j₀] at hlt; omega

/-- Inverse color-conjugate map $\mathrm{C}_{t,r}^{-1}$. -/
def colorConjugateInv (t r : ℕ)
    (p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
      Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n) : _root_.YoungDiagram :=
  YoungDiagram.splitJoin (r - 1) p.2.2.parts.card p.1.1
    (colorConjugateLower t p.2.2) (rowLen_zero_colorConjugateLower t p.2.2)

private lemma colLen_injective {μ₁ μ₂ : _root_.YoungDiagram}
    (h : ∀ j, μ₁.colLen j = μ₂.colLen j) : μ₁ = μ₂ := by
  rw [← _root_.YoungDiagram.transpose_transpose μ₁, ← _root_.YoungDiagram.transpose_transpose μ₂]
  congr 1; exact _root_.YoungDiagram.rowLen_injective (funext fun j ↦ by simp [h j])

/-- **The color-conjugate bijection $\mathrm{C}_{t,r}$**. -/
def colorConjugateEquiv (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r) :
    _root_.YoungDiagram ≃
      { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n where
  toFun := colorConjugateMap t r ht hr
  invFun := colorConjugateInv t r
  left_inv lam := by
    let μ := colorConjugatePartition t r ht hr lam
    have hcard : μ.parts.card = lam.rowLen (r - 1) := by
      change (colorConjugateParts t r lam : Multiset (ℕ × ℕ)).card = _; simp [colorConjugateParts]
    have hlow : colorConjugateLower t μ = _root_.YoungDiagram.dropRows (r - 1) lam := by
      refine colLen_injective fun j ↦ ?_
      rw [colLen_colorConjugateLower, YoungDiagram.colLen_dropRows]
      have hsort : ColoredPartition.sortedParts μ = colorConjugateParts t r lam :=
        sortedParts_colorConjugatePartition ht hr lam
      have hlen : (ColoredPartition.sortedParts μ).length = lam.rowLen (r - 1) := by
        rw [hsort]; simp [colorConjugateParts]
      split_ifs with hj
      · have hj' : j < lam.rowLen (r - 1) := hlen ▸ hj
        have hpos : 1 ≤ lam.colLen j - (r - 1) := by
          have := _root_.YoungDiagram.mem_iff_lt_colLen.mp
            (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj'); omega
        have hget : (ColoredPartition.sortedParts μ)[j] =
            colToColoredPart t (lam.colLen j - (r - 1)) := by
          simp_rw [hsort]; simp [colorConjugateParts]
        rw [hget, coloredPartToCol_colToColoredPart t hpos]
      · have hle : lam.colLen j ≤ r - 1 := not_lt.mp fun hlt ↦ hj (hlen.symm ▸
          _root_.YoungDiagram.mem_iff_lt_rowLen.mp (_root_.YoungDiagram.mem_iff_lt_colLen.mpr hlt))
        omega
    have hsplit := (YoungDiagram.splitAtRowEquiv (r - 1) (lam.rowLen (r - 1))).left_inv ⟨lam, rfl⟩
    refine (_root_.YoungDiagram.rowLen_injective (funext fun i ↦ ?_)).trans
      (congrArg Subtype.val hsplit)
    let sp := YoungDiagram.splitAtRowEquiv (r - 1) (lam.rowLen (r - 1)) ⟨lam, rfl⟩
    have hsp1 : sp.1.1 = YoungDiagram.splitUpper (r - 1) (lam.rowLen (r - 1)) lam :=
      YoungDiagram.splitAtRowEquiv_fst_eq_splitUpper _
    have hsp2 : sp.2.1 = _root_.YoungDiagram.dropRows (r - 1) lam :=
      YoungDiagram.splitAtRowEquiv_snd_eq_dropRows _
    change (YoungDiagram.splitJoin (r - 1) μ.parts.card
        (YoungDiagram.splitUpper (r - 1) (lam.rowLen (r - 1)) lam)
        (colorConjugateLower t μ) (rowLen_zero_colorConjugateLower t μ)).rowLen i =
      ((YoungDiagram.splitAtRowEquiv (r - 1) (lam.rowLen (r - 1))).symm sp).1.rowLen i
    rw [YoungDiagram.splitAtRowEquiv_symm_eq_splitJoin,
      YoungDiagram.rowLen_splitJoin, YoungDiagram.rowLen_splitJoin, ← hsp1, hcard, hlow, ← hsp2]
  right_inv p := by
    rcases p with ⟨ν, ⟨n, μ⟩⟩
    let k := μ.parts.card
    let τ : { τ : _root_.YoungDiagram // τ.rowLen 0 = k } :=
      ⟨colorConjugateLower t μ, rowLen_zero_colorConjugateLower t μ⟩
    let lam := colorConjugateInv t r (ν, ⟨n, μ⟩)
    have hlam_eq : lam = ((YoungDiagram.splitAtRowEquiv (r - 1) k).symm (ν, τ)).1 :=
      (YoungDiagram.splitAtRowEquiv_symm_eq_splitJoin (ν, τ)).symm
    have hlam_r : lam.rowLen (r - 1) = k :=
      hlam_eq ▸ ((YoungDiagram.splitAtRowEquiv (r - 1) k).symm (ν, τ)).2
    have hright := (YoungDiagram.splitAtRowEquiv (r - 1) k).right_inv (ν, τ)
    have hfst : (colorConjugateMap t r ht hr lam).1 = ν := by
      ext1; dsimp [colorConjugateMap]; rw [hlam_r]
      have h1 : (YoungDiagram.splitAtRowEquiv (r - 1) k
          ((YoungDiagram.splitAtRowEquiv (r - 1) k).symm (ν, τ))).1.1 = ν.1 :=
        congrArg (fun x ↦ x.1.1) hright
      rw [YoungDiagram.splitAtRowEquiv_fst_eq_splitUpper] at h1
      exact hlam_eq ▸ h1
    have hdrop : _root_.YoungDiagram.dropRows (r - 1) lam = colorConjugateLower t μ := by
      have h2 : (YoungDiagram.splitAtRowEquiv (r - 1) k
          ((YoungDiagram.splitAtRowEquiv (r - 1) k).symm (ν, τ))).2.1 = τ.1 :=
        congrArg (fun x ↦ x.2.1) hright
      rw [YoungDiagram.splitAtRowEquiv_snd_eq_dropRows] at h2
      exact hlam_eq ▸ h2
    have hparts_list : colorConjugateParts t r lam = ColoredPartition.sortedParts μ := by
      rw [← colorConjugateParts_dropRows_sub_one, hdrop]
      refine List.ext_getElem (by simp [colorConjugateParts, rowLen_zero_colorConjugateLower])
        fun j _ hj₂ ↦ ?_
      simp only [colorConjugateParts, List.getElem_map, List.getElem_range]
      have hcol : (colorConjugateLower t μ).colLen j - (1 - 1) =
          coloredPartToCol t (ColoredPartition.sortedParts μ)[j] := by
        rw [Nat.sub_self, Nat.sub_zero, colLen_colorConjugateLower]; split_ifs; rfl
      have hmem := (ColoredPartition.mem_sortedParts μ).mp (List.getElem_mem hj₂)
      rw [hcol, colToColoredPart_coloredPartToCol (μ.parts_pos hmem) (μ.parts_color hmem)]
    refine Prod.ext hfst (sigma_coloredPartition_ext ?_)
    change (colorConjugateParts t r lam : Multiset (ℕ × ℕ)) = μ.parts
    rw [hparts_list, ColoredPartition.coe_sortedParts]

/-- Forward evaluation of `colorConjugateEquiv`. -/
theorem colorConjugateEquiv_apply (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    colorConjugateEquiv t r ht hr lam = colorConjugateMap t r ht hr lam := by rfl

/-- Inverse evaluation of `colorConjugateEquiv`. -/
theorem colorConjugateEquiv_symm_apply (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
      Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n) :
    (colorConjugateEquiv t r ht hr).symm p = colorConjugateInv t r p := by rfl

/-- Weight of the $t$-colored partition in `colorConjugateEquiv t r ht hr lam`. -/
@[simp] theorem colorConjugateEquiv_snd_fst (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    (colorConjugateEquiv t r ht hr lam).2.1 = YoungDiagram.schmidtWeight t r lam := by rfl

/-- Number of parts of the $t$-colored partition in `colorConjugateEquiv t r ht hr lam`. -/
@[simp] theorem card_parts_colorConjugateEquiv (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    (colorConjugateEquiv t r ht hr lam).2.2.parts.card = lam.rowLen (r - 1) := by
  change (colorConjugateParts t r lam : Multiset (ℕ × ℕ)).card = _; simp [colorConjugateParts]

/-- Count of color `c < t` in `colorConjugateEquiv t r ht hr lam`. -/
theorem colorCount_colorConjugateEquiv (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) {c : ℕ} (hc : c < t) :
    ColoredPartition.colorCount (colorConjugateEquiv t r ht hr lam).2.2 c =
      colorDiffCount t r lam c := by
  rw [ColoredPartition.colorCount_def]
  change ((colorConjugateParts t r lam : Multiset (ℕ × ℕ)).filter (·.2 = c)).card = _
  rw [← colorConjugateParts_dropRows_sub_one, coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht,
    card_filter_liYeeBlockMultiset_snd t _ hc, colorDiffCount_dropRows_sub_one ht r]

/-- Unconditional additive recovery of `lam.rowLen 0` from `colorConjugateEquiv t r ht hr lam`. -/
theorem rowLen_zero_eq_add_colorConjugateEquiv (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    lam.rowLen 0 = (colorConjugateEquiv t r ht hr lam).1.1.rowLen 0 +
      (colorConjugateEquiv t r ht hr lam).2.2.parts.card := by
  rw [card_parts_colorConjugateEquiv]
  change lam.rowLen 0 =
    (YoungDiagram.splitUpper (r - 1) (lam.rowLen (r - 1)) lam).rowLen 0 + lam.rowLen (r - 1)
  rw [YoungDiagram.rowLen_splitUpper]; split_ifs with h
  · have := lam.rowLen_anti 0 (r - 1) (Nat.zero_le _); omega
  · rw [show r - 1 = 0 from by omega]; omega

/-- First row length `lam.rowLen 0` expressed via `colorConjugateEquiv t r ht hr lam`. -/
theorem rowLen_zero_colorConjugateEquiv (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (lam : _root_.YoungDiagram) :
    lam.rowLen 0 = if r = 1 then (colorConjugateEquiv t r ht hr lam).2.2.parts.card
      else (colorConjugateEquiv t r ht hr lam).1.1.rowLen 0 +
        (colorConjugateEquiv t r ht hr lam).2.2.parts.card := by
  rw [rowLen_zero_eq_add_colorConjugateEquiv t r ht hr lam]; split_ifs with hr1
  · subst hr1
    have := _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le
      (i := 0) (colorConjugateEquiv t 1 ht le_rfl lam).1.2; omega
  · rfl

private lemma figureExample_colLen (j : Fin 5) :
    (_root_.YoungDiagram.ofRowLensFin ![9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1]
      (by decide)).colLen j.1 = (![11, 10, 9, 8, 4] : Fin 5 → ℕ) j := by
  have hfin : ∀ (j : Fin 5) (i' : Fin 11),
      j.1 < (![9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1] : Fin 11 → ℕ) i' ↔
        i'.1 < (![11, 10, 9, 8, 4] : Fin 5 → ℕ) j := by decide
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← _root_.YoungDiagram.mem_iff_lt_colLen, _root_.YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < 11
  · rw [_root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]; exact hfin j ⟨i, hi⟩
  · rw [_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
    have : (![11, 10, 9, 8, 4] : Fin 5 → ℕ) j ≤ 11 := by fin_cases j <;> decide
    omega

/-- Concrete verification of the `(t, r) = (3, 4)` example: for
`λ = (9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1)`, `colorConjugateEquiv` produces `ν = (4, 2, 1)` and
`μ = (3², 3¹, 2³, 2², 1¹)` (`0`-based colors `[(3, 1), (3, 0), (2, 2), (2, 1), (1, 0)]`). -/
theorem colorConjugateEquiv_example :
    let lam := _root_.YoungDiagram.ofRowLensFin ![9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1] (by decide)
    let res := colorConjugateEquiv 3 4 (by decide) (by decide) lam
    res.1.1 = _root_.YoungDiagram.ofRowLensFin ![4, 2, 1] (by decide) ∧
      ColoredPartition.sortedParts res.2.2 = [(3, 1), (3, 0), (2, 2), (2, 1), (1, 0)] := by
  intro lam res; refine ⟨_root_.YoungDiagram.rowLen_injective (funext fun i ↦ ?_), ?_⟩
  · change (YoungDiagram.splitUpper 3 (lam.rowLen 3) lam).rowLen i = _
    rw [YoungDiagram.rowLen_splitUpper]; split_ifs with hi
    · have hrow3 : lam.rowLen 3 = 5 :=
        _root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨3, by decide⟩ : Fin 11)
      rw [hrow3, _root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, by omega⟩,
        _root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
      have hfin3 : ∀ i' : Fin 3,
          (![9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1] : Fin 11 → ℕ)
              ⟨i'.1, Nat.lt_trans i'.2 (by decide)⟩ - 5 =
            (![4, 2, 1] : Fin 3 → ℕ) i' := by decide
      exact hfin3 ⟨i, hi⟩
    · exact (_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)).symm
  · change ColoredPartition.sortedParts
        (colorConjugatePartition 3 4 (by decide) (by decide) lam) = _
    rw [sortedParts_colorConjugatePartition]
    have hrow3 : lam.rowLen 3 = 5 :=
      _root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨3, by decide⟩ : Fin 11)
    have hc0 : lam.colLen 0 = 11 := figureExample_colLen 0; have hc1 : lam.colLen 1 = 10 :=
      figureExample_colLen 1
    have hc2 : lam.colLen 2 = 9 := figureExample_colLen 2; have hc3 : lam.colLen 3 = 8 :=
      figureExample_colLen 3
    have hc4 : lam.colLen 4 = 4 := figureExample_colLen 4
    simp [colorConjugateParts, hrow3, List.range_succ, hc0, hc1, hc2, hc3, hc4, colToColoredPart]

/-- Genuine-carrier counterexample witnessing that `(t - 1) * m + c_1based` does not equal
`lam.colLen 4 - (r - 1)` on the `(t, r) = (3, 4)` example at column `4`, whereas
`(m - 1) * t + (c_0based + 1)` does. -/
theorem colorConjugateInv_erratum_counterexample :
    let lam := _root_.YoungDiagram.ofRowLensFin ![9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1] (by decide)
    let p := (ColoredPartition.sortedParts
      (colorConjugateEquiv 3 4 (by decide) (by decide) lam).2.2)[4]'(by
        rw [colorConjugateEquiv_example.2]; decide)
    lam.colLen 4 - (4 - 1) = (p.1 - 1) * 3 + (p.2 + 1) ∧
      lam.colLen 4 - (4 - 1) ≠ (3 - 1) * p.1 + (p.2 + 1) := by
  intro lam p
  have h4 : ∀ (L : List (ℕ × ℕ)), L = [(3, 1), (3, 0), (2, 2), (2, 1), (1, 0)] →
      ∀ (hlt : 4 < L.length), L[4]'hlt = (1, 0) := by rintro _ rfl _; rfl
  have hp : p = (1, 0) := h4 _ colorConjugateEquiv_example.2 _
  rw [hp, show lam.colLen 4 = 4 from figureExample_colLen 4]; decide

/-! ### Refined color-conjugate enumeration theorem -/

/-- Restricted color-conjugate equivalence for fixed `k₁`, `k_r`, `n`, and color counts `c`. -/
def colorConjugateRestrictedEquiv {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (k₁ k_r n : ℕ) (c : Fin t → ℕ) :
    { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ lam.rowLen (r - 1) = k_r ∧
        YoungDiagram.schmidtWeight t r lam = n ∧
        ∀ i : Fin t, colorDiffCount t r lam i.1 = c i } ≃
    { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ t) n //
      (p.1.1.rowLen 0 : ℤ) = (k₁ : ℤ) - (k_r : ℤ) ∧
        p.2.parts.card = k_r ∧ ∀ i : Fin t, ColoredPartition.colorCount p.2 i.1 = c i } where
  toFun := fun ⟨lam, hk₁, hkr, hn, hc⟩ ↦
    let img := colorConjugateEquiv t r ht hr lam
    let hcast : img.2.1 = n := (colorConjugateEquiv_snd_fst t r ht hr lam).trans hn
    ⟨(img.1, img.2.2.cast hcast), by
      have hrow0 := rowLen_zero_eq_add_colorConjugateEquiv t r ht hr lam
      have hcard := card_parts_colorConjugateEquiv t r ht hr lam
      refine ⟨by dsimp [img]; omega, ?_, fun i ↦ ?_⟩
      · dsimp only; rw [Combinatorics.ColoredPartition.cast_parts]; dsimp [img]; omega
      · dsimp only; rw [ColoredPartition.colorCount_def, Combinatorics.ColoredPartition.cast_parts,
          ← ColoredPartition.colorCount_def, colorCount_colorConjugateEquiv t r ht hr lam i.isLt,
          hc i]⟩
  invFun := fun ⟨⟨ν, μ⟩, hν0, hcard, hc⟩ ↦
    let lam := (colorConjugateEquiv t r ht hr).symm (ν, ⟨n, μ⟩)
    have himg := (colorConjugateEquiv t r ht hr).apply_symm_apply (ν, ⟨n, μ⟩)
    ⟨lam, by
      have hrow0 := rowLen_zero_eq_add_colorConjugateEquiv t r ht hr lam
      have hcard' := card_parts_colorConjugateEquiv t r ht hr lam
      have hn' := colorConjugateEquiv_snd_fst t r ht hr lam
      rw [himg] at hrow0 hcard' hn'; dsimp only at hrow0 hcard' hn' hν0 hcard
      refine ⟨by omega, hcard'.symm.trans hcard, hn'.symm, fun i ↦ ?_⟩
      have hci := colorCount_colorConjugateEquiv t r ht hr lam i.isLt
      rw [himg] at hci; exact hci.symm.trans (hc i)⟩
  left_inv x := by
    rcases x with ⟨lam, _, _, hn, _⟩; refine Subtype.ext ?_; dsimp only
    have hsigma : (⟨n, (colorConjugateEquiv t r ht hr lam).2.2.cast
          ((colorConjugateEquiv_snd_fst t r ht hr lam).trans hn)⟩ :
        Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m) =
        (colorConjugateEquiv t r ht hr lam).2 :=
      sigma_coloredPartition_ext (Combinatorics.ColoredPartition.cast_parts
        ((colorConjugateEquiv_snd_fst t r ht hr lam).trans hn) _)
    rw [hsigma]; exact (colorConjugateEquiv t r ht hr).left_inv lam
  right_inv y := by
    rcases y with ⟨⟨ν, μ⟩, _, _, _⟩; refine Subtype.ext ?_; dsimp only
    have himg := (colorConjugateEquiv t r ht hr).apply_symm_apply (ν, ⟨n, μ⟩)
    refine Prod.ext (congrArg
      (fun x : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ x.1) himg) ?_
    ext1; rw [Combinatorics.ColoredPartition.cast_parts]
    exact congrArg (fun x : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
      Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ x.2.2.parts) himg

/-- Finiteness of the left-hand subtype in `color_conjugate_card_eq`. -/
theorem finite_colorConjugateLHS {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (k₁ k_r n : ℕ) (c : Fin t → ℕ) :
    Finite { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ lam.rowLen (r - 1) = k_r ∧
        YoungDiagram.schmidtWeight t r lam = n ∧
        ∀ i : Fin t, colorDiffCount t r lam i.1 = c i } := by
  have := YoungDiagram.finite_rowLen_zero_and_schmidtWeight ht hr k₁ n
  exact Finite.of_injective (fun x ↦ (⟨x.1, x.2.1, x.2.2.2.1⟩ :
    { lam : _root_.YoungDiagram // lam.rowLen 0 = k₁ ∧ YoungDiagram.schmidtWeight t r lam = n }))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ YoungDiagram.schmidtWeight t r lam = n } → _) h))

/-- Finiteness of the right-hand subtype in `color_conjugate_card_eq`. -/
theorem finite_colorConjugateRHS {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (k₁ k_r n : ℕ) (c : Fin t → ℕ) :
    Finite { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ t) n //
      (p.1.1.rowLen 0 : ℤ) = (k₁ : ℤ) - (k_r : ℤ) ∧
        p.2.parts.card = k_r ∧ ∀ i : Fin t, ColoredPartition.colorCount p.2 i.1 = c i } := by
  have := finite_colorConjugateLHS ht hr k₁ k_r n c
  exact Finite.of_equiv _ (colorConjugateRestrictedEquiv ht hr k₁ k_r n c)

/-- **Refined color-conjugate partition theorem**: the number of partitions `λ` with
`λ_1 = k₁`, `λ_r = k_r`, `(t, r)`-Schmidt weight `n`, and color-difference counts `c` equals the
number of pairs `(ν, μ)` where `ν` has at most `r - 1` parts and first part `k₁ - k_r` and `μ` is
a `t`-colored partition of `n` with `k_r` parts and color counts `c`. -/
theorem color_conjugate_card_eq {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (k₁ k_r n : ℕ) (c : Fin t → ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ lam.rowLen (r - 1) = k_r ∧
        YoungDiagram.schmidtWeight t r lam = n ∧ ∀ i : Fin t, colorDiffCount t r lam i.1 = c i } =
    Nat.card { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ t) n //
      (p.1.1.rowLen 0 : ℤ) = (k₁ : ℤ) - (k_r : ℤ) ∧
        p.2.parts.card = k_r ∧ ∀ i : Fin t, ColoredPartition.colorCount p.2 i.1 = c i } :=
  Nat.card_congr (colorConjugateRestrictedEquiv ht hr k₁ k_r n c)

/-- `Fintype.card` formulation of the refined color-conjugate enumeration theorem. -/
theorem color_conjugate_fintype_card_eq {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (k₁ k_r n : ℕ) (c : Fin t → ℕ)
    [Fintype { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ lam.rowLen (r - 1) = k_r ∧
        YoungDiagram.schmidtWeight t r lam = n ∧
        ∀ i : Fin t, colorDiffCount t r lam i.1 = c i }]
    [Fintype { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ t) n //
      (p.1.1.rowLen 0 : ℤ) = (k₁ : ℤ) - (k_r : ℤ) ∧
        p.2.parts.card = k_r ∧ ∀ i : Fin t, ColoredPartition.colorCount p.2 i.1 = c i }] :
    Fintype.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ lam.rowLen (r - 1) = k_r ∧
        YoungDiagram.schmidtWeight t r lam = n ∧
        ∀ i : Fin t, colorDiffCount t r lam i.1 = c i } =
    Fintype.card { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ t) n //
      (p.1.1.rowLen 0 : ℤ) = (k₁ : ℤ) - (k_r : ℤ) ∧
        p.2.parts.card = k_r ∧ ∀ i : Fin t, ColoredPartition.colorCount p.2 i.1 = c i } :=
  Fintype.card_congr (colorConjugateRestrictedEquiv ht hr k₁ k_r n c)

/-- Natural-subtraction form of `color_conjugate_card_eq` when `k_r ≤ k₁`. -/
theorem color_conjugate_card_eq_of_le {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    {k₁ k_r : ℕ} (hk : k_r ≤ k₁) (n : ℕ) (c : Fin t → ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k₁ ∧ lam.rowLen (r - 1) = k_r ∧
        YoungDiagram.schmidtWeight t r lam = n ∧ ∀ i : Fin t, colorDiffCount t r lam i.1 = c i } =
    Nat.card { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ t) n //
      p.1.1.rowLen 0 = k₁ - k_r ∧ p.2.parts.card = k_r ∧
        ∀ i : Fin t, ColoredPartition.colorCount p.2 i.1 = c i } := by
  rw [color_conjugate_card_eq ht hr k₁ k_r n c]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun ⟨_, h2, h3⟩ ↦ ⟨by omega, h2, h3⟩, fun ⟨_, h2, h3⟩ ↦ ⟨by omega, h2, h3⟩⟩)

/-! ### Block-difference bijection and the Li–Yee theorem -/

/-- The `t`-colored partition constructed from row-block differences
`m_{b, c} = lam.rowLen (b * t + c) - lam.rowLen (b * t + c + 1)` as copies of `(b + 1, c)`. -/
def liYeeBlockPartition (t : ℕ) (ht : 1 ≤ t) (lam : _root_.YoungDiagram) :
    Combinatorics.ColoredPartition (fun _ ↦ t) (YoungDiagram.schmidtWeight t 1 lam) where
  parts := liYeeBlockMultiset t lam
  parts_pos hp := by
    have hc := Multiset.count_pos.mpr hp; rw [count_liYeeBlockMultiset] at hc
    split_ifs at hc with h; · exact h.1
    · omega
  parts_color hp := by
    have hc := Multiset.count_pos.mpr hp; rw [count_liYeeBlockMultiset] at hc
    split_ifs at hc with h; · exact h.2
    · omega
  parts_sum := sum_liYeeBlockMultiset_fst ht lam

/-- **Block-difference bijection** sending `lam` to `Λ` with
`lam.rowLen (b * t + c) - lam.rowLen (b * t + c + 1)` copies of `(b + 1, c)`. -/
def liYeeBlockEquiv (t : ℕ) (ht : 1 ≤ t) :
    _root_.YoungDiagram ≃ Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n where
  toFun lam := ⟨YoungDiagram.schmidtWeight t 1 lam, liYeeBlockPartition t ht lam⟩
  invFun x := (colorConjugateEquiv t 1 ht le_rfl).symm (⟨⊥, by simp⟩, x)
  left_inv lam := by
    dsimp only
    have hsigma : (⟨YoungDiagram.schmidtWeight t 1 lam, liYeeBlockPartition t ht lam⟩ :
        Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n) =
        (colorConjugateEquiv t 1 ht le_rfl lam).2 :=
      sigma_coloredPartition_ext (coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht lam).symm
    have hν : (⟨⊥, by simp⟩ : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 1 - 1 }) =
        (colorConjugateEquiv t 1 ht le_rfl lam).1 := by
      ext1; symm; refine _root_.YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [_root_.YoungDiagram.rowLen_bot]
      exact _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le
        ((colorConjugateEquiv t 1 ht le_rfl lam).1.2.trans (Nat.zero_le i))
    rw [hsigma, hν]; exact (colorConjugateEquiv t 1 ht le_rfl).left_inv lam
  right_inv x := by
    dsimp only; let lam := (colorConjugateEquiv t 1 ht le_rfl).symm (⟨⊥, by simp⟩, x)
    have hsigma : (⟨YoungDiagram.schmidtWeight t 1 lam, liYeeBlockPartition t ht lam⟩ :
        Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n) =
        (colorConjugateEquiv t 1 ht le_rfl lam).2 :=
      sigma_coloredPartition_ext (coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht lam).symm
    exact hsigma.trans (congrArg (fun p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 1 - 1 } ×
      Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n ↦ p.2)
      ((colorConjugateEquiv t 1 ht le_rfl).apply_symm_apply (⟨⊥, by simp⟩, x)))

@[simp] theorem liYeeBlockEquiv_fst (t : ℕ) (ht : 1 ≤ t) (lam : _root_.YoungDiagram) :
    (liYeeBlockEquiv t ht lam).1 = YoungDiagram.schmidtWeight t 1 lam := by rfl
@[simp] theorem liYeeBlockEquiv_snd_parts (t : ℕ) (ht : 1 ≤ t) (lam : _root_.YoungDiagram) :
    (liYeeBlockEquiv t ht lam).2.parts = liYeeBlockMultiset t lam := by rfl

/-- Under `liYeeBlockEquiv t ht`, `lam.colLen 0 = (s - 1) * t + (j + 1)` (`1 ≤ s`, `j < t`) holds
iff the largest part size is `s` and the largest color on a part of size `s` is `j`. -/
theorem colLen_zero_eq_iff_liYeeBlockEquiv {t : ℕ} (ht : 1 ≤ t) (lam : _root_.YoungDiagram)
    {s j : ℕ} (hs : 1 ≤ s) (hj : j < t) :
    lam.colLen 0 = (s - 1) * t + (j + 1) ↔
      ColoredPartition.maxPartSize (liYeeBlockEquiv t ht lam).2 = s ∧
        ColoredPartition.maxColorAtMaxPart (liYeeBlockEquiv t ht lam).2 = j := by
  let Λ := (liYeeBlockEquiv t ht lam).2
  have hparts : Λ.parts = (colorConjugateParts t 1 lam : Multiset (ℕ × ℕ)) :=
    (coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht lam).symm
  rcases Nat.eq_zero_or_pos (lam.colLen 0) with hcol0 | hcol_pos
  · have hrow0 := _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (i := 0) hcol0.le
    have hempty : Λ.parts = 0 := by simp [hparts, colorConjugateParts, hrow0]
    have hmax0 : ColoredPartition.maxPartSize Λ = 0 := by
      rw [ColoredPartition.maxPartSize_def, hempty]; simp
    rw [hcol0, hmax0]; omega
  · have hrow_pos : 0 < lam.rowLen 0 :=
      _root_.YoungDiagram.mem_iff_lt_rowLen.mp (_root_.YoungDiagram.mem_iff_lt_colLen.mpr hcol_pos)
    let p₀ := colToColoredPart t (lam.colLen 0)
    have hp₀_mem : p₀ ∈ Λ.parts := by
      rw [hparts, Multiset.mem_coe, colorConjugateParts, List.mem_map]
      exact ⟨0, List.mem_range.mpr hrow_pos, by simp [p₀]⟩
    have hp₀_dom : ∀ p ∈ Λ.parts, p.1 < p₀.1 ∨ (p₀.1 = p.1 ∧ p.2 ≤ p₀.2) := fun p hp ↦ by
      rw [hparts, Multiset.mem_coe, colorConjugateParts, List.mem_map] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hk_pos : 1 ≤ lam.colLen k := _root_.YoungDiagram.mem_iff_lt_colLen.mp
        (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr (List.mem_range.mp hk))
      rw [Nat.sub_self, Nat.sub_zero,
        ← coloredPartToCol_le_iff (colToColoredPart_pos _ _) (colToColoredPart_color_lt ht _)
          (colToColoredPart_pos _ _) (colToColoredPart_color_lt ht _),
        coloredPartToCol_colToColoredPart t hk_pos, coloredPartToCol_colToColoredPart t hcol_pos]
      exact lam.colLen_anti 0 k (Nat.zero_le k)
    have hmax_sz : ColoredPartition.maxPartSize Λ = p₀.1 := by
      rw [ColoredPartition.maxPartSize_def]; refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm)
        have := hp₀_dom p hp; dsimp [id]; omega
      · exact Finset.le_sup (f := id)
          (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem Prod.fst hp₀_mem))
    have hmax_col : ColoredPartition.maxColorAtMaxPart Λ = p₀.2 := by
      rw [ColoredPartition.maxColorAtMaxPart_def, hmax_sz]
      refine le_antisymm (Finset.sup_le fun c hc ↦ ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hc)
        obtain ⟨hpΛ, hp1⟩ := Multiset.mem_filter.mp hp; have := hp₀_dom p hpΛ; dsimp [id]; omega
      · exact Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨p₀, Multiset.mem_filter.mpr ⟨hp₀_mem, rfl⟩, rfl⟩))
    rw [hmax_sz, hmax_col]; constructor
    · intro hcol; have hp : p₀ = (s, j) := by
        dsimp [p₀]; rw [hcol]; exact colToColoredPart_coloredPartToCol (p := (s, j)) hs hj
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨rfl, rfl⟩; exact (coloredPartToCol_colToColoredPart t hcol_pos).symm

private lemma maxPart_eq_of_parts_eq {α : ℕ → ℕ} {n₁ n₂ : ℕ}
    {Λ₁ : Combinatorics.ColoredPartition α n₁} {Λ₂ : Combinatorics.ColoredPartition α n₂}
    (h : Λ₁.parts = Λ₂.parts) :
    ColoredPartition.maxPartSize Λ₁ = ColoredPartition.maxPartSize Λ₂ ∧
      ColoredPartition.maxColorAtMaxPart Λ₁ = ColoredPartition.maxColorAtMaxPart Λ₂ := by
  have hsz : ColoredPartition.maxPartSize Λ₁ = ColoredPartition.maxPartSize Λ₂ := by
    rw [ColoredPartition.maxPartSize_def, ColoredPartition.maxPartSize_def, h]
  refine ⟨hsz, ?_⟩
  rw [ColoredPartition.maxColorAtMaxPart_def, ColoredPartition.maxColorAtMaxPart_def, hsz, h]

/-- Explicit Li–Yee bijection composing `liYeeBlockEquiv` with `ColoredPartition.conjColorwise`. -/
def liYeeEquiv {t : ℕ} (ht : 1 ≤ t) {s j : ℕ} (hs : 1 ≤ s) (hj : j < t) :
    (n : ℕ) →
    { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } ≃
    { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n //
      ColoredPartition.maxColorCount Λ = s ∧ ColoredPartition.largestMaxColor Λ = j }
  | 0 =>
      let hL : ∀ x : { lam : _root_.YoungDiagram //
          lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = 0 }, False :=
        fun ⟨lam, _, _⟩ ↦ by
          have hrow : 0 < lam.rowLen 0 := _root_.YoungDiagram.mem_iff_lt_rowLen.mp
            (_root_.YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
          have hsch := YoungDiagram.schmidtWeight_one_eq_rowLen_zero_add ht lam; omega
      let hR : ∀ y : { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) 0 //
          ColoredPartition.maxColorCount Λ = s ∧ ColoredPartition.largestMaxColor Λ = j }, False :=
        fun ⟨Λ, hmax, _⟩ ↦ by
          rw [Combinatorics.ColoredPartition.eq_empty Λ, ColoredPartition.maxColorCount_empty]
            at hmax; omega
      ⟨fun x ↦ (hL x).elim, fun y ↦ (hR y).elim, fun x ↦ (hL x).elim, fun y ↦ (hR y).elim⟩
  | n + 1 =>
      let hn : 0 < n + 1 := Nat.succ_pos n
      { toFun := fun ⟨lam, hcol, hsch⟩ ↦
          let hcast : (liYeeBlockEquiv t ht lam).1 = n + 1 :=
            (liYeeBlockEquiv_fst t ht lam).trans hsch
          let Λ₀ := (liYeeBlockEquiv t ht lam).2.cast hcast
          ⟨ColoredPartition.conjColorwise Λ₀, by
            obtain ⟨hsz, hcl⟩ :=
              maxPart_eq_of_parts_eq (Combinatorics.ColoredPartition.cast_parts hcast _)
            rw [ColoredPartition.maxColorCount_conjColorwise,
              ColoredPartition.largestMaxColor_conjColorwise hn, hsz, hcl]
            exact (colLen_zero_eq_iff_liYeeBlockEquiv ht lam hs hj).mp hcol⟩
        invFun := fun ⟨Λ, hmax, hcol_max⟩ ↦
          let Λ' := ColoredPartition.conjColorwise Λ
          let lam := (liYeeBlockEquiv t ht).symm ⟨n + 1, Λ'⟩
          have himg := (liYeeBlockEquiv t ht).apply_symm_apply ⟨n + 1, Λ'⟩
          ⟨lam, by
            have hsch := (liYeeBlockEquiv_fst t ht lam).symm.trans (congrArg Sigma.fst himg)
            obtain ⟨hsz, hcl⟩ := maxPart_eq_of_parts_eq (congrArg
              (fun x : Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ x.2.parts) himg)
            refine ⟨(colLen_zero_eq_iff_liYeeBlockEquiv ht lam hs hj).mpr ?_, hsch⟩
            rw [hsz, hcl, ColoredPartition.maxPartSize_conjColorwise,
              ColoredPartition.maxColorAtMaxPart_conjColorwise hn]; exact ⟨hmax, hcol_max⟩⟩
        left_inv := fun ⟨lam, _, hsch⟩ ↦ Subtype.ext <| by
          dsimp only; rw [ColoredPartition.conjColorwise_involutive]
          have hsigma : (⟨n + 1, (liYeeBlockEquiv t ht lam).2.cast
                ((liYeeBlockEquiv_fst t ht lam).trans hsch)⟩ :
              Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m) = liYeeBlockEquiv t ht lam :=
            sigma_coloredPartition_ext (Combinatorics.ColoredPartition.cast_parts
              ((liYeeBlockEquiv_fst t ht lam).trans hsch) _)
          rw [hsigma]; exact (liYeeBlockEquiv t ht).left_inv lam
        right_inv := fun ⟨Λ, _, _⟩ ↦ Subtype.ext <| by
          dsimp only
          let lam := (liYeeBlockEquiv t ht).symm ⟨n + 1, ColoredPartition.conjColorwise Λ⟩
          have himg := (liYeeBlockEquiv t ht).apply_symm_apply
            ⟨n + 1, ColoredPartition.conjColorwise Λ⟩
          have hcast : ∀ h : (liYeeBlockEquiv t ht lam).1 = n + 1,
              (liYeeBlockEquiv t ht lam).2.cast h = ColoredPartition.conjColorwise Λ := by
            intro h; ext1; rw [Combinatorics.ColoredPartition.cast_parts]
            exact congrArg (fun x : Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦
              x.2.parts) himg
          rw [hcast _, ColoredPartition.conjColorwise_involutive] }

/-- Finiteness of the Young-diagram subtype in `li_yee_card_eq`. -/
theorem finite_liYeeLHS {t s j : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) (hj : j < t) (n : ℕ) :
    Finite { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } :=
  Finite.of_equiv _ (liYeeEquiv ht hs hj n).symm

/-- **Theorem (Li–Yee)**: the number of partitions `λ` with `(s - 1) * t + (j + 1)` parts (`1 ≤ s`,
`0 ≤ j < t`, corresponding to `1`-based color `j + 1`) and `(t, 1)`-Schmidt weight `n` equals the
number of `t`-colored partitions of `n` whose maximum color multiplicity is `s` and whose largest
color achieving multiplicity `s` is `j`. -/
theorem li_yee_card_eq {t : ℕ} (ht : 1 ≤ t) {s j : ℕ} (hs : 1 ≤ s) (hj : j < t) (n : ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } =
    Nat.card { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n //
      ColoredPartition.maxColorCount Λ = s ∧ ColoredPartition.largestMaxColor Λ = j } :=
  Nat.card_congr (liYeeEquiv ht hs hj n)

/-- `Fintype.card` formulation of the Li–Yee theorem. -/
theorem li_yee_fintype_card_eq {t : ℕ} (ht : 1 ≤ t) {s j : ℕ} (hs : 1 ≤ s)
    (hj : j < t) (n : ℕ)
    [Fintype { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n }] :
    Fintype.card { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } =
    Fintype.card { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n //
      ColoredPartition.maxColorCount Λ = s ∧ ColoredPartition.largestMaxColor Λ = j } :=
  Fintype.card_congr (liYeeEquiv ht hs hj n)

/-- Concrete verification comparing $\mathrm{C}_{3,1}$ and the Li–Yee map on
`λ = (4, 4, 3, 3, 3, 3)`: `colorConjugateEquiv` produces `(2³, 2³, 2³, 1²)` (`0`-based colors
`[(2, 2), (2, 2), (2, 2), (1, 1)]`), whereas colorwise conjugation yields `maxPartSize = 3` and
color counts `(0, 1, 2)` corresponding to `(3³, 3³, 1²)`. -/
theorem colorConjugate_vs_liYee_example :
    let lam := _root_.YoungDiagram.ofRowLensFin ![4, 4, 3, 3, 3, 3] (by decide)
    let μ := (colorConjugateEquiv 3 1 (by decide) (by decide) lam).2.2
    let Λ' := ColoredPartition.conjColorwise (liYeeBlockEquiv 3 (by decide) lam).2
    ColoredPartition.sortedParts μ = [(2, 2), (2, 2), (2, 2), (1, 1)] ∧
      ColoredPartition.maxPartSize Λ' = 3 ∧ ColoredPartition.colorCount Λ' 2 = 2 ∧
      ColoredPartition.colorCount Λ' 1 = 1 ∧ ColoredPartition.colorCount Λ' 0 = 0 := by
  intro lam μ Λ'
  have hcol : ∀ j : Fin 4, lam.colLen j.1 = (![6, 6, 6, 2] : Fin 4 → ℕ) j := by
    have hfin : ∀ (j : Fin 4) (i' : Fin 6),
        j.1 < (![4, 4, 3, 3, 3, 3] : Fin 6 → ℕ) i' ↔
          i'.1 < (![6, 6, 6, 2] : Fin 4 → ℕ) j := by decide
    intro j; refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← _root_.YoungDiagram.mem_iff_lt_colLen, _root_.YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < 6
    · rw [_root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]; exact hfin j ⟨i, hi⟩
    · rw [_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
      have : (![6, 6, 6, 2] : Fin 4 → ℕ) j ≤ 6 := by fin_cases j <;> decide
      omega
  have hrow0 : lam.rowLen 0 = 4 :=
    _root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 6)
  have hsort : ColoredPartition.sortedParts μ = [(2, 2), (2, 2), (2, 2), (1, 1)] := by
    change ColoredPartition.sortedParts
      (colorConjugatePartition 3 1 (by decide) (by decide) lam) = _
    rw [sortedParts_colorConjugatePartition]
    have hc0 : lam.colLen 0 = 6 := hcol 0; have hc1 : lam.colLen 1 = 6 := hcol 1
    have hc2 : lam.colLen 2 = 6 := hcol 2; have hc3 : lam.colLen 3 = 2 := hcol 3
    simp [colorConjugateParts, hrow0, List.range_succ, hc0, hc1, hc2, hc3, colToColoredPart]
  have hparts : (liYeeBlockEquiv 3 (by decide) lam).2.parts =
      ([(2, 2), (2, 2), (2, 2), (1, 1)] : Multiset (ℕ × ℕ)) := by
    rw [liYeeBlockEquiv_snd_parts, ← coe_colorConjugateParts_one_eq_liYeeBlockMultiset (by decide)]
    have hcoe := congrArg (fun L : List (ℕ × ℕ) ↦ (L : Multiset (ℕ × ℕ))) hsort
    rwa [ColoredPartition.coe_sortedParts] at hcoe
  refine ⟨hsort, ?_, ?_, ?_, ?_⟩
  · rw [ColoredPartition.maxPartSize_conjColorwise, ColoredPartition.maxColorCount_def]
    have hc : ∀ c ∈ Finset.range 3,
        ColoredPartition.colorCount (liYeeBlockEquiv 3 (by decide) lam).2 c =
          if c = 2 then 3 else if c = 1 then 1 else 0 := by
      intro c hc_mem; rw [ColoredPartition.colorCount_def, hparts]; fin_cases hc_mem <;> decide
    rw [Finset.sup_congr rfl hc]; decide
  all_goals
    rw [ColoredPartition.colorCount_conjColorwise, Nat.Partition.largestPart_def,
      ColoredPartition.colorSlice_parts, hparts]; decide

/-- Count of color `c < t` in `(liYeeBlockEquiv t ht lam).2` equals `colorDiffCount t 1 lam c`. -/
theorem colorCount_liYeeBlockEquiv {t : ℕ} (ht : 1 ≤ t) (lam : _root_.YoungDiagram)
    {c : ℕ} (hc : c < t) :
    ColoredPartition.colorCount (liYeeBlockEquiv t ht lam).2 c = colorDiffCount t 1 lam c := by
  rw [ColoredPartition.colorCount_def, liYeeBlockEquiv_snd_parts]
  exact card_filter_liYeeBlockMultiset_snd t lam hc

private def liYeeBlockFiberEquiv {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    { lam : _root_.YoungDiagram // YoungDiagram.schmidtWeight t 1 lam = n } ≃
      Combinatorics.ColoredPartition (fun _ ↦ t) n where
  toFun x := (liYeeBlockEquiv t ht x.1).2.cast ((liYeeBlockEquiv_fst t ht x.1).trans x.2)
  invFun Λ := let lam := (liYeeBlockEquiv t ht).symm ⟨n, Λ⟩
    ⟨lam, (liYeeBlockEquiv_fst t ht lam).symm.trans
      (congrArg Sigma.fst ((liYeeBlockEquiv t ht).apply_symm_apply ⟨n, Λ⟩))⟩
  left_inv x := Subtype.ext <| by
    have hσ : (⟨n, (liYeeBlockEquiv t ht x.1).2.cast
          ((liYeeBlockEquiv_fst t ht x.1).trans x.2)⟩ :
        Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m) = liYeeBlockEquiv t ht x.1 :=
      sigma_coloredPartition_ext
        (Combinatorics.ColoredPartition.cast_parts ((liYeeBlockEquiv_fst t ht x.1).trans x.2) _)
    dsimp only; rw [hσ]; exact (liYeeBlockEquiv t ht).left_inv x.1
  right_inv Λ := by
    ext1; rw [Combinatorics.ColoredPartition.cast_parts]
    exact congrArg (fun x : Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ x.2.parts)
      ((liYeeBlockEquiv t ht).apply_symm_apply ⟨n, Λ⟩)

/-- Genuine-carrier counterexample showing that omitting the weight condition `|μ| = n` in the
refined color-conjugate theorem makes the right-hand side infinite at `t = 1, r = 1, k₁ = k_r = 1,
n = 1, c₁ = 1`, whereas the left-hand side has cardinality `1`. -/
theorem colorConjugate_unsized_erratum_counterexample :
    Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = 1 ∧ lam.rowLen 0 = 1 ∧
        YoungDiagram.schmidtWeight 1 1 lam = 1 ∧
        ∀ i : Fin 1, colorDiffCount 1 1 lam i.1 = (![1] : Fin 1 → ℕ) i } = 1 ∧
    Infinite { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 0 } ×
        (Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ 1) m) //
      (p.1.1.rowLen 0 : ℤ) = (1 : ℤ) - (1 : ℤ) ∧
        p.2.2.parts.card = 1 ∧
        ∀ i : Fin 1, ColoredPartition.colorCount p.2.2 i.1 = (![1] : Fin 1 → ℕ) i } := by
  let mkP (m : ℕ) : Combinatorics.ColoredPartition (fun _ ↦ 1) (m + 1) :=
    { parts := {(m + 1, 0)}, parts_pos := by simp, parts_color := by simp, parts_sum := by simp }
  refine ⟨?_, ?_⟩
  · rw [color_conjugate_card_eq (t := 1) (r := 1) (by decide) (by decide) 1 1 1 ![1]]
    refine @Nat.card_unique _ ⟨⟨(⟨⊥, by simp⟩, mkP 0), by simp, by simp [mkP], fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i; rw [ColoredPartition.colorCount_def]; decide⟩⟩
      ⟨fun ⟨⟨ν₁, μ₁⟩, _, hc₁, _⟩ ⟨⟨ν₂, μ₂⟩, _, hc₂, _⟩ ↦ Subtype.ext <| Prod.ext
        (Subtype.ext <| _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ by
          rw [_root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (ν₁.2.trans (Nat.zero_le i)),
            _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (ν₂.2.trans (Nat.zero_le i))])
        (Combinatorics.ColoredPartition.ext <| by
          have hrep : ∀ μ : Combinatorics.ColoredPartition (fun _ ↦ 1) 1,
              μ.parts = Multiset.replicate μ.parts.card (1, 0) := fun μ ↦
            Multiset.eq_replicate_card.mpr fun p hp ↦ by
              have := μ.parts_pos hp; have := μ.le_of_mem_parts hp
              have := μ.parts_color hp; exact Prod.ext (by omega) (by omega)
          rw [hrep μ₁, hrep μ₂, hc₁, hc₂])⟩
  · refine Infinite.of_injective (fun m : ℕ ↦
      ⟨(⟨⊥, by simp⟩, ⟨m + 1, mkP m⟩), by simp, by simp [mkP], fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        rw [ColoredPartition.colorCount_def, Multiset.filter_eq_self.mpr fun p hp ↦ by
          simp only [mkP, Multiset.mem_singleton] at hp; rw [hp]; rfl]; simp [mkP]⟩)
      fun m₁ m₂ h ↦ by have hm := congrArg (fun x ↦ x.1.2.1) h; dsimp at hm; omega

/-- Partitions of `(t, 1)`-Schmidt weight `n` are equinumerous with `t`-colored partitions of
`n`. -/
theorem schmidt_t_colored_card_eq {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    Nat.card { lam : _root_.YoungDiagram // YoungDiagram.schmidtWeight t 1 lam = n } =
      Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ t) n) :=
  (Nat.card_congr (liYeeBlockFiberEquiv ht n)).trans Nat.card_eq_fintype_card

/-- Direct `r = 1` color-conjugate equivalence placing partitions with `(s - 1) * t + (j + 1)`
parts (`1 ≤ s`, `j < t`) and `(t, 1)`-Schmidt weight `n` in bijection with `t`-colored partitions
of `n` whose largest part size is `s` and whose largest color on a part of size `s` is `j`. -/
def colorConjugateROneEquiv {t : ℕ} (ht : 1 ≤ t) {s j : ℕ} (hs : 1 ≤ s) (hj : j < t) (n : ℕ) :
    { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } ≃
    { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n //
      ColoredPartition.maxPartSize Λ = s ∧ ColoredPartition.maxColorAtMaxPart Λ = j } where
  toFun := fun ⟨lam, hcol, hsch⟩ ↦
    let hcast : (colorConjugateEquiv t 1 ht le_rfl lam).2.1 = n :=
      (colorConjugateEquiv_snd_fst t 1 ht le_rfl lam).trans hsch
    ⟨(colorConjugateEquiv t 1 ht le_rfl lam).2.2.cast hcast, by
      have hparts : ((colorConjugateEquiv t 1 ht le_rfl lam).2.2.cast hcast).parts =
          (liYeeBlockEquiv t ht lam).2.parts :=
        (Combinatorics.ColoredPartition.cast_parts hcast _).trans
          (coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht lam)
      obtain ⟨hsz, hcl⟩ := maxPart_eq_of_parts_eq hparts
      rw [hsz, hcl]; exact (colLen_zero_eq_iff_liYeeBlockEquiv ht lam hs hj).mp hcol⟩
  invFun := fun ⟨Λ, hsz, hcl⟩ ↦
    let lam := (colorConjugateEquiv t 1 ht le_rfl).symm (⟨⊥, by simp⟩, ⟨n, Λ⟩)
    have himg := (colorConjugateEquiv t 1 ht le_rfl).apply_symm_apply (⟨⊥, by simp⟩, ⟨n, Λ⟩)
    ⟨lam, by
      have hsch : YoungDiagram.schmidtWeight t 1 lam = n :=
        (colorConjugateEquiv_snd_fst t 1 ht le_rfl lam).symm.trans (congrArg
          (fun p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 1 - 1 } ×
            Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ p.2.1) himg)
      have hparts : (liYeeBlockEquiv t ht lam).2.parts = Λ.parts := by
        rw [liYeeBlockEquiv_snd_parts, ← coe_colorConjugateParts_one_eq_liYeeBlockMultiset ht lam]
        exact congrArg (fun p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 1 - 1 } ×
          Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ p.2.2.parts) himg
      obtain ⟨hsz', hcl'⟩ := maxPart_eq_of_parts_eq hparts
      refine ⟨(colLen_zero_eq_iff_liYeeBlockEquiv ht lam hs hj).mpr ?_, hsch⟩
      rw [hsz', hcl']; exact ⟨hsz, hcl⟩⟩
  left_inv := fun ⟨lam, _, hsch⟩ ↦ Subtype.ext <| by
    dsimp only
    have hσ : (⟨n, (colorConjugateEquiv t 1 ht le_rfl lam).2.2.cast
          ((colorConjugateEquiv_snd_fst t 1 ht le_rfl lam).trans hsch)⟩ :
        Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m) =
        (colorConjugateEquiv t 1 ht le_rfl lam).2 :=
      sigma_coloredPartition_ext (Combinatorics.ColoredPartition.cast_parts
        ((colorConjugateEquiv_snd_fst t 1 ht le_rfl lam).trans hsch) _)
    have hν : (⟨⊥, by simp⟩ : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 1 - 1 }) =
        (colorConjugateEquiv t 1 ht le_rfl lam).1 :=
      Subtype.ext <| (_root_.YoungDiagram.rowLen_injective <| funext fun i ↦ by
        rw [_root_.YoungDiagram.rowLen_bot]
        exact _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((colorConjugateEquiv t 1 ht le_rfl lam).1.2.trans (Nat.zero_le i))).symm
    rw [hσ, hν]; exact (colorConjugateEquiv t 1 ht le_rfl).left_inv lam
  right_inv := fun ⟨Λ, _, _⟩ ↦ Subtype.ext <| by
    dsimp only
    let lam := (colorConjugateEquiv t 1 ht le_rfl).symm (⟨⊥, by simp⟩, ⟨n, Λ⟩)
    have himg := (colorConjugateEquiv t 1 ht le_rfl).apply_symm_apply (⟨⊥, by simp⟩, ⟨n, Λ⟩)
    have hcast : ∀ h : (colorConjugateEquiv t 1 ht le_rfl lam).2.1 = n,
        (colorConjugateEquiv t 1 ht le_rfl lam).2.2.cast h = Λ := fun h ↦ by
      ext1; rw [Combinatorics.ColoredPartition.cast_parts]
      exact congrArg (fun p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 1 - 1 } ×
        Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ p.2.2.parts) himg
    exact hcast _

/-- Partitions with `(s - 1) * t + (j + 1)` parts (`1 ≤ s`, `j < t`) and `(t, 1)`-Schmidt weight
`n` are equinumerous with `t`-colored partitions of `n` whose largest part size is `s` and whose
largest color on a part of size `s` is `j`. -/
theorem color_conjugate_r_one_card_eq {t : ℕ} (ht : 1 ≤ t) {s j : ℕ} (hs : 1 ≤ s)
    (hj : j < t) (n : ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } =
    Nat.card { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n //
      ColoredPartition.maxPartSize Λ = s ∧ ColoredPartition.maxColorAtMaxPart Λ = j } := by
  let e₀ : { lam : _root_.YoungDiagram //
      lam.colLen 0 = (s - 1) * t + (j + 1) ∧ YoungDiagram.schmidtWeight t 1 lam = n } ≃
      { x : { lam : _root_.YoungDiagram // YoungDiagram.schmidtWeight t 1 lam = n } //
        x.1.colLen 0 = (s - 1) * t + (j + 1) } :=
    ⟨fun ⟨lam, h1, h2⟩ ↦ ⟨⟨lam, h2⟩, h1⟩, fun ⟨⟨lam, h2⟩, h1⟩ ↦ ⟨lam, h1, h2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Nat.card_congr (e₀.trans (Equiv.subtypeEquiv (liYeeBlockFiberEquiv ht n) fun x ↦ ?_))
  obtain ⟨hsz, hcl⟩ := maxPart_eq_of_parts_eq (Combinatorics.ColoredPartition.cast_parts
    ((liYeeBlockEquiv_fst t ht x.1).trans x.2) (liYeeBlockEquiv t ht x.1).2)
  have hcoe : liYeeBlockFiberEquiv ht n x =
      (liYeeBlockEquiv t ht x.1).2.cast ((liYeeBlockEquiv_fst t ht x.1).trans x.2) := rfl
  rw [hcoe, hsz, hcl]; exact colLen_zero_eq_iff_liYeeBlockEquiv ht x.1 hs hj

/-- Integer-indexed form of the Li–Yee theorem valid for all `s : ℕ` and `j < t`. -/
theorem li_yee_card_eq_int {t : ℕ} (ht : 1 ≤ t) (s : ℕ) {j : ℕ} (hj : j < t) (n : ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      (lam.colLen 0 : ℤ) = ((s : ℤ) - 1) * (t : ℤ) + ((j : ℤ) + 1) ∧
        YoungDiagram.schmidtWeight t 1 lam = n } =
    Nat.card { Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n //
      ColoredPartition.maxColorCount Λ = s ∧ ColoredPartition.largestMaxColor Λ = j } := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hmax0 : ∀ {Λ : Combinatorics.ColoredPartition (fun _ ↦ t) n},
        ColoredPartition.maxColorCount Λ = 0 →
        Λ.parts = 0 ∧ n = 0 ∧ ColoredPartition.largestMaxColor Λ = t - 1 := fun {Λ} hmax ↦ by
      have hcnt0 : ∀ c ∈ Finset.range t, ColoredPartition.colorCount Λ c = 0 := fun c hc ↦
        Nat.eq_zero_of_le_zero ((ColoredPartition.maxColorCount_def Λ ▸ hmax) ▸
          Finset.le_sup (f := ColoredPartition.colorCount Λ) hc)
      have hparts0 : Λ.parts = 0 := Multiset.card_eq_zero.mp <| by
        rw [← ColoredPartition.sum_colorCount_const Λ]; exact Finset.sum_eq_zero hcnt0
      refine ⟨hparts0, by rw [← Λ.parts_sum, hparts0, Multiset.map_zero, Multiset.sum_zero], ?_⟩
      rw [ColoredPartition.largestMaxColor_def,
        Finset.filter_true_of_mem fun c hc ↦ by rw [hcnt0 c hc, hmax]]
      exact le_antisymm (Finset.sup_le fun c hc ↦ Nat.le_pred_of_lt (Finset.mem_range.mp hc))
        (Finset.le_sup (f := id) (Finset.mem_range.mpr (Nat.sub_lt ht Nat.one_pos)))
    by_cases hjt : j = t - 1
    · subst hjt
      have ht_int : (((0 : ℕ) : ℤ) - 1) * (t : ℤ) + (((t - 1 : ℕ) : ℤ) + 1) = 0 := by
        rw [Nat.cast_zero, Nat.cast_sub ht]; ring
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [@Nat.card_unique _
            ⟨⟨⊥, by rw [_root_.YoungDiagram.colLen_bot, Nat.cast_zero]; exact ht_int.symm, by simp⟩⟩
            ⟨fun ⟨_, hc₁, _⟩ ⟨_, hc₂, _⟩ ↦ Subtype.ext <| _root_.YoungDiagram.rowLen_injective <|
              funext fun i ↦ by
                rw [ht_int, Nat.cast_eq_zero] at hc₁ hc₂
                rw [_root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hc₁.le.trans (Nat.zero_le i)),
                  _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hc₂.le.trans (Nat.zero_le i))]⟩,
          @Nat.card_unique _ ⟨⟨Combinatorics.ColoredPartition.empty (fun _ ↦ t),
              ColoredPartition.maxColorCount_empty t,
              (hmax0 (ColoredPartition.maxColorCount_empty t)).2.2⟩⟩
            ⟨fun ⟨Λ₁, _⟩ ⟨Λ₂, _⟩ ↦ Subtype.ext <| (Combinatorics.ColoredPartition.eq_empty Λ₁).trans
              (Combinatorics.ColoredPartition.eq_empty Λ₂).symm⟩]
      · rw [@Nat.card_of_isEmpty _ ⟨fun ⟨lam, hcol, hsch⟩ ↦ by
            rw [ht_int, Nat.cast_eq_zero] at hcol
            have := YoungDiagram.schmidtWeight_eq_zero_of_colLen_lt (t := t) (r := 1)
              (by omega : lam.colLen 0 < 1); omega⟩,
          @Nat.card_of_isEmpty _ ⟨fun ⟨Λ, hmax, _⟩ ↦ by have := (hmax0 hmax).2.1; omega⟩]
    · rw [@Nat.card_of_isEmpty _ ⟨fun ⟨lam, hcol, _⟩ ↦ by
          rw [Nat.cast_zero, zero_sub, neg_one_mul] at hcol; omega⟩,
        @Nat.card_of_isEmpty _ ⟨fun ⟨Λ, hmax, hlg⟩ ↦ hjt (hlg.symm.trans (hmax0 hmax).2.2)⟩]
  · have hcast : ((s : ℤ) - 1) * (t : ℤ) + ((j : ℤ) + 1) = (((s - 1) * t + (j + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    rw [← li_yee_card_eq ht hs hj n]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun lam ↦ by rw [hcast, Nat.cast_inj])

/-- Non-degenerate joint-hypothesis witness for `color_conjugate_card_eq` on the `(t, r) = (3, 4)`
worked example (`λ = (9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1)`, `k₁ = 9`, `k_r = 5`, `n = 11`,
`c = (2, 2, 1)`). -/
theorem color_conjugate_nonvacuity_example :
    (1 ≤ 3 ∧ 1 ≤ 4 ∧ 5 ≤ 9) ∧
    0 < Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = 9 ∧ lam.rowLen (4 - 1) = 5 ∧
        YoungDiagram.schmidtWeight 3 4 lam = 11 ∧
        ∀ i : Fin 3, colorDiffCount 3 4 lam i.1 = (![2, 2, 1] : Fin 3 → ℕ) i } ∧
    0 < Nat.card { p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ 4 - 1 } ×
        Combinatorics.ColoredPartition (fun _ ↦ 3) 11 //
      (p.1.1.rowLen 0 : ℤ) = (9 : ℤ) - (5 : ℤ) ∧
        p.2.parts.card = 5 ∧
        ∀ i : Fin 3, ColoredPartition.colorCount p.2 i.1 = (![2, 2, 1] : Fin 3 → ℕ) i } := by
  let lam := _root_.YoungDiagram.ofRowLensFin ![9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1] (by decide)
  let res := colorConjugateEquiv 3 4 (by decide) (by decide) lam
  have hparts : res.2.2.parts =
      ([(3, 1), (3, 0), (2, 2), (2, 1), (1, 0)] : Multiset (ℕ × ℕ)) := by
    rw [← ColoredPartition.coe_sortedParts, colorConjugateEquiv_example.2]
  have hlhs : 0 < Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = 9 ∧ lam.rowLen (4 - 1) = 5 ∧
        YoungDiagram.schmidtWeight 3 4 lam = 11 ∧
        ∀ i : Fin 3, colorDiffCount 3 4 lam i.1 = (![2, 2, 1] : Fin 3 → ℕ) i } :=
    Nat.card_pos_iff.mpr ⟨⟨lam,
      _root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 11),
      _root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨3, by decide⟩ : Fin 11),
      by rw [← colorConjugateEquiv_snd_fst 3 4 (by decide) (by decide) lam,
        ← res.2.2.parts_sum, hparts]; decide,
      fun i ↦ by
        rw [← colorCount_colorConjugateEquiv 3 4 (by decide) (by decide) lam i.isLt,
          ColoredPartition.colorCount_def, hparts]; fin_cases i <;> decide⟩,
      finite_colorConjugateLHS (t := 3) (r := 4) (by decide) (by decide) 9 5 11 _⟩
  exact ⟨by decide, hlhs,
    (color_conjugate_card_eq (t := 3) (r := 4) (by decide) (by decide) 9 5 11 _).symm ▸ hlhs⟩

private lemma rOneExample_lhs_pos :
    0 < Nat.card { lam : _root_.YoungDiagram //
      lam.colLen 0 = (2 - 1) * 3 + (2 + 1) ∧ YoungDiagram.schmidtWeight 3 1 lam = 7 } := by
  let lam := _root_.YoungDiagram.ofRowLensFin ![4, 4, 3, 3, 3, 3] (by decide)
  have hparts : (colorConjugateEquiv 3 1 (by decide) (by decide) lam).2.2.parts =
      ([(2, 2), (2, 2), (2, 2), (1, 1)] : Multiset (ℕ × ℕ)) := by
    rw [← ColoredPartition.coe_sortedParts, colorConjugate_vs_liYee_example.1]
  exact Nat.card_pos_iff.mpr ⟨⟨lam,
    le_antisymm (_root_.YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      (_root_.YoungDiagram.mem_iff_lt_colLen.mp (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [_root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨5, by decide⟩ : Fin 6)]; decide))),
    by rw [← colorConjugateEquiv_snd_fst 3 1 (by decide) (by decide) lam,
      ← (colorConjugateEquiv 3 1 (by decide) (by decide) lam).2.2.parts_sum, hparts]; decide⟩,
    finite_liYeeLHS (t := 3) (s := 2) (j := 2) (by decide) (by decide) (by decide) 7⟩

/-- Non-degenerate joint-hypothesis witness for `color_conjugate_r_one_card_eq` at
`t = 3, s = 2, j = 2, n = 7` using `λ = (4, 4, 3, 3, 3, 3)`. -/
theorem color_conjugate_r_one_nonvacuity_example :
    (1 ≤ 3 ∧ 1 ≤ 2 ∧ 2 < 3) ∧
    0 < Nat.card { lam : _root_.YoungDiagram //
      lam.colLen 0 = (2 - 1) * 3 + (2 + 1) ∧ YoungDiagram.schmidtWeight 3 1 lam = 7 } ∧
    0 < Nat.card { Λ : Combinatorics.ColoredPartition (fun _ ↦ 3) 7 //
      ColoredPartition.maxPartSize Λ = 2 ∧ ColoredPartition.maxColorAtMaxPart Λ = 2 } :=
  ⟨by decide, rOneExample_lhs_pos,
    (color_conjugate_r_one_card_eq (t := 3) (s := 2) (j := 2)
      (by decide) (by decide) (by decide) 7).symm ▸ rOneExample_lhs_pos⟩

/-- Non-degenerate joint-hypothesis witness for `li_yee_card_eq` at `t = 3, s = 2, j = 2, n = 7`
using `λ = (4, 4, 3, 3, 3, 3)`. -/
theorem li_yee_nonvacuity_example :
    (1 ≤ 3 ∧ 1 ≤ 2 ∧ 2 < 3) ∧
    0 < Nat.card { lam : _root_.YoungDiagram //
      lam.colLen 0 = (2 - 1) * 3 + (2 + 1) ∧ YoungDiagram.schmidtWeight 3 1 lam = 7 } ∧
    0 < Nat.card { Λ : Combinatorics.ColoredPartition (fun _ ↦ 3) 7 //
      ColoredPartition.maxColorCount Λ = 2 ∧ ColoredPartition.largestMaxColor Λ = 2 } :=
  ⟨by decide, rOneExample_lhs_pos,
    (li_yee_card_eq (t := 3) (s := 2) (j := 2)
      (by decide) (by decide) (by decide) 7).symm ▸ rOneExample_lhs_pos⟩

end Papers.arxiv_2207_14586
