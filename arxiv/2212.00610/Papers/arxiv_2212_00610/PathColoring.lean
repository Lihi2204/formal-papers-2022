module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v2,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.CycleConcat
public import Papers.arxiv_2212_00610.Defs
public import Papers.arxiv_2212_00610.PathBlocksLarge

import Mathlib.Tactic

/-!
# Small-`n` Exact Path Coloring (`n ≤ pathThreshold t`)

Proves the small-`n` $t$-tone upper bound `(pathGraph n).IsTToneColorable t (pathBound t n)` for
`1 ≤ t` and `n ≤ pathThreshold t` (`isTToneColorable_pathGraph_small_n`) by pairing shared colors
across non-adjacent vertices `(j, i)` (`i - j - 1` shared colors) with vertex-private colors.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Binomial and Disjoint Triple-Set Cardinality Helpers -/

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.add_comm]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [choose_two_succ]
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel] at ih ⊢; linarith

private lemma choose_two_add_ge (a b : ℕ) : a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := by
  have ha := two_mul_choose_two a
  have hb := two_mul_choose_two b
  have hab := two_mul_choose_two (a + b)
  rcases a with _ | a' <;> rcases b with _ | b'
  · simp
  · simp
  · simp
  · simp only [Nat.add_sub_cancel] at ha hb
    rw [show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega] at hab
    nlinarith

private lemma sum_range_sub_one (k : ℕ) :
    ∑ j ∈ Finset.range k, (k - j - 1) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - k - 1 = 0 by omega, add_zero, choose_two_succ]
    have hcongr : ∑ j ∈ Finset.range k, (k + 1 - j - 1) =
        ∑ j ∈ Finset.range k, ((k - j - 1) + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; omega
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]

private lemma sum_Ico_sub_one (k n : ℕ) (hkn : k < n) :
    ∑ i ∈ Finset.Ico (k + 1) n, (i - k - 1) = (n - 1 - k).choose 2 := by
  rw [← sum_range_sub_one (n - 1 - k)]
  refine Finset.sum_bij (fun i _ ↦ n - 1 - i)
    (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega)
    (fun i₁ h1 i₂ h2 heq ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)

private lemma card_attach_filter {α : Type*} (U : Finset α) (P : α → Prop) [DecidablePred P] :
    (U.attach.filter fun c ↦ P c.val).card = (U.filter P).card := by
  classical
  have himg : (U.attach.filter fun c ↦ P c.val).image Subtype.val = U.filter P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, hP, hxy⟩ ↦ hxy ▸ ⟨hy, hP⟩, fun ⟨hx, hP⟩ ↦ ⟨⟨x, hx⟩, hP, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_image_triple (a b m : ℕ) :
    ((Finset.range m).image fun r ↦ (a, b, r)).card = m := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
    Finset.card_range]

private lemma card_biUnion_triple_fst (s : Finset ℕ) (b f : ℕ → ℕ) :
    (s.biUnion fun a ↦ (Finset.range (f a)).image fun r ↦ (a, b a, r)).card = ∑ a ∈ s, f a := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun a _ ↦ card_image_triple a (b a) (f a)
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      exact hne (congrArg Prod.fst h).symm

private lemma card_biUnion_triple_snd (s : Finset ℕ) (a f : ℕ → ℕ) :
    (s.biUnion fun b ↦ (Finset.range (f b)).image fun r ↦ (a b, b, r)).card = ∑ b ∈ s, f b := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ ↦ card_image_triple (a b) b (f b)
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      exact hne (congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) h).symm

/-! ### 2. Exact Small-`n` Path Coloring (`n ≤ pathThreshold t`) -/

/-- Exact $t$-tone upper bound for short paths `pathGraph n` with `n ≤ pathThreshold t` and
`1 ≤ t`. -/
theorem isTToneColorable_pathGraph_small_n {t n : ℕ} (ht : 1 ≤ t)
    (hn : n ≤ pathThreshold t) :
    (pathGraph n).IsTToneColorable t (pathBound t n) := by
  classical
  rcases n with _ | n'
  · rw [pathBound_zero]
    exact ⟨Fin.elim0, fun v ↦ Fin.elim0 v, fun u ↦ Fin.elim0 u⟩
  · set n := n' + 1
    have hlt_t : (n - 1).choose 2 < t :=
      lt_of_le_of_lt (Nat.choose_le_choose 2 (by omega)) (choose_two_pathThreshold_lt ht)
    let privCnt (k : ℕ) : ℕ := t - k.choose 2 - (n - 1 - k).choose 2
    let Ush : Finset (ℕ × ℕ × ℕ) := (Finset.range n).biUnion fun i ↦
      (Finset.range i).biUnion fun j ↦ (Finset.range (i - j - 1)).image fun r ↦ (j, i, r)
    let Upr : Finset (ℕ × ℕ × ℕ) := (Finset.range n).biUnion fun k ↦
      (Finset.range (privCnt k)).image fun r ↦ (k, k, r)
    let U : Finset (ℕ × ℕ × ℕ) := Ush ∪ Upr
    have hmem_sh : ∀ x : ℕ × ℕ × ℕ, x ∈ Ush ↔
        x.1 < x.2.1 ∧ x.2.1 < n ∧ x.2.2 < x.2.1 - x.1 - 1 := by
      rintro ⟨a, b, r⟩
      simp only [Ush, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨i, hi, j, hj, r', hr', h1, h2, h3⟩ ↦ by subst h1 h2 h3; exact ⟨hj, hi, hr'⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨b, h2, a, h1, r, h3, rfl, rfl, rfl⟩⟩
    have hmem_pr : ∀ x : ℕ × ℕ × ℕ, x ∈ Upr ↔
        x.1 = x.2.1 ∧ x.1 < n ∧ x.2.2 < privCnt x.1 := by
      rintro ⟨a, b, r⟩
      simp only [Upr, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨k, hk, r', hr', h1, h2, h3⟩ ↦ by subst h1 h2 h3; exact ⟨rfl, hk, hr'⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨a, h2, r, h3, rfl, h1, rfl⟩⟩
    have hcard_sh : Ush.card = ∑ i ∈ Finset.range n, i.choose 2 := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ ↦
          (card_biUnion_triple_fst _ (fun _ ↦ i) (fun j ↦ i - j - 1)).trans (sum_range_sub_one i)
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
          obtain ⟨_, _, _, _, rfl⟩ := h1
          obtain ⟨_, _, _, _, h⟩ := h2
          exact hne (congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) h).symm
    have hcard_pr : Upr.card + 2 * ∑ i ∈ Finset.range n, i.choose 2 = n * t := by
      have hpr : Upr.card = ∑ k ∈ Finset.range n, privCnt k :=
        card_biUnion_triple_fst (Finset.range n) id privCnt
      have hrev : ∑ k ∈ Finset.range n, (n - 1 - k).choose 2 =
          ∑ k ∈ Finset.range n, k.choose 2 :=
        Finset.sum_bij (fun k _ ↦ n - 1 - k)
          (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
          (fun k₁ h1 k₂ h2 heq ↦ by rw [Finset.mem_range] at h1 h2; omega)
          (fun j hj ↦ by
            rw [Finset.mem_range] at hj
            exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hpr, two_mul]
      nth_rw 1 [← hrev]
      rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hcongr : ∑ k ∈ Finset.range n,
          (privCnt k + (n - 1 - k).choose 2 + k.choose 2) = ∑ _k ∈ Finset.range n, t :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk
          have hle := choose_two_add_ge k (n - 1 - k)
          rw [show k + (n - 1 - k) = n - 1 by omega] at hle
          dsimp only [privCnt]
          omega
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hpb : pathBound t n + ∑ i ∈ Finset.range n, i.choose 2 = n * t := by
      rw [pathBound_def, ← Finset.sum_add_distrib]
      have hcongr : ∑ i ∈ Finset.range n, ((t - i.choose 2) + i.choose 2) =
          ∑ _i ∈ Finset.range n, t := Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have := Nat.choose_le_choose 2 (show i ≤ n - 1 by omega)
        omega
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hdisjU : Disjoint Ush Upr := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [hmem_sh] at h1
      rw [hmem_pr] at h2
      omega
    have hcardU : Fintype.card { x // x ∈ U } = pathBound t n := by
      rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisjU, hcard_sh]
      omega
    let col : Fin n → Finset { x // x ∈ U } := fun k ↦
      U.attach.filter fun c ↦ c.val.1 = k.val ∨ c.val.2.1 = k.val
    suffices hcol : (pathGraph n).IsTToneColoring t col by
      rw [← hcardU]
      exact hcol.isTToneColorable
    refine ⟨fun k ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp only [col]
      rw [card_attach_filter U (fun x ↦ x.1 = k.val ∨ x.2.1 = k.val)]
      let A1 : Finset (ℕ × ℕ × ℕ) := (Finset.range k.val).biUnion fun j ↦
        (Finset.range (k.val - j - 1)).image fun r ↦ (j, k.val, r)
      let A2 : Finset (ℕ × ℕ × ℕ) := (Finset.Ico (k.val + 1) n).biUnion fun i ↦
        (Finset.range (i - k.val - 1)).image fun r ↦ (k.val, i, r)
      let A3 : Finset (ℕ × ℕ × ℕ) :=
        (Finset.range (privCnt k.val)).image fun r ↦ (k.val, k.val, r)
      have heq : U.filter (fun x ↦ x.1 = k.val ∨ x.2.1 = k.val) = A1 ∪ A2 ∪ A3 := by
        ext ⟨a, b, r⟩
        simp only [U, Finset.mem_filter, Finset.mem_union, hmem_sh, hmem_pr, A1, A2, A3,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, ha | hb⟩
          · subst ha; left; right; exact ⟨b, ⟨by omega, h2⟩, r, h3, rfl, rfl, rfl⟩
          · subst hb; left; left; exact ⟨a, h1, r, h3, rfl, rfl, rfl⟩
          · subst ha; right; exact ⟨r, h3, rfl, h1, rfl⟩
          · subst hb; right; exact ⟨r, by rwa [h1] at h3, h1.symm, rfl, rfl⟩
        · rintro ((⟨j, hj, r', hr', rfl, rfl, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, r', hr', rfl, rfl, rfl⟩) |
            ⟨r', hr', rfl, rfl, rfl⟩)
          · exact ⟨Or.inl ⟨hj, k.isLt, hr'⟩, Or.inr rfl⟩
          · exact ⟨Or.inl ⟨by omega, hi2, hr'⟩, Or.inl rfl⟩
          · exact ⟨Or.inr ⟨rfl, k.isLt, hr'⟩, Or.inl rfl⟩
      have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [A1, A2, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico,
          Finset.mem_image] at h1 h2
        obtain ⟨j, hj, _, _, rfl⟩ := h1
        obtain ⟨i, ⟨_, _⟩, _, _, h⟩ := h2
        have := congrArg Prod.fst h
        dsimp at this
        omega
      have hd123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun x h12 h3 ↦ by
        simp only [Finset.mem_union, A1, A2, A3, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_Ico, Finset.mem_image] at h12 h3
        obtain ⟨_, _, rfl⟩ := h3
        rcases h12 with ⟨j, hj, _, _, h⟩ | ⟨i, ⟨hi1, _⟩, _, _, h⟩
        · have := congrArg Prod.fst h
          dsimp at this
          omega
        · have := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) h
          dsimp at this
          omega
      have hc1 : A1.card = k.val.choose 2 :=
        (card_biUnion_triple_fst _ (fun _ ↦ k.val) (fun j ↦ k.val - j - 1)).trans
          (sum_range_sub_one k.val)
      have hc2 : A2.card = (n - 1 - k.val).choose 2 :=
        (card_biUnion_triple_snd _ (fun _ ↦ k.val) (fun i ↦ i - k.val - 1)).trans
          (sum_Ico_sub_one k.val n k.isLt)
      have hc3 : A3.card = privCnt k.val := card_image_triple k.val k.val (privCnt k.val)
      rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
        hc1, hc2, hc3]
      have hle := choose_two_add_ge k.val (n - 1 - k.val)
      rw [show k.val + (n - 1 - k.val) = n - 1 by omega] at hle
      dsimp only [privCnt]
      omega
    · rw [pathGraph_edist]
      have hcard_inter : ∀ a b : Fin n, a.val < b.val →
          (col a ∩ col b).card = b.val - a.val - 1 := by
        intro a b hab
        have hfilt : col a ∩ col b = U.attach.filter fun c ↦
            (c.val.1 = a.val ∨ c.val.2.1 = a.val) ∧ (c.val.1 = b.val ∨ c.val.2.1 = b.val) := by
          ext c
          simp [col]
        rw [hfilt, card_attach_filter U (fun x ↦
          (x.1 = a.val ∨ x.2.1 = a.val) ∧ (x.1 = b.val ∨ x.2.1 = b.val))]
        have himg : U.filter (fun x ↦
            (x.1 = a.val ∨ x.2.1 = a.val) ∧ (x.1 = b.val ∨ x.2.1 = b.val)) =
            (Finset.range (b.val - a.val - 1)).image fun r ↦ (a.val, b.val, r) := by
          ext ⟨x, y, r⟩
          simp only [U, Finset.mem_filter, Finset.mem_union, hmem_sh, hmem_pr, Finset.mem_image,
            Finset.mem_range, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, ha, hb⟩
            · rcases ha with hxa | hya <;> rcases hb with hxb | hyb <;> try omega
              exact ⟨r, by rw [hxa, hyb] at h3; exact h3, hxa.symm, hyb.symm, rfl⟩
            · omega
          · rintro ⟨r', hr', rfl, rfl, rfl⟩
            exact ⟨Or.inl ⟨hab, b.isLt, hr'⟩, Or.inl rfl, Or.inr rfl⟩
        rw [himg, card_image_triple]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
      · rw [hcard_inter u v hlt]
        exact_mod_cast (show v.val - u.val - 1 < ((u.val : ℤ) - v.val).natAbs by omega)
      · rw [Finset.inter_comm, hcard_inter v u hgt]
        exact_mod_cast (show u.val - v.val - 1 < ((u.val : ℤ) - v.val).natAbs by omega)

/-! ### 3. Lemma 2.4: Exact $t$-Tone Chromatic Number of Paths (`Bickle–Phillips, Prop. 5`) -/

/-- For every `t ≥ 1` and `n : ℕ`, `pathGraph n` is $t$-tone `(pathBound t n)`-colorable. -/
theorem isTToneColorable_pathGraph_pathBound {t n : ℕ} (ht : 1 ≤ t) :
    (pathGraph n).IsTToneColorable t (pathBound t n) := by
  by_cases hn : n ≤ pathThreshold t
  · exact isTToneColorable_pathGraph_small_n ht hn
  · rw [pathBound_eq_K_t (by omega)]
    exact isTToneColorable_pathGraph_all ht

/-- Exact $t$-tone chromatic number of a path graph: for all `t ≥ 1` and `n : ℕ`,
`(pathGraph n).tToneChromaticNumber t = pathBound t n`. -/
theorem lemma2_4_path_chromatic_number {t n : ℕ} (ht : 1 ≤ t) :
    (pathGraph n).tToneChromaticNumber t = pathBound t n :=
  le_antisymm
    (tToneChromaticNumber_le (isTToneColorable_pathGraph_pathBound ht))
    (pathBound_le_tToneChromaticNumber_pathGraph t n)

/-- Integer `max 0 (t - binom(i, 2))` form of the $t$-tone chromatic number of a path graph:
for all `t ≥ 1` and `n : ℕ`,
`((pathGraph n).tToneChromaticNumber t : ℤ) = ∑ i ∈ range n, max 0 (t - C(i, 2))`. -/
theorem lemma2_4_path_chromatic_number_int {t n : ℕ} (ht : 1 ≤ t) :
    ((pathGraph n).tToneChromaticNumber t : ℤ) =
      ∑ i ∈ Finset.range n, max (0 : ℤ) ((t : ℤ) - (i.choose 2 : ℤ)) := by
  rw [lemma2_4_path_chromatic_number ht, pathBound_eq_sum_max_zero]

end Papers.arxiv_2212_00610
