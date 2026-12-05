module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/


public import Papers.arxiv_2210_07306.YoungDiagrams

/-!
# Feynman Checkers ↔ Young Diagrams Correspondence

This module formalizes the combinatorial bijection of §2 between odd-turn Feynman checker paths
at `m = ε = 1` from `(0, 0)` to `(x, t)` through `(1, 1)` and Young diagrams of size
`((t - x) / 2) × ((t + x) / 2)`, expressing `2 ^ ((t - 1) / 2) * Re a(x, t)` and
`2 ^ ((w + h - 2) / 2) * ã_1(h - w, h + w - 1)` as differences between odd-step and even-step
Young diagram counts.

## Main declarations

- `Papers.arxiv_2210_07306.odd_turns_pathOfSigns_iff`
- `Papers.arxiv_2210_07306.turns_pathOfSigns_eq_two_mul_steps_sub_one`
- `Papers.arxiv_2210_07306.two_pow_mul_re_waveFunction_eq`
- `Papers.arxiv_2210_07306.oddStepCount_gt_evenStepCount_iff_re_waveFunction_pos`
- `Papers.arxiv_2210_07306.two_pow_mul_tildeA1_eq`
- `Papers.arxiv_2210_07306.oddStepCount_gt_evenStepCount_iff_tildeA1_pos`
- `Papers.arxiv_2210_07306.card_oddCornerYoungDiagrams_gt_even_iff_tildeA1_pos`

## Source correspondence

- §2, paragraph following Definition 1: `turns_pathOfSigns_eq_two_mul_steps_sub_one`,
  `two_pow_mul_re_waveFunction_eq`, `two_pow_mul_tildeA1_eq`,
  `oddStepCount_gt_evenStepCount_iff_tildeA1_pos`,
  `card_oddCornerYoungDiagrams_gt_even_iff_tildeA1_pos`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Section 2: Feynman checkers ↔ Young diagrams correspondence -/

private lemma finset_range_add_one (m : ℕ) : Finset.range (m + 1) = insert m (Finset.range m) := by
  ext j
  simp only [Finset.mem_range, Finset.mem_insert]
  omega

private lemma parity_transitions_aux {n : ℕ} (hn : 0 < n) (σ : Fin n → Bool) (m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((Finset.range m).filter fun j ↦
      ∃ (h1 : 1 ≤ j) (h2 : j < n), σ ⟨j, h2⟩ ≠ σ ⟨j - 1, by omega⟩).card % 2 =
      if σ ⟨0, hn⟩ = σ ⟨m - 1, by omega⟩ then 0 else 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hempty : (Finset.range 1).filter (fun j ↦
          ∃ (h1 : 1 ≤ j) (h2 : j < n), σ ⟨j, h2⟩ ≠ σ ⟨j - 1, by omega⟩) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rcases hj with ⟨hj1, h1, _⟩
        omega
      rw [hempty, Finset.card_empty]
      simp
    · have ih' := ih hmpos (by omega)
      rw [finset_range_add_one, Finset.filter_insert]
      have hnotMem : m ∉ (Finset.range m).filter fun j ↦
          ∃ (h1 : 1 ≤ j) (h2 : j < n), σ ⟨j, h2⟩ ≠ σ ⟨j - 1, by omega⟩ := by
        intro hmem
        rw [Finset.mem_filter, Finset.mem_range] at hmem
        omega
      by_cases hchg : σ ⟨m, hmn⟩ ≠ σ ⟨m - 1, by omega⟩
      · have hcond : ∃ (h1 : 1 ≤ m) (h2 : m < n), σ ⟨m, h2⟩ ≠ σ ⟨m - 1, by omega⟩ :=
          ⟨hmpos, hmn, hchg⟩
        rw [ite_eq_left hcond, Finset.card_insert_of_notMem hnotMem, Nat.add_mod, ih']
        have hidx : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := rfl
        rw [hidx]
        cases h0 : σ ⟨0, hn⟩ <;> cases hm1_b : σ ⟨m - 1, by omega⟩ <;>
          cases hm_b : σ ⟨m, hmn⟩ <;> simp_all
      · have hnotcond : ¬ ∃ (h1 : 1 ≤ m) (h2 : m < n), σ ⟨m, h2⟩ ≠ σ ⟨m - 1, by omega⟩ := by
          rintro ⟨_, _, h⟩; exact hchg h
        rw [ite_eq_right hnotcond, ih']
        have hidx : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := rfl
        rw [hidx]
        have heq : σ ⟨m, hmn⟩ = σ ⟨m - 1, by omega⟩ := by simpa using hchg
        rw [heq]

/-- For any step-sign sequence `σ : Fin n → Bool` of length `n ≥ 1` and `ε ≠ 0`,
`turns (pathOfSigns ε σ)` is odd if and only if the first and last steps have opposite signs. -/
theorem odd_turns_pathOfSigns_iff {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Bool) :
    Odd (turns (pathOfSigns ε σ)) ↔ σ ⟨0, hn⟩ ≠ σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [turns_pathOfSigns hε σ, Nat.odd_iff, parity_transitions_aux hn σ n hn le_rfl]
  split_ifs with heq
  · simp [heq]
  · simp [heq]

private lemma strictMono_fin_sub_le {h t : ℕ} {f : Fin h → Fin t} (hf : StrictMono f) :
    ∀ (d : ℕ) (a b : Fin h), a ≤ b → b.val - a.val = d → d ≤ (f b).val - (f a).val := by
  intro d
  induction d with
  | zero =>
    intro a b _ _
    exact Nat.zero_le _
  | succ d ih =>
    intro a b hab hd
    have hb_lt := b.isLt
    have hlt : a.val + d < b.val := by omega
    let c : Fin h := ⟨a.val + d, by omega⟩
    have hac : a ≤ c := by change a.val ≤ a.val + d; omega
    have hcb : c < b := by change a.val + d < b.val; omega
    have ihc := ih a c hac (by change a.val + d - a.val = d; omega)
    have hfcb : (f c).val < (f b).val := hf hcb
    have hfac : (f a).val ≤ (f c).val := hf.monotone hac
    omega

private lemma width_height_spec {t : ℕ} {x : ℤ} (heven : Even ((t : ℤ) + x))
    (hlo : -(t : ℤ) + 2 ≤ x) (hhi : x ≤ (t : ℤ) - 2) :
    1 ≤ ((t : ℤ) - x).toNat / 2 ∧
      1 ≤ ((t : ℤ) + x).toNat / 2 ∧
      ((t : ℤ) - x).toNat / 2 + ((t : ℤ) + x).toNat / 2 = t ∧
      (((t : ℤ) + x).toNat / 2 : ℤ) - (((t : ℤ) - x).toNat / 2 : ℤ) = x := by
  rcases heven with ⟨k, hk⟩
  omega

private lemma sum_signs_eq_iff_card_filter_true {t : ℕ} {x : ℤ} {h : ℕ}
    (hx : 2 * (h : ℤ) = (t : ℤ) + x) (σ : Fin t → Bool) :
    (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x ↔
      (Finset.univ.filter fun i : Fin t ↦ σ i = true).card = h := by
  let T : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ σ i = true
  have hsum : (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = 2 * (T.card : ℤ) - (t : ℤ) := by
    rw [Finset.sum_ite]
    have hcard_add : T.card + (Finset.univ.filter fun i : Fin t ↦ ¬ σ i = true).card = t := by
      simpa [T, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
          (p := fun i : Fin t ↦ σ i = true)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    change ((T.card : ℤ) + -((Finset.univ.filter fun i : Fin t ↦ ¬ σ i = true).card : ℤ)) =
      2 * (T.card : ℤ) - (t : ℤ)
    omega
  rw [hsum]
  change (2 * (T.card : ℤ) - (t : ℤ) = x ↔ T.card = h)
  omega

private lemma orderEmb_shift_le {t w h : ℕ} (ht : 1 ≤ t) (hw : 1 ≤ w) (hh : 1 ≤ h)
    (hwh : w + h = t) {T : Finset (Fin t)} (hT : T.card = h)
    (h0 : ⟨0, ht⟩ ∈ T) (hlast : ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ ∉ T) (k : Fin h) :
    k.val ≤ (T.orderEmbOfFin hT k).val ∧ (T.orderEmbOfFin hT k).val - k.val ≤ w - 1 := by
  have hk_lt := k.isLt
  have hle1 : k.val ≤ (T.orderEmbOfFin hT k).val - (T.orderEmbOfFin hT ⟨0, hh⟩).val :=
    strictMono_fin_sub_le (T.orderEmbOfFin hT).strictMono k.val ⟨0, hh⟩ k (Nat.zero_le _) rfl
  have hemb_zero : T.orderEmbOfFin hT ⟨0, hh⟩ = ⟨0, ht⟩ := by
    rw [Finset.orderEmbOfFin_zero hT hh]
    exact le_antisymm (Finset.min'_le T ⟨0, ht⟩ h0) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  have hk_le : k.val ≤ (T.orderEmbOfFin hT k).val := by
    rw [hemb_zero] at hle1
    change k.val ≤ (T.orderEmbOfFin hT k).val - 0 at hle1
    omega
  have hmem_last : T.orderEmbOfFin hT ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩ ∈ T :=
    Finset.orderEmbOfFin_mem T hT _
  have hne_last : T.orderEmbOfFin hT ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩ ≠
      ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ := by
    intro heq
    rw [heq] at hmem_last
    exact hlast hmem_last
  have hval_ne : (T.orderEmbOfFin hT ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩).val ≠ t - 1 :=
    fun hv ↦ hne_last (Fin.ext (by exact hv))
  have hval_lt := (T.orderEmbOfFin hT ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩).isLt
  have hle2 : (h - 1) - k.val ≤
      (T.orderEmbOfFin hT ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩).val - (T.orderEmbOfFin hT k).val :=
    strictMono_fin_sub_le (T.orderEmbOfFin hT).strictMono ((h - 1) - k.val) k
      ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩ (by change k.val ≤ h - 1; omega) rfl
  have hk_top : (T.orderEmbOfFin hT k).val ≤
      (T.orderEmbOfFin hT ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩).val :=
    (T.orderEmbOfFin hT).monotone (by change k.val ≤ h - 1; omega)
  exact ⟨hk_le, by omega⟩

private lemma orderEmb_shift_mono {t h : ℕ} (hh : 1 ≤ h) {T : Finset (Fin t)} (hT : T.card = h)
    {k₁ k₂ : Fin h} (hle : k₁ ≤ k₂) :
    (T.orderEmbOfFin hT k₁).val - k₁.val ≤ (T.orderEmbOfFin hT k₂).val - k₂.val := by
  have hk₁_lt := k₁.isLt
  have hk₂_lt := k₂.isLt
  have hle_val : k₁.val ≤ k₂.val := hle
  have hk₁_ge : k₁.val ≤ (T.orderEmbOfFin hT k₁).val := by
    have h := strictMono_fin_sub_le (T.orderEmbOfFin hT).strictMono k₁.val ⟨0, hh⟩ k₁
      (Nat.zero_le _) rfl
    omega
  have hk₂_ge : k₂.val ≤ (T.orderEmbOfFin hT k₂).val := by
    have h := strictMono_fin_sub_le (T.orderEmbOfFin hT).strictMono k₂.val ⟨0, hh⟩ k₂
      (Nat.zero_le _) rfl
    omega
  have hsub := strictMono_fin_sub_le (T.orderEmbOfFin hT).strictMono (k₂.val - k₁.val) k₁ k₂ hle rfl
  have hk_mono : (T.orderEmbOfFin hT k₁).val ≤ (T.orderEmbOfFin hT k₂).val :=
    (T.orderEmbOfFin hT).monotone hle
  omega

private def stripePosMap {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h)
    (k : Fin h) : Fin t :=
  ⟨k.val + (w - D.stripe ⟨h - 1 - k.val, by have := k.isLt; omega⟩), by
    have hk := k.isLt
    have h1 := D.stripe_pos ⟨h - 1 - k.val, by omega⟩
    have h2 := D.stripe_le_width ⟨h - 1 - k.val, by omega⟩
    omega⟩

private lemma stripePosMap_strictMono {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h) :
    StrictMono (stripePosMap hwh D) := by
  intro k₁ k₂ hlt
  have hk₁ := k₁.isLt
  have hk₂ := k₂.isLt
  have hlt_val : k₁.val < k₂.val := hlt
  have hidx : (⟨h - 1 - k₂.val, by omega⟩ : Fin h) ≤ ⟨h - 1 - k₁.val, by omega⟩ := by
    change h - 1 - k₂.val ≤ h - 1 - k₁.val
    omega
  have hle : D.stripe ⟨h - 1 - k₂.val, by omega⟩ ≤ D.stripe ⟨h - 1 - k₁.val, by omega⟩ :=
    D.mono hidx
  have hw1 := D.stripe_le_width ⟨h - 1 - k₁.val, by omega⟩
  have hw2 := D.stripe_le_width ⟨h - 1 - k₂.val, by omega⟩
  change k₁.val + (w - D.stripe ⟨h - 1 - k₁.val, by omega⟩) <
    k₂.val + (w - D.stripe ⟨h - 1 - k₂.val, by omega⟩)
  omega

private lemma stripePosMap_zero {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h) :
    (stripePosMap hwh D ⟨0, D.height_pos⟩).val = 0 := by
  have hh := D.height_pos
  change 0 + (w - D.stripe ⟨h - 1 - 0, by omega⟩) = 0
  have hidx : (⟨h - 1 - 0, by omega⟩ : Fin h) = ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩ := rfl
  rw [hidx, D.last_eq]
  omega

private lemma stripePosMap_lt_last {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h)
    (k : Fin h) : (stripePosMap hwh D k).val < t - 1 := by
  have hk := k.isLt
  have hpos := D.stripe_pos ⟨h - 1 - k.val, by omega⟩
  have hw := D.stripe_le_width ⟨h - 1 - k.val, by omega⟩
  change k.val + (w - D.stripe ⟨h - 1 - k.val, by omega⟩) < t - 1
  omega

private def stripeOfOddTurnSigns {t w h : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (hw_pos : 1 ≤ w) (hh_pos : 1 ≤ h) (hwh : w + h = t)
    (hx_sum : 2 * (h : ℤ) = (t : ℤ) + x)
    (σ : { σ : Fin t → Bool // σ ⟨0, ht⟩ = true ∧
      (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x ∧ Odd (turns (pathOfSigns 1 σ)) }) :
    YoungStripeDiagram w h :=
  let T : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ σ.1 i = true
  have hT : T.card = h := (sum_signs_eq_iff_card_filter_true hx_sum σ.1).mp σ.2.2.1
  have h0_mem : ⟨0, ht⟩ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2.1⟩
  have hlast_notMem : ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ ∉ T := by
    intro hmem
    have htrue : σ.1 ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ = true := (Finset.mem_filter.mp hmem).2
    have hne := (odd_turns_pathOfSigns_iff one_ne_zero ht σ.1).mp σ.2.2.2
    rw [σ.2.1] at hne
    exact hne htrue.symm
  { height_pos := hh_pos
    stripe := fun m ↦ w - ((T.orderEmbOfFin hT ⟨h - 1 - m.val, by
      have := m.isLt; omega⟩).val - (h - 1 - m.val))
    stripe_pos := fun m ↦ by
      have hm := m.isLt
      have hb : (T.orderEmbOfFin hT ⟨h - 1 - m.val, by omega⟩).val - (h - 1 - m.val) ≤ w - 1 :=
        (orderEmb_shift_le ht hw_pos hh_pos hwh hT h0_mem hlast_notMem
          ⟨h - 1 - m.val, by omega⟩).2
      change 1 ≤ w - ((T.orderEmbOfFin hT ⟨h - 1 - m.val, by omega⟩).val - (h - 1 - m.val))
      omega
    mono := fun m₁ m₂ hle ↦ by
      have hm₁ := m₁.isLt; have hm₂ := m₂.isLt
      have hm_le : m₁.val ≤ m₂.val := hle
      have hk_le : (⟨h - 1 - m₂.val, by omega⟩ : Fin h) ≤ ⟨h - 1 - m₁.val, by omega⟩ := by
        change h - 1 - m₂.val ≤ h - 1 - m₁.val; omega
      have hsub : (T.orderEmbOfFin hT ⟨h - 1 - m₂.val, by omega⟩).val - (h - 1 - m₂.val) ≤
          (T.orderEmbOfFin hT ⟨h - 1 - m₁.val, by omega⟩).val - (h - 1 - m₁.val) :=
        orderEmb_shift_mono hh_pos hT hk_le
      change w - ((T.orderEmbOfFin hT ⟨h - 1 - m₁.val, by omega⟩).val - (h - 1 - m₁.val)) ≤
        w - ((T.orderEmbOfFin hT ⟨h - 1 - m₂.val, by omega⟩).val - (h - 1 - m₂.val))
      omega
    last_eq := by
      have hemb_zero : T.orderEmbOfFin hT ⟨0, hh_pos⟩ = ⟨0, ht⟩ := by
        rw [Finset.orderEmbOfFin_zero hT hh_pos]
        exact le_antisymm (Finset.min'_le T ⟨0, ht⟩ h0_mem)
          (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      have hidx : (⟨h - 1 - (h - 1), by omega⟩ : Fin h) = ⟨0, hh_pos⟩ :=
        Fin.ext (by dsimp; omega)
      change w - ((T.orderEmbOfFin hT ⟨h - 1 - (h - 1), by omega⟩).val - (h - 1 - (h - 1))) = w
      rw [hidx, hemb_zero]
      simp }

private def oddTurnSignsOfStripe {t w h : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (hh_pos : 1 ≤ h) (hwh : w + h = t) (hx_sum : 2 * (h : ℤ) = (t : ℤ) + x)
    (D : YoungStripeDiagram w h) :
    { σ : Fin t → Bool // σ ⟨0, ht⟩ = true ∧
      (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x ∧ Odd (turns (pathOfSigns 1 σ)) } :=
  let p := stripePosMap hwh D
  let S : Finset (Fin t) := Finset.univ.image p
  let σ : Fin t → Bool := fun j ↦ decide (j ∈ S)
  have hT_eq : (Finset.univ.filter fun i : Fin t ↦ σ i = true) = S := by
    ext i; simp [σ]
  have hS_card : S.card = h := by
    rw [Finset.card_image_of_injective _ (stripePosMap_strictMono hwh D).injective,
    Finset.card_fin]
  have h0 : σ ⟨0, ht⟩ = true := by
    simp only [σ, decide_eq_true_eq, S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, hh_pos⟩, Fin.ext (stripePosMap_zero hwh D)⟩
  have hlast : σ ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ = false := by
    simp only [σ, decide_eq_false_iff_not, S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    have hlt := stripePosMap_lt_last hwh D k
    change (stripePosMap hwh D k).val = t - 1 at hval
    omega
  have hsum : (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x := by
    rw [sum_signs_eq_iff_card_filter_true hx_sum σ, hT_eq]
    exact hS_card
  have hodd : Odd (turns (pathOfSigns 1 σ)) := by
    rw [odd_turns_pathOfSigns_iff one_ne_zero ht σ, h0, hlast]
    decide
  ⟨σ, h0, hsum, hodd⟩

/-- Explicit bijection between odd-turn admissible checker step-sign sequences `σ : Fin t → Bool`
from `(0, 0)` to `(x, t)` passing through `(1, 1)` and `YoungStripeDiagram w h` with
`w = (t - x) / 2` and `h = (t + x) / 2` (§2, paragraph following Definition 1). -/
noncomputable def oddTurnSignsEquivYoungStripe {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2) :
    { σ : Fin t → Bool // σ ⟨0, ht⟩ = true ∧
        (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x ∧
        Odd (turns (pathOfSigns 1 σ)) } ≃
      YoungStripeDiagram (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) :=
  let w := ((t : ℤ) - x).toNat / 2
  let h := ((t : ℤ) + x).toNat / 2
  have hwh_spec := width_height_spec heven hlo hhi
  have hw_pos : 1 ≤ w := hwh_spec.1
  have hh_pos : 1 ≤ h := hwh_spec.2.1
  have hwh : w + h = t := hwh_spec.2.2.1
  have hx_sum : 2 * (h : ℤ) = (t : ℤ) + x := by have := hwh_spec.2.2.2; omega
  { toFun := stripeOfOddTurnSigns ht hw_pos hh_pos hwh hx_sum
    invFun := oddTurnSignsOfStripe ht hh_pos hwh hx_sum
    left_inv := fun σ ↦ by
      ext j
      let T : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ σ.1 i = true
      have hT : T.card = h := (sum_signs_eq_iff_card_filter_true hx_sum σ.1).mp σ.2.2.1
      have h0_mem : ⟨0, ht⟩ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2.1⟩
      have hlast_notMem : ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ ∉ T := by
        intro hmem
        have htrue : σ.1 ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ = true :=
          (Finset.mem_filter.mp hmem).2
        have hne := (odd_turns_pathOfSigns_iff one_ne_zero ht σ.1).mp σ.2.2.2
        rw [σ.2.1] at hne
        exact hne htrue.symm
      have hpos_eq : ∀ k : Fin h,
          stripePosMap hwh (stripeOfOddTurnSigns ht hw_pos hh_pos hwh hx_sum σ) k =
            T.orderEmbOfFin hT k := by
        intro k
        have hk := k.isLt
        have hb := orderEmb_shift_le ht hw_pos hh_pos hwh hT h0_mem hlast_notMem k
        ext
        change k.val + (w - (w - ((T.orderEmbOfFin hT ⟨h - 1 - (h - 1 - k.val), by omega⟩).val -
          (h - 1 - (h - 1 - k.val))))) = (T.orderEmbOfFin hT k).val
        have hidx : (⟨h - 1 - (h - 1 - k.val), by omega⟩ : Fin h) = k :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        have hsub1 : h - 1 - (h - 1 - k.val) = k.val := by omega
        rw [hsub1]
        omega
      change decide (j ∈ Finset.univ.image
        (stripePosMap hwh (stripeOfOddTurnSigns ht hw_pos hh_pos hwh hx_sum σ))) = σ.1 j
      have himg : Finset.univ.image
          (stripePosMap hwh (stripeOfOddTurnSigns ht hw_pos hh_pos hwh hx_sum σ)) = T := by
        rw [Finset.image_congr (fun k _ ↦ hpos_eq k)]
        exact Finset.image_orderEmbOfFin_univ T hT
      rw [himg]
      cases hval : σ.1 j <;> simp [T, hval]
    right_inv := fun D ↦ by
      ext m
      have hm := m.isLt
      let p := stripePosMap hwh D
      let S : Finset (Fin t) := Finset.univ.image p
      let σ : Fin t → Bool := fun j ↦ decide (j ∈ S)
      have hT_eq : (Finset.univ.filter fun i : Fin t ↦ σ i = true) = S := by ext i; simp [σ]
      have hT_card : (Finset.univ.filter fun i : Fin t ↦ σ i = true).card = h := by
        rw [hT_eq, Finset.card_image_of_injective _ (stripePosMap_strictMono hwh D).injective,
          Finset.card_fin]
      have hp_eq : p = (Finset.univ.filter fun i : Fin t ↦ σ i = true).orderEmbOfFin hT_card := by
        apply Finset.orderEmbOfFin_unique hT_card
        · intro k
          rw [hT_eq]
          exact Finset.mem_image_of_mem p (Finset.mem_univ k)
        · exact stripePosMap_strictMono hwh D
      change w - (((Finset.univ.filter fun i : Fin t ↦ σ i = true).orderEmbOfFin hT_card
        ⟨h - 1 - m.val, by omega⟩).val - (h - 1 - m.val)) = D.stripe m
      rw [← hp_eq]
      change w - (((h - 1 - m.val) + (w - D.stripe ⟨h - 1 - (h - 1 - m.val), by omega⟩)) -
        (h - 1 - m.val)) = D.stripe m
      have hidx : (⟨h - 1 - (h - 1 - m.val), by omega⟩ : Fin h) = m :=
        Fin.ext (by dsimp; omega)
      have hle := D.stripe_le_width m
      rw [hidx]
      omega }

private def revStripe {w h : ℕ} (D : YoungStripeDiagram w h) (k : Fin h) : ℕ :=
  D.stripe ⟨h - 1 - k.val, by have := k.isLt; omega⟩

private lemma revStripe_anti {w h : ℕ} (D : YoungStripeDiagram w h) : Antitone (revStripe D) := by
  intro k₁ k₂ hle
  have hk₁ := k₁.isLt
  have hk₂ := k₂.isLt
  have hle_val : k₁.val ≤ k₂.val := hle
  exact D.mono (show (⟨h - 1 - k₂.val, by omega⟩ : Fin h) ≤ ⟨h - 1 - k₁.val, by omega⟩ from
    by change h - 1 - k₂.val ≤ h - 1 - k₁.val; omega)

private lemma steps_eq_one_add_card_drops {w h : ℕ} (D : YoungStripeDiagram w h) :
    D.steps = 1 + ((Finset.univ : Finset (Fin h)).filter fun k : Fin h ↦
      ∃ hk : k.val + 1 < h, revStripe D ⟨k.val + 1, hk⟩ < revStripe D k).card := by
  classical
  have hh := D.height_pos
  let R : Finset (Fin h) := Finset.univ.filter fun k : Fin h ↦
    ∃ hk : k.val + 1 < h, revStripe D ⟨k.val + 1, hk⟩ < revStripe D k
  let klast : Fin h := ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩
  let stepSet : Finset (Fin h) := insert klast R
  have hlast_notMem : klast ∉ R := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hk, _⟩
    change (h - 1) + 1 < h at hk
    omega
  have hstep_card : stepSet.card = 1 + R.card := by
    rw [Finset.card_insert_of_notMem hlast_notMem, Nat.add_comm]
  have himg_eq : Finset.univ.image (revStripe D) = Finset.univ.image D.stripe := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨⟨h - 1 - k.val, by have := k.isLt; omega⟩, hk⟩
    · rintro ⟨m, hm⟩
      have hm_lt := m.isLt
      refine ⟨⟨h - 1 - m.val, by omega⟩, ?_⟩
      change D.stripe ⟨h - 1 - (h - 1 - m.val), by omega⟩ = s
      have hidx : (⟨h - 1 - (h - 1 - m.val), by omega⟩ : Fin h) = m :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hm
  rw [← hstep_card, YoungStripeDiagram.steps_def, ← himg_eq]
  symm
  refine Finset.card_bij (fun k _ ↦ revStripe D k) ?_ ?_ ?_
  · intro k _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ hk₂ k₁ hk₁ heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hk₁_lt := k₁.isLt; have hk₂_lt := k₂.isLt
    have hlt_val : k₁.val < k₂.val := hlt
    have hk₁_ne : k₁ ≠ klast := fun heq_last ↦ by
      have hv := congrArg Fin.val heq_last
      change k₁.val = h - 1 at hv
      omega
    have hk₁_R : k₁ ∈ R := by
      rcases Finset.mem_insert.mp hk₁ with hlast | hR
      · exact (hk₁_ne hlast).elim
      · exact hR
    rcases (Finset.mem_filter.mp hk₁_R).2 with ⟨hk₁_succ, hdrop⟩
    have hle_k : (⟨k₁.val + 1, hk₁_succ⟩ : Fin h) ≤ k₂ := by change k₁.val + 1 ≤ k₂.val; omega
    have hanti := revStripe_anti D hle_k
    omega
  · intro s hs
    let S : Finset (Fin h) := Finset.univ.filter fun k : Fin h ↦ revStripe D k = s
    have hS : S.Nonempty := by
      rw [Finset.mem_image] at hs
      rcases hs with ⟨k, _, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let k₀ : Fin h := S.max' hS
    have hk₀_lt := k₀.isLt
    have hk₀_eq : revStripe D k₀ = s := (Finset.mem_filter.mp (S.max'_mem hS)).2
    refine ⟨k₀, ?_, hk₀_eq⟩
    by_cases hk₀_last : k₀.val = h - 1
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hk₀_last))
    · have hk₀_succ : k₀.val + 1 < h := by omega
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hk₀_succ, ?_⟩
      have hk₀_lt_k₁ : k₀ < ⟨k₀.val + 1, hk₀_succ⟩ := by
        change k₀.val < k₀.val + 1; omega
      have hk₁_notMem : ⟨k₀.val + 1, hk₀_succ⟩ ∉ S :=
        fun hmem ↦ not_lt_of_ge (S.le_max' ⟨k₀.val + 1, hk₀_succ⟩ hmem) hk₀_lt_k₁
      have hk₁_ne : revStripe D ⟨k₀.val + 1, hk₀_succ⟩ ≠ s := by
        simpa [S, Finset.mem_filter] using hk₁_notMem
      have hk₁_le : revStripe D ⟨k₀.val + 1, hk₀_succ⟩ ≤ revStripe D k₀ :=
        revStripe_anti D hk₀_lt_k₁.le
      omega

private lemma stripePosMap_gap {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h)
    (k : Fin h) (hk : k.val + 1 < h) :
    (stripePosMap hwh D ⟨k.val + 1, hk⟩).val = (stripePosMap hwh D k).val + 1 +
      (revStripe D k - revStripe D ⟨k.val + 1, hk⟩) := by
  have hk_lt := k.isLt
  have hle1 := revStripe_anti D (show k ≤ ⟨k.val + 1, hk⟩ from by change k.val ≤ k.val + 1; omega)
  have hle2 : revStripe D k ≤ w := D.stripe_le_width _
  change (k.val + 1) + (w - revStripe D ⟨k.val + 1, hk⟩) =
    k.val + (w - revStripe D k) + 1 + (revStripe D k - revStripe D ⟨k.val + 1, hk⟩)
  omega

private lemma card_J_FT_eq {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h) :
    ((Finset.range t).filter fun j ↦
      ∃ (h1 : 1 ≤ j) (h2 : j < t),
        decide (⟨j - 1, by omega⟩ ∈ Finset.univ.image (stripePosMap hwh D)) = false ∧
        decide (⟨j, h2⟩ ∈ Finset.univ.image (stripePosMap hwh D)) = true).card =
    ((Finset.univ : Finset (Fin h)).filter fun k : Fin h ↦
      ∃ hk : k.val + 1 < h, revStripe D ⟨k.val + 1, hk⟩ < revStripe D k).card := by
  classical
  have hh := D.height_pos
  let p := stripePosMap hwh D
  let S : Finset (Fin t) := Finset.univ.image p
  let σ : Fin t → Bool := fun j ↦ decide (j ∈ S)
  have hp_mono : StrictMono p := stripePosMap_strictMono hwh D
  have hσ_true : ∀ j : Fin t, σ j = true ↔ ∃ k : Fin h, p k = j := fun j ↦ by simp [σ, S]
  have hσ_false : ∀ j : Fin t, σ j = false ↔ ∀ k : Fin h, p k ≠ j := fun j ↦ by simp [σ, S]
  symm
  refine Finset.card_bij (fun k hk ↦ (p ⟨k.val + 1,
      (Finset.mem_filter.mp hk).2.1⟩).val) ?_ ?_ ?_
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hk_succ, hdrop⟩
    have hgap_k := stripePosMap_gap hwh D k hk_succ
    have hj_pos : 1 ≤ (p ⟨k.val + 1, hk_succ⟩).val := by
      change 1 ≤ (stripePosMap hwh D ⟨k.val + 1, hk_succ⟩).val; omega
    have hj_lt : (p ⟨k.val + 1, hk_succ⟩).val < t := (p ⟨k.val + 1, hk_succ⟩).isLt
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hj_lt, hj_pos, hj_lt, ?_, ?_⟩
    · change σ ⟨(p ⟨k.val + 1, hk_succ⟩).val - 1, _⟩ = false
      rw [hσ_false]
      intro k' hk'
      have hk'_val := congrArg Fin.val hk'
      rcases le_or_gt k' k with hle | hgt
      · have hple : (p k').val ≤ (p k).val := hp_mono.monotone hle
        change (stripePosMap hwh D ⟨k.val + 1, hk_succ⟩).val = _ at hgap_k
        dsimp only [p] at hk'_val hgap_k hple ⊢
        rw [Fin.val_mk] at hk'_val
        omega
      · have hkle : (⟨k.val + 1, hk_succ⟩ : Fin h) ≤ k' := by
          change k.val + 1 ≤ k'.val; change k.val < k'.val at hgt; omega
        have hple : (p ⟨k.val + 1, hk_succ⟩).val ≤ (p k').val := hp_mono.monotone hkle
        dsimp only [p] at hk'_val hple
        rw [Fin.val_mk] at hk'_val
        omega
    · change σ ⟨(p ⟨k.val + 1, hk_succ⟩).val, hj_lt⟩ = true
      rw [hσ_true]
      exact ⟨⟨k.val + 1, hk_succ⟩, rfl⟩
  · intro k₁ _ k₂ _ heq
    have hv := congrArg Fin.val (hp_mono.injective (Fin.ext heq))
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hj_lt, hj1, hj2, hfalse, htrue⟩
    change σ ⟨j - 1, by omega⟩ = false at hfalse
    change σ ⟨j, hj2⟩ = true at htrue
    rw [hσ_true] at htrue
    rcases htrue with ⟨kp, hkp⟩
    have hkp_pos : 0 < kp.val := by
      by_contra h0
      have hkp0 : kp = ⟨0, hh⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hkp0] at hkp
      have hz := stripePosMap_zero hwh D
      have hv := congrArg Fin.val hkp
      dsimp [p] at hz hv
      omega
    let k : Fin h := ⟨kp.val - 1, by have := kp.isLt; omega⟩
    have hk_succ : k.val + 1 < h := by change kp.val - 1 + 1 < h; have := kp.isLt; omega
    have hkp_eq : (⟨k.val + 1, hk_succ⟩ : Fin h) = kp := Fin.ext (by dsimp [k]; omega)
    have hgap_k := stripePosMap_gap hwh D k hk_succ
    rw [hkp_eq] at hgap_k
    have hpk_ne : p k ≠ ⟨j - 1, by omega⟩ := (hσ_false _).mp hfalse k
    have hpk_val_ne : (p k).val ≠ j - 1 := fun hv ↦ hpk_ne (Fin.ext hv)
    have hpkp_val : (p kp).val = j := congrArg Fin.val hkp
    have hanti := revStripe_anti D (show k ≤ kp from by change kp.val - 1 ≤ kp.val; omega)
    have hdrop : revStripe D kp < revStripe D k := by
      dsimp [p] at hgap_k hpk_val_ne hpkp_val
      omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_succ, ?_⟩, ?_⟩
    · rw [hkp_eq]; exact hdrop
    · rw [hkp_eq, hpkp_val]

private lemma card_J_TF_eq {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h) :
    ((Finset.range t).filter fun j ↦
      ∃ (h1 : 1 ≤ j) (h2 : j < t),
        decide (⟨j - 1, by omega⟩ ∈ Finset.univ.image (stripePosMap hwh D)) = true ∧
        decide (⟨j, h2⟩ ∈ Finset.univ.image (stripePosMap hwh D)) = false).card =
    1 + ((Finset.univ : Finset (Fin h)).filter fun k : Fin h ↦
      ∃ hk : k.val + 1 < h, revStripe D ⟨k.val + 1, hk⟩ < revStripe D k).card := by
  classical
  have hh := D.height_pos
  let p := stripePosMap hwh D
  let S : Finset (Fin t) := Finset.univ.image p
  let σ : Fin t → Bool := fun j ↦ decide (j ∈ S)
  have hp_mono : StrictMono p := stripePosMap_strictMono hwh D
  have hσ_true : ∀ j : Fin t, σ j = true ↔ ∃ k : Fin h, p k = j := fun j ↦ by simp [σ, S]
  have hσ_false : ∀ j : Fin t, σ j = false ↔ ∀ k : Fin h, p k ≠ j := fun j ↦ by simp [σ, S]
  let R : Finset (Fin h) := Finset.univ.filter fun k : Fin h ↦
    ∃ hk : k.val + 1 < h, revStripe D ⟨k.val + 1, hk⟩ < revStripe D k
  let klast : Fin h := ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩
  let stepSet : Finset (Fin h) := insert klast R
  have hlast_notMem : klast ∉ R := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hk, _⟩
    change (h - 1) + 1 < h at hk
    omega
  rw [Nat.add_comm 1, ← Finset.card_insert_of_notMem hlast_notMem]
  change _ = stepSet.card
  symm
  refine Finset.card_bij (fun k _ ↦ (p k).val + 1) ?_ ?_ ?_
  · intro k hk
    have hk_lt := k.isLt
    have hj_pos : 1 ≤ (p k).val + 1 := Nat.succ_pos _
    have hj_lt : (p k).val + 1 < t := by
      have hlt := stripePosMap_lt_last hwh D k
      dsimp [p]
      omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hj_lt, hj_pos, hj_lt, ?_, ?_⟩
    · change σ ⟨(p k).val + 1 - 1, _⟩ = true
      rw [hσ_true]
      exact ⟨k, Fin.ext rfl⟩
    · change σ ⟨(p k).val + 1, hj_lt⟩ = false
      rw [hσ_false]
      intro k' hk'
      have hk'_val := congrArg Fin.val hk'
      by_cases hklast : k = klast
      · have hk'lt := k'.isLt
        have hkle : k' ≤ k :=
          Fin.le_iff_val_le_val.mpr (by rw [hklast]; change k'.val ≤ h - 1; omega)
        have hple : (p k').val ≤ (p k).val := hp_mono.monotone hkle
        dsimp only [p] at hk'_val hple
        rw [Fin.val_mk] at hk'_val
        omega
      · have hkR : k ∈ R := by
          rcases Finset.mem_insert.mp hk with hl | hR
          · exact (hklast hl).elim
          · exact hR
        rcases (Finset.mem_filter.mp hkR).2 with ⟨hk_succ, _⟩
        have hgap_k := stripePosMap_gap hwh D k hk_succ
        rcases le_or_gt k' k with hle | hgt
        · have hple : (p k').val ≤ (p k).val := hp_mono.monotone hle
          dsimp only [p] at hk'_val hple
          rw [Fin.val_mk] at hk'_val
          omega
        · have hkle : (⟨k.val + 1, hk_succ⟩ : Fin h) ≤ k' := by
            change k.val + 1 ≤ k'.val; change k.val < k'.val at hgt; omega
          have hple : (p ⟨k.val + 1, hk_succ⟩).val ≤ (p k').val := hp_mono.monotone hkle
          dsimp only [p] at hk'_val hgap_k hple
          rw [Fin.val_mk] at hk'_val
          omega
  · intro k₁ _ k₂ _ heq
    exact hp_mono.injective (Fin.ext (Nat.succ.inj heq))
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨_, hj1, hj2, htrue, hfalse⟩
    change σ ⟨j - 1, by omega⟩ = true at htrue
    change σ ⟨j, hj2⟩ = false at hfalse
    rw [hσ_true] at htrue
    rcases htrue with ⟨k, hk⟩
    have hpk_val : (p k).val = j - 1 := congrArg Fin.val hk
    have hk_lt := k.isLt
    refine ⟨k, ?_, by omega⟩
    by_cases hklast : k.val = h - 1
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hklast))
    · have hk_succ : k.val + 1 < h := by omega
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hk_succ, ?_⟩
      have hgap_k := stripePosMap_gap hwh D k hk_succ
      have hne_succ : p ⟨k.val + 1, hk_succ⟩ ≠ ⟨j, hj2⟩ := (hσ_false _).mp hfalse _
      have hne_val : (p ⟨k.val + 1, hk_succ⟩).val ≠ j := fun hv ↦ hne_succ (Fin.ext hv)
      have hanti := revStripe_anti D (show k ≤ ⟨k.val + 1, hk_succ⟩ from
        by change k.val ≤ k.val + 1; omega)
      dsimp only [p] at hgap_k hpk_val hne_val
      omega

private lemma turns_stripePosMap {t w h : ℕ} (hwh : w + h = t) (D : YoungStripeDiagram w h) :
    turns (pathOfSigns 1 (fun j : Fin t ↦ decide (j ∈ Finset.univ.image (stripePosMap hwh D)))) =
      2 * D.steps - 1 := by
  classical
  let σ : Fin t → Bool := fun j ↦ decide (j ∈ Finset.univ.image (stripePosMap hwh D))
  rw [turns_pathOfSigns one_ne_zero σ]
  let J_FT : Finset ℕ := (Finset.range t).filter fun j ↦
    ∃ (h1 : 1 ≤ j) (h2 : j < t), σ ⟨j - 1, by omega⟩ = false ∧ σ ⟨j, h2⟩ = true
  let J_TF : Finset ℕ := (Finset.range t).filter fun j ↦
    ∃ (h1 : 1 ≤ j) (h2 : j < t), σ ⟨j - 1, by omega⟩ = true ∧ σ ⟨j, h2⟩ = false
  have hJ_union : ((Finset.range t).filter fun j ↦
      ∃ (h1 : 1 ≤ j) (h2 : j < t), σ ⟨j, h2⟩ ≠ σ ⟨j - 1, by omega⟩) = J_FT ∪ J_TF := by
    ext j
    simp only [J_FT, J_TF, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h1, h2, hne⟩
      cases hb1 : σ ⟨j - 1, by omega⟩ <;> cases hb2 : σ ⟨j, h2⟩
      · exact (hne (hb2.trans hb1.symm)).elim
      · exact Or.inl ⟨hj, h1, h2, hb1, hb2⟩
      · exact Or.inr ⟨hj, h1, h2, hb1, hb2⟩
      · exact (hne (hb2.trans hb1.symm)).elim
    · rintro (⟨hj, h1, h2, hb1, hb2⟩ | ⟨hj, h1, h2, hb1, hb2⟩)
      · exact ⟨hj, h1, h2, by rw [hb1, hb2]; decide⟩
      · exact ⟨hj, h1, h2, by rw [hb1, hb2]; decide⟩
  have hdisj : Disjoint J_FT J_TF := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_filter] at hj1 hj2
    rcases hj1.2 with ⟨_, _, hf, _⟩
    rcases hj2.2 with ⟨_, _, ht, _⟩
    rw [hf] at ht
    exact Bool.false_ne_true ht
  rw [hJ_union, Finset.card_union_of_disjoint hdisj, card_J_FT_eq hwh D, card_J_TF_eq hwh D]
  have hstep_eq := steps_eq_one_add_card_drops D
  omega

/-- Under the correspondence `oddTurnSignsEquivYoungStripe`, the turn count of the checker path
equals `2 * D.steps - 1`. -/
theorem turns_pathOfSigns_eq_two_mul_steps_sub_one {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2)
    (σ : { σ : Fin t → Bool // σ ⟨0, ht⟩ = true ∧
      (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x ∧ Odd (turns (pathOfSigns 1 σ)) }) :
    turns (pathOfSigns 1 σ.1) =
      2 * (oddTurnSignsEquivYoungStripe ht heven hlo hhi σ).steps - 1 := by
  let e := oddTurnSignsEquivYoungStripe ht heven hlo hhi
  have hsymm : (e.symm (e σ)).1 = σ.1 := congrArg Subtype.val (e.symm_apply_apply σ)
  rw [← hsymm]
  have hwh_spec := width_height_spec heven hlo hhi
  exact turns_stripePosMap hwh_spec.2.2.1 (e σ)

/-- Under the inverse correspondence `(oddTurnSignsEquivYoungStripe ...).symm`, the turn count of
the checker path associated to `D` equals `2 * D.steps - 1`. -/
theorem turns_pathOfSigns_symm {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2)
    (D : YoungStripeDiagram (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2)) :
    turns (pathOfSigns 1 ((oddTurnSignsEquivYoungStripe ht heven hlo hhi).symm D).1) =
      2 * D.steps - 1 := by
  have hwh_spec := width_height_spec heven hlo hhi
  exact turns_stripePosMap hwh_spec.2.2.1 D

/-- Under `oddTurnSignsEquivYoungStripe`, the sign factor `(-1)^((turns - 1)/2)` equals
`(-1)^(D.steps - 1)`. -/
theorem neg_one_pow_turns_sub_one_div_two {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2)
    (σ : { σ : Fin t → Bool // σ ⟨0, ht⟩ = true ∧
      (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x ∧ Odd (turns (pathOfSigns 1 σ)) }) :
    (-1 : ℝ) ^ ((turns (pathOfSigns 1 σ.1) - 1) / 2) =
      (-1 : ℝ) ^ ((oddTurnSignsEquivYoungStripe ht heven hlo hhi σ).steps - 1) := by
  have hturns := turns_pathOfSigns_eq_two_mul_steps_sub_one ht heven hlo hhi σ
  have hpos := (oddTurnSignsEquivYoungStripe ht heven hlo hhi σ).steps_pos
  have hexp : (turns (pathOfSigns 1 σ.1) - 1) / 2 =
      (oddTurnSignsEquivYoungStripe ht heven hlo hhi σ).steps - 1 := by
    rw [hturns]
    omega
  rw [hexp]

private lemma re_I_mul_neg_I_pow (k : ℕ) :
    (Complex.I * (-Complex.I) ^ k).re = if Odd k then (-1 : ℝ) ^ ((k - 1) / 2) else 0 := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk)]
    rcases hk with ⟨r, rfl⟩
    have hpow : (-Complex.I) ^ (r + r) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
      rw [← two_mul, pow_mul]
      have hsq : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
      rw [hsq]
      push_cast
      rfl
    rw [hpow, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [ite_eq_left hk]
    rcases hk with ⟨r, rfl⟩
    have hexp : (2 * r + 1 - 1) / 2 = r := by omega
    rw [hexp, pow_add, pow_one, pow_mul]
    have hsq : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
    rw [hsq]
    have hmul : Complex.I * ((-1 : ℂ) ^ r * -Complex.I) =
        (-1 : ℂ) ^ r * -(Complex.I ^ 2) := by
      ring
    rw [hmul, Complex.I_sq, neg_neg, mul_one]
    have hcast : (-1 : ℂ) ^ r = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]

private lemma pathOfSigns_cast {m n : ℕ} (h : m = n) (ε : ℝ) (σ : Fin m → Bool) :
    pathOfSigns ε (σ ∘ Fin.cast h.symm) = pathOfSigns ε σ := by
  subst h
  rfl

private lemma sum_signs_cast {m n : ℕ} (h : m = n) (σ : Fin m → Bool) :
    (∑ i : Fin n, (if (σ ∘ Fin.cast h.symm) i then (1 : ℝ) else -1)) =
      ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) := by
  subst h
  rfl

private lemma admissiblePaths_one_eq_image_signs {t : ℕ} (ht : 1 ≤ t) (x : ℤ) :
    admissiblePaths (x : ℝ) (t : ℝ) 1 =
      ((Finset.univ : Finset (Fin t → Bool)).filter fun σ ↦
        σ ⟨0, ht⟩ = true ∧ (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x).image
        (pathOfSigns 1) := by
  classical
  ext s
  rw [mem_admissiblePaths_iff zero_lt_one, Finset.mem_image]
  constructor
  · intro hs
    have hs_parts := (isAdmissibleCheckerPath_def _ _ _ _).mp hs
    rcases eq_pathOfSigns_of_isCheckerPath zero_lt_one hs_parts.1 hs_parts.2.1 with ⟨σ₀, hσ₀⟩
    have hs_copy := hs
    rw [hσ₀, isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one] at hs_copy
    rcases hs_copy with ⟨hsum, hlen_mul, _, h0⟩
    have hlen : s.length - 1 = t := by
      rw [mul_one] at hlen_mul
      exact_mod_cast hlen_mul
    let σ : Fin t → Bool := σ₀ ∘ Fin.cast hlen.symm
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, ?_⟩,
      (pathOfSigns_cast hlen 1 σ₀).trans hσ₀.symm⟩
    have hsum' : (∑ i : Fin t, (if σ i then (1 : ℝ) else -1)) = (x : ℝ) :=
      (sum_signs_cast hlen σ₀).trans hsum
    have hcast : ((∑ i : Fin t, if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) = (x : ℝ) := by
      push_cast
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsum'
      cases σ i <;> simp
    exact Int.cast_inj.mp hcast
  · rintro ⟨σ, hσ, rfl⟩
    rw [Finset.mem_filter] at hσ
    rw [isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one]
    refine ⟨?_, mul_one _, ht, hσ.2.1⟩
    have hcast : (∑ i : Fin t, (if σ i then (1 : ℝ) else -1)) =
        ((∑ i : Fin t, if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases σ i <;> simp
    rw [hcast, hσ.2.2]

/-- For `1 ≤ t`, `x : ℤ` with `Even ((t : ℤ) + x)` and `-(t : ℤ) + 2 ≤ x ≤ (t : ℤ) - 2`,
`(2 : ℝ) ^ (((t : ℝ) - 1) / 2) * (waveFunction (x : ℝ) (t : ℝ) 1 1).re` equals
`(oddStepCount w h : ℝ) - (evenStepCount w h : ℝ)` where `w = ((t : ℤ) - x).toNat / 2` and
`h = ((t : ℤ) + x).toNat / 2` (§2, paragraph following Definition 1). -/
theorem two_pow_mul_re_waveFunction_eq {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2) :
    (2 : ℝ) ^ (((t : ℝ) - 1) / 2) * (waveFunction (x : ℝ) (t : ℝ) 1 1).re =
      (oddStepCount (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) : ℝ) -
        (evenStepCount (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) : ℝ) := by
  classical
  let w := ((t : ℤ) - x).toNat / 2
  let h := ((t : ℤ) + x).toNat / 2
  rw [waveFunction_def]
  have hbase : (1 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 : ℝ) = 2 := by norm_num
  have hdiv : (1 - (t : ℝ) / 1) / 2 = (1 - (t : ℝ)) / 2 := by ring
  have hconst : (-Complex.I * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = -Complex.I := by simp
  rw [hbase, hdiv, hconst]
  have hre_mul : (((((2 : ℝ) ^ ((1 - (t : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
      ∑ s ∈ admissiblePaths (x : ℝ) (t : ℝ) 1, (-Complex.I) ^ turns s).re) =
      (2 : ℝ) ^ ((1 - (t : ℝ)) / 2) *
        ∑ s ∈ admissiblePaths (x : ℝ) (t : ℝ) 1, (Complex.I * (-Complex.I) ^ turns s).re := by
    rw [mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1
    exact Complex.re_sum _ _
  rw [hre_mul, ← mul_assoc, ← Real.rpow_add two_pos]
  have hexp0 : ((t : ℝ) - 1) / 2 + (1 - (t : ℝ)) / 2 = 0 := by ring
  rw [hexp0, Real.rpow_zero, one_mul]
  rw [admissiblePaths_one_eq_image_signs ht x,
    Finset.sum_image (fun σ₁ _ σ₂ _ h_eq ↦ pathOfSigns_injective one_ne_zero h_eq)]
  have hre_terms :
      ∑ σ ∈ (Finset.univ : Finset (Fin t → Bool)).filter (fun σ ↦
        σ ⟨0, ht⟩ = true ∧ (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x),
        (Complex.I * (-Complex.I) ^ turns (pathOfSigns 1 σ)).re =
      ∑ σ ∈ ((Finset.univ : Finset (Fin t → Bool)).filter (fun σ ↦
        σ ⟨0, ht⟩ = true ∧ (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x)).filter
        (fun σ ↦ Odd (turns (pathOfSigns 1 σ))),
        (-1 : ℝ) ^ ((turns (pathOfSigns 1 σ) - 1) / 2) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (re_I_mul_neg_I_pow _).symm
  rw [hre_terms]
  let e := oddTurnSignsEquivYoungStripe ht heven hlo hhi
  have hsum_bij :
      ∑ σ ∈ ((Finset.univ : Finset (Fin t → Bool)).filter (fun σ ↦
        σ ⟨0, ht⟩ = true ∧ (∑ i : Fin t, if σ i then (1 : ℤ) else -1) = x)).filter
        (fun σ ↦ Odd (turns (pathOfSigns 1 σ))),
        (-1 : ℝ) ^ ((turns (pathOfSigns 1 σ) - 1) / 2) =
      ∑ D : YoungStripeDiagram w h, (-1 : ℝ) ^ (D.steps - 1) := by
    refine Finset.sum_bij (fun σ hσ ↦ e ⟨σ, ?_⟩) ?_ ?_ ?_ ?_
    · rw [Finset.mem_filter, Finset.mem_filter] at hσ
      exact ⟨hσ.1.2.1, hσ.1.2.2, hσ.2⟩
    · intro σ _
      exact Finset.mem_univ _
    · intro σ₁ _ σ₂ _ heq
      exact congrArg Subtype.val (e.injective heq)
    · intro D _
      refine ⟨(e.symm D).1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (e.symm D).2.1, (e.symm D).2.2.1⟩, (e.symm D).2.2.2⟩
      · exact e.apply_symm_apply D
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_filter] at hσ
      exact neg_one_pow_turns_sub_one_div_two ht heven hlo hhi ⟨σ, hσ.1.2.1, hσ.1.2.2, hσ.2⟩
  rw [hsum_bij]
  have hpart : (Finset.univ : Finset (YoungStripeDiagram w h)) =
      oddStepDiagrams w h ∪ evenStepDiagrams w h := by
    ext D
    simp only [Finset.mem_univ, Finset.mem_union, mem_oddStepDiagrams, mem_evenStepDiagrams,
      true_iff]
    exact (Nat.even_or_odd D.steps).symm
  have hdisj : Disjoint (oddStepDiagrams w h) (evenStepDiagrams w h) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    rw [mem_oddStepDiagrams] at h1
    rw [mem_evenStepDiagrams] at h2
    exact (Nat.not_odd_iff_even.mpr h2) h1
  rw [hpart, Finset.sum_union hdisj]
  have hodd_sum : ∑ D ∈ oddStepDiagrams w h, (-1 : ℝ) ^ (D.steps - 1) =
      (oddStepCount w h : ℝ) := by
    have hconst1 : ∀ D ∈ oddStepDiagrams w h, (-1 : ℝ) ^ (D.steps - 1) = 1 := by
      intro D hD
      rw [mem_oddStepDiagrams] at hD
      have hpos := D.steps_pos
      rcases hD with ⟨r, hr⟩
      have hexp : D.steps - 1 = 2 * r := by omega
      rw [hexp]
      simp
    rw [Finset.sum_congr rfl hconst1, Finset.sum_const, nsmul_eq_mul, mul_one, oddStepCount_def]
  have heven_sum : ∑ D ∈ evenStepDiagrams w h, (-1 : ℝ) ^ (D.steps - 1) =
      -(evenStepCount w h : ℝ) := by
    have hconst_neg1 : ∀ D ∈ evenStepDiagrams w h, (-1 : ℝ) ^ (D.steps - 1) = -1 := by
      intro D hD
      rw [mem_evenStepDiagrams] at hD
      have hpos := D.steps_pos
      rcases hD with ⟨r, hr⟩
      have hexp : D.steps - 1 = 2 * (r - 1) + 1 := by omega
      rw [hexp, pow_succ, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hconst_neg1, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      evenStepCount_def]
  rw [hodd_sum, heven_sum, sub_eq_add_neg]

/-- Under the hypotheses of `two_pow_mul_re_waveFunction_eq`, there are strictly more odd-step
`YoungStripeDiagram w h`s than even-step ones if and only if
`0 < (waveFunction (x : ℝ) (t : ℝ) 1 1).re`. -/
theorem oddStepCount_gt_evenStepCount_iff_re_waveFunction_pos {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2) :
    oddStepCount (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) >
        evenStepCount (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) ↔
      0 < (waveFunction (x : ℝ) (t : ℝ) 1 1).re := by
  have hpow : 0 < (2 : ℝ) ^ (((t : ℝ) - 1) / 2) := Real.rpow_pos_of_pos two_pos _
  have heq := two_pow_mul_re_waveFunction_eq ht heven hlo hhi
  constructor
  · intro hgt
    have hpos : (0 : ℝ) <
        (oddStepCount (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) : ℝ) -
          (evenStepCount (((t : ℤ) - x).toNat / 2) (((t : ℤ) + x).toNat / 2) : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hgt)
    rw [← heq] at hpos
    exact pos_of_mul_pos_right hpos hpow.le
  · intro hpos
    have hmul : 0 < (2 : ℝ) ^ (((t : ℝ) - 1) / 2) * (waveFunction (x : ℝ) (t : ℝ) 1 1).re :=
      mul_pos hpow hpos
    rw [heq, sub_pos, Nat.cast_lt] at hmul
    exact hmul

/-- Canonical `YoungDiagram` corner-count version of `two_pow_mul_re_waveFunction_eq`. -/
theorem two_pow_mul_re_waveFunction_eq_corners {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2) :
    (2 : ℝ) ^ (((t : ℝ) - 1) / 2) * (waveFunction (x : ℝ) (t : ℝ) 1 1).re =
      ((oddCornerYoungDiagrams (((t : ℤ) - x).toNat / 2)
          (((t : ℤ) + x).toNat / 2)).card : ℝ) -
        ((evenCornerYoungDiagrams (((t : ℤ) - x).toNat / 2)
          (((t : ℤ) + x).toNat / 2)).card : ℝ) := by
  have hwh := width_height_spec heven hlo hhi
  rw [← oddStepCount_eq_card_oddCornerYoungDiagrams hwh.1 hwh.2.1,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hwh.1 hwh.2.1]
  exact two_pow_mul_re_waveFunction_eq ht heven hlo hhi

/-- Canonical `YoungDiagram` corner-count version of
`oddStepCount_gt_evenStepCount_iff_re_waveFunction_pos`. -/
theorem card_oddCornerYoungDiagrams_gt_even_iff_re_waveFunction_pos {t : ℕ} {x : ℤ}
    (ht : 1 ≤ t) (heven : Even ((t : ℤ) + x)) (hlo : -(t : ℤ) + 2 ≤ x)
    (hhi : x ≤ (t : ℤ) - 2) :
    (oddCornerYoungDiagrams (((t : ℤ) - x).toNat / 2)
        (((t : ℤ) + x).toNat / 2)).card >
      (evenCornerYoungDiagrams (((t : ℤ) - x).toNat / 2)
        (((t : ℤ) + x).toNat / 2)).card ↔
      0 < (waveFunction (x : ℝ) (t : ℝ) 1 1).re := by
  have hwh := width_height_spec heven hlo hhi
  rw [← oddStepCount_eq_card_oddCornerYoungDiagrams hwh.1 hwh.2.1,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hwh.1 hwh.2.1]
  exact oddStepCount_gt_evenStepCount_iff_re_waveFunction_pos ht heven hlo hhi

/-- For positive integers `w` and `h` (`1 ≤ w`, `1 ≤ h`),
`2^((h + w)/2 - 1/2) * ã_1(h - w, h + w - 1, 1, 1) = oddStepCount w h - evenStepCount w h`. -/
theorem two_pow_mul_tildeA1_eq {w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (2 : ℝ) ^ (((h + w : ℕ) : ℝ) / 2 - 1 / 2) *
        tildeA1 ((h : ℤ) - (w : ℤ)) (h + w - 1 : ℕ) 1 1 =
      (oddStepCount w h : ℝ) - (evenStepCount w h : ℝ) := by
  let t : ℕ := h + w
  let x : ℤ := (h : ℤ) - (w : ℤ)
  have ht : 1 ≤ t := by omega
  have heven : Even ((t : ℤ) + x) := ⟨(h : ℤ), by dsimp [t, x]; omega⟩
  have hlo : -(t : ℤ) + 2 ≤ x := by dsimp [t, x]; omega
  have hhi : x ≤ (t : ℤ) - 2 := by dsimp [t, x]; omega
  have hw_eq : ((t : ℤ) - x).toNat / 2 = w := by dsimp [t, x]; omega
  have hh_eq : ((t : ℤ) + x).toNat / 2 = h := by dsimp [t, x]; omega
  have hstep : ((h + w - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    have hle : 1 ≤ h + w := by omega
    rw [Nat.cast_sub hle, Nat.cast_one]
    dsimp [t]
    ring
  have hexp : ((h + w : ℕ) : ℝ) / 2 - 1 / 2 = ((t : ℝ) - 1) / 2 := by
    dsimp [t]
    ring
  have hx_cast : (((h : ℤ) : ℝ) - ((w : ℤ) : ℝ)) = (x : ℝ) := by
    dsimp [x]
    push_cast
    rfl
  rw [tildeA1_def, hstep, hexp, hx_cast]
  have hmain := two_pow_mul_re_waveFunction_eq ht heven hlo hhi
  rw [hw_eq, hh_eq] at hmain
  exact hmain

/-- For `1 ≤ w` and `1 ≤ h`, `oddStepCount w h > evenStepCount w h` holds if and only if
`0 < ã_1(h - w, h + w - 1, 1, 1)`. -/
theorem oddStepCount_gt_evenStepCount_iff_tildeA1_pos {w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    oddStepCount w h > evenStepCount w h ↔
      0 < tildeA1 ((h : ℤ) - (w : ℤ)) (h + w - 1 : ℕ) 1 1 := by
  have hpow : 0 < (2 : ℝ) ^ (((h + w : ℕ) : ℝ) / 2 - 1 / 2) := Real.rpow_pos_of_pos two_pos _
  have heq := two_pow_mul_tildeA1_eq hw hh
  constructor
  · intro hgt
    have hpos : (0 : ℝ) < (oddStepCount w h : ℝ) - (evenStepCount w h : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hgt)
    rw [← heq] at hpos
    exact pos_of_mul_pos_right hpos hpow.le
  · intro hpos
    have hmul : 0 < (2 : ℝ) ^ (((h + w : ℕ) : ℝ) / 2 - 1 / 2) *
        tildeA1 ((h : ℤ) - (w : ℤ)) (h + w - 1 : ℕ) 1 1 :=
      mul_pos hpow hpos
    rw [heq, sub_pos, Nat.cast_lt] at hmul
    exact hmul

/-- Canonical `YoungDiagram` corner-count version of `two_pow_mul_tildeA1_eq`. -/
theorem two_pow_mul_tildeA1_eq_corners {w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (2 : ℝ) ^ (((h + w : ℕ) : ℝ) / 2 - 1 / 2) *
        tildeA1 ((h : ℤ) - (w : ℤ)) (h + w - 1 : ℕ) 1 1 =
      ((oddCornerYoungDiagrams w h).card : ℝ) - ((evenCornerYoungDiagrams w h).card : ℝ) := by
  rw [← oddStepCount_eq_card_oddCornerYoungDiagrams hw hh,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hw hh]
  exact two_pow_mul_tildeA1_eq hw hh

/-- Canonical `YoungDiagram` corner-count version of
`oddStepCount_gt_evenStepCount_iff_tildeA1_pos`: for `1 ≤ w` and `1 ≤ h`, there are strictly more
`w × h` canonical `YoungDiagram`s with an odd number of corners than with an even number of
corners if and only if `0 < ã_1(h - w, h + w - 1, 1, 1)`. -/
theorem card_oddCornerYoungDiagrams_gt_even_iff_tildeA1_pos {w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (oddCornerYoungDiagrams w h).card > (evenCornerYoungDiagrams w h).card ↔
      0 < tildeA1 ((h : ℤ) - (w : ℤ)) (h + w - 1 : ℕ) 1 1 := by
  rw [← oddStepCount_eq_card_oddCornerYoungDiagrams hw hh,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hw hh]
  exact oddStepCount_gt_evenStepCount_iff_tildeA1_pos hw hh


end Papers.arxiv_2210_07306
