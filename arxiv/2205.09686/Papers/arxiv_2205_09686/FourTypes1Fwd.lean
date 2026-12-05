module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps
public import Papers.arxiv_2205_09686.TwoStarCriteria
public import Papers.arxiv_2205_09686.FourTypes1

/-!
# Two-Star Dyck Paths with $L(D) = 4$: Type 1 Forward Construction

Forward modified Motzkin word construction and criteria verification for the first subfamily of
two-star Dyck paths in $\widehat{\mathcal{D}}_n$: paths satisfying
$x_1(D) \notin \{y_2(D), y_2(D) + 1\}$.

## Main declarations

- `buildL4Type1Word`, `buildL4Type1Word_def`: forward modified Motzkin word map from
  $((j_1, j_2), M)$.
- `invL4Type1Mbar`, `invL4Type1Mbar_def`: sequential inverse deletion map.
- `buildL4Type1Word_spec`: proof that `buildL4Type1Word` produces a valid two-star modified
  Motzkin word satisfying `IsTwoStarFourCriteria`, $x_1 \notin \{y_2, y_2 + 1\}$, and right
  inversion under `invL4Type1Mbar`.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:707–739` (forward direction of `Lemma \ref{L4Type1}`): `buildL4Type1Word`,
  `buildL4Type1Word_spec`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Type 1 Enumeration (`x₁(D) ∉ {y₂(D), y₂(D) + 1}`) -/

theorem starMotzkinOfDyck_dyckOfStarMotzkin_t1 {n : ℕ} (hn : 1 ≤ n)
    (M : StarMotzkinWord (n - 1)) : starMotzkinOfDyck hn (dyckOfStarMotzkin hn M) = M := by
  rw [← starMotzkinEquivDyck_apply n hn M, ← starMotzkinEquivDyck_symm_apply n hn]
  exact (starMotzkinEquivDyck n hn).symm_apply_apply M

theorem card_fin_lt_pairs :
    ∀ m : ℕ, Fintype.card { p : Fin m × Fin m // p.1 < p.2 } = m.choose 2
  | 0 => Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i⟩
  | m + 1 => by
    let e : { p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2 } ≃
        { q : Fin m × Fin m // q.1 < q.2 } ⊕ Fin m :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
          if hb : b.1 < m then
            Sum.inl ⟨(⟨a.1, lt_trans hab hb⟩, ⟨b.1, hb⟩), hab⟩
          else
            Sum.inr ⟨a.1, by have := b.2; change a.1 < b.1 at hab; omega⟩
        invFun
          | Sum.inl ⟨⟨a, b⟩, hab⟩ =>
            ⟨(⟨a.1, lt_trans a.2 (Nat.lt_succ_self m)⟩,
              ⟨b.1, lt_trans b.2 (Nat.lt_succ_self m)⟩), hab⟩
          | Sum.inr a => ⟨(⟨a.1, lt_trans a.2 (Nat.lt_succ_self m)⟩, ⟨m, Nat.lt_succ_self m⟩), a.2⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          dsimp only; split_ifs with hb
          · rfl
          · have hbm : b.1 = m := by have := b.2; omega
            exact Subtype.ext (Prod.ext rfl (Fin.ext hbm.symm))
        right_inv
          | Sum.inl ⟨⟨a, b⟩, hab⟩ => by dsimp only; simp [b.2]
          | Sum.inr a => by dsimp only; simp }
    rw [Fintype.card_congr e, Fintype.card_sum, card_fin_lt_pairs m, Fintype.card_fin,
      Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

/-- Forward modified Motzkin word construction for two-star paths in $\widehat{\mathcal{D}}_n$
with $x_1(D) \notin \{y_2(D), y_2(D) + 1\}$. -/
def buildL4Type1Word (j₁ j₂ : ℕ) (m : List Combinatorics.MotzkinStep) : List StarMotzkinStep :=
  let mbar := insertAt (insertAt (m.map motzkinStepToStar) j₁ [.star]) j₂ [.star]
  let xb₁ := countBeforeStar .up 0 mbar
  let yb₁ := countBeforeStar .down 0 mbar
  let xb₂ := countBeforeStar .up 1 mbar
  let yb₂ := countBeforeStar .down 1 mbar
  let w₁ := insertBeforeNth (· == .down) mbar xb₂ [.down]
  let w₂ := insertBeforeNth (· == .down) w₁ xb₁ [.down]
  let w₃ := insertAfterNth (· == .up) w₂ yb₂ [.up]
  insertAfterNth (· == .up) w₃ yb₁ [.up]

theorem buildL4Type1Word_def (j₁ j₂ : ℕ) (m : List Combinatorics.MotzkinStep) :
    buildL4Type1Word j₁ j₂ m =
      let mbar := insertAt (insertAt (m.map motzkinStepToStar) j₁ [.star]) j₂ [.star]
      let xb₁ := countBeforeStar .up 0 mbar
      let yb₁ := countBeforeStar .down 0 mbar
      let xb₂ := countBeforeStar .up 1 mbar
      let yb₂ := countBeforeStar .down 1 mbar
      let w₁ := insertBeforeNth (· == .down) mbar xb₂ [.down]
      let w₂ := insertBeforeNth (· == .down) w₁ xb₁ [.down]
      let w₃ := insertAfterNth (· == .up) w₂ yb₂ [.up]
      insertAfterNth (· == .up) w₃ yb₁ [.up] := by
  unfold buildL4Type1Word; rfl

/-- Pre-insertion two-star modified Motzkin word $\overline{M}$ recovered from $w = M^*_D$ by
sequentially deleting two `.up` steps and two `.down` steps when
$x_1(D) \notin \{y_2(D), y_2(D) + 1\}$. -/
def invL4Type1Mbar (w : List StarMotzkinStep) : List StarMotzkinStep :=
  let x₁ := countBeforeStar .up 0 w
  let y₁ := countBeforeStar .down 0 w
  let x₂ := countBeforeStar .up 1 w
  let y₂ := countBeforeStar .down 1 w
  let yb₂ := if x₁ < y₂ then y₂ - 1 else y₂
  let xb₁ := if x₁ < y₂ then x₁ - 1 else x₁ - 2
  let w₃ := deleteAtNth (· == .up) w y₁
  let w₂ := deleteAtNth (· == .up) w₃ yb₂
  let w₁ := deleteAtNth (· == .down) w₂ xb₁
  deleteAtNth (· == .down) w₁ (x₂ - 2)

theorem invL4Type1Mbar_def (w : List StarMotzkinStep) :
    invL4Type1Mbar w =
      let x₁ := countBeforeStar .up 0 w
      let y₁ := countBeforeStar .down 0 w
      let x₂ := countBeforeStar .up 1 w
      let y₂ := countBeforeStar .down 1 w
      let yb₂ := if x₁ < y₂ then y₂ - 1 else y₂
      let xb₁ := if x₁ < y₂ then x₁ - 1 else x₁ - 2
      let w₃ := deleteAtNth (· == .up) w y₁
      let w₂ := deleteAtNth (· == .up) w₃ yb₂
      let w₁ := deleteAtNth (· == .down) w₂ xb₁
      deleteAtNth (· == .down) w₁ (x₂ - 2) := by
  unfold invL4Type1Mbar; rfl

theorem buildL4Type1Word_spec {n : ℕ} (hn : 7 ≤ n)
    (p : { p : Fin (n - 5) × Fin (n - 5) // p.1 < p.2 }) (M : MotzkinListWord (n - 7)) :
    let j₁ := p.1.1.1
    let j₂ := p.1.2.1
    let w := buildL4Type1Word j₁ j₂ M.1
    w.length = n - 1 ∧ IsStarMotzkinList w ∧ w.count .star = 2 ∧
      IsTwoStarFourCriteria n w ∧
      countBeforeStar .up 0 w ≠ countBeforeStar .down 1 w ∧
      countBeforeStar .up 0 w ≠ countBeforeStar .down 1 w + 1 ∧
      let mbar := invL4Type1Mbar w
      starIndices mbar = [j₁, j₂] ∧ eraseStars mbar = M.1 := by
  set j₁ := p.1.1.1
  set j₂ := p.1.2.1
  have hj12 : j₁ < j₂ := p.2
  have hj2_lt : j₂ < n - 5 := p.1.2.2
  have hj1_le_m : j₁ ≤ (M.1.map motzkinStepToStar).length := by simp [M.2.1]; omega
  have hj2_le_m1 : j₂ ≤ (M.1.map motzkinStepToStar).length + 1 := by simp [M.2.1]; omega
  let mbar := insertAt (insertAt (M.1.map motzkinStepToStar) j₁ [.star]) j₂ [.star]
  have hmbar_len : mbar.length = n - 5 := by simp [mbar, M.2.1]; omega
  have hmbar_sm : IsStarMotzkinList mbar :=
    isStarMotzkinList_insertAt_star (isStarMotzkinList_insertAt_star
      ((isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2) j₁) j₂
  have hmbar_si : starIndices mbar = [j₁, j₂] :=
    starIndices_insertAt_insertAt_star (count_star_map_motzkinStepToStar_ft M.1) hj12 hj2_le_m1
  have hmbar_er : eraseStars mbar = M.1 := by
    dsimp only [mbar]
    rw [eraseStars_insertAt_star, eraseStars_insertAt_star, eraseStars_map_motzkinStepToStar]
  set xb₁ := countBeforeStar .up 0 mbar
  set yb₁ := countBeforeStar .down 0 mbar
  set xb₂ := countBeforeStar .up 1 mbar
  set yb₂ := countBeforeStar .down 1 mbar
  have hxb₁_tk : (mbar.take j₁).count .up = xb₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (k := j₁) (by simp [hmbar_si])).symm
  have hyb₁_tk : (mbar.take j₁).count .down = yb₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (k := j₁) (by simp [hmbar_si])).symm
  have hxb₂_tk : (mbar.take j₂).count .up = xb₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (k := j₂) (by simp [hmbar_si])).symm
  have hyb₂_tk : (mbar.take j₂).count .down = yb₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (k := j₂) (by simp [hmbar_si])).symm
  have hmbar_j1 : mbar[j₁]? = some .star := (mem_starIndices_iff mbar j₁).mp (by simp [hmbar_si])
  have hmbar_j2 : mbar[j₂]? = some .star := (mem_starIndices_iff mbar j₂).mp (by simp [hmbar_si])
  have hyb₁_xb₁ : yb₁ ≤ xb₁ := by
    rw [← hyb₁_tk, ← hxb₁_tk]; exact starMotzkin_prefix_down_le_up hmbar_sm j₁
  have hyb₂_xb₂ : yb₂ ≤ xb₂ := by
    rw [← hyb₂_tk, ← hxb₂_tk]; exact starMotzkin_prefix_down_le_up hmbar_sm j₂
  have hxb₁_xb₂ : xb₁ ≤ xb₂ := by
    rw [← hxb₁_tk, ← hxb₂_tk]; exact count_take_mono .up mbar hj12.le
  have hyb₁_yb₂ : yb₁ ≤ yb₂ := by
    rw [← hyb₁_tk, ← hyb₂_tk]; exact count_take_mono .down mbar hj12.le
  have hxb₂_d : xb₂ ≤ mbar.count .down := by
    rw [← starMotzkin_count_up_eq_down hmbar_sm, ← hxb₂_tk]
    have := congrArg (List.count .up) (List.take_append_drop j₂ mbar)
    rw [List.count_append] at this; omega
  have hyb₂_u : yb₂ ≤ mbar.count .up := by
    rw [← hyb₂_tk]
    have := congrArg (List.count .down) (List.take_append_drop j₂ mbar)
    rw [List.count_append, ← starMotzkin_count_up_eq_down hmbar_sm] at this; omega
  have hmbar_j21_d : (mbar.take (j₂ + 1)).count .down = yb₂ := by
    rw [List.take_add_one, hmbar_j2, Option.toList_some, List.count_append, hyb₂_tk]; simp
  have hmbar_j11_d : (mbar.take (j₁ + 1)).count .down = yb₁ := by
    rw [List.take_add_one, hmbar_j1, Option.toList_some, List.count_append, hyb₁_tk]; simp
  have hmbar_j11_u : (mbar.take (j₁ + 1)).count .up = xb₁ := by
    rw [List.take_add_one, hmbar_j1, Option.toList_some, List.count_append, hxb₁_tk]; simp
  set pd₂ := posBeforeNth (· == .down) mbar xb₂
  have hpd₂_le : pd₂ ≤ mbar.length := posBeforeNth_le_length _ mbar xb₂
  have hj2_lt_pd₂ : j₂ + 1 ≤ pd₂ :=
    le_posBeforeNth (by omega) (by rw [← List.count_eq_countP, hmbar_j21_d]; exact hyb₂_xb₂)
  let w₁ := insertBeforeNth (· == .down) mbar xb₂ [.down]
  have hw₁_eq : w₁ = insertAt mbar pd₂ [.down] := insertBeforeNth_eq_insertAt _ mbar xb₂ [.down]
  have hw₁_len : w₁.length = n - 4 := by rw [hw₁_eq, length_insertAt, hmbar_len]; simp; omega
  have hw₁_cnt_d : w₁.count .down = mbar.count .down + 1 := by
    rw [hw₁_eq, count_insertAt]; simp
  have hw₁_cnt_u : w₁.count .up = mbar.count .up := by rw [hw₁_eq, count_insertAt]; simp
  have hw₁_j11_d : (w₁.take (j₁ + 1)).count .down = yb₁ := by
    rw [hw₁_eq, take_insertAt_le hpd₂_le (by omega), hmbar_j11_d]
  have hw₁_j2_d : (w₁.take j₂).count .down = yb₂ := by
    rw [hw₁_eq, take_insertAt_le hpd₂_le (by omega), hyb₂_tk]
  have hw₁_j21_d : (w₁.take (j₂ + 1)).count .down = yb₂ := by
    rw [hw₁_eq, take_insertAt_le hpd₂_le hj2_lt_pd₂, hmbar_j21_d]
  have hw₁_pd21_d : (w₁.take (pd₂ + 1)).count .down = xb₂ + 1 := by
    rw [hw₁_eq, count_take_insertAt_singleton hpd₂_le (by omega), Nat.add_sub_cancel]
    have hc : (mbar.take pd₂).count .down = xb₂ := by
      rw [List.count_eq_countP]; exact countP_take_posBeforeNth (by rwa [← List.count_eq_countP])
    rw [hc]; simp
  set pd₁ := posBeforeNth (· == .down) w₁ xb₁
  have hpd₁_le : pd₁ ≤ w₁.length := posBeforeNth_le_length _ w₁ xb₁
  have hj1_lt_pd₁ : j₁ + 1 ≤ pd₁ :=
    le_posBeforeNth (by omega) (by rw [← List.count_eq_countP, hw₁_j11_d]; exact hyb₁_xb₁)
  have hpd₁_le_pd₂ : pd₁ ≤ pd₂ := by
    have hlt : pd₁ < pd₂ + 1 :=
      posBeforeNth_lt (by rw [← List.count_eq_countP, hw₁_pd21_d]; omega)
    omega
  have hpd₁_vs_j2 : (xb₁ < yb₂ → pd₁ < j₂) ∧ (yb₂ ≤ xb₁ → j₂ + 1 ≤ pd₁) :=
    ⟨fun h ↦ posBeforeNth_lt (by rw [← List.count_eq_countP, hw₁_j2_d]; exact h),
     fun h ↦ le_posBeforeNth (by omega) (by rw [← List.count_eq_countP, hw₁_j21_d]; exact h)⟩
  let w₂ := insertBeforeNth (· == .down) w₁ xb₁ [.down]
  have hw₂_eq : w₂ = insertAt w₁ pd₁ [.down] := insertBeforeNth_eq_insertAt _ w₁ xb₁ [.down]
  have hw₂_len : w₂.length = n - 3 := by rw [hw₂_eq, length_insertAt, hw₁_len]; simp; omega
  have hw₂_cnt_u : w₂.count .up = mbar.count .up := by
    rw [hw₂_eq, count_insertAt, hw₁_cnt_u]; simp
  have hw₂_j1_u : (w₂.take j₁).count .up = xb₁ := by
    rw [hw₂_eq, take_insertAt_le hpd₁_le (by omega), hw₁_eq,
      take_insertAt_le hpd₂_le (by omega), hxb₁_tk]
  have hw₂_j11_u : (w₂.take (j₁ + 1)).count .up = xb₁ := by
    rw [hw₂_eq, take_insertAt_le hpd₁_le hj1_lt_pd₁, hw₁_eq,
      take_insertAt_le hpd₂_le (by omega), hmbar_j11_u]
  have hw₂_j21_u : xb₁ < yb₂ → (w₂.take (j₂ + 1)).count .up = xb₂ := fun hlt ↦ by
    have hp1 : pd₁ < j₂ := hpd₁_vs_j2.1 hlt
    rw [hw₂_eq, count_take_insertAt_singleton hpd₁_le (by omega), Nat.add_sub_cancel,
      hw₁_eq, take_insertAt_le hpd₂_le (by omega), hxb₂_tk]
    simp
  set pu₂ := posAfterNth (· == .up) w₂ yb₂
  have hpu₂_le : pu₂ ≤ w₂.length := posAfterNth_le_length _ w₂ yb₂
  have hpu₂_case : (xb₁ < yb₂ → j₁ + 1 < pu₂ ∧ pu₂ ≤ j₂ + 1) ∧ (yb₂ ≤ xb₁ → pu₂ ≤ j₁) :=
    ⟨fun hlt ↦ ⟨lt_posAfterNth (by rw [← List.count_eq_countP, hw₂_cnt_u]; exact hyb₂_u)
        (by rw [← List.count_eq_countP, hw₂_j11_u]; exact hlt),
      posAfterNth_le (by rw [← List.count_eq_countP, hw₂_j21_u hlt]; exact hyb₂_xb₂)⟩,
     fun hge ↦ posAfterNth_le (by rw [← List.count_eq_countP, hw₂_j1_u]; exact hge)⟩
  have hpu₂_le_pd₂ : pu₂ ≤ pd₂ := by
    by_cases hlt : xb₁ < yb₂
    · have := (hpu₂_case.1 hlt).2; omega
    · have := hpu₂_case.2 (by omega); omega
  let w₃ := insertAfterNth (· == .up) w₂ yb₂ [.up]
  have hw₃_eq : w₃ = insertAt w₂ pu₂ [.up] := insertAfterNth_eq_insertAt _ w₂ yb₂ [.up]
  have hw₃_len : w₃.length = n - 2 := by rw [hw₃_eq, length_insertAt, hw₂_len]; simp; omega
  have hw₃_cnt_u : w₃.count .up = mbar.count .up + 1 := by
    rw [hw₃_eq, count_insertAt, hw₂_cnt_u]; simp
  set pu₁ := posAfterNth (· == .up) w₃ yb₁
  have hpu₁_le : pu₁ ≤ w₃.length := posAfterNth_le_length _ w₃ yb₁
  have hpu₁_le_pu₂ : pu₁ ≤ pu₂ ∧ pu₁ ≤ j₁ := by
    by_cases hlt : xb₁ < yb₂
    · obtain ⟨h1, _⟩ := hpu₂_case.1 hlt
      have hw₃_j1_u : (w₃.take j₁).count .up = xb₁ := by
        rw [hw₃_eq, take_insertAt_le hpu₂_le (by omega), hw₂_j1_u]
      have hp1 : pu₁ ≤ j₁ :=
        posAfterNth_le (by rw [← List.count_eq_countP, hw₃_j1_u]; exact hyb₁_xb₁)
      exact ⟨by omega, hp1⟩
    · have hp2 : pu₂ ≤ j₁ := hpu₂_case.2 (by omega)
      have hw₃_pu2_u : (w₃.take pu₂).count .up = yb₂ := by
        rw [hw₃_eq, take_insertAt_le hpu₂_le le_rfl, List.count_eq_countP]
        exact countP_take_posAfterNth (by rw [← List.count_eq_countP, hw₂_cnt_u]; exact hyb₂_u)
      have hp1 : pu₁ ≤ pu₂ :=
        posAfterNth_le (by rw [← List.count_eq_countP, hw₃_pu2_u]; exact hyb₁_yb₂)
      exact ⟨hp1, le_trans hp1 hp2⟩
  let w := insertAfterNth (· == .up) w₃ yb₁ [.up]
  have hw_eq : w = insertAt w₃ pu₁ [.up] := insertAfterNth_eq_insertAt _ w₃ yb₁ [.up]
  have hw_def : buildL4Type1Word j₁ j₂ M.1 = w := rfl
  dsimp only
  rw [hw_def]
  have hw_len : w.length = n - 1 := by rw [hw_eq, length_insertAt, hw₃_len]; simp; omega
  have hw_sm : IsStarMotzkinList w := by
    let u₁ := insertAfterNth (· == .up) w₁ yb₂ [.up]
    have hu₁_sm : IsStarMotzkinList u₁ :=
      isStarMotzkinList_insertUpDown hmbar_sm (k := j₂) (by omega)
        (by rw [hxb₂_tk]; exact hyb₂_xb₂) (by rw [hyb₂_tk]; exact hyb₂_xb₂)
    have hw₃_comm : w₃ = insertBeforeNth (· == .down) u₁ xb₁ [.down] := by
      dsimp only [w₃, w₂, u₁]
      exact insertAfterNth_insertBeforeNth_comm (fun c h ↦ by simp [beq_iff_eq.mp h])
        (by decide) (by decide) (by rw [← List.count_eq_countP, hw₁_cnt_u]; exact hyb₂_u)
    have hpu₂_u1 : posAfterNth (· == .up) w₁ yb₂ ≤ w₁.length := posAfterNth_le_length _ w₁ yb₂
    have hu₁_eq : u₁ = insertAt w₁ (posAfterNth (· == .up) w₁ yb₂) [.up] :=
      insertAfterNth_eq_insertAt _ w₁ yb₂ [.up]
    set ku := if posAfterNth (· == .up) w₁ yb₂ ≤ j₁ then j₁ + 1 else j₁
    have hku_le : ku ≤ u₁.length := by
      rw [hu₁_eq, length_insertAt, hw₁_len]; dsimp only [ku]; split_ifs <;> simp <;> omega
    have hu₁_ku_d : (u₁.take ku).count .down = yb₁ := by
      rw [hu₁_eq]; dsimp only [ku]; split_ifs with hle
      · rw [count_take_insertAt_singleton hpu₂_u1 (by omega), Nat.add_sub_cancel,
          hw₁_eq, take_insertAt_le hpd₂_le (by omega), hyb₁_tk]; simp
      · rw [take_insertAt_le hpu₂_u1 (by omega), hw₁_eq,
          take_insertAt_le hpd₂_le (by omega), hyb₁_tk]
    have hu₁_ku_u : yb₁ ≤ (u₁.take ku).count .up := by
      rw [hu₁_eq]; dsimp only [ku]; split_ifs with hle
      · rw [count_take_insertAt_singleton hpu₂_u1 (by omega), Nat.add_sub_cancel,
          hw₁_eq, take_insertAt_le hpd₂_le (by omega), hxb₁_tk]; simp; omega
      · rw [take_insertAt_le hpu₂_u1 (by omega), hw₁_eq,
          take_insertAt_le hpd₂_le (by omega), hxb₁_tk]; exact hyb₁_xb₁
    dsimp only [w]; rw [hw₃_comm]
    exact isStarMotzkinList_insertUpDown hu₁_sm hku_le hu₁_ku_u (by rw [hu₁_ku_d]; exact hyb₁_xb₁)
  have hw₁_si : starIndices w₁ = [j₁, j₂] := by
    rw [hw₁_eq, starIndices_insertAt_ne_star (by decide) hpd₂_le, hmbar_si]
    simp [show j₁ < pd₂ by omega, show j₂ < pd₂ by omega]
  set k₁_w := if xb₁ < yb₂ then j₁ + 1 else j₁ + 2
  set k₂_w := if xb₁ < yb₂ then j₂ + 3 else j₂ + 2
  have hsi : starIndices w = [k₁_w, k₂_w] := by
    by_cases hlt : xb₁ < yb₂
    · have hp_d1 := hpd₁_vs_j2.1 hlt
      obtain ⟨hp_u2a, hp_u2b⟩ := hpu₂_case.1 hlt
      have hw₂_si : starIndices w₂ = [j₁, j₂ + 1] := by
        rw [hw₂_eq, starIndices_insertAt_ne_star (by decide) hpd₁_le, hw₁_si]
        simp [show j₁ < pd₁ by omega, show ¬j₂ < pd₁ by omega]
      have hw₃_si : starIndices w₃ = [j₁, j₂ + 2] := by
        rw [hw₃_eq, starIndices_insertAt_ne_star (by decide) hpu₂_le, hw₂_si]
        simp [show j₁ < pu₂ by omega, show ¬j₂ + 1 < pu₂ by omega]
      rw [hw_eq, starIndices_insertAt_ne_star (by decide) hpu₁_le, hw₃_si]
      simp [k₁_w, k₂_w, hlt, show ¬j₁ < pu₁ by omega, show ¬j₂ + 2 < pu₁ by omega]
    · have hp_d1 := hpd₁_vs_j2.2 (by omega)
      have hp_u2 := hpu₂_case.2 (by omega)
      have hw₂_si : starIndices w₂ = [j₁, j₂] := by
        rw [hw₂_eq, starIndices_insertAt_ne_star (by decide) hpd₁_le, hw₁_si]
        simp [show j₁ < pd₁ by omega, show j₂ < pd₁ by omega]
      have hw₃_si : starIndices w₃ = [j₁ + 1, j₂ + 1] := by
        rw [hw₃_eq, starIndices_insertAt_ne_star (by decide) hpu₂_le, hw₂_si]
        simp [show ¬j₁ < pu₂ by omega, show ¬j₂ < pu₂ by omega]
      rw [hw_eq, starIndices_insertAt_ne_star (by decide) hpu₁_le, hw₃_si]
      simp [k₁_w, k₂_w, hlt, show ¬j₁ + 1 < pu₁ by omega, show ¬j₂ + 1 < pu₁ by omega]
  have hw_st : w.count .star = 2 := by rw [← starIndices_length, hsi]; rfl
  have hx1 : countBeforeStar .up 0 w = if xb₁ < yb₂ then xb₁ + 1 else xb₁ + 2 := by
    rw [countBeforeStar_of_getElem? (k := k₁_w) (by simp [hsi])]
    by_cases hlt : xb₁ < yb₂
    · obtain ⟨hp_u2a, _⟩ := hpu₂_case.1 hlt
      simp only [k₁_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega), Nat.add_sub_cancel,
        hw₃_eq, take_insertAt_le hpu₂_le (by omega), hw₂_j1_u]
      simp
    · have hp_u2 := hpu₂_case.2 (by omega)
      simp only [k₁_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
        show j₁ + 2 - 1 = j₁ + 1 by omega,
        hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega), Nat.add_sub_cancel, hw₂_j1_u]
      simp
  have hy1 : countBeforeStar .down 0 w = yb₁ := by
    rw [countBeforeStar_of_getElem? (k := k₁_w) (by simp [hsi])]
    by_cases hlt : xb₁ < yb₂
    · obtain ⟨hp_u2a, _⟩ := hpu₂_case.1 hlt
      simp only [k₁_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega), Nat.add_sub_cancel,
        hw₃_eq, take_insertAt_le hpu₂_le (by omega),
        hw₂_eq, take_insertAt_le hpd₁_le (by omega),
        hw₁_eq, take_insertAt_le hpd₂_le (by omega), hyb₁_tk]
      simp
    · have hp_u2 := hpu₂_case.2 (by omega)
      simp only [k₁_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
        show j₁ + 2 - 1 = j₁ + 1 by omega,
        hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega), Nat.add_sub_cancel,
        hw₂_eq, take_insertAt_le hpd₁_le (by omega),
        hw₁_eq, take_insertAt_le hpd₂_le (by omega), hyb₁_tk]
      simp
  have hx2 : countBeforeStar .up 1 w = xb₂ + 2 := by
    rw [countBeforeStar_of_getElem? (k := k₂_w) (by simp [hsi])]
    by_cases hlt : xb₁ < yb₂
    · obtain ⟨_, hp_u2b⟩ := hpu₂_case.1 hlt
      simp only [k₂_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
        show j₂ + 3 - 1 = j₂ + 2 by omega,
        hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega),
        show j₂ + 2 - 1 = j₂ + 1 by omega, hw₂_j21_u hlt]
      simp
    · have hp_d1 := hpd₁_vs_j2.2 (by omega)
      have hp_u2 := hpu₂_case.2 (by omega)
      simp only [k₂_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
        show j₂ + 2 - 1 = j₂ + 1 by omega,
        hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega), Nat.add_sub_cancel,
        hw₂_eq, take_insertAt_le hpd₁_le (by omega),
        hw₁_eq, take_insertAt_le hpd₂_le (by omega), hxb₂_tk]
      simp
  have hy2 : countBeforeStar .down 1 w = if xb₁ < yb₂ then yb₂ + 1 else yb₂ := by
    rw [countBeforeStar_of_getElem? (k := k₂_w) (by simp [hsi])]
    by_cases hlt : xb₁ < yb₂
    · have hp_d1 := hpd₁_vs_j2.1 hlt
      obtain ⟨_, hp_u2b⟩ := hpu₂_case.1 hlt
      simp only [k₂_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
        show j₂ + 3 - 1 = j₂ + 2 by omega,
        hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega),
        show j₂ + 2 - 1 = j₂ + 1 by omega,
        hw₂_eq, count_take_insertAt_singleton hpd₁_le (by omega), Nat.add_sub_cancel, hw₁_j2_d]
      simp
    · have hp_d1 := hpd₁_vs_j2.2 (by omega)
      have hp_u2 := hpu₂_case.2 (by omega)
      simp only [k₂_w, hlt, ↓reduceIte]
      rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
        show j₂ + 2 - 1 = j₂ + 1 by omega,
        hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega), Nat.add_sub_cancel,
        hw₂_eq, take_insertAt_le hpd₁_le (by omega), hw₁_j2_d]
      simp
  have hcrit : IsTwoStarFourCriteria n w := by
    rw [isTwoStarFourCriteria_iff, hx1, hy1, hx2, hy2]
    have hpd_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .down) (by decide)
    have hpu_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .up) (by decide)
    have hp_d2 := posBeforeNth_followed_or_last (p := (· == .down)) StarMotzkinStep.down
      (w := mbar) (m := xb₂) (by rwa [← List.count_eq_countP])
    dsimp only at hp_d2
    rw [show posBeforeNth (· == .down) mbar xb₂ = pd₂ from rfl, ← hw₁_eq] at hp_d2
    have hfol_w1 : w₁[pd₂ + 1]? = some .down ∨ pd₂ + 1 = w₁.length := by
      rcases hp_d2.2.2.2 with hany | ⟨_, hlast⟩
      · cases hc : w₁[pd₂ + 1]? with
        | none => rw [hp_d2.2.2.1] at hc; simp [hc] at hany
        | some c =>
          rw [hp_d2.2.2.1] at hc; simp only [hc, Option.any_some, beq_iff_eq] at hany
          subst hany; exact Or.inl rfl
      · exact Or.inr (by rw [hw₁_eq, length_insertAt, hlast]; simp)
    have hp_d2_w2 := followed_or_last_insertAt_le hpd₁_le_pd₂ hp_d2.1 hp_d2.2.1 hfol_w1 (c := .down)
    rw [← hw₂_eq] at hp_d2_w2
    have hp_d2_w3 := followed_or_last_insertAt_le (by omega : pu₂ ≤ pd₂ + 1)
      hp_d2_w2.1 hp_d2_w2.2.1 hp_d2_w2.2.2 (c := .up)
    rw [← hw₃_eq, show pd₂ + 1 + 1 = pd₂ + 2 by omega, show pd₂ + 1 + 2 = pd₂ + 3 by omega]
      at hp_d2_w3
    have hp_d2_w := followed_or_last_insertAt_le (by omega : pu₁ ≤ pd₂ + 2)
      hp_d2_w3.1 hp_d2_w3.2.1 hp_d2_w3.2.2 (c := .up)
    rw [← hw_eq, show pd₂ + 2 + 1 = pd₂ + 3 by omega, show pd₂ + 2 + 2 = pd₂ + 4 by omega]
      at hp_d2_w
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isFollowedBy_iff]
      have hp_d1 := posBeforeNth_followed_or_last (p := (· == .down)) StarMotzkinStep.down
        (w := w₁) (m := xb₁) (by rw [← List.count_eq_countP, hw₁_cnt_d]; omega)
      dsimp only at hp_d1
      rw [show posBeforeNth (· == .down) w₁ xb₁ = pd₁ from rfl, ← hw₂_eq] at hp_d1
      have hw₂_pd1_next : w₂[pd₁ + 1]? = some .down := by
        rcases hp_d1.2.2.2 with hany | ⟨hxb1_all, _⟩
        · rw [hp_d1.2.2.1]; cases hc : w₁[pd₁]? with
          | none => simp [hc] at hany
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hany; subst hany; rfl
        · rw [← List.count_eq_countP, hw₁_cnt_d] at hxb1_all; omega
      have hpu2_ne : pu₂ ≠ pd₁ + 1 := fun heq ↦ by
        have hp_u2 := posAfterNth_preceded_or_zero (p := (· == .up)) (w := w₂) (m := yb₂)
          StarMotzkinStep.up (by rw [← List.count_eq_countP, hw₂_cnt_u]; exact hyb₂_u)
        dsimp only at hp_u2
        rw [show posAfterNth (· == .up) w₂ yb₂ = pu₂ from rfl] at hp_u2
        rcases hp_u2.2.2 with ⟨_, h0⟩ | ⟨_, _, hprev⟩
        · omega
        · rw [heq, Nat.add_sub_cancel,
            getElem?_insertAt_lt (by omega) (Nat.lt_succ_self _), hp_d1.2.1] at hprev
          simp at hprev
      set q₁ := if pu₂ ≤ pd₁ then pd₁ + 2 else pd₁ + 1
      have hq₁_props : q₁ < w.length ∧ w[q₁]? = some .down ∧ w[q₁ + 1]? = some .down ∧
          (w.take q₁).count .down = xb₁ := by
        have hcnt_w1 : (w₁.take pd₁).count .down = xb₁ := by
          rw [List.count_eq_countP]
          exact countP_take_posBeforeNth (by rw [← List.count_eq_countP, hw₁_cnt_d]; omega)
        dsimp only [q₁]; split_ifs with hle
        · have hg3_0 := getElem?_insertAt_add (w := w₂) (ins := [.up]) hpu₂_le (j := pd₁ - pu₂)
          have hg3_1 := getElem?_insertAt_add (w := w₂) (ins := [.up]) hpu₂_le
            (j := pd₁ + 1 - pu₂)
          simp only [List.length_singleton, show pu₂ + 1 + (pd₁ - pu₂) = pd₁ + 1 by omega,
            show pu₂ + (pd₁ - pu₂) = pd₁ by omega,
            show pu₂ + 1 + (pd₁ + 1 - pu₂) = pd₁ + 2 by omega,
            show pu₂ + (pd₁ + 1 - pu₂) = pd₁ + 1 by omega] at hg3_0 hg3_1
          have hg_0 := getElem?_insertAt_add (w := w₃) (ins := [.up]) hpu₁_le
            (j := pd₁ + 1 - pu₁)
          have hg_1 := getElem?_insertAt_add (w := w₃) (ins := [.up]) hpu₁_le
            (j := pd₁ + 2 - pu₁)
          simp only [List.length_singleton, show pu₁ + 1 + (pd₁ + 1 - pu₁) = pd₁ + 2 by omega,
            show pu₁ + (pd₁ + 1 - pu₁) = pd₁ + 1 by omega,
            show pu₁ + 1 + (pd₁ + 2 - pu₁) = pd₁ + 3 by omega,
            show pu₁ + (pd₁ + 2 - pu₁) = pd₁ + 2 by omega] at hg_0 hg_1
          refine ⟨by have := hp_d1.1; omega, ?_, ?_, ?_⟩
          · rw [hw_eq, hg_0, hw₃_eq, hg3_0]; exact hp_d1.2.1
          · rw [hw_eq, hg_1, hw₃_eq, hg3_1]; exact hw₂_pd1_next
          · rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
              show pd₁ + 2 - 1 = pd₁ + 1 by omega,
              hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega), Nat.add_sub_cancel,
              hw₂_eq, take_insertAt_le hpd₁_le le_rfl, hcnt_w1]
            simp
        · have hgt : pd₁ + 2 ≤ pu₂ := by omega
          have hg_0 := getElem?_insertAt_add (w := w₃) (ins := [.up]) hpu₁_le (j := pd₁ - pu₁)
          have hg_1 := getElem?_insertAt_add (w := w₃) (ins := [.up]) hpu₁_le
            (j := pd₁ + 1 - pu₁)
          simp only [List.length_singleton, show pu₁ + 1 + (pd₁ - pu₁) = pd₁ + 1 by omega,
            show pu₁ + (pd₁ - pu₁) = pd₁ by omega,
            show pu₁ + 1 + (pd₁ + 1 - pu₁) = pd₁ + 2 by omega,
            show pu₁ + (pd₁ + 1 - pu₁) = pd₁ + 1 by omega] at hg_0 hg_1
          refine ⟨by have := hp_d1.1; omega, ?_, ?_, ?_⟩
          · rw [hw_eq, hg_0, hw₃_eq, getElem?_insertAt_lt hpu₂_le (by omega)]; exact hp_d1.2.1
          · rw [hw_eq, hg_1, hw₃_eq, getElem?_insertAt_lt hpu₂_le (by omega)]
            exact hw₂_pd1_next
          · rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega), Nat.add_sub_cancel,
              hw₃_eq, take_insertAt_le hpu₂_le (by omega),
              hw₂_eq, take_insertAt_le hpd₁_le le_rfl, hcnt_w1]
            simp
      have hdn_nth : nthIndex (· == .down) w xb₁ = some q₁ :=
        (nthIndex_eq_some_iff _ w xb₁ q₁).mpr
          ⟨hq₁_props.1, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hq₁_props.1).symm.trans
              hq₁_props.2.1)]; rfl,
            by rw [← List.count_eq_countP]; exact hq₁_props.2.2.2⟩
      have hst_q1 : (w.take q₁).count .star = if xb₁ < yb₂ then 1 else 2 := by
        rw [count_star_take_of_two_stars hw_st hsi q₁]
        by_cases hlt : xb₁ < yb₂
        · have := hpd₁_vs_j2.1 hlt
          dsimp only [k₁_w, k₂_w, q₁]; split_ifs <;> omega
        · have := hpd₁_vs_j2.2 (by omega); have := hpu₂_case.2 (by omega)
          dsimp only [k₁_w, k₂_w, q₁]; split_ifs <;> omega
      refine ⟨q₁, ?_, by simp [hq₁_props.2.2.1]⟩
      have h := hpd_star.2.2.1 xb₁ q₁ hdn_nth
      rw [hst_q1] at h
      split_ifs at h ⊢ <;> exact h
    · have htk_d2 : (w.take (pd₂ + 3)).count .down = xb₂ + 1 := by
        rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega),
          show pd₂ + 3 - 1 = pd₂ + 2 by omega,
          hw₃_eq, count_take_insertAt_singleton hpu₂_le (by omega),
          show pd₂ + 2 - 1 = pd₂ + 1 by omega,
          hw₂_eq, count_take_insertAt_singleton hpd₁_le (by omega), Nat.add_sub_cancel,
          hw₁_eq, take_insertAt_le hpd₂_le le_rfl]
        have hc : (mbar.take pd₂).count .down = xb₂ := by
          rw [List.count_eq_countP]
          exact countP_take_posBeforeNth (by rwa [← List.count_eq_countP])
        rw [hc]; simp
      have hdn2_nth : nthIndex (· == .down) w (xb₂ + 1) = some (pd₂ + 3) :=
        (nthIndex_eq_some_iff _ w (xb₂ + 1) (pd₂ + 3)).mpr
          ⟨hp_d2_w.1, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hp_d2_w.1).symm.trans hp_d2_w.2.1)]; rfl,
            by rwa [← List.count_eq_countP]⟩
      have hst_d2 : (w.take (pd₂ + 3)).count .star = 2 := by
        rw [count_star_take_of_two_stars hw_st hsi (pd₂ + 3)]
        by_cases hlt : xb₁ < yb₂ <;>
          simp [k₁_w, k₂_w, hlt, show ¬pd₂ + 3 ≤ j₁ + 1 by omega,
            show ¬pd₂ + 3 ≤ j₁ + 2 by omega, show ¬pd₂ + 3 ≤ j₂ + 3 by omega,
            show ¬pd₂ + 3 ≤ j₂ + 2 by omega]
      have hpd2_nth : nthIndex (fun c ↦ c == .down || c == .star) w (xb₂ + 3) =
          some (pd₂ + 3) := by
        simpa [hst_d2, show xb₂ + 1 + 2 = xb₂ + 3 by omega] using
          hpd_star.2.2.1 (xb₂ + 1) (pd₂ + 3) hdn2_nth
      rcases hp_d2_w.2.2 with hnext | hlast
      · left; rw [isFollowedBy_iff]; exact ⟨pd₂ + 3, hpd2_nth, by simp [hnext]⟩
      · right
        have hwd : w.count .down = mbar.count .down + 2 := by
          rw [hw_eq, count_insertAt, hw₃_eq, count_insertAt, hw₂_eq, count_insertAt, hw₁_cnt_d]
          simp
        have hpd2_all : pd₂ = mbar.length := by omega
        have hxb2_all : xb₂ = mbar.count .down := by
          have hc := countP_take_posBeforeNth (p := (· == .down)) (w := mbar) (m := xb₂)
            (by rwa [← List.count_eq_countP])
          change (mbar.take pd₂).countP (· == .down) = xb₂ at hc
          rw [hpd2_all, List.take_length, ← List.count_eq_countP] at hc; exact hc.symm
        refine ⟨by omega, ?_⟩
        rw [show n - 2 = pd₂ + 3 by omega, hp_d2_w.2.1]; rfl
    · have hp_u1 := posAfterNth_preceded_or_zero (p := (· == .up)) (w := w₃) (m := yb₁)
        StarMotzkinStep.up (by
          rw [← List.count_eq_countP, hw₃_cnt_u]; omega)
      dsimp only at hp_u1
      rw [show posAfterNth (· == .up) w₃ yb₁ = pu₁ from rfl, ← hw_eq] at hp_u1
      rcases hp_u1.2.2 with ⟨hy0, hpu0⟩ | ⟨hypos, hpupos, hprev⟩
      · left; refine ⟨hy0, ?_⟩; rw [← hpu0, hp_u1.2.1]; rfl
      · right; refine ⟨hypos, ?_⟩
        rw [isFollowedBy_iff]
        have hw_prev : w[pu₁ - 1]? = some .up := by
          cases hc : w[pu₁ - 1]? with
          | none => simp [hc] at hprev
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hprev; subst hprev; rfl
        have hlt_u : pu₁ - 1 < w.length := by have := hp_u1.1; omega
        have htk_u : (w.take (pu₁ - 1)).count .up = yb₁ - 1 := by
          have h1 : (w.take pu₁).count .up = yb₁ := by
            rw [hw_eq, take_insertAt_le hpu₁_le le_rfl, List.count_eq_countP]
            exact countP_take_posAfterNth (by rw [← List.count_eq_countP, hw₃_cnt_u]; omega)
          rw [show pu₁ = (pu₁ - 1) + 1 by omega, List.take_add_one,
            hw_prev, Option.toList_some, List.count_append] at h1
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        have hu_nth : nthIndex (· == .up) w (yb₁ - 1) = some (pu₁ - 1) :=
          (nthIndex_eq_some_iff _ w (yb₁ - 1) (pu₁ - 1)).mpr
            ⟨hlt_u, by
              rw [Option.some.inj ((List.getElem?_eq_getElem hlt_u).symm.trans hw_prev)]; rfl,
              by rwa [← List.count_eq_countP]⟩
        have hst0 : (w.take (pu₁ - 1)).count .star = 0 := by
          rw [count_star_take_of_two_stars hw_st hsi (pu₁ - 1)]
          dsimp only [k₁_w, k₂_w]; split_ifs <;> omega
        refine ⟨pu₁ - 1, by simpa [hst0] using hpu_star.2.2.1 (yb₁ - 1) (pu₁ - 1) hu_nth, ?_⟩
        rw [show pu₁ - 1 + 1 = pu₁ by omega, hp_u1.2.1]; rfl
    · rw [isFollowedBy_iff]
      have hp_u2 := posAfterNth_preceded_or_zero (p := (· == .up)) (w := w₂) (m := yb₂)
        StarMotzkinStep.up (by rw [← List.count_eq_countP, hw₂_cnt_u]; exact hyb₂_u)
      dsimp only at hp_u2
      rw [show posAfterNth (· == .up) w₂ yb₂ = pu₂ from rfl, ← hw₃_eq] at hp_u2
      have hpre2 : pu₂ = 0 ∨ (0 < pu₂ ∧ w₃[pu₂ - 1]? = some .up) := by
        rcases hp_u2.2.2 with ⟨_, h0⟩ | ⟨_, hpos, hprev⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hpos, ?_⟩
          cases hc : w₃[pu₂ - 1]? with
          | none => simp [hc] at hprev
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hprev; subst hprev; rfl
      have hp_u2_w : pu₂ + 1 < w.length ∧ w[pu₂ + 1]? = some .up ∧ w[pu₂]? = some .up := by
        have hg1 := getElem?_insertAt_add (w := w₃) (ins := [.up]) hpu₁_le (j := pu₂ - pu₁)
        simp only [List.length_singleton, show pu₁ + 1 + (pu₂ - pu₁) = pu₂ + 1 by omega,
          show pu₁ + (pu₂ - pu₁) = pu₂ by omega] at hg1
        refine ⟨by have := hp_u2.1; omega, by rw [hw_eq, hg1]; exact hp_u2.2.1, ?_⟩
        by_cases hpeq : pu₁ = pu₂
        · rw [hw_eq, ← hpeq]; exact getElem?_insertAt_singleton_eq hpu₁_le
        · rcases hpre2 with hpu2_0 | ⟨_, hprev⟩
          · omega
          · have hg0 := getElem?_insertAt_add (w := w₃) (ins := [.up]) hpu₁_le
              (j := pu₂ - 1 - pu₁)
            simp only [List.length_singleton, show pu₁ + 1 + (pu₂ - 1 - pu₁) = pu₂ by omega,
              show pu₁ + (pu₂ - 1 - pu₁) = pu₂ - 1 by omega] at hg0
            rw [hw_eq, hg0]; exact hprev
      have hlt_pu2 : pu₂ < w.length := by have := hp_u2_w.1; omega
      have htk_pu2 : (w.take pu₂).count .up = yb₂ := by
        have h1 : (w.take (pu₂ + 1)).count .up = yb₂ + 1 := by
          rw [hw_eq, count_take_insertAt_singleton hpu₁_le (by omega), Nat.add_sub_cancel,
            hw₃_eq, take_insertAt_le hpu₂_le le_rfl]
          have hc : (w₂.take pu₂).count .up = yb₂ := by
            rw [List.count_eq_countP]
            exact countP_take_posAfterNth (by rw [← List.count_eq_countP, hw₂_cnt_u]; exact hyb₂_u)
          rw [hc]; simp
        rw [List.take_add_one, hp_u2_w.2.2, Option.toList_some, List.count_append] at h1
        have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
        omega
      have hu2_nth : nthIndex (· == .up) w yb₂ = some pu₂ :=
        (nthIndex_eq_some_iff _ w yb₂ pu₂).mpr
          ⟨hlt_pu2, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hlt_pu2).symm.trans hp_u2_w.2.2)]; rfl,
            by rwa [← List.count_eq_countP]⟩
      have hst_pu2 : (w.take pu₂).count .star = if xb₁ < yb₂ then 1 else 0 := by
        rw [count_star_take_of_two_stars hw_st hsi pu₂]
        by_cases hlt : xb₁ < yb₂
        · obtain ⟨h1, h2⟩ := hpu₂_case.1 hlt
          dsimp only [k₁_w, k₂_w]; split_ifs <;> omega
        · have h1 := hpu₂_case.2 (by omega)
          dsimp only [k₁_w, k₂_w]; split_ifs <;> omega
      refine ⟨pu₂, ?_, by simp [hp_u2_w.2.1]⟩
      have h := hpu_star.2.2.1 yb₂ pu₂ hu2_nth
      rw [hst_pu2] at h
      split_ifs at h ⊢ <;> exact h
  have hne1 : countBeforeStar .up 0 w ≠ countBeforeStar .down 1 w := by
    rw [hx1, hy2]; split_ifs <;> omega
  have hne2 : countBeforeStar .up 0 w ≠ countBeforeStar .down 1 w + 1 := by
    rw [hx1, hy2]; split_ifs <;> omega
  have hinv : invL4Type1Mbar w = mbar := by
    rw [invL4Type1Mbar_def]
    rw [hx1, hy1, hx2, hy2]
    have hcond : ((if xb₁ < yb₂ then xb₁ + 1 else xb₁ + 2) <
        if xb₁ < yb₂ then yb₂ + 1 else yb₂) ↔ xb₁ < yb₂ := by split_ifs <;> omega
    have hyb2_eq : (if (if xb₁ < yb₂ then xb₁ + 1 else xb₁ + 2) <
        (if xb₁ < yb₂ then yb₂ + 1 else yb₂) then
        (if xb₁ < yb₂ then yb₂ + 1 else yb₂) - 1 else
        if xb₁ < yb₂ then yb₂ + 1 else yb₂) = yb₂ := by split_ifs <;> omega
    have hxb1_eq : (if (if xb₁ < yb₂ then xb₁ + 1 else xb₁ + 2) <
        (if xb₁ < yb₂ then yb₂ + 1 else yb₂) then
        (if xb₁ < yb₂ then xb₁ + 1 else xb₁ + 2) - 1 else
        (if xb₁ < yb₂ then xb₁ + 1 else xb₁ + 2) - 2) = xb₁ := by split_ifs <;> omega
    dsimp only
    rw [hyb2_eq, hxb1_eq, show xb₂ + 2 - 2 = xb₂ by omega]
    have hdel4 : deleteAtNth (· == .up) w yb₁ = w₃ :=
      deleteAtNth_insertAfterNth_singleton (by decide)
        (by rw [← List.count_eq_countP, hw₃_cnt_u]; omega)
    have hdel3 : deleteAtNth (· == .up) w₃ yb₂ = w₂ :=
      deleteAtNth_insertAfterNth_singleton (by decide)
        (by rw [← List.count_eq_countP, hw₂_cnt_u]; exact hyb₂_u)
    have hdel2 : deleteAtNth (· == .down) w₂ xb₁ = w₁ :=
      deleteAtNth_insertBeforeNth_singleton (by decide)
        (by rw [← List.count_eq_countP, hw₁_cnt_d]; omega)
    have hdel1 : deleteAtNth (· == .down) w₁ xb₂ = mbar :=
      deleteAtNth_insertBeforeNth_singleton (by decide) (by rwa [← List.count_eq_countP])
    rw [hdel4, hdel3, hdel2, hdel1]
  refine ⟨hw_len, hw_sm, hw_st, hcrit, hne1, hne2, ?_⟩
  rw [hinv]; exact ⟨hmbar_si, hmbar_er⟩

end Papers.arxiv_2205_09686
