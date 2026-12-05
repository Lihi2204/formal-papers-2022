module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.BoxTilingAPI
public import Papers.arxiv_2201_11545.ObliqueTriangleAPI
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-!
# Sharpness Constructions for Diophantine Tiling Bounds

Formalization of the sharpness examples from Section 1 of *Tiling of rectangles with squares and
related problems via Diophantine approximation* (`arXiv:2201.11545`): the `17`-square
`1/4`-bound counterexample (`fig:counterexample3`), Fibonacci square tilings, dyadic square and
equilateral triangle tilings (`fig:counterexample4`, `fig:counterexample5`), and higher-dimensional
dyadic hypercube and prime tilings.
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-! ### Rectangle and Hypercube Constructors and Shared Helpers -/

/-- The axis-parallel planar rectangle `[a, b] × [c, d]` as a `BoxIntegral.Box (Fin 2)`. -/
@[expose] def mkRect2 (a b c d : ℝ) (hab : a < b) (hcd : c < d) : Box (Fin 2) where
  lower := ![a, c]
  upper := ![b, d]
  lower_lt_upper i := by fin_cases i <;> assumption

@[simp] theorem mkRect2_lower (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (mkRect2 a b c d hab hcd).lower = ![a, c] := rfl

@[simp] theorem mkRect2_upper (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (mkRect2 a b c d hab hcd).upper = ![b, d] := rfl

/-- The `d`-dimensional axis-parallel hypercube `[0, s]^d` for `s > 0`. -/
@[expose] def cubeBox (d : ℕ) (s : ℝ) (hs : 0 < s) : Box (Fin d) where
  lower := fun _ ↦ 0
  upper := fun _ ↦ s
  lower_lt_upper _ := hs

@[simp] theorem cubeBox_lower (d : ℕ) (s : ℝ) (hs : 0 < s) (i : Fin d) :
    (cubeBox d s hs).lower i = 0 := rfl

@[simp] theorem cubeBox_upper (d : ℕ) (s : ℝ) (hs : 0 < s) (i : Fin d) :
    (cubeBox d s hs).upper i = s := rfl

private lemma box_eq_of_bounds {ι : Type*} {B₁ B₂ : Box ι}
    (hl : ∀ i, B₁.lower i = B₂.lower i) (hu : ∀ i, B₁.upper i = B₂.upper i) : B₁ = B₂ := by
  cases B₁; cases B₂; simp only [Box.mk.injEq]; exact ⟨funext hl, funext hu⟩

private lemma mem_box_Icc_iff {ι : Type*} {B : Box ι} {x : ι → ℝ} :
    x ∈ Box.Icc B ↔ ∀ i, B.lower i ≤ x i ∧ x i ≤ B.upper i :=
  ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

private lemma box_Ioo_nonempty {ι : Type*} (B : Box ι) : (Box.Ioo B).Nonempty :=
  ⟨fun i ↦ (B.lower i + B.upper i) / 2, fun i _ ↦ by constructor <;> linarith [B.lower_lt_upper i]⟩

private lemma disjoint_Ioo_of_sep {ι : Type*} {B₁ B₂ : Box ι} (i : ι)
    (h : B₁.upper i ≤ B₂.lower i ∨ B₂.upper i ≤ B₁.lower i) :
    Disjoint (Box.Ioo B₁) (Box.Ioo B₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases hx₁ i trivial with ⟨_, _⟩; rcases hx₂ i trivial with ⟨_, _⟩
  rcases h with h | h <;> linarith

private lemma inj_of_pairwise_disjoint_Ioo {ι α : Type*} {f : α → Box ι}
    (h : Pairwise (fun a b ↦ Disjoint (Box.Ioo (f a)) (Box.Ioo (f b)))) :
    Function.Injective f := fun a b hab ↦ by
  by_contra hne; obtain ⟨x, hx⟩ := box_Ioo_nonempty (f b)
  exact Set.disjoint_left.mp (h hne) (by rw [hab]; exact hx) hx

private lemma iUnion_finset_union {α β : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → Set β) : (⋃ x ∈ s ∪ t, f x) = (⋃ x ∈ s, f x) ∪ (⋃ x ∈ t, f x) := by
  ext p; simp only [Finset.mem_union, Set.mem_iUnion, Set.mem_union, exists_prop, or_and_right,
    exists_or]

private lemma iUnion_finset_insert {α β : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (f : α → Set β) : (⋃ x ∈ insert a s, f x) = f a ∪ (⋃ x ∈ s, f x) := by
  ext p; simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union, exists_prop, or_and_right,
    exists_or, exists_eq_left]

private lemma pairwise_union_of {α β : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {r : α → Set β} (h1 : Set.Pairwise (s₁ : Set α) (Function.onFun Disjoint r))
    (h2 : Set.Pairwise (s₂ : Set α) (Function.onFun Disjoint r))
    (h12 : ∀ a ∈ s₁, ∀ b ∈ s₂, Disjoint (r a) (r b)) :
    Set.Pairwise ((s₁ ∪ s₂ : Finset α) : Set α) (Function.onFun Disjoint r) :=
  fun a ha b hb hne ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha | ha <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hb | hb
    exacts [h1 ha hb hne, h12 a ha b hb, (h12 b hb a ha).symm, h2 ha hb hne]

private lemma prepartition_of_insert_disjoint {ι : Type*} [DecidableEq (Box ι)]
    {I A : Box ι} {rest : Finset (Box ι)}
    (hcov : Box.Icc A ∪ (⋃ B ∈ rest, Box.Icc B) = Box.Icc I)
    (hdisj_rest : Set.Pairwise (rest : Set (Box ι)) (Function.onFun Disjoint Box.Ioo))
    (hdisj_act : ∀ B ∈ rest, Disjoint (Box.Ioo B) (Box.Ioo A)) :
    ∃ π : Prepartition I,
      π.IsPartition ∧ π.boxes = insert A rest ∧ π.boxes.card = rest.card + 1 := by
  have hnot : A ∉ rest := fun hm ↦ let ⟨x, hx⟩ := box_Ioo_nonempty A
    Set.disjoint_left.mp (hdisj_act A hm) hx hx
  obtain ⟨π, hb, hp⟩ := prepartitionOfClosedTiling (insert A rest)
    (by rw [iUnion_finset_insert, hcov])
    (Finset.coe_insert A rest ▸ Set.pairwise_insert.mpr
      ⟨hdisj_rest, fun B hB _ ↦ ⟨(hdisj_act B hB).symm, hdisj_act B hB⟩⟩)
  exact ⟨π, hp, hb, by rw [hb, Finset.card_insert_of_notMem hnot]⟩

private lemma mem_Icc_mkRect2_iff {a b c d : ℝ} {hab : a < b} {hcd : c < d} {p : Fin 2 → ℝ} :
    p ∈ Box.Icc (mkRect2 a b c d hab hcd) ↔ a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d := by
  rw [mem_box_Icc_iff, Fin.forall_fin_two]; simp [and_assoc]

private lemma isSquare_mkRect2 {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    (heq : b - a = d - c) : IsSquare (mkRect2 a b c d hab hcd) := by
  rw [isSquare_def]; simpa using heq

private noncomputable def dyadic (k : ℕ) : ℝ := (2 : ℝ) ^ (- (k : ℤ))
private lemma dyadic_zero : dyadic 0 = 1 := by simp [dyadic]
private lemma dyadic_pos (k : ℕ) : 0 < dyadic k := by dsimp [dyadic]; positivity
private lemma dyadic_step (k : ℕ) : 2 * dyadic (k + 1) = dyadic k := by
  dsimp [dyadic]; rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
private lemma dyadic_antitone {j r : ℕ} (hjr : j ≤ r) : dyadic r ≤ dyadic j :=
  zpow_le_zpow_right₀ (by norm_num) (by omega)
private lemma le_of_mul_dyadic_eq_nat {t : ℝ} {k m : ℕ} (hm : 0 < m)
    (heq : t * dyadic k = (m : ℝ)) : (2 : ℝ) ^ k ≤ t := by
  have hpow : (2 : ℝ) ^ k * dyadic k = 1 := by
    dsimp [dyadic]; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k, (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]

/-! ### Sharpness of the `1/4`-Bound via a 17-Square Tiling -/

private def coords17 (k : Fin 17) : ℤ × ℤ × ℤ × ℤ := match k.1 with
  | 0 => (-4,-1,1,4) | 1 => (1,4,1,4) | 2 => (-4,-1,-4,-1) | 3 => (1,4,-4,-1)
  | 4 => (-1,1,-1,1) | 5 => (-3,-1,-1,1) | 6 => (1,3,-1,1) | 7 => (-1,1,1,3)
  | 8 => (-1,1,-3,-1) | 9 => (-4,-3,0,1) | 10 => (-4,-3,-1,0) | 11 => (3,4,0,1)
  | 12 => (3,4,-1,0) | 13 => (-1,0,3,4) | 14 => (0,1,3,4) | 15 => (-1,0,-4,-3)
  | _ => (0,1,-4,-3)

private def pts17 (k : Fin 7) : ℤ := match k.1 with
  | 0 => -4 | 1 => -3 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 3 | _ => 4

private lemma coords17_props : ∀ k : Fin 17,
    (coords17 k).1 < (coords17 k).2.1 ∧ (coords17 k).2.2.1 < (coords17 k).2.2.2 ∧
    (coords17 k).2.1 - (coords17 k).1 = (coords17 k).2.2.2 - (coords17 k).2.2.1 ∧
    0 < (coords17 k).2.1 - (coords17 k).1 ∧ (coords17 k).2.1 - (coords17 k).1 < 4 ∧
    -4 ≤ (coords17 k).1 ∧ (coords17 k).2.1 ≤ 4 ∧
    -4 ≤ (coords17 k).2.2.1 ∧ (coords17 k).2.2.2 ≤ 4 := by decide

private lemma coords17_mem : ∀ k : Fin 17,
    let s : List ℤ := [-4, -3, -1, 0, 1, 3, 4]
    (coords17 k).1 ∈ s ∧ (coords17 k).2.1 ∈ s ∧
    (coords17 k).2.2.1 ∈ s ∧ (coords17 k).2.2.2 ∈ s := by decide

private lemma coords17_disj : ∀ j k : Fin 17, j ≠ k →
    (coords17 j).2.1 ≤ (coords17 k).1 ∨ (coords17 k).2.1 ≤ (coords17 j).1 ∨
    (coords17 j).2.2.2 ≤ (coords17 k).2.2.1 ∨ (coords17 k).2.2.2 ≤ (coords17 j).2.2.1 := by decide

private lemma coords17_cover : ∀ i j : Fin 6, ∃ k : Fin 17,
    (coords17 k).1 ≤ pts17 i.castSucc ∧ pts17 i.succ ≤ (coords17 k).2.1 ∧
    (coords17 k).2.2.1 ≤ pts17 j.castSucc ∧ pts17 j.succ ≤ (coords17 k).2.2.2 := by decide

private lemma distToInt_div_four_le_quarter {n : ℤ}
    (hn : n ∈ ([-4, -3, -1, 0, 1, 3, 4] : List ℤ)) :
    Real.distToInt ((n : ℝ) / 4) ≤ 1 / 4 := by
  rw [Real.distToInt_def]
  let z : ℤ := if n ≤ -3 then -1 else if n ≤ 1 then 0 else 1
  refine le_trans (round_le _ z) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [z]

private lemma real_mem_pts17_interval {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    ∃ m : Fin 6, (pts17 m.castSucc : ℝ) / 4 ≤ x ∧ x ≤ (pts17 m.succ : ℝ) / 4 := by
  by_cases h1 : x ≤ -3 / 4; · refine ⟨0, ?_, ?_⟩ <;> simp [pts17] <;> linarith
  by_cases h2 : x ≤ -1 / 4; · refine ⟨1, ?_, ?_⟩ <;> simp [pts17] <;> linarith
  by_cases h3 : x ≤ 0; · refine ⟨2, ?_, ?_⟩ <;> simp [pts17] <;> linarith
  by_cases h4 : x ≤ 1 / 4; · refine ⟨3, ?_, ?_⟩ <;> simp [pts17] <;> linarith
  by_cases h5 : x ≤ 3 / 4; · refine ⟨4, ?_, ?_⟩ <;> simp [pts17] <;> linarith
  · refine ⟨5, ?_, ?_⟩ <;> simp [pts17] <;> linarith

private noncomputable def tile17 (k : Fin 17) : Box (Fin 2) :=
  mkRect2 (((coords17 k).1 : ℝ) / 4) (((coords17 k).2.1 : ℝ) / 4)
    (((coords17 k).2.2.1 : ℝ) / 4) (((coords17 k).2.2.2 : ℝ) / 4)
    (div_lt_div_of_pos_right (Int.cast_lt.mpr (coords17_props k).1) (by norm_num))
    (div_lt_div_of_pos_right (Int.cast_lt.mpr (coords17_props k).2.1) (by norm_num))

/-- Sharpness of Theorem `intro_keycorollary` (`fig:counterexample3`, `main.tex:299-304, 406-463`):
the square `[-1, 1] × [-1, 1]` has a `17`-square tiling (of side lengths `3/4, 1/2, 1/4`) whose
vertex coordinates all lie in `{0, ±1/4, ±3/4, ±1}` — hence at distance `≤ 1/4` from `ℤ` — yet
no square tile has integer side length. -/
theorem sharpness_quarter_quarter_bound_17 :
    let R : Box (Fin 2) := mkRect2 (-1) 1 (-1) 1 (by norm_num) (by norm_num)
    ∃ π : Prepartition R,
      π.IsPartition ∧
      π.boxes.card = 17 ∧
      (∀ B ∈ π.boxes, IsSquare B) ∧
      (∀ B ∈ π.boxes, ∀ i : Fin 2,
        Real.distToInt (B.lower i) ≤ 1 / 4 ∧ Real.distToInt (B.upper i) ≤ 1 / 4) ∧
      (∀ B ∈ π.boxes, ¬ ∃ k : ℕ, B.upper 0 - B.lower 0 = (k : ℝ)) := by
  classical
  dsimp only
  let R : Box (Fin 2) := mkRect2 (-1) 1 (-1) 1 (by norm_num) (by norm_num)
  let s : Finset (Box (Fin 2)) := Finset.univ.image tile17
  have cast_div {a b : ℤ} (h : a ≤ b) : (a : ℝ) / 4 ≤ (b : ℝ) / 4 :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)
  have hdisj_fn : Pairwise (fun j k ↦ Disjoint (Box.Ioo (tile17 j)) (Box.Ioo (tile17 k))) :=
    fun j k hne ↦ by
      rcases coords17_disj j k hne with h | h | h | h <;>
        first | exact disjoint_Ioo_of_sep 0 (.inl (cast_div h)) |
          exact disjoint_Ioo_of_sep 0 (.inr (cast_div h)) |
          exact disjoint_Ioo_of_sep 1 (.inl (cast_div h)) |
          exact disjoint_Ioo_of_sep 1 (.inr (cast_div h))
  have hdisj : Set.Pairwise (s : Set (Box (Fin 2))) (Function.onFun Disjoint Box.Ioo) := by
    rintro _ h1 _ h2 hne; rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
    exact hdisj_fn (fun hjk ↦ hne (congr_arg tile17 hjk))
  have hcov : (⋃ B ∈ s, Box.Icc B) = Box.Icc R := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun B hB p hp ↦ ?_) fun p hp ↦ ?_
    · rcases Finset.mem_image.mp hB with ⟨k, _, rfl⟩
      dsimp only [tile17] at hp; rw [mem_Icc_mkRect2_iff] at hp ⊢
      have hk := coords17_props k
      exact ⟨by linarith [cast_div hk.2.2.2.2.2.1], by linarith [cast_div hk.2.2.2.2.2.2.1],
        by linarith [cast_div hk.2.2.2.2.2.2.2.1], by linarith [cast_div hk.2.2.2.2.2.2.2.2]⟩
    · rw [mem_Icc_mkRect2_iff] at hp
      obtain ⟨i, hi0, hi1⟩ := real_mem_pts17_interval hp.1 hp.2.1
      obtain ⟨j, hj0, hj1⟩ := real_mem_pts17_interval hp.2.2.1 hp.2.2.2
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := coords17_cover i j
      refine Set.mem_iUnion₂.mpr ⟨tile17 k, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
      dsimp only [tile17]; rw [mem_Icc_mkRect2_iff]
      exact ⟨(cast_div hk1).trans hi0, hi1.trans (cast_div hk2),
        (cast_div hk3).trans hj0, hj1.trans (cast_div hk4)⟩
  obtain ⟨π, hboxes, hpart⟩ := prepartitionOfClosedTiling s hcov hdisj
  refine ⟨π, hpart, by rw [hboxes, Finset.card_image_of_injective _
      (inj_of_pairwise_disjoint_Ioo hdisj_fn), Finset.card_fin], fun B hB ↦ ?_,
    fun B hB i ↦ ?_, fun B hB ↦ ?_⟩
  · rcases Finset.mem_image.mp (hboxes ▸ hB) with ⟨k, _, rfl⟩
    have hk : ((coords17 k).2.1 : ℝ) - (coords17 k).1 =
        ((coords17 k).2.2.2 : ℝ) - (coords17 k).2.2.1 := by
      exact_mod_cast (coords17_props k).2.2.1
    exact isSquare_mkRect2 (by linarith)
  · rcases Finset.mem_image.mp (hboxes ▸ hB) with ⟨k, _, rfl⟩
    obtain ⟨m1, m2, m3, m4⟩ := coords17_mem k
    fin_cases i; exacts [⟨distToInt_div_four_le_quarter m1, distToInt_div_four_le_quarter m2⟩,
      ⟨distToInt_div_four_le_quarter m3, distToInt_div_four_le_quarter m4⟩]
  · rcases Finset.mem_image.mp (hboxes ▸ hB) with ⟨k, _, rfl⟩
    have hk := coords17_props k
    have h0 : (0 : ℝ) < (coords17 k).2.1 - (coords17 k).1 := by exact_mod_cast hk.2.2.2.1
    have h4 : (coords17 k).2.1 - (coords17 k).1 < (4 : ℝ) := by exact_mod_cast hk.2.2.2.2.1
    rintro ⟨n, hn⟩; simp only [tile17, mkRect2_upper, mkRect2_lower, Matrix.cons_val_zero] at hn
    rcases n with _ | n; · linarith
    · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n); linarith

/-! ### Sharpness via the Fibonacci Square Tiling -/

private lemma fib_cast_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (Nat.fib n : ℝ) :=
  Nat.cast_pos.mpr (Nat.fib_pos.mpr hn)

private lemma fibTiling_aux :
    ∀ m : ℕ,
      let R := mkRect2 0 (Nat.fib (m + 1)) 0 (Nat.fib (m + 2))
        (fib_cast_pos (by omega)) (fib_cast_pos (by omega))
      ∃ π : Prepartition R,
        π.IsPartition ∧ π.boxes.card = m + 1 ∧
        (∀ B ∈ π.boxes, IsSquare B) ∧ (∃ B ∈ π.boxes, B.upper 0 - B.lower 0 = 1) := by
  classical
  intro m; induction m with
  | zero =>
    dsimp only
    let R := mkRect2 0 (Nat.fib 1) 0 (Nat.fib 2) (fib_cast_pos (by omega)) (fib_cast_pos (by omega))
    obtain ⟨π, hb, hp⟩ := prepartitionOfClosedTiling (I := R) {R} (by simp) (by simp)
    refine ⟨π, hp, by rw [hb, Finset.card_singleton], fun B hB ↦ ?_,
      ⟨R, hb ▸ Finset.mem_singleton_self R, by simp [R, Nat.fib_one]⟩⟩
    rw [hb, Finset.mem_singleton] at hB; subst hB
    exact isSquare_mkRect2 (by simp [Nat.fib_one, Nat.fib_two])
  | succ m ih =>
    dsimp only at ih ⊢; obtain ⟨π, hπ, hcard, hsq, U, hU, hU1⟩ := ih
    let R := mkRect2 0 (Nat.fib (m + 1)) 0 (Nat.fib (m + 2))
      (fib_cast_pos (by omega)) (fib_cast_pos (by omega))
    let R' := mkRect2 0 (Nat.fib (m + 2)) 0 (Nat.fib (m + 3))
      (fib_cast_pos (by omega)) (fib_cast_pos (by omega))
    have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have htop_lt : (Nat.fib (m + 1) : ℝ) < (Nat.fib (m + 3) : ℝ) := by
      rw [hfib, Nat.cast_add]; linarith [fib_cast_pos (n := m + 2) (by omega)]
    have hswap_eq : boxSwap R = mkRect2 0 (Nat.fib (m + 2)) 0 (Nat.fib (m + 1))
        (fib_cast_pos (by omega)) (fib_cast_pos (by omega)) :=
      box_eq_of_bounds (fun i ↦ by fin_cases i <;> simp [R]) (fun i ↦ by fin_cases i <;> simp [R])
    let S := mkRect2 0 (Nat.fib (m + 2)) (Nat.fib (m + 1)) (Nat.fib (m + 3))
      (fib_cast_pos (by omega)) htop_lt
    let πs := prepartitionSwap π
    have hcov : Box.Icc S ∪ (⋃ B ∈ πs.boxes, Box.Icc B) = Box.Icc R' := by
      rw [(prepartition_isPartition_iff_closed_tiling πs).mp (isPartition_prepartitionSwap hπ),
        hswap_eq]
      ext p; dsimp only [S, R']; simp only [Set.mem_union, mem_Icc_mkRect2_iff]
      refine ⟨fun h ↦ h.elim
          (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, le_trans (fib_cast_pos (by omega)).le h3, h4⟩)
          (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, le_trans h4 htop_lt.le⟩),
        fun ⟨h1, h2, h3, h4⟩ ↦ (le_or_gt (p 1) (Nat.fib (m + 1) : ℝ)).elim
          (fun hy ↦ .inr ⟨h1, h2, h3, hy⟩) (fun hy ↦ .inl ⟨h1, h2, hy.le, h4⟩)⟩
    obtain ⟨π', hpart', hboxes', hcard'⟩ := prepartition_of_insert_disjoint hcov
      (fun B₁ h1 B₂ h2 hne ↦ box_disjoint_coe_iff_disjoint_Ioo.mp
        (πs.disjoint_coe_of_mem h1 h2 hne))
      (fun B hB ↦ disjoint_Ioo_of_sep 1 (.inl (by
        simpa [S, hswap_eq] using (Box.le_iff_bounds.mp (πs.le_of_mem hB)).2 1)))
    refine ⟨π', hpart', by rw [hcard', prepartitionSwap_card, hcard], fun B hB ↦ ?_,
      ⟨boxSwap U, hboxes' ▸ Finset.mem_insert_of_mem ((Prepartition.mem_boxes πs).mpr
        (mem_prepartitionSwap.mpr ⟨U, (Prepartition.mem_boxes π).mpr hU, rfl⟩)), ?_⟩⟩
    · rcases Finset.mem_insert.mp (hboxes' ▸ hB) with rfl | hBπ
      · have hfibR : (Nat.fib (m + 3) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
          exact_mod_cast hfib
        exact isSquare_mkRect2 (by linarith)
      · rcases mem_prepartitionSwap.mp ((Prepartition.mem_boxes πs).mp hBπ) with ⟨K, hK, rfl⟩
        have hKs := (isSquare_def K).mp (hsq K ((Prepartition.mem_boxes π).mpr hK))
        rw [isSquare_def]; simpa [boxSwap_lower, boxSwap_upper] using hKs.symm
    · have hUs := (isSquare_def U).mp (hsq U hU)
      simp only [boxSwap_upper, boxSwap_lower, show Fin.rev (0 : Fin 2) = 1 from rfl]; linarith

/-- Classical Fibonacci square tiling (`main.tex:511-518`): for every `n ≥ 1`, the rectangle
`[0, F_n] × [0, F_{n+1}]` is tiled by `n` squares containing a unit square, with
`Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))`, so every positive scaling `t > 0` giving all tiles
positive integer side lengths satisfies `1 ≤ t` and longest side length at least `F_{n+1}`. -/
theorem sharpness_fibonacci_square_tiling {n : ℕ} (hn : 1 ≤ n) :
    let R : Box (Fin 2) := mkRect2 0 (Nat.fib n) 0 (Nat.fib (n + 1))
      (Nat.cast_pos.mpr (Nat.fib_pos.mpr hn))
      (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
    Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) ∧
    ∃ π : Prepartition R,
      π.IsPartition ∧
      π.boxes.card = n ∧
      (∀ B ∈ π.boxes, IsSquare B) ∧
      (∃ B ∈ π.boxes, B.upper 0 - B.lower 0 = 1) ∧
      (∀ (t : ℝ) (ht : 0 < t),
        (∀ B ∈ π.boxes, ∃ m : ℕ, 0 < m ∧
          (boxScale t ht B).upper 0 - (boxScale t ht B).lower 0 = (m : ℝ)) →
        1 ≤ t ∧
          (Nat.fib (n + 1) : ℝ) ≤
            max ((boxScale t ht R).upper 0 - (boxScale t ht R).lower 0)
                ((boxScale t ht R).upper 1 - (boxScale t ht R).lower 1)) := by
  refine ⟨Nat.fib_coprime_fib_succ n, ?_⟩
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  obtain ⟨π, hpart, hcard, hsq, hunit⟩ := fibTiling_aux m
  refine ⟨π, hpart, hcard, hsq, hunit, fun t ht hscale ↦ ?_⟩
  obtain ⟨B₀, hB₀, hB₀_side⟩ := hunit; obtain ⟨k, hk_pos, hk_eq⟩ := hscale B₀ hB₀
  have h1t : 1 ≤ t := by
    simp only [boxScale_upper, boxScale_lower] at hk_eq
    rw [← mul_sub, hB₀_side, mul_one] at hk_eq
    linarith [(Nat.one_le_cast.mpr hk_pos : (1 : ℝ) ≤ (k : ℝ))]
  refine ⟨h1t, le_trans ?_ (le_max_right _ _)⟩
  simp only [boxScale_upper, boxScale_lower, mkRect2_upper, mkRect2_lower,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
  exact le_mul_of_one_le_left (fib_cast_pos (by omega)).le h1t

/-! ### Dyadic Equilateral Triangle Tiling -/

private noncomputable def activeTri (k : ℕ) : ObliqueTriangle :=
  ⟨0, 1 - dyadic k, dyadic k, (dyadic_pos k).ne'⟩
private noncomputable def stepTriL (k : ℕ) : ObliqueTriangle :=
  ⟨0, 1 - dyadic k, dyadic (k + 1), (dyadic_pos (k + 1)).ne'⟩
private noncomputable def stepTriR (k : ℕ) : ObliqueTriangle :=
  ⟨dyadic (k + 1), 1 - dyadic k, dyadic (k + 1), (dyadic_pos (k + 1)).ne'⟩
private noncomputable def stepTriM (k : ℕ) : ObliqueTriangle :=
  ⟨dyadic (k + 1), 1 - dyadic (k + 1), - dyadic (k + 1), neg_ne_zero.mpr (dyadic_pos (k + 1)).ne'⟩

private lemma mem_tri_pos {T : ObliqueTriangle} (h : 0 < T.side) {p : ℝ × ℝ} :
    p ∈ T.coordsSet ↔ T.x ≤ p.1 ∧ T.y ≤ p.2 ∧ p.1 + p.2 ≤ T.x + T.y + T.side := by
  rw [T.coordsSet_pos h, Set.mem_ofPred_eq]
private lemma mem_tri_neg {T : ObliqueTriangle} (h : T.side < 0) {p : ℝ × ℝ} :
    p ∈ T.coordsSet ↔ p.1 ≤ T.x ∧ p.2 ≤ T.y ∧ T.x + T.y + T.side ≤ p.1 + p.2 := by
  rw [T.coordsSet_neg h, Set.mem_ofPred_eq]
private lemma mem_itri_pos {T : ObliqueTriangle} (h : 0 < T.side) {p : ℝ × ℝ} :
    p ∈ T.interiorCoordsSet ↔ T.x < p.1 ∧ T.y < p.2 ∧ p.1 + p.2 < T.x + T.y + T.side := by
  rw [T.interiorCoordsSet_pos h, Set.mem_ofPred_eq]
private lemma mem_itri_neg {T : ObliqueTriangle} (h : T.side < 0) {p : ℝ × ℝ} :
    p ∈ T.interiorCoordsSet ↔ p.1 < T.x ∧ p.2 < T.y ∧ T.x + T.y + T.side < p.1 + p.2 := by
  rw [T.interiorCoordsSet_neg h, Set.mem_ofPred_eq]

private lemma obliqueTriangle_interiorCoordsSet_nonempty (T : ObliqueTriangle) :
    T.interiorCoordsSet.Nonempty :=
  ⟨(T.x + T.side / 4, T.y + T.side / 4), (lt_or_gt_of_ne T.side_ne_zero).elim
    (fun h ↦ (mem_itri_neg h).mpr ⟨by linarith, by linarith, by linarith⟩)
    (fun h ↦ (mem_itri_pos h).mpr ⟨by linarith, by linarith, by linarith⟩)⟩

private lemma dyadicTri_aux :
    ∀ k : ℕ, ∃ rest : Finset ObliqueTriangle,
      rest.card = 3 * k ∧
      (∀ T ∈ rest, (∀ p ∈ T.interiorCoordsSet, p.2 < 1 - dyadic k)) ∧
      Set.Pairwise (rest : Set ObliqueTriangle)
        (Function.onFun Disjoint ObliqueTriangle.interiorCoordsSet) ∧
      (activeTri k).coordsSet ∪ (⋃ T ∈ rest, T.coordsSet) = (activeTri 0).coordsSet := by
  classical
  intro k; induction k with
  | zero => exact ⟨∅, rfl, fun T hT ↦ absurd hT (Finset.notMem_empty _), by simp, by simp⟩
  | succ k ih =>
    obtain ⟨rest, hcard, hinv, hdisj_rest, hcov⟩ := ih
    have hk_pos := dyadic_pos k; have hkp_pos := dyadic_pos (k + 1)
    have hM_neg : (stepTriM k).side < 0 := by dsimp [stepTriM]; linarith
    have h2 : 2 * dyadic (k + 1) = dyadic k := dyadic_step k
    have hsub_act : ∀ T ∈ ({activeTri (k + 1), stepTriL k, stepTriR k, stepTriM k} :
        Finset ObliqueTriangle), T.coordsSet ⊆ (activeTri k).coordsSet := fun T hT p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rw [mem_tri_pos hk_pos]; dsimp [activeTri]
      rcases hT with rfl | rfl | rfl | rfl <;>
        (first | rw [mem_tri_pos hkp_pos] at hp | rw [mem_tri_neg hM_neg] at hp) <;>
        (dsimp [activeTri, stepTriL, stepTriR, stepTriM] at hp
         exact ⟨by linarith, by linarith, by linarith⟩)
    let step3 : Finset ObliqueTriangle := {stepTriL k, stepTriR k, stepTriM k}
    have hdisj_3 : Set.Pairwise (step3 : Set ObliqueTriangle)
        (Function.onFun Disjoint ObliqueTriangle.interiorCoordsSet) := fun A hA B hB hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro p hpA hpB
      simp only [step3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        try exact absurd rfl hne
      all_goals
        first | rw [mem_itri_pos hkp_pos] at hpA | rw [mem_itri_neg hM_neg] at hpA
        first | rw [mem_itri_pos hkp_pos] at hpB | rw [mem_itri_neg hM_neg] at hpB
        dsimp [stepTriL, stepTriR, stepTriM] at hpA hpB; linarith
    have hdisj_rn : ∀ T ∈ rest, ∀ U ∈ insert (activeTri (k + 1)) step3,
        Disjoint T.interiorCoordsSet U.interiorCoordsSet := fun T hT U hU ↦ by
      rw [Set.disjoint_left]; intro p hpT hpU
      have hTp := hinv T hT p hpT
      simp only [step3, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl <;>
        (first | rw [mem_itri_pos hkp_pos] at hpU | rw [mem_itri_neg hM_neg] at hpU) <;>
        (dsimp [activeTri, stepTriL, stepTriR, stepTriM] at hpU; linarith)
    have hcard3 : step3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro h
        simp only [Finset.mem_singleton, ObliqueTriangle.ext_iff, stepTriR, stepTriM] at h
        linarith [h.2.2]
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, ObliqueTriangle.ext_iff,
          stepTriL, stepTriR, stepTriM] at h; rcases h with h | h <;> linarith [h.1]
    have hdisj_sr : Disjoint step3 rest := Finset.disjoint_left.mpr fun T hT3 hTr ↦ by
      obtain ⟨p, hp⟩ := obliqueTriangle_interiorCoordsSet_nonempty T
      exact Set.disjoint_left.mp (hdisj_rn T hTr T (Finset.mem_insert_of_mem hT3)) hp hp
    refine ⟨step3 ∪ rest, by rw [Finset.card_union_of_disjoint hdisj_sr, hcard3, hcard]; omega,
      fun T hT p hp ↦ ?_, pairwise_union_of hdisj_3 hdisj_rest fun T₁ h1 T₂ h2 ↦
        (hdisj_rn T₂ h2 T₁ (Finset.mem_insert_of_mem h1)).symm, ?_⟩
    · rcases Finset.mem_union.mp hT with hT3 | hTr
      · simp only [step3, Finset.mem_insert, Finset.mem_singleton] at hT3
        rcases hT3 with rfl | rfl | rfl <;>
          (first | rw [mem_itri_pos hkp_pos] at hp | rw [mem_itri_neg hM_neg] at hp) <;>
          (dsimp [stepTriL, stepTriR, stepTriM] at hp; linarith)
      · linarith [hinv T hTr p hp]
    · have hsplit : (activeTri k).coordsSet = (activeTri (k + 1)).coordsSet ∪
          (stepTriL k).coordsSet ∪ (stepTriR k).coordsSet ∪ (stepTriM k).coordsSet := by
        refine Set.Subset.antisymm (fun p hp ↦ ?_) (Set.union_subset (Set.union_subset
          (Set.union_subset (hsub_act _ (by simp)) (hsub_act _ (by simp)))
          (hsub_act _ (by simp))) (hsub_act _ (by simp)))
        rw [mem_tri_pos hk_pos] at hp; dsimp [activeTri] at hp
        by_cases hv : 1 - dyadic (k + 1) ≤ p.2
        · exact .inl (.inl (.inl ((mem_tri_pos hkp_pos).mpr
            (by dsimp [activeTri]; exact ⟨hp.1, hv, by linarith⟩))))
        by_cases hu : dyadic (k + 1) ≤ p.1
        · exact .inl (.inr ((mem_tri_pos hkp_pos).mpr
            (by dsimp [stepTriR]; exact ⟨hu, hp.2.1, by linarith⟩)))
        by_cases hs : p.1 + p.2 ≤ 1 - dyadic (k + 1)
        · exact .inl (.inl (.inr ((mem_tri_pos hkp_pos).mpr
            (by dsimp [stepTriL]; exact ⟨hp.1, hp.2.1, by linarith⟩))))
        · exact .inr ((mem_tri_neg hM_neg).mpr (by
            dsimp [stepTriM]
            exact ⟨le_of_not_ge hu, le_of_not_ge hv, by linarith [le_of_not_ge hs]⟩))
      rw [iUnion_finset_union, iUnion_finset_insert, iUnion_finset_insert]
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, ← Set.union_assoc]
      rw [← hsplit, hcov]

/-- Dyadic equilateral triangle tiling (`fig:counterexample5`, `main.tex:488-507, 522-527`): for
every `k ≥ 1`, the unit equilateral triangle `T(0, 0, 1)` can be tiled by `3 * k + 1` equilateral
triangles containing a triangle of side `2 ^ (-k)`, so any scaling `t > 0` giving all tiles
positive integer side lengths satisfies `2 ^ k ≤ t` and `2 ^ ((tiles.card - 1) / 3) ≤ t * 1`. -/
theorem sharpness_dyadic_triangle_tiling {k : ℕ} (hk : 1 ≤ k) :
    ∃ tiles : Finset ObliqueTriangle,
      IsEquilateralTiling (ObliqueTriangle.mk 0 0 1 one_ne_zero).toSet tiles ∧
      tiles.card = 3 * k + 1 ∧
      (∃ T ∈ tiles, T.side = (2 : ℝ) ^ (- (k : ℤ))) ∧
      (∀ (t : ℝ) (ht : 0 < t),
        (∀ T ∈ tiles, ∃ m : ℕ, 0 < m ∧ |(T.scale t ht).side| = (m : ℝ)) →
        (2 : ℝ) ^ k ≤ t ∧
          (2 : ℝ) ^ (((tiles.card - 1 : ℕ) : ℝ) / 3) ≤ t * 1) := by
  classical
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  obtain ⟨rest, hcard, hinv, hdisj_rest, hcov_eq⟩ := dyadicTri_aux (m + 1)
  have hact0 : activeTri 0 = ObliqueTriangle.mk 0 0 1 one_ne_zero := by
    ext <;> simp [activeTri, dyadic_zero]
  have hdisj_act : ∀ T ∈ rest,
      Disjoint T.interiorCoordsSet (activeTri (m + 1)).interiorCoordsSet := fun T hT ↦ by
    rw [Set.disjoint_left]; intro p hpT hpA
    rw [mem_itri_pos (dyadic_pos (m + 1))] at hpA; dsimp [activeTri] at hpA
    linarith [hinv T hT p hpT, hpA.2.1]
  let tiles := insert (activeTri (m + 1)) rest
  have hcard_t : tiles.card = 3 * (m + 1) + 1 := by
    rw [Finset.card_insert_of_notMem fun hm ↦
      let ⟨p, hp⟩ := obliqueTriangle_interiorCoordsSet_nonempty (activeTri (m + 1))
      Set.disjoint_left.mp (hdisj_act _ hm) hp hp, hcard]
  refine ⟨tiles, (isEquilateralTiling_def _ _).mpr ⟨?_, ?_⟩, hcard_t,
    ⟨activeTri (m + 1), Finset.mem_insert_self _ _, rfl⟩, fun t ht hscale ↦ ?_⟩
  · ext v; rw [ObliqueTriangle.mem_toSet_iff, ← hact0, ← hcov_eq, iUnion_finset_insert]
    simp only [Set.mem_union, Set.mem_iUnion, ObliqueTriangle.mem_toSet_iff]
  · rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨fun T₁ h1 T₂ h2 hne ↦ ?_, fun T hT _ ↦ ⟨?_, ?_⟩⟩ <;>
      (rw [Function.onFun, Set.disjoint_left]; intro v hv₁ hv₂
       rw [ObliqueTriangle.mem_interiorSet_iff] at hv₁ hv₂)
    exacts [Set.disjoint_left.mp (hdisj_rest h1 h2 hne) hv₁ hv₂,
      Set.disjoint_left.mp (hdisj_act T hT).symm hv₁ hv₂,
      Set.disjoint_left.mp (hdisj_act T hT) hv₁ hv₂]
  · obtain ⟨n, hn_pos, hn_eq⟩ := hscale (activeTri (m + 1)) (Finset.mem_insert_self _ _)
    rw [ObliqueTriangle.scale_side, activeTri,
      abs_of_pos (mul_pos ht (dyadic_pos (m + 1)))] at hn_eq
    have ht_ge : (2 : ℝ) ^ (m + 1) ≤ t := le_of_mul_dyadic_eq_nat hn_pos hn_eq
    have hexp : (((tiles.card - 1 : ℕ) : ℝ) / 3) = ((m + 1 : ℕ) : ℝ) := by
      rw [hcard_t, Nat.add_sub_cancel]; push_cast; ring
    exact ⟨ht_ge, by rw [hexp, Real.rpow_natCast, mul_one]; exact ht_ge⟩

/-! ### Dyadic Hypercube, Square, and Prime Tilings -/

private noncomputable def activeCube (d k : ℕ) : Box (Fin d) := cubeBox d (dyadic k) (dyadic_pos k)

private noncomputable def orthantCube (d k : ℕ) (f : Fin d → Bool) : Box (Fin d) where
  lower := fun i ↦ if f i then dyadic (k + 1) else 0
  upper := fun i ↦ if f i then dyadic k else dyadic (k + 1)
  lower_lt_upper i := by
    have h2 := dyadic_step k; have hp := dyadic_pos (k + 1); cases f i <;> simp <;> linarith

private lemma orthantCube_false (d k : ℕ) :
    orthantCube d k (fun _ ↦ false) = activeCube d (k + 1) :=
  box_eq_of_bounds (fun _ ↦ by simp [orthantCube, activeCube])
    (fun _ ↦ by simp [orthantCube, activeCube])

private lemma dyadicCube_aux (d : ℕ) :
    ∀ r : ℕ, ∃ rest : Finset (Box (Fin d)),
      rest.card = r * (2 ^ d - 1) ∧
      (∀ B ∈ rest, IsHypercube B ∧
        (∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ ∀ i : Fin d, B.upper i - B.lower i = dyadic m) ∧
        (∃ i : Fin d, dyadic r ≤ B.lower i)) ∧
      Set.Pairwise (rest : Set (Box (Fin d))) (Function.onFun Disjoint Box.Ioo) ∧
      Box.Icc (activeCube d r) ∪ (⋃ B ∈ rest, Box.Icc B) = Box.Icc (activeCube d 0) := by
  classical
  intro r; induction r with
  | zero => exact ⟨∅, by simp, fun B hB ↦ absurd hB (Finset.notMem_empty _), by simp, by simp⟩
  | succ r ih =>
    obtain ⟨rest, hcard, hinv, hdisj_rest, hcov⟩ := ih
    have h2 := dyadic_step r; have hle_step := dyadic_antitone (Nat.le_succ r)
    let f0 : Fin d → Bool := fun _ ↦ false
    have hdisj_orth : Pairwise (fun f g : Fin d → Bool ↦
        Disjoint (Box.Ioo (orthantCube d r f)) (Box.Ioo (orthantCube d r g))) := fun f g hne ↦ by
      obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := not_forall.mp (mt funext hne)
      refine disjoint_Ioo_of_sep i ?_
      cases hfi : f i <;> cases hgi : g i <;> simp_all [orthantCube]
    let stepSet : Finset (Box (Fin d)) := (Finset.univ.erase f0).image (orthantCube d r)
    have hcard_step : stepSet.card = 2 ^ d - 1 := by
      rw [Finset.card_image_of_injective _ (inj_of_pairwise_disjoint_Ioo hdisj_orth),
        Finset.card_erase_of_mem (Finset.mem_univ f0), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hle_act (f : Fin d → Bool) : orthantCube d r f ≤ activeCube d r :=
      Box.le_iff_bounds.mpr ⟨fun i ↦ by
          cases hfi : f i <;> simp [orthantCube, activeCube, hfi, (dyadic_pos _).le],
        fun i ↦ by cases hfi : f i <;> simp [orthantCube, activeCube, hfi, hle_step]⟩
    have hdisj_ro : ∀ B ∈ rest, ∀ f : Fin d → Bool,
        Disjoint (Box.Ioo B) (Box.Ioo (orthantCube d r f)) := fun B hB f ↦
      let ⟨i, hi⟩ := (hinv B hB).2.2
      disjoint_Ioo_of_sep i (.inr (le_trans ((Box.le_iff_bounds.mp (hle_act f)).2 i) hi))
    have hdisj_sr : Disjoint stepSet rest := Finset.disjoint_left.mpr fun C hCs hCr ↦ by
      rcases Finset.mem_image.mp hCs with ⟨f, _, rfl⟩
      obtain ⟨x, hx⟩ := box_Ioo_nonempty (orthantCube d r f)
      exact Set.disjoint_left.mp (hdisj_ro _ hCr f) hx hx
    refine ⟨stepSet ∪ rest,
      by rw [Finset.card_union_of_disjoint hdisj_sr, hcard_step, hcard, Nat.succ_mul]; omega,
      fun B hB ↦ ?_, pairwise_union_of (fun B₁ h1 B₂ h2 hne ↦ ?_) hdisj_rest (fun B₁ h1 B₂ h2 ↦ ?_),
      ?_⟩
    · rcases Finset.mem_union.mp hB with hBs | hBr
      · rcases Finset.mem_image.mp hBs with ⟨f, hf, rfl⟩
        obtain ⟨i₀, hi₀⟩ : ∃ i, f i = true := by
          by_contra hall; push Not at hall
          exact (Finset.mem_erase.mp hf).1 (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
        have hside (i : Fin d) : (orthantCube d r f).upper i - (orthantCube d r f).lower i =
            dyadic (r + 1) := by cases hfi : f i <;> simp [orthantCube, hfi]; linarith
        exact ⟨(isHypercube_def _).mpr fun i j ↦ by rw [hside i, hside j],
          ⟨r + 1, by omega, le_rfl, hside⟩, ⟨i₀, by simp [orthantCube, hi₀]⟩⟩
      · obtain ⟨hsq, ⟨m, hm1, hmr, hside⟩, ⟨i, hi⟩⟩ := hinv B hBr
        exact ⟨hsq, ⟨m, hm1, Nat.le_succ_of_le hmr, hside⟩, ⟨i, le_trans hle_step hi⟩⟩
    · rcases Finset.mem_image.mp h1 with ⟨f₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨f₂, _, rfl⟩
      exact hdisj_orth (fun heq ↦ hne (congr_arg (orthantCube d r) heq))
    · rcases Finset.mem_image.mp h1 with ⟨f, _, rfl⟩; exact (hdisj_ro B₂ h2 f).symm
    · have hsplit : Box.Icc (activeCube d r) =
          Box.Icc (activeCube d (r + 1)) ∪ (⋃ B ∈ stepSet, Box.Icc B) := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.union_subset
          (orthantCube_false d r ▸ Box.le_iff_Icc.mp (hle_act _)) (Set.iUnion₂_subset fun B hB ↦
            let ⟨f, _, hfB⟩ := Finset.mem_image.mp hB; hfB ▸ Box.le_iff_Icc.mp (hle_act f)))
        rw [mem_box_Icc_iff] at hx
        let f : Fin d → Bool := fun i ↦ decide (dyadic (r + 1) ≤ x i)
        have hxf : x ∈ Box.Icc (orthantCube d r f) := mem_box_Icc_iff.mpr fun i ↦ by
          have hxi := hx i; simp only [activeCube, cubeBox_lower, cubeBox_upper] at hxi
          by_cases hle : dyadic (r + 1) ≤ x i <;>
            simp [orthantCube, f, hle, hxi.1, hxi.2, le_of_not_ge]
        exact if hf : f = f0 then .inl (by rw [hf, orthantCube_false] at hxf; exact hxf)
          else .inr (Set.mem_iUnion₂.mpr ⟨orthantCube d r f,
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩), hxf⟩)
      rw [iUnion_finset_union, ← Set.union_assoc, ← hsplit, hcov]

/-- Higher-dimensional dyadic hypercube tiling (`main.tex:528-535`): for every `d ≥ 2` and `r ≥ 1`,
the unit hypercube `[0, 1]^d` can be tiled by `r * (2 ^ d - 1) + 1` hypercubes (with side lengths
`2 ^ (-j)` for `1 ≤ j ≤ r`) containing a hypercube of side `2 ^ (-r)`, so any scaling `t > 0`
giving all tiles positive integer side lengths satisfies `2 ^ r ≤ t` and
`2 ^ ((π.boxes.card - 1) / (2 ^ d - 1)) ≤ t * 1`. -/
theorem sharpness_dyadic_hypercube_tiling {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    let I : Box (Fin d) := cubeBox d 1 zero_lt_one
    ∃ π : Prepartition I,
      π.IsPartition ∧
      π.boxes.card = r * (2 ^ d - 1) + 1 ∧
      (∀ B ∈ π.boxes, IsHypercube B) ∧
      (∀ B ∈ π.boxes, ∃ j : ℕ, j ≤ r ∧
        ∀ i : Fin d, B.upper i - B.lower i = (2 : ℝ) ^ (- (j : ℤ))) ∧
      (∃ B₀ ∈ π.boxes, ∀ i : Fin d, B₀.upper i - B₀.lower i = (2 : ℝ) ^ (- (r : ℤ))) ∧
      (∀ (t : ℝ) (ht : 0 < t),
        (∀ B ∈ π.boxes, ∃ m : ℕ, 0 < m ∧
          ∀ i : Fin d, (boxScale t ht B).upper i - (boxScale t ht B).lower i = (m : ℝ)) →
        (2 : ℝ) ^ r ≤ t ∧
          (2 : ℝ) ^ (((π.boxes.card - 1 : ℕ) : ℝ) / (2 ^ d - 1 : ℝ)) ≤ t * 1) := by
  classical
  dsimp only
  rcases Nat.exists_eq_add_of_le' hr with ⟨s, rfl⟩
  obtain ⟨rest, hcard, hinv, hdisj_rest, hcov_eq⟩ := dyadicCube_aux d (s + 1)
  have hact0 : activeCube d 0 = cubeBox d 1 zero_lt_one :=
    box_eq_of_bounds (fun _ ↦ by simp [activeCube]) (fun _ ↦ by simp [activeCube, dyadic_zero])
  obtain ⟨π, hpart, hboxes, hcard_π⟩ := prepartition_of_insert_disjoint (hact0 ▸ hcov_eq) hdisj_rest
    fun B hB ↦ let ⟨i, hi⟩ := (hinv B hB).2.2
      disjoint_Ioo_of_sep i (.inr (by simp only [activeCube, cubeBox_upper]; exact hi))
  have hcard' : π.boxes.card = (s + 1) * (2 ^ d - 1) + 1 := by rw [hcard_π, hcard]
  refine ⟨π, hpart, hcard', fun B hB ↦ ?_, fun B hB ↦ ?_,
    ⟨activeCube d (s + 1), hboxes ▸ Finset.mem_insert_self _ _,
      fun _ ↦ by simp [activeCube, dyadic]⟩,
    fun t ht hscale ↦ ?_⟩
  · rcases Finset.mem_insert.mp (hboxes ▸ hB) with rfl | hBr
    exacts [(isHypercube_def _).mpr fun _ _ ↦ by simp [activeCube], (hinv B hBr).1]
  · rcases Finset.mem_insert.mp (hboxes ▸ hB) with rfl | hBr
    · exact ⟨s + 1, le_rfl, fun _ ↦ by simp [activeCube, dyadic]⟩
    · obtain ⟨j, _, hjr, hside⟩ := (hinv B hBr).2.1
      exact ⟨j, hjr, fun i ↦ by simpa [dyadic] using hside i⟩
  · obtain ⟨m, hm_pos, hm_eq⟩ :=
      hscale (activeCube d (s + 1)) (hboxes ▸ Finset.mem_insert_self _ _)
    have ht_ge : (2 : ℝ) ^ (s + 1) ≤ t := le_of_mul_dyadic_eq_nat hm_pos
      (by simpa [boxScale_upper, boxScale_lower, activeCube] using hm_eq ⟨0, by omega⟩)
    have hexp : (((π.boxes.card - 1 : ℕ) : ℝ) / (2 ^ d - 1 : ℝ)) = ((s + 1 : ℕ) : ℝ) := by
      have hne : (2 : ℝ) ^ d - 1 ≠ 0 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [hcard', Nat.add_sub_cancel, Nat.cast_mul,
        Nat.cast_sub (Nat.one_le_pow d 2 (by norm_num))]
      push_cast; field_simp [hne]
    exact ⟨ht_ge, by rw [hexp, Real.rpow_natCast, mul_one]; exact ht_ge⟩

/-- Dyadic square tiling (`fig:counterexample4`, `main.tex:464-487, 519-521`): for every `k ≥ 1`,
the unit square `[0, 1] × [0, 1]` can be tiled by `3 * k + 1` squares containing a tile of side
`2 ^ (-k)`, so any scaling `t > 0` giving all tiles positive integer side lengths satisfies
`2 ^ k ≤ t` and `2 ^ ((π.boxes.card - 1) / 3) ≤ t * 1`. -/
theorem sharpness_dyadic_square_tiling {k : ℕ} (hk : 1 ≤ k) :
    let R : Box (Fin 2) := mkRect2 0 1 0 1 zero_lt_one zero_lt_one
    ∃ π : Prepartition R,
      π.IsPartition ∧
      π.boxes.card = 3 * k + 1 ∧
      (∀ B ∈ π.boxes, IsSquare B) ∧
      (∃ B ∈ π.boxes, B.upper 0 - B.lower 0 = (2 : ℝ) ^ (- (k : ℤ))) ∧
      (∀ (t : ℝ) (ht : 0 < t),
        (∀ B ∈ π.boxes, ∃ m : ℕ, 0 < m ∧
          (boxScale t ht B).upper 0 - (boxScale t ht B).lower 0 = (m : ℝ)) →
        (2 : ℝ) ^ k ≤ t ∧
          (2 : ℝ) ^ (((π.boxes.card - 1 : ℕ) : ℝ) / 3) ≤ t * 1) := by
  dsimp only
  rw [box_eq_of_bounds (B₁ := mkRect2 0 1 0 1 zero_lt_one zero_lt_one)
    (B₂ := cubeBox 2 1 zero_lt_one)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)]
  obtain ⟨π, hpart, hcard, hcube, _, hex, hbound⟩ :=
    sharpness_dyadic_hypercube_tiling (d := 2) (r := k) (by norm_num) hk
  refine ⟨π, hpart, by omega, fun B hB ↦ (isSquare_def B).mpr
      ((isHypercube_def B).mp (hcube B hB) 0 1),
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2 0⟩, fun t ht hscale ↦ ?_⟩
  have hscale' : ∀ B ∈ π.boxes, ∃ m : ℕ, 0 < m ∧
      ∀ i : Fin 2, (boxScale t ht B).upper i - (boxScale t ht B).lower i = (m : ℝ) :=
    fun B hB ↦ let ⟨m, hm_pos, hm_eq⟩ := hscale B hB; ⟨m, hm_pos, fun i ↦ by
      simp only [boxScale_upper, boxScale_lower] at hm_eq ⊢
      rw [← mul_sub, (isHypercube_def B).mp (hcube B hB) i 0, mul_sub]; exact hm_eq⟩
  simpa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] using hbound t ht hscale'

/-- Higher-dimensional Prime Tiling witness (`main.tex:528-535`): for every `d ≥ 2` and `r ≥ 1`,
the hypercube `[0, 2^r]^d` can be tiled by `r * (2 ^ d - 1) + 1 ≤ r * 2 ^ d` integer-sided
hypercubes containing a `1^d` hypercube, so their side lengths are jointly coprime. -/
theorem sharpness_hypercube_prime_tiling {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    let I : Box (Fin d) := cubeBox d ((2 : ℝ) ^ r) (by positivity)
    ∃ π : Prepartition I,
      π.IsPartition ∧
      π.boxes.card = r * (2 ^ d - 1) + 1 ∧
      π.boxes.card ≤ r * 2 ^ d ∧
      (∀ B ∈ π.boxes, IsHypercube B) ∧
      ∃ side : Box (Fin d) → ℕ,
        (∀ B ∈ π.boxes, 0 < side B ∧
          ∀ i : Fin d, B.upper i - B.lower i = (side B : ℝ)) ∧
        (∃ B₀ ∈ π.boxes, side B₀ = 1) ∧
        π.boxes.gcd side = 1 := by
  classical
  dsimp only
  have ht : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [box_eq_of_bounds (B₁ := cubeBox d ((2 : ℝ) ^ r) (by positivity))
      (B₂ := boxScale ((2 : ℝ) ^ r) ht (cubeBox d 1 zero_lt_one))
      (fun _ ↦ by simp) (fun _ ↦ by simp)]
  obtain ⟨π₀, hpart₀, hcard₀, _, hpow₀, ⟨B₀, hB₀, hB₀_eq⟩, _⟩ :=
    sharpness_dyadic_hypercube_tiling hd hr
  let π := prepartitionScale ((2 : ℝ) ^ r) ht π₀
  have hcard_le : π.boxes.card ≤ r * 2 ^ d := by
    rw [prepartitionScale_card, hcard₀]
    nlinarith [Nat.sub_add_cancel (Nat.one_le_pow d 2 (by norm_num))]
  let i0 : Fin d := ⟨0, by omega⟩
  let side : Box (Fin d) → ℕ := fun B ↦ Nat.floor (B.upper i0 - B.lower i0)
  have hside_spec : ∀ B ∈ π.boxes, 0 < side B ∧
      ∀ i : Fin d, B.upper i - B.lower i = (side B : ℝ) := fun B hB ↦ by
    rcases mem_prepartitionScale.mp ((Prepartition.mem_boxes π).mp hB) with ⟨K, hK, rfl⟩
    obtain ⟨j, hjr, hj_eq⟩ := hpow₀ K ((Prepartition.mem_boxes π₀).mpr hK)
    have hlen (i : Fin d) : (boxScale ((2 : ℝ) ^ r) ht K).upper i -
        (boxScale ((2 : ℝ) ^ r) ht K).lower i = ((2 ^ (r - j) : ℕ) : ℝ) := by
      simp only [boxScale_upper, boxScale_lower]
      rw [← mul_sub, hj_eq i, zpow_neg, zpow_natCast, ← pow_sub₀ (2 : ℝ) (by norm_num) hjr]
      norm_cast
    rw [show side (boxScale ((2 : ℝ) ^ r) ht K) = 2 ^ (r - j) by
      have hi0 := hlen i0
      simp only [boxScale_upper, boxScale_lower] at hi0
      dsimp [side]; rw [hi0, Nat.floor_natCast]]
    exact ⟨Nat.pow_pos (by norm_num), hlen⟩
  let S₀ := boxScale ((2 : ℝ) ^ r) ht B₀
  have hS₀_mem : S₀ ∈ π.boxes := (Prepartition.mem_boxes π).mpr
    (mem_prepartitionScale.mpr ⟨B₀, (Prepartition.mem_boxes π₀).mpr hB₀, rfl⟩)
  have hS₀_side : side S₀ = 1 := by
    dsimp [side, S₀]
    rw [← mul_sub, hB₀_eq i0, zpow_neg, zpow_natCast, mul_inv_cancel₀ ht.ne', Nat.floor_one]
  exact ⟨π, isPartition_prepartitionScale _ ht hpart₀, by rw [prepartitionScale_card, hcard₀],
    hcard_le, fun B hB ↦ (isHypercube_def B).mpr fun i j ↦ by
      rw [(hside_spec B hB).2 i, (hside_spec B hB).2 j],
    side, hside_spec, ⟨S₀, hS₀_mem, hS₀_side⟩,
    Nat.dvd_one.mp (by simpa [hS₀_side] using Finset.gcd_dvd (f := side) hS₀_mem)⟩

end

end Papers.arxiv_2201_11545
