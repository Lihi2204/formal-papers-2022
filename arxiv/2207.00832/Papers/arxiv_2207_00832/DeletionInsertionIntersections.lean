module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.BallIntersections
public import Papers.arxiv_2207_00832.Defs
public import Papers.arxiv_2207_00832.SubstitutionAndBalls

/-!
# Deletion and Insertion Error-Ball Intersections

Formalizes Proposition  of Wu and Zhang (`arXiv:2207.00832v1`) for
single-deletion and single-insertion error balls $B^{\mathrm{D}}$ and $B^{\mathrm{I}}$ on
balanced words $U_n$, together with the resulting $N \ge 3$ optimal redundancy identity
$\rho_b(n, N; B_2) = \Delta$ for $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$.

## Main declarations

- `Papers.arxiv_2207_00832.card_ballD_inter_eq_card_ballI_inter`:
  $|B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})| =
  |B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})|$ ((iii)).
- `Papers.arxiv_2207_00832.card_ballD_inter_le_two`,
  `Papers.arxiv_2207_00832.card_ballI_inter_le_two`,
  `Papers.arxiv_2207_00832.ballInterCard_D_I_le_two`: upper bound $\le 2$ for distinct
  words in $U_n$.
- `Papers.arxiv_2207_00832.ballInterCard_D_I_eq_two_iff`:
  $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 2 \iff$ Type-A-confusable
  ((ii)).
- `Papers.arxiv_2207_00832.ballInterCard_D_I_eq_one_iff_of_dist_two`:
  for $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
  $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 1 \iff$ Type-B-confusable
  ((i)).
- `Papers.arxiv_2207_00832.maxBalancedReconSize_D_eq_I`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_D_I_eq_balancedSpaceRedundancy`:
  $A^{\mathrm{D}}(n, N) = A^{\mathrm{I}}(n, N)$ and $\rho_b(n, N; B_2) = \Delta$ for $N \ge 3$.

## Source correspondence

- `main.tex:310`: $B_2(\mathbf{x}) \cap B_2(\mathbf{y})$ cardinality bound $\le 2$ and
  $\rho_b(n, N; B_2) = \Delta$ for $N \ge 3$.
- `main.tex:313-324`: parts (i), (ii), (iii) characterizing
  $B^{\mathrm{D}}$ and $B^{\mathrm{I}}$ intersection sizes via Type-A and Type-B confusability.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

private def ShiftMatch {n : ℕ} (x y : Fin n → ZMod 2) (i₀ i₁ : Fin n) : Prop :=
  ∀ k : ℕ, i₀.val ≤ k → (hk : k < i₁.val) →
    x ⟨k + 1, Nat.lt_of_le_of_lt hk i₁.isLt⟩ = y ⟨k, Nat.lt_trans hk i₁.isLt⟩

private noncomputable def shiftInd {n : ℕ} (x y : Fin n → ZMod 2) (i₀ i₁ : Fin n) : ℕ := by
  classical
  exact if ShiftMatch x y i₀ i₁ then 1 else 0

private theorem ite_one_zero_eq_shiftInd {n : ℕ} {x y : Fin n → ZMod 2} {i₀ i₁ : Fin n}
    {P : Prop} [Decidable P] (hiff : P ↔ ShiftMatch x y i₀ i₁) :
    (if P then 1 else 0) = shiftInd x y i₀ i₁ := by
  unfold shiftInd
  split_ifs with ha hb <;> simp_all

private theorem shiftInd_le_one {n : ℕ} (x y : Fin n → ZMod 2) (i₀ i₁ : Fin n) :
    shiftInd x y i₀ i₁ ≤ 1 := by
  unfold shiftInd
  split_ifs <;> decide

private theorem shiftInd_add_eq_two_iff {n : ℕ} {x y : Fin n → ZMod 2} {i₀ i₁ : Fin n} :
    shiftInd x y i₀ i₁ + shiftInd y x i₀ i₁ = 2 ↔
      ShiftMatch x y i₀ i₁ ∧ ShiftMatch y x i₀ i₁ := by
  unfold shiftInd
  split_ifs <;> simp_all

private theorem shiftInd_add_eq_one_iff {n : ℕ} {x y : Fin n → ZMod 2} {i₀ i₁ : Fin n} :
    shiftInd x y i₀ i₁ + shiftInd y x i₀ i₁ = 1 ↔
      (ShiftMatch x y i₀ i₁ ∧ ¬ ShiftMatch y x i₀ i₁) ∨
        (¬ ShiftMatch x y i₀ i₁ ∧ ShiftMatch y x i₀ i₁) := by
  unfold shiftInd
  split_ifs <;> simp_all

private theorem deleteAt_firstDiff_eq_lastDiff_iff {n : ℕ} {x y : Fin n → ZMod 2}
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    TauCeti.deleteAt x i₀ = TauCeti.deleteAt y i₁ ↔ ShiftMatch x y i₀ i₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  constructor
  · intro h k hk1 hk2
    have hkm : k < m := by have : i₁.val ≤ m := Nat.le_of_lt_succ i₁.isLt; omega
    let kf : Fin m := ⟨k, hkm⟩
    have hk_eq := congrFun h kf
    rw [deleteAt_apply_ge x (by dsimp only [kf]; exact hk1),
      deleteAt_apply_lt y (by dsimp only [kf]; exact hk2)] at hk_eq
    exact hk_eq
  · intro h
    ext kf
    rcases lt_or_ge kf.val i₀.val with hki₀ | hi₀k
    · rw [deleteAt_apply_lt x hki₀,
        deleteAt_apply_lt y (lt_trans hki₀ (Fin.lt_def.mp hi_lt))]
      exact hmin _ (Fin.lt_def.mpr hki₀)
    · rcases lt_or_ge kf.val i₁.val with hki₁ | hi₁k
      · rw [deleteAt_apply_ge x hi₀k, deleteAt_apply_lt y hki₁]
        exact h kf.val hi₀k hki₁
      · rw [deleteAt_apply_ge x (le_trans (Fin.lt_def.mp hi_lt).le hi₁k), deleteAt_apply_ge y hi₁k]
        exact hmax _ (Fin.lt_def.mpr (by dsimp only; omega))

private theorem insertAt_firstDiff_eq_lastDiff_iff {n : ℕ} {x y : Fin n → ZMod 2}
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    insertAt y i₀.castSucc (x i₀) = insertAt x i₁.succ (y i₁) ↔ ShiftMatch x y i₀ i₁ := by
  have hi_lt' : i₀.val < i₁.val := Fin.lt_def.mp hi_lt
  constructor
  · intro h k hk1 hk2
    let j : Fin n := ⟨k + 1, Nat.lt_of_le_of_lt hk2 i₁.isLt⟩
    have hval := congrFun h j.castSucc
    rw [insertAt_apply_gt y (x i₀) (by simp only [Fin.val_castSucc, j]; omega),
      insertAt_apply_lt x (y i₁) (by simp only [Fin.val_castSucc, Fin.val_succ, j]; omega)]
      at hval
    exact (congrArg x (Fin.ext rfl)).trans
      (hval.symm.trans (congrArg y (Fin.ext (by simp only [Fin.val_castSucc, j]; omega))))
  · intro h
    funext m
    rcases lt_or_ge m.val i₀.val with hmi₀ | hi₀m
    · rw [insertAt_apply_lt y _ (by rw [Fin.val_castSucc]; exact hmi₀),
        insertAt_apply_lt x _ (by rw [Fin.val_succ]; omega)]
      exact (hmin _ (Fin.lt_def.mpr hmi₀)).symm
    · rcases eq_or_lt_of_le hi₀m with hm_eq | hi₀_lt
      · rw [show m = i₀.castSucc from Fin.ext (by rw [Fin.val_castSucc]; exact hm_eq.symm),
          insertAt_apply_self,
          insertAt_apply_lt x _ (by rw [Fin.val_succ, Fin.val_castSucc]; omega)]
        exact congrArg x (Fin.ext (by rw [Fin.val_castSucc]))
      · rcases lt_or_ge m.val (i₁.val + 1) with hmi₁ | hi₁m
        · rw [insertAt_apply_gt y _ (by rw [Fin.val_castSucc]; exact hi₀_lt),
            insertAt_apply_lt x _ (by rw [Fin.val_succ]; exact hmi₁)]
          have hsm := h (m.val - 1) (by omega) (by omega)
          exact hsm.symm.trans (congrArg x (Fin.ext (by dsimp only; omega)))
        · rcases eq_or_lt_of_le hi₁m with hi₁_eq | hi₁_lt
          · rw [show m = i₁.succ from Fin.ext (by rw [Fin.val_succ]; exact hi₁_eq.symm),
              insertAt_apply_gt y _ (by rw [Fin.val_castSucc, Fin.val_succ]; omega),
              insertAt_apply_self]
            exact congrArg y (Fin.ext (by dsimp only; rw [Fin.val_succ]; omega))
          · rw [insertAt_apply_gt y _ (by rw [Fin.val_castSucc]; omega),
              insertAt_apply_gt x _ (by rw [Fin.val_succ]; exact hi₁_lt)]
            exact (hmax _ (Fin.lt_def.mpr (by dsimp only; omega))).symm

private theorem deleteAt_firstDiff_mem_ballD_iff {n : ℕ} {x y : Fin n → ZMod 2}
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hmin : ∀ j : Fin n, j < i₀ → x j = y j) (hmax : ∀ j : Fin n, i₁ < j → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hdel_ne : TauCeti.deleteAt x i₀ ≠ TauCeti.deleteAt y i₀) :
    TauCeti.deleteAt x i₀ ∈ ballD y ↔ TauCeti.deleteAt x i₀ = TauCeti.deleteAt y i₁ := by
  constructor
  · intro hy
    rw [mem_ballD] at hy
    obtain ⟨b, hb⟩ := hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
    rcases le_or_gt b i₀ with hbi₀ | hi₀b
    · exfalso
      apply hdel_ne
      rw [← hb]
      refine deleteAt_eq_of_eq_range y hbi₀ fun k hbk hki ↦ ?_
      have hk_eq := congrFun hb k
      rw [deleteAt_apply_ge y hbk, deleteAt_apply_lt x hki] at hk_eq
      exact (hmin _ (Fin.lt_def.mpr hki)).symm.trans hk_eq.symm
    · rcases lt_or_ge b i₁ with hbi₁ | hi₁b
      · exfalso
        let k : Fin m := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
        have h1 : i₀.val < b.val := Fin.lt_def.mp hi₀b
        have h2 : b.val < i₁.val := Fin.lt_def.mp hbi₁
        have hk_eq := congrFun hb k
        rw [deleteAt_apply_ge y (by dsimp only [k]; omega),
          deleteAt_apply_ge x (by dsimp only [k]; omega)] at hk_eq
        exact hne1 ((congrArg y (Fin.ext (by dsimp only [k]; omega))).symm.trans
          (hk_eq.trans (congrArg x (Fin.ext (by dsimp only [k]; omega))))).symm
      · rw [← hb]
        refine (deleteAt_eq_of_eq_range y hi₁b fun k hki₁ hkb ↦ ?_).symm
        have hk_eq := congrFun hb k
        rw [deleteAt_apply_lt y hkb,
          deleteAt_apply_ge x (le_trans (Fin.lt_def.mp hi_lt).le hki₁)] at hk_eq
        exact hk_eq.trans (hmax _ (Fin.lt_def.mpr (by dsimp only; omega)))
  · intro heq
    exact mem_ballD.mpr ⟨i₁, heq.symm⟩

private theorem insertAt_firstDiff_mem_ballI_iff {n : ℕ} {x y : Fin n → ZMod 2}
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hmax : ∀ j : Fin n, i₁ < j → x j = y j)
    (hne0 : x i₀ ≠ y i₀) (hne1 : x i₁ ≠ y i₁) :
    insertAt y i₀.castSucc (x i₀) ∈ ballI x ↔
      insertAt y i₀.castSucc (x i₀) = insertAt x i₁.succ (y i₁) := by
  have hi_lt' : i₀.val < i₁.val := Fin.lt_def.mp hi_lt
  constructor
  · intro hx
    rw [mem_ballI] at hx
    obtain ⟨b, β, hb⟩ := hx
    rcases le_or_gt b i₀.castSucc with hbi₀ | hi₀b
    · exfalso
      have hval := congrFun hb i₀.succ
      rw [insertAt_apply_above x b β hbi₀, insertAt_apply_above y i₀.castSucc (x i₀) le_rfl]
        at hval
      exact hne0 hval
    · rcases le_or_gt b i₁.castSucc with hbi₁ | hi₁b
      · exfalso
        have hval := congrFun hb i₁.succ
        rw [insertAt_apply_above x b β hbi₁,
          insertAt_apply_above y i₀.castSucc (x i₀) (Fin.castSucc_le_castSucc_iff.mpr hi_lt.le)]
          at hval
        exact hne1 hval
      · have hsb : i₁.succ ≤ b :=
          Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hi₁b))
        have hsb_val : i₁.val + 1 ≤ b.val := by
          have := Fin.le_def.mp hsb
          rwa [Fin.val_succ] at this
        rw [← hb]
        have hconst : ∀ d : ℕ, ∀ k : Fin n, i₁.val + 1 ≤ k.val → k.val < b.val →
            k.val - (i₁.val + 1) = d → x k = y i₁ := by
          intro d
          induction d with
          | zero =>
            intro k hk1 hk2 hd
            have hval := congrFun hb i₁.succ
            rw [insertAt_apply_lt x β (by rw [Fin.val_succ]; omega),
              insertAt_apply_above y i₀.castSucc (x i₀)
                (Fin.castSucc_le_castSucc_iff.mpr hi_lt.le)] at hval
            exact (congrArg x (Fin.ext (by dsimp only; rw [Fin.val_succ]; omega))).trans hval
          | succ d ih =>
            intro k hk1 hk2 hd
            let kp : Fin n := ⟨k.val - 1, by omega⟩
            have hval := congrFun hb kp.succ
            rw [insertAt_apply_lt x β (by rw [Fin.val_succ]; dsimp only [kp]; omega),
              insertAt_apply_above y i₀.castSucc (x i₀)
                (Fin.le_def.mpr (by simp only [Fin.val_castSucc, kp]; omega)),
              ← hmax kp (Fin.lt_def.mpr (by dsimp only [kp]; omega))] at hval
            exact (congrArg x (Fin.ext (by rw [Fin.val_succ]; dsimp only [kp]; omega))).trans
              (hval.trans (ih kp (by dsimp only [kp]; omega) (by dsimp only [kp]; omega)
                (by dsimp only [kp]; omega)))
        have hval := congrFun hb b
        rw [insertAt_apply_self,
          insertAt_apply_gt y (x i₀) (by rw [Fin.val_castSucc]; omega)] at hval
        rcases eq_or_lt_of_le hsb with rfl | hsb_lt
        · have hy1 : y ⟨i₁.succ.val - 1, by omega⟩ = y i₁ :=
            congrArg y (Fin.ext (by dsimp only; rw [Fin.val_succ]; omega))
          rw [hval, hy1]
        · have hsb_lt' : i₁.val + 1 < b.val := by
            have := Fin.lt_def.mp hsb_lt
            rwa [Fin.val_succ] at this
          let jb : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
          have hjb_eq := hconst (jb.val - (i₁.val + 1)) jb
            (by dsimp only [jb]; omega) (by dsimp only [jb]; omega) rfl
          rw [← hmax jb (Fin.lt_def.mpr (by dsimp only [jb]; omega))] at hval
          have hβ : β = y i₁ := hval.trans hjb_eq
          rw [hβ]
          refine (insertAt_eq_of_eq_range x hsb (y i₁) fun k hk1 hk2 ↦ ?_).symm
          rw [Fin.val_succ] at hk1
          exact hconst (k.val - (i₁.val + 1)) k hk1 hk2 rfl
  · intro heq
    exact mem_ballI.mpr ⟨i₁.succ, y i₁, heq.symm⟩

private theorem card_inter_eq_ite_add_ite {α : Type*} [DecidableEq α]
    {A B : Finset α} {a b : α} (hab : a ≠ b)
    (ha : a ∈ A) (hb : b ∈ B) (hsub : A ∩ B ⊆ {a, b}) :
    (A ∩ B).card = (if a ∈ B then 1 else 0) + (if b ∈ A then 1 else 0) := by
  classical
  have hsplit : A ∩ B = (if a ∈ B then {a} else ∅) ∪ (if b ∈ A then {b} else ∅) := by
    ext z
    simp only [mem_inter, mem_union]
    constructor
    · intro hz
      have hmem := hsub (mem_inter.mpr hz)
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · left; simp [hz.2]
      · right; simp [hz.1]
    · rintro (hz | hz)
      · split_ifs at hz with hB
        · simp only [mem_singleton] at hz; subst hz; exact ⟨ha, hB⟩
        · simp at hz
      · split_ifs at hz with hA
        · simp only [mem_singleton] at hz; subst hz; exact ⟨hA, hb⟩
        · simp at hz
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs <;> simp [hab]

private theorem card_ballD_inter_eq_ite {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n)
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    (ballD x ∩ ballD y).card = shiftInd x y i₀ i₁ + shiftInd y x i₀ i₁ := by
  classical
  have hdel_ne := deleteAt_firstDiff_ne hx hy hne0
  have hsub : ballD x ∩ ballD y ⊆ {TauCeti.deleteAt x i₀, TauCeti.deleteAt y i₀} := by
    intro z hz
    simp only [mem_insert, mem_singleton]
    exact mem_ballD_inter_eq_pair hne0 hmin hz
  have hcard := card_inter_eq_ite_add_ite hdel_ne
    (mem_ballD.mpr ⟨i₀, rfl⟩) (mem_ballD.mpr ⟨i₀, rfl⟩) hsub
  have hiff1 : TauCeti.deleteAt x i₀ ∈ ballD y ↔ ShiftMatch x y i₀ i₁ :=
    (deleteAt_firstDiff_mem_ballD_iff hi_lt hmin hmax hne1 hdel_ne).trans
      (deleteAt_firstDiff_eq_lastDiff_iff hi_lt hmin hmax)
  have hiff2 : TauCeti.deleteAt y i₀ ∈ ballD x ↔ ShiftMatch y x i₀ i₁ :=
    (deleteAt_firstDiff_mem_ballD_iff hi_lt (fun j hj ↦ (hmin j hj).symm)
      (fun j hj ↦ (hmax j hj).symm) hne1.symm hdel_ne.symm).trans
      (deleteAt_firstDiff_eq_lastDiff_iff hi_lt (fun j hj ↦ (hmin j hj).symm)
        (fun j hj ↦ (hmax j hj).symm))
  rw [hcard, ite_one_zero_eq_shiftInd hiff1, ite_one_zero_eq_shiftInd hiff2]

private theorem card_ballI_inter_eq_ite {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n)
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    (ballI x ∩ ballI y).card = shiftInd y x i₀ i₁ + shiftInd x y i₀ i₁ := by
  classical
  have hins_ne := insertAt_firstDiff_ne hx hy hne0
  have hsub : ballI x ∩ ballI y ⊆
      {insertAt x i₀.castSucc (y i₀), insertAt y i₀.castSucc (x i₀)} := by
    intro w hw
    simp only [mem_insert, mem_singleton]
    exact mem_ballI_inter_eq_pair hne0 hmin hw
  have hcard := card_inter_eq_ite_add_ite hins_ne
    (mem_ballI.mpr ⟨i₀.castSucc, y i₀, rfl⟩) (mem_ballI.mpr ⟨i₀.castSucc, x i₀, rfl⟩) hsub
  have hiff1 : insertAt x i₀.castSucc (y i₀) ∈ ballI y ↔ ShiftMatch y x i₀ i₁ :=
    (insertAt_firstDiff_mem_ballI_iff hi_lt (fun j hj ↦ (hmax j hj).symm)
      hne0.symm hne1.symm).trans
      (insertAt_firstDiff_eq_lastDiff_iff hi_lt (fun j hj ↦ (hmin j hj).symm)
        (fun j hj ↦ (hmax j hj).symm))
  have hiff2 : insertAt y i₀.castSucc (x i₀) ∈ ballI x ↔ ShiftMatch x y i₀ i₁ :=
    (insertAt_firstDiff_mem_ballI_iff hi_lt hmax hne0 hne1).trans
      (insertAt_firstDiff_eq_lastDiff_iff hi_lt hmin hmax)
  rw [hcard, ite_one_zero_eq_shiftInd hiff1, ite_one_zero_eq_shiftInd hiff2]

/-- For any two distinct balanced words $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})| =
|B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})|$ ((iii)). -/
theorem card_ballD_inter_eq_card_ballI_inter {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    (ballD x ∩ ballD y).card = (ballI x ∩ ballI y).card := by
  obtain ⟨i₀, i₁, hle, hne0, hmin, hne1, hmax⟩ := exists_first_last_diff hxy
  have hi_lt := first_lt_last_of_balanced hx hy hxy hle hmin hmax
  rw [card_ballD_inter_eq_ite hx hy hi_lt hne0 hmin hne1 hmax,
    card_ballI_inter_eq_ite hx hy hi_lt hne0 hmin hne1 hmax, add_comm]

/-- For any two distinct balanced words $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})| \le 2$. -/
theorem card_ballD_inter_le_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    (ballD x ∩ ballD y).card ≤ 2 := by
  obtain ⟨i₀, i₁, hle, hne0, hmin, hne1, hmax⟩ := exists_first_last_diff hxy
  have hi_lt := first_lt_last_of_balanced hx hy hxy hle hmin hmax
  rw [card_ballD_inter_eq_ite hx hy hi_lt hne0 hmin hne1 hmax]
  exact Nat.add_le_add (shiftInd_le_one x y i₀ i₁) (shiftInd_le_one y x i₀ i₁)

/-- For any two distinct balanced words $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})| \le 2$. -/
theorem card_ballI_inter_le_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    (ballI x ∩ ballI y).card ≤ 2 := by
  rw [← card_ballD_inter_eq_card_ballI_inter hx hy hxy]
  exact card_ballD_inter_le_two hx hy hxy

private theorem alt_sum_range_two_mul_add_one (r : ℕ) (δ : ℤ) :
    ∑ t ∈ Finset.range (2 * r + 1), (if t % 2 = 0 then δ else -δ) = δ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1 : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hr2 : (2 * r + 2) % 2 = 0 := by omega
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [hr1, hr2, ↓reduceIte]
    ring

private theorem shiftMatch_of_typeA_case {n m : ℕ} {x y : Fin n → ZMod 2} (hm : 1 ≤ m)
    {u v : List (ZMod 2)}
    (hx : List.ofFn x = u ++ altList10 m ++ v)
    (hy : List.ofFn y = u ++ altList01 m ++ v)
    {i₀ i₁ : Fin n} (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    ShiftMatch x y i₀ i₁ ∧ ShiftMatch y x i₀ i₁ := by
  obtain ⟨hlen, hlo, hhi, hmid⟩ :=
    list_ofFn_eq_append_elim (length_altList10 m) (length_altList01 m) hx hy
  have hi₀_ge : u.length ≤ i₀.val := by
    by_contra hlt
    exact hne0 (hlo i₀ (by omega))
  have hi₀_le : i₀.val ≤ u.length := by
    by_contra hlt
    have hlt' : (⟨u.length, by omega⟩ : Fin n) < i₀ := Fin.lt_def.mpr (by dsimp only; omega)
    obtain ⟨hx0, hy0⟩ := hmid 0 (by omega) (by omega)
    simp only [add_zero] at hx0 hy0
    rw [altList10_getElem (by rw [length_altList10]; omega)] at hx0
    rw [altList01_getElem (by rw [length_altList01]; omega)] at hy0
    have heq := hmin ⟨u.length, by omega⟩ hlt'
    rw [hx0, hy0] at heq
    revert heq
    decide
  have hi₁_lt : i₁.val < u.length + 2 * m := by
    by_contra hge
    exact hne1 (hhi i₁ (by omega))
  have hi₁_ge : u.length + 2 * m - 1 ≤ i₁.val := by
    by_contra hlt
    have hlt' : i₁ < ⟨u.length + (2 * m - 1), by omega⟩ :=
      Fin.lt_def.mpr (by dsimp only; omega)
    obtain ⟨hxm, hym⟩ := hmid (2 * m - 1) (by omega) (by omega)
    rw [altList10_getElem (by rw [length_altList10]; omega)] at hxm
    rw [altList01_getElem (by rw [length_altList01]; omega)] at hym
    have heq := hmax ⟨u.length + (2 * m - 1), by omega⟩ hlt'
    rw [hxm, hym] at heq
    split_ifs at heq <;> revert heq <;> decide
  constructor <;> intro k hk1 hk2 <;>
  · have ht_lt : k - u.length + 1 < 2 * m := by omega
    have hidx1 : (⟨k + 1, Nat.lt_of_le_of_lt hk2 i₁.isLt⟩ : Fin n) =
        ⟨u.length + (k - u.length + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx0 : (⟨k, Nat.lt_trans hk2 i₁.isLt⟩ : Fin n) =
        ⟨u.length + (k - u.length), by omega⟩ := Fin.ext (by dsimp only; omega)
    obtain ⟨hx1, hy1⟩ := hmid (k - u.length + 1) ht_lt (by omega)
    obtain ⟨hx0, hy0⟩ := hmid (k - u.length) (by omega) (by omega)
    first
    | rw [hidx1, hidx0, hx1, hy0,
        altList10_getElem (by rw [length_altList10]; exact ht_lt),
        altList01_getElem (by rw [length_altList01]; omega)]
    | rw [hidx1, hidx0, hy1, hx0,
        altList01_getElem (by rw [length_altList01]; exact ht_lt),
        altList10_getElem (by rw [length_altList10]; omega)]
    by_cases hmod : (k - u.length) % 2 = 0
    · have hmod1 : (k - u.length + 1) % 2 ≠ 0 := by omega
      simp [hmod, hmod1]
    · have hmod1 : (k - u.length + 1) % 2 = 0 := by omega
      simp [hmod, hmod1]

private theorem shiftMatch_both_iff_typeAConfusable {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y)
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    (ShiftMatch x y i₀ i₁ ∧ ShiftMatch y x i₀ i₁) ↔ ∃ m, TypeAConfusable x y m := by
  constructor
  · rintro ⟨hxy_s, hyx_s⟩
    have hstep : ∀ t : ℕ, (ht : i₀.val + t < n) → i₀.val + t ≤ i₁.val →
        (t % 2 = 0 → x ⟨i₀.val + t, ht⟩ = x i₀ ∧ y ⟨i₀.val + t, ht⟩ = y i₀) ∧
        (t % 2 = 1 → x ⟨i₀.val + t, ht⟩ = y i₀ ∧ y ⟨i₀.val + t, ht⟩ = x i₀) := by
      intro t
      induction t with
      | zero => intro ht _; exact ⟨fun _ ↦ ⟨rfl, rfl⟩, by omega⟩
      | succ t ih =>
        intro ht _
        have hlt1 : i₀.val + t < i₁.val := by omega
        obtain ⟨ih_even, ih_odd⟩ := ih (lt_trans hlt1 i₁.isLt) hlt1.le
        have hx_next := hxy_s (i₀.val + t) (by omega) hlt1
        have hy_next := hyx_s (i₀.val + t) (by omega) hlt1
        have hidx_succ : (⟨i₀.val + t + 1, Nat.lt_of_le_of_lt hlt1 i₁.isLt⟩ : Fin n) =
            ⟨i₀.val + (t + 1), ht⟩ := Fin.ext rfl
        rw [hidx_succ] at hx_next hy_next
        constructor <;> intro hmod
        · obtain ⟨hxt, hyt⟩ := ih_odd (by omega)
          exact ⟨hx_next.trans hyt, hy_next.trans hxt⟩
        · obtain ⟨hxt, hyt⟩ := ih_even (by omega)
          exact ⟨hx_next.trans hyt, hy_next.trans hxt⟩
    have hodd : (i₁.val - i₀.val) % 2 = 1 := by
      by_contra heven
      obtain ⟨r, hr⟩ : ∃ r : ℕ, i₁.val - i₀.val = 2 * r := ⟨(i₁.val - i₀.val) / 2, by omega⟩
      let f : Fin n → ℤ := fun i ↦
        (if x i ≠ 0 then (1 : ℤ) else 0) - (if y i ≠ 0 then (1 : ℤ) else 0)
      have hf_zero : ∑ i : Fin n, f i = 0 := by
        have hnorm_eq : hammingNorm x = hammingNorm y :=
          (mem_balancedWords.mp hx).trans (mem_balancedWords.mp hy).symm
        simp only [hammingNorm, Finset.card_filter] at hnorm_eq
        have hcast : ∀ w : Fin n → ZMod 2,
            (∑ i : Fin n, if w i ≠ 0 then (1 : ℤ) else 0) =
              ((∑ i : Fin n, if w i ≠ 0 then 1 else 0 : ℕ) : ℤ) := fun w ↦ by
          push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> rfl
        rw [Finset.sum_sub_distrib, hcast x, hcast y, hnorm_eq, sub_self]
      let shiftIdx : Fin (2 * r + 1) → Fin n :=
        fun t ↦ ⟨i₀.val + t.val, by have := t.isLt; have := i₁.isLt; omega⟩
      let img : Finset (Fin n) := (Finset.univ : Finset (Fin (2 * r + 1))).image shiftIdx
      have hsum_sub : ∑ i ∈ img, f i = ∑ i : Fin n, f i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
        have hnot_range : ¬ (i₀.val ≤ i.val ∧ i.val ≤ i₁.val) := fun hrange ↦ hi_not <|
          Finset.mem_image.mpr
            ⟨⟨i.val - i₀.val, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only [shiftIdx]; omega)⟩
        have heq_xy : x i = y i := by
          rcases lt_or_ge i i₀ with hlt | hge
          · exact hmin i hlt
          · exact hmax i (Fin.lt_def.mpr (by have := Fin.le_def.mp hge; omega))
        simp [f, heq_xy]
      have hsum_img : ∑ i ∈ img, f i = ∑ t : Fin (2 * r + 1), f (shiftIdx t) :=
        Finset.sum_image fun a _ b _ hab ↦ by
          have := congrArg Fin.val hab
          dsimp only [shiftIdx] at this
          exact Fin.ext (by omega)
      let δ : ℤ := f i₀
      have hsum_range : ∑ t : Fin (2 * r + 1), f (shiftIdx t) = δ := by
        calc ∑ t : Fin (2 * r + 1), f (shiftIdx t)
          _ = ∑ t : Fin (2 * r + 1), if t.val % 2 = 0 then δ else -δ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have ht_le : i₀.val + t.val ≤ i₁.val := by have := t.isLt; omega
            obtain ⟨h0, h1⟩ := hstep t.val (by omega) ht_le
            by_cases hmod : t.val % 2 = 0
            · obtain ⟨hx_eq, hy_eq⟩ := h0 hmod
              simp only [f, shiftIdx, δ, hx_eq, hy_eq, hmod, ↓reduceIte]
            · obtain ⟨hx_eq, hy_eq⟩ := h1 (by omega)
              simp only [f, shiftIdx, δ, hx_eq, hy_eq, hmod, ↓reduceIte]
              ring
          _ = ∑ t ∈ Finset.range (2 * r + 1), if t % 2 = 0 then δ else -δ :=
            Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ if t % 2 = 0 then δ else -δ) (2 * r + 1)
          _ = δ := alt_sum_range_two_mul_add_one r δ
      have hδ_zero : δ = 0 := hsum_range.symm.trans (hsum_img.symm.trans (hsum_sub.trans hf_zero))
      rcases zmod2_eq_zero_or_one (x i₀) with hxi | hxi <;>
        rcases zmod2_eq_zero_or_one (y i₀) with hyi | hyi
      · exact hne0 (hxi.trans hyi.symm)
      · simp [δ, f, hxi, hyi] at hδ_zero
      · simp [δ, f, hxi, hyi] at hδ_zero
      · exact hne0 (hxi.trans hyi.symm)
    obtain ⟨m, hm1, hm_eq⟩ : ∃ m : ℕ, 1 ≤ m ∧ i₁.val - i₀.val = 2 * m - 1 :=
      ⟨(i₁.val - i₀.val + 1) / 2, by omega, by omega⟩
    have haL : i₀.val + 2 * m ≤ n := by have := i₁.isLt; omega
    let u := (List.ofFn x).take i₀.val
    let v := (List.ofFn x).drop (i₀.val + 2 * m)
    obtain ⟨hu_eq, hv_eq⟩ := list_ofFn_take_drop_eq i₀.val (2 * m) x y
      (fun i hi ↦ hmin i (Fin.lt_def.mpr hi))
      (fun i hi ↦ hmax i (Fin.lt_def.mpr (by omega)))
    refine ⟨m, ?_⟩
    rw [typeAConfusable_iff]
    refine ⟨hx, hy, hxy, hm1, u, v, ?_⟩
    rcases zmod2_eq_zero_or_one (x i₀) with hxi | hxi <;>
      rcases zmod2_eq_zero_or_one (y i₀) with hyi | hyi
    · exact absurd (hxi.trans hyi.symm) hne0
    · right
      refine ⟨?_, ?_⟩
      · refine list_ofFn_eq_append_take_drop haL x (altList01 m) (length_altList01 m) fun t ht ↦ ?_
        obtain ⟨h0, h1⟩ := hstep t (by omega) (by omega)
        rw [altList01_getElem (by rw [length_altList01]; exact ht)]
        by_cases hmod : t % 2 = 0
        · simp [hmod, (h0 hmod).1, hxi]
        · simp [hmod, (h1 (by omega)).1, hyi]
      · dsimp only [u, v]; rw [hu_eq, hv_eq]
        refine list_ofFn_eq_append_take_drop haL y (altList10 m) (length_altList10 m) fun t ht ↦ ?_
        obtain ⟨h0, h1⟩ := hstep t (by omega) (by omega)
        rw [altList10_getElem (by rw [length_altList10]; exact ht)]
        by_cases hmod : t % 2 = 0
        · simp [hmod, (h0 hmod).2, hyi]
        · simp [hmod, (h1 (by omega)).2, hxi]
    · left
      refine ⟨?_, ?_⟩
      · refine list_ofFn_eq_append_take_drop haL x (altList10 m) (length_altList10 m) fun t ht ↦ ?_
        obtain ⟨h0, h1⟩ := hstep t (by omega) (by omega)
        rw [altList10_getElem (by rw [length_altList10]; exact ht)]
        by_cases hmod : t % 2 = 0
        · simp [hmod, (h0 hmod).1, hxi]
        · simp [hmod, (h1 (by omega)).1, hyi]
      · dsimp only [u, v]; rw [hu_eq, hv_eq]
        refine list_ofFn_eq_append_take_drop haL y (altList01 m) (length_altList01 m) fun t ht ↦ ?_
        obtain ⟨h0, h1⟩ := hstep t (by omega) (by omega)
        rw [altList01_getElem (by rw [length_altList01]; exact ht)]
        by_cases hmod : t % 2 = 0
        · simp [hmod, (h0 hmod).2, hyi]
        · simp [hmod, (h1 (by omega)).2, hxi]
    · exact absurd (hxi.trans hyi.symm) hne0
  · rintro ⟨m, hTA⟩
    rw [typeAConfusable_iff] at hTA
    rcases hTA with ⟨_, _, _, hm, u, v, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩
    · exact shiftMatch_of_typeA_case hm hx' hy' hne0 hmin hne1 hmax
    · have hswap := shiftMatch_of_typeA_case hm hy' hx' hne0.symm
        (fun j hj ↦ (hmin j hj).symm) hne1.symm (fun j hj ↦ (hmax j hj).symm)
      exact ⟨hswap.2, hswap.1⟩

/-- Characterization of intersection size $2$ for $B^{\mathrm{D}}$: for distinct
$\mathbf{x}, \mathbf{y} \in U_n$, $|B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})|$
equals $2$ if and only if $\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable
((ii)). -/
theorem card_ballD_inter_eq_two_iff {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    (ballD x ∩ ballD y).card = 2 ↔ ∃ m, TypeAConfusable x y m := by
  obtain ⟨i₀, i₁, hle, hne0, hmin, hne1, hmax⟩ := exists_first_last_diff hxy
  have hi_lt := first_lt_last_of_balanced hx hy hxy hle hmin hmax
  rw [card_ballD_inter_eq_ite hx hy hi_lt hne0 hmin hne1 hmax, shiftInd_add_eq_two_iff,
    shiftMatch_both_iff_typeAConfusable hx hy hxy hi_lt hne0 hmin hne1 hmax]

/-- Characterization of intersection size $2$ for $B^{\mathrm{I}}$: for distinct
$\mathbf{x}, \mathbf{y} \in U_n$, $|B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})|$
equals $2$ if and only if $\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable
((ii)). -/
theorem card_ballI_inter_eq_two_iff {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    (ballI x ∩ ballI y).card = 2 ↔ ∃ m, TypeAConfusable x y m := by
  rw [← card_ballD_inter_eq_card_ballI_inter hx hy hxy]
  exact card_ballD_inter_eq_two_iff hx hy hxy

private theorem shiftMatch_of_typeB_case {n m : ℕ} {x y : Fin n → ZMod 2} (hm : 2 ≤ m)
    {u v : List (ZMod 2)} (a b : ZMod 2) (hab : a ≠ b)
    (hx : List.ofFn x = u ++ (a :: List.replicate m b) ++ v)
    (hy : List.ofFn y = u ++ (List.replicate m b ++ [a]) ++ v)
    {i₀ i₁ : Fin n} (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    ShiftMatch x y i₀ i₁ ∧ ¬ ShiftMatch y x i₀ i₁ := by
  have hc : (a :: List.replicate m b).length = m + 1 := by simp
  have hc' : (List.replicate m b ++ [a]).length = m + 1 := by simp
  obtain ⟨hlen, hlo, hhi, hmid⟩ := list_ofFn_eq_append_elim hc hc' hx hy
  have hi₀_ge : u.length ≤ i₀.val := by
    by_contra hlt
    exact hne0 (hlo i₀ (by omega))
  have hi₀_le : i₀.val ≤ u.length := by
    by_contra hlt
    have hlt' : (⟨u.length, by omega⟩ : Fin n) < i₀ := Fin.lt_def.mpr (by dsimp only; omega)
    obtain ⟨hx0, hy0⟩ := hmid 0 (by omega) (by omega)
    simp only [add_zero, List.getElem_cons_zero] at hx0 hy0
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hy0
    have heq := hmin ⟨u.length, by omega⟩ hlt'
    rw [hx0, hy0] at heq
    exact hab heq
  have hi₁_lt : i₁.val < u.length + (m + 1) := by
    by_contra hge
    exact hne1 (hhi i₁ (by omega))
  have hi₁_ge : u.length + m ≤ i₁.val := by
    by_contra hlt
    have hlt' : i₁ < ⟨u.length + m, by omega⟩ := Fin.lt_def.mpr (by dsimp only; omega)
    obtain ⟨hxm, hym⟩ := hmid m (by omega) (by omega)
    have hget1 : (a :: List.replicate m b)[m]'(by simp) = b := by
      rcases m with _ | k
      · omega
      · simp
    have hget2 : (List.replicate m b ++ [a])[m]'(by simp) = a := by
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hget1] at hxm
    rw [hget2] at hym
    have heq := hmax ⟨u.length + m, by omega⟩ hlt'
    rw [hxm, hym] at heq
    exact hab heq.symm
  constructor
  · intro k hk1 hk2
    have ht_lt : k - u.length < m := by omega
    obtain ⟨hx1, _⟩ := hmid (k - u.length + 1) (by omega) (by omega)
    obtain ⟨_, hy0⟩ := hmid (k - u.length) (by omega) (by omega)
    have hidx1 : (⟨k + 1, Nat.lt_of_le_of_lt hk2 i₁.isLt⟩ : Fin n) =
        ⟨u.length + (k - u.length + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx0 : (⟨k, Nat.lt_trans hk2 i₁.isLt⟩ : Fin n) =
        ⟨u.length + (k - u.length), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx0, hx1, hy0]
    rw [List.getElem_cons_succ, List.getElem_replicate,
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · intro hsm
    have hsm0 := hsm u.length (by omega) (by omega)
    obtain ⟨hx0, _⟩ := hmid 0 (by omega) (by omega)
    obtain ⟨_, hy1⟩ := hmid 1 (by omega) (by omega)
    have hidx1 : (⟨u.length + 1, Nat.lt_of_le_of_lt (by omega : u.length < i₁.val) i₁.isLt⟩ :
        Fin n) = ⟨u.length + 1, by omega⟩ := Fin.ext rfl
    have hidx0 : (⟨u.length, Nat.lt_trans (by omega : u.length < i₁.val) i₁.isLt⟩ : Fin n) =
        ⟨u.length + 0, by omega⟩ := Fin.ext (by simp)
    rw [hidx1, hidx0, hy1, hx0] at hsm0
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
      List.getElem_cons_zero] at hsm0
    exact hab hsm0.symm

private theorem typeB_of_shiftMatch {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y)
    {i₀ i₁ : Fin n} (hm : 2 ≤ i₁.val - i₀.val)
    (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hmax : ∀ j : Fin n, i₁ < j → x j = y j)
    (hdiff : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → x j = y j)
    (hswap : x i₁ = y i₀ ∧ y i₁ = x i₀)
    (hsm : ShiftMatch x y i₀ i₁) :
    TypeBConfusable x y (i₁.val - i₀.val) := by
  let m := i₁.val - i₀.val
  have hm_ge : 2 ≤ m := hm
  have hconst_x : ∀ t : ℕ, 1 ≤ t → t ≤ m → (ht : i₀.val + t < n) →
      x ⟨i₀.val + t, ht⟩ = y i₀ := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro _ htm ht
      rcases t with _ | t
      · have hstep := hsm i₀.val le_rfl (by omega)
        exact (congrArg x (Fin.ext rfl)).trans (hstep.trans (congrArg y (Fin.ext rfl)))
      · have hlt : i₀.val + (t + 1) < i₁.val := by omega
        have hstep := hsm (i₀.val + (t + 1)) (by omega) hlt
        have hne_i₀ : (⟨i₀.val + (t + 1), lt_trans hlt i₁.isLt⟩ : Fin n) ≠ i₀ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hne_i₁ : (⟨i₀.val + (t + 1), lt_trans hlt i₁.isLt⟩ : Fin n) ≠ i₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [← hdiff _ hne_i₀ hne_i₁] at hstep
        exact (congrArg x (Fin.ext rfl)).trans (hstep.trans (ih (by omega) (by omega) _))
  have haL : i₀.val + (m + 1) ≤ n := by have := i₁.isLt; omega
  let u := (List.ofFn x).take i₀.val
  let v := (List.ofFn x).drop (i₀.val + (m + 1))
  obtain ⟨hu_eq, hv_eq⟩ := list_ofFn_take_drop_eq i₀.val (m + 1) x y
    (fun i hi ↦ hmin i (Fin.lt_def.mpr hi))
    (fun i hi ↦ hmax i (Fin.lt_def.mpr (by omega)))
  rw [typeBConfusable_iff]
  refine ⟨hx, hy, hxy, hm_ge, u, v, ?_⟩
  have hmid_fn : ∀ (a b : ZMod 2), x i₀ = a → y i₀ = b →
      List.ofFn x = u ++ (a :: List.replicate m b) ++ v ∧
      List.ofFn y = u ++ (List.replicate m b ++ [a]) ++ v := by
    intro a b ha hb
    constructor
    · refine list_ofFn_eq_append_take_drop haL x (a :: List.replicate m b) (by simp) ?_
      intro t ht
      rcases t with _ | t
      · exact (congrArg x (Fin.ext rfl)).trans ha
      · simp only [List.getElem_cons_succ, List.getElem_replicate]
        exact (hconst_x (t + 1) (by omega) (by omega) _).trans hb
    · dsimp only [u, v]; rw [hu_eq, hv_eq]
      refine list_ofFn_eq_append_take_drop haL y (List.replicate m b ++ [a]) (by simp) ?_
      intro t ht
      rcases lt_or_ge t m with htm | hmt
      · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact htm),
          List.getElem_replicate]
        rcases t with _ | t
        · exact (congrArg y (Fin.ext rfl)).trans hb
        · have hlt : i₀.val + (t + 1) < i₁.val := by omega
          have hne_i₀ : (⟨i₀.val + (t + 1), by omega⟩ : Fin n) ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hne_i₁ : (⟨i₀.val + (t + 1), by omega⟩ : Fin n) ≠ i₁ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [← hdiff _ hne_i₀ hne_i₁]
          exact (hconst_x (t + 1) (by omega) (by omega) _).trans hb
      · have htm_eq : t = m := by omega
        subst htm_eq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
        have hidx_i₁ : (⟨i₀.val + m, by omega⟩ : Fin n) = i₁ :=
          Fin.ext (by dsimp only [m]; omega)
        rw [hidx_i₁, hswap.2, ha]
  rcases zmod2_eq_zero_or_one (x i₀) with hxi | hxi <;>
    rcases zmod2_eq_zero_or_one (y i₀) with hyi | hyi
  · exact absurd (hxi.trans hyi.symm) hne0
  · exact Or.inl (hmid_fn 0 1 hxi hyi)
  · exact Or.inr (Or.inr (Or.inl (hmid_fn 1 0 hxi hyi)))
  · exact absurd (hxi.trans hyi.symm) hne0

private theorem shiftMatch_xor_iff_typeBConfusable_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2)
    {i₀ i₁ : Fin n} (hi_lt : i₀ < i₁)
    (hne0 : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    (hne1 : x i₁ ≠ y i₁) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    ((ShiftMatch x y i₀ i₁ ∧ ¬ ShiftMatch y x i₀ i₁) ∨
      (¬ ShiftMatch x y i₀ i₁ ∧ ShiftMatch y x i₀ i₁)) ↔ ∃ m, TypeBConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  have hdiff : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → x j = y j := by
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x j ≠ y j
    have hsub : {i₀, i₁} ⊆ S := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hj with rfl | rfl <;> assumption
    have hS_eq : ({i₀, i₁} : Finset (Fin n)) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hi_lt.ne]; exact hdist.le)
    intro j hj0 hj1
    by_contra hne
    have hjS : j ∈ ({i₀, i₁} : Finset (Fin n)) :=
      hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    simp only [mem_insert, mem_singleton] at hjS
    rcases hjS with rfl | rfl <;> contradiction
  have hswap : x i₁ = y i₀ ∧ y i₁ = x i₀ := by
    have hwt_eq : hammingNorm x = hammingNorm y :=
      (mem_balancedWords.mp hx).trans (mem_balancedWords.mp hy).symm
    have hsum : ∀ w : Fin n → ZMod 2, hammingNorm w =
        (if w i₀ ≠ 0 then 1 else 0) + (if w i₁ ≠ 0 then 1 else 0) +
          ∑ j ∈ (Finset.univ.erase i₀).erase i₁, if w j ≠ 0 then 1 else 0 := fun w ↦ by
      simp only [hammingNorm, Finset.card_filter]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_lt.ne', Finset.mem_univ i₁⟩)]
      ring
    have htail : (∑ j ∈ (Finset.univ.erase i₀).erase i₁, if x j ≠ 0 then 1 else 0) =
        ∑ j ∈ (Finset.univ.erase i₀).erase i₁, if y j ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [mem_erase] at hj
        rw [hdiff j hj.2.1 hj.1]
    rw [hsum x, hsum y, htail] at hwt_eq
    have hxy0 : (x i₀ = 0 ∧ y i₀ = 1) ∨ (x i₀ = 1 ∧ y i₀ = 0) := by
      rcases zmod2_eq_zero_or_one (x i₀) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (y i₀) with h1 | h1 <;> simp_all
    have hxy1 : (x i₁ = 0 ∧ y i₁ = 1) ∨ (x i₁ = 1 ∧ y i₁ = 0) := by
      rcases zmod2_eq_zero_or_one (x i₁) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (y i₁) with h3 | h3 <;> simp_all
    rcases hxy0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hxy1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exfalso
      simp only [h0, h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte,
        one_ne_zero, not_false_eq_true] at hwt_eq
      omega
    · exact ⟨h2.trans h1.symm, h3.trans h0.symm⟩
    · exact ⟨h2.trans h1.symm, h3.trans h0.symm⟩
    · exfalso
      simp only [h0, h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte,
        one_ne_zero, not_false_eq_true] at hwt_eq
      omega
  constructor
  · intro hxor
    have hm : 2 ≤ i₁.val - i₀.val := by
      by_contra hlt
      have h1 : i₁.val = i₀.val + 1 := by have := Fin.lt_def.mp hi_lt; omega
      have hsm1 : ShiftMatch x y i₀ i₁ := fun k hk1 hk2 ↦ by
        have hk_eq : k = i₀.val := by omega
        subst hk_eq
        exact (congrArg x (Fin.ext (by simp [h1]))).trans
          (hswap.1.trans (congrArg y (Fin.ext rfl)))
      have hsm2 : ShiftMatch y x i₀ i₁ := fun k hk1 hk2 ↦ by
        have hk_eq : k = i₀.val := by omega
        subst hk_eq
        exact (congrArg y (Fin.ext (by simp [h1]))).trans
          (hswap.2.trans (congrArg x (Fin.ext rfl)))
      rcases hxor with ⟨_, hn⟩ | ⟨hn, _⟩ <;> exact hn (by first | exact hsm1 | exact hsm2)
    refine ⟨i₁.val - i₀.val, ?_⟩
    rcases hxor with ⟨hsm, _⟩ | ⟨_, hsm⟩
    · exact typeB_of_shiftMatch hx hy hxy hm hne0 hmin hmax hdiff hswap hsm
    · exact typeBConfusable_symm
        (typeB_of_shiftMatch hy hx hxy.symm hm hne0.symm (fun j hj ↦ (hmin j hj).symm)
          (fun j hj ↦ (hmax j hj).symm) (fun j hj0 hj1 ↦ (hdiff j hj0 hj1).symm)
          ⟨hswap.2, hswap.1⟩ hsm)
  · rintro ⟨m, hTB⟩
    rw [typeBConfusable_iff] at hTB
    rcases hTB with ⟨_, _, _, hm, u, v, h1 | h2 | h3 | h4⟩
    · exact Or.inl (shiftMatch_of_typeB_case hm 0 1 (by decide) h1.1 h1.2 hne0 hmin hne1 hmax)
    · have hswap := shiftMatch_of_typeB_case hm 0 1 (by decide) h2.2 h2.1 hne0.symm
        (fun j hj ↦ (hmin j hj).symm) hne1.symm (fun j hj ↦ (hmax j hj).symm)
      exact Or.inr ⟨hswap.2, hswap.1⟩
    · exact Or.inl (shiftMatch_of_typeB_case hm 1 0 (by decide) h3.1 h3.2 hne0 hmin hne1 hmax)
    · have hswap := shiftMatch_of_typeB_case hm 1 0 (by decide) h4.2 h4.1 hne0.symm
        (fun j hj ↦ (hmin j hj).symm) hne1.symm (fun j hj ↦ (hmax j hj).symm)
      exact Or.inr ⟨hswap.2, hswap.1⟩

/-- Characterization of intersection size $1$ for $B^{\mathrm{D}}$ when
$d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$: for $\mathbf{x}, \mathbf{y} \in U_n$ with
$d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})| = 1$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-B-confusable ((i)). -/
theorem card_ballD_inter_eq_one_iff_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    (ballD x ∩ ballD y).card = 1 ↔ ∃ m, TypeBConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  obtain ⟨i₀, i₁, hle, hne0, hmin, hne1, hmax⟩ := exists_first_last_diff hxy
  have hi_lt := first_lt_last_of_balanced hx hy hxy hle hmin hmax
  rw [card_ballD_inter_eq_ite hx hy hi_lt hne0 hmin hne1 hmax, shiftInd_add_eq_one_iff,
    shiftMatch_xor_iff_typeBConfusable_of_dist_two hx hy hdist hi_lt hne0 hmin hne1 hmax]

/-- Characterization of intersection size $1$ for $B^{\mathrm{I}}$ when
$d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$: for $\mathbf{x}, \mathbf{y} \in U_n$ with
$d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})| = 1$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-B-confusable ((i)). -/
theorem card_ballI_inter_eq_one_iff_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    (ballI x ∩ ballI y).card = 1 ↔ ∃ m, TypeBConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [← card_ballD_inter_eq_card_ballI_inter hx hy hxy]
  exact card_ballD_inter_eq_one_iff_of_dist_two hx hy hdist

/-- For $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ and distinct $\mathbf{x}, \mathbf{y}$ in
$U_n$, $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| \le 2$. -/
theorem ballInterCard_D_I_le_two {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    B.ballInterCard x y ≤ 2 := by
  simp only [mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl
  · simpa using card_ballD_inter_le_two hx hy hxy
  · simpa using card_ballI_inter_le_two hx hy hxy

/-- Unified Proposition (ii) for $B_2 \in \{B^{\mathrm{D}},
B^{\mathrm{I}}\}$: $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 2$ if and only if $\mathbf{x}$
and $\mathbf{y}$ are Type-A-confusable. -/
theorem ballInterCard_D_I_eq_two_iff {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    B.ballInterCard x y = 2 ↔ ∃ m, TypeAConfusable x y m := by
  simp only [mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl
  · simpa using card_ballD_inter_eq_two_iff hx hy hxy
  · simpa using card_ballI_inter_eq_two_iff hx hy hxy

/-- Unified Proposition (i) for $B_2 \in \{B^{\mathrm{D}},
B^{\mathrm{I}}\}$: when $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 1$ if and only if $\mathbf{x}$ and $\mathbf{y}$ are
Type-B-confusable. -/
theorem ballInterCard_D_I_eq_one_iff_of_dist_two {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    B.ballInterCard x y = 1 ↔ ∃ m, TypeBConfusable x y m := by
  simp only [mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl
  · simpa using card_ballD_inter_eq_one_iff_of_dist_two hx hy hdist
  · simpa using card_ballI_inter_eq_one_iff_of_dist_two hx hy hdist

/-- For any length $n$ and threshold $N \ge 1$, the maximum balanced reconstruction code size
is the same for single-deletion and single-insertion channels:
$A^{\mathrm{D}}(n, N) = A^{\mathrm{I}}(n, N)$. -/
theorem maxBalancedReconSize_D_eq_I (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    maxBalancedReconSize n N .D = maxBalancedReconSize n N .I := by
  refine maxBalancedReconSize_congr hN fun x hx y hy hxy ↦ ?_
  simp only [EditChannel.ballInterCard_D, EditChannel.ballInterCard_I,
    card_ballD_inter_eq_card_ballI_inter hx hy hxy]

/-- For $N \ge 3$, $\rho_b(n, N; B^{\mathrm{D}}) = \Delta$ (`main.tex:310`). -/
theorem optBalancedRedundancy_D_eq_balancedSpaceRedundancy {n N : ℕ} (hN : 3 ≤ N) :
    optBalancedRedundancy n N .D = balancedSpaceRedundancy n := by
  refine optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt ?_
  rw [readCoverage_lt_iff .D (balancedWords n) (by omega)]
  intro x hx y hy hxy
  simp only [EditChannel.ballInterCard_D]
  exact lt_of_le_of_lt (card_ballD_inter_le_two hx hy hxy) (by omega)

/-- For $N \ge 3$, $\rho_b(n, N; B^{\mathrm{I}}) = \Delta$ (`main.tex:310`). -/
theorem optBalancedRedundancy_I_eq_balancedSpaceRedundancy {n N : ℕ} (hN : 3 ≤ N) :
    optBalancedRedundancy n N .I = balancedSpaceRedundancy n := by
  refine optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt ?_
  rw [readCoverage_lt_iff .I (balancedWords n) (by omega)]
  intro x hx y hy hxy
  simp only [EditChannel.ballInterCard_I]
  exact lt_of_le_of_lt (card_ballI_inter_le_two hx hy hxy) (by omega)

/-- For $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ and $N \ge 3$,
$\rho_b(n, N; B_2) = \Delta$ (`main.tex:310`). -/
theorem optBalancedRedundancy_D_I_eq_balancedSpaceRedundancy {n N : ℕ} {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) (hN : 3 ≤ N) :
    optBalancedRedundancy n N B = balancedSpaceRedundancy n := by
  simp only [mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl
  · exact optBalancedRedundancy_D_eq_balancedSpaceRedundancy hN
  · exact optBalancedRedundancy_I_eq_balancedSpaceRedundancy hN

end Papers.arxiv_2207_00832
