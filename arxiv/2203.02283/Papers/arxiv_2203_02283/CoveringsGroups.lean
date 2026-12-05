module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic

/-!
# Finite Permutation Groups for Table 1 Coverings (`arXiv:2203.02283`)

This module defines the explicit finite permutation groups (`rotPrefixPerm`, `rotPrefixGroup`,
`dihedralPerm`, `dihedralGroup`, `perm11`, `group11`, `permAgl7`, `groupAgl7`, `perm8`, `group8`,
`perm9`, `group9`) and proves their multiplicative closure lemmas (`rotPrefixGroup_closed`,
`dihedralGroup_closed`, `group11_closed`, `groupAgl7_closed`, `group8_closed`, `group9_closed`)
used to verify the Table 1 coverings of Section 2.1 of Jeremy Tan, *An attack on Zarankiewicz's
problem through SAT solving* (`arXiv:2203.02283`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_02283

/-- Cyclic shift of the first `k` coordinates of `Fin m` by `r`, fixing `k, …, m - 1`. -/
@[expose] def rotPrefixPerm (m k r : ℕ) (hk : k ≤ m) (hr : r < k) : Equiv.Perm (Fin m) where
  toFun x :=
    if h : x.1 < k then ⟨(x.1 + r) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hk⟩ else x
  invFun x :=
    if h : x.1 < k then ⟨(x.1 + (k - r)) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hk⟩ else x
  left_inv x := by
    ext
    by_cases h : x.1 < k
    · have hmod : (x.1 + r) % k < k := Nat.mod_lt _ (by omega)
      simp only [h, ↓reduceDIte, hmod]
      rw [Nat.mod_add_mod]
      have : x.1 + r + (k - r) = x.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · simp [h]
  right_inv x := by
    ext
    by_cases h : x.1 < k
    · have hmod : (x.1 + (k - r)) % k < k := Nat.mod_lt _ (by omega)
      simp only [h, ↓reduceDIte, hmod]
      rw [Nat.mod_add_mod]
      have : x.1 + (k - r) + r = x.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · simp [h]

/-- Cyclic rotation group of order `k` acting on the first `k` coordinates of `Fin m`. -/
@[expose] def rotPrefixGroup (m k : ℕ) (hk : k ≤ m) : List (Equiv.Perm (Fin m)) :=
  (List.finRange k).map fun r ↦ rotPrefixPerm m k r.1 hk r.2

/-- `rotPrefixGroup m k hk` is closed under multiplication. -/
lemma rotPrefixGroup_closed (m k : ℕ) (hk : k ≤ m) :
    ∀ g ∈ rotPrefixGroup m k hk, ∀ h ∈ rotPrefixGroup m k hk, g * h ∈ rotPrefixGroup m k hk := by
  intro g hg h hh
  simp only [rotPrefixGroup, List.mem_map, List.mem_finRange, true_and] at hg hh ⊢
  rcases hg with ⟨r₁, rfl⟩; rcases hh with ⟨r₂, rfl⟩
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.2
  refine ⟨⟨(r₁.1 + r₂.1) % k, Nat.mod_lt _ hkpos⟩, ?_⟩
  ext x; simp only [Equiv.Perm.mul_apply, rotPrefixPerm, Equiv.coe_fn_mk]
  by_cases hx : x.1 < k
  · have hmod : (x.1 + r₂.1) % k < k := Nat.mod_lt _ hkpos
    simp only [hx, ↓reduceDIte, hmod]; rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  · simp [hx]

private lemma mod_sub_refl {m r a : ℕ} (hm : 0 < m) (ha : a < m) :
    (r + (m - (r + (m - a)) % m)) % m = a := by
  have hlt : (r + (m - a)) % m < m := Nat.mod_lt _ hm
  have hq : m * ((r + (m - a)) / m) + (r + (m - a)) % m = r + (m - a) := Nat.div_add_mod _ _
  have heq : r + (m - (r + (m - a)) % m) = m * ((r + (m - a)) / m) + a := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

/-- Dihedral permutation on `Fin m`: rotation by `r` when `refl = false`, reflection when `true`. -/
@[expose] def dihedralPerm (m r : ℕ) (refl : Bool) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun x :=
    if refl then ⟨(r + (m - x.1)) % m, Nat.mod_lt _ hm⟩ else ⟨(x.1 + r) % m, Nat.mod_lt _ hm⟩
  invFun x :=
    if refl then ⟨(r + (m - x.1)) % m, Nat.mod_lt _ hm⟩
    else ⟨(x.1 + (m - r % m)) % m, Nat.mod_lt _ hm⟩
  left_inv x := by
    ext; cases refl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.mod_add_mod, Nat.add_assoc]
      have hlt : r % m < m := Nat.mod_lt r hm
      have hq : m * (r / m) + r % m = r := Nat.div_add_mod r m
      have hsum : x.1 + (r + (m - r % m)) = m * (r / m + 1) + x.1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
    · simp only [↓reduceIte]; exact mod_sub_refl hm x.2
  right_inv x := by
    ext; cases refl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.mod_add_mod, Nat.add_assoc]
      have hlt : r % m < m := Nat.mod_lt r hm
      have hq : m * (r / m) + r % m = r := Nat.div_add_mod r m
      have hsum : x.1 + (m - r % m + r) = m * (r / m + 1) + x.1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
    · simp only [↓reduceIte]; exact mod_sub_refl hm x.2

/-- Dihedral group `D_m` acting on `Fin m`. -/
@[expose] def dihedralGroup (m : ℕ) (hm : 0 < m) : List (Equiv.Perm (Fin m)) :=
  ((List.finRange m).map fun r ↦ dihedralPerm m r.1 false hm) ++
  ((List.finRange m).map fun r ↦ dihedralPerm m r.1 true hm)

/-- `dihedralGroup m hm` is closed under multiplication. -/
lemma dihedralGroup_closed (m : ℕ) (hm : 0 < m) :
    ∀ g ∈ dihedralGroup m hm, ∀ h ∈ dihedralGroup m hm, g * h ∈ dihedralGroup m hm := by
  have hmem : ∀ r refl, dihedralPerm m (r % m) refl hm ∈ dihedralGroup m hm := fun r refl ↦ by
    cases refl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r % m, Nat.mod_lt _ hm⟩,
        List.mem_finRange _, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨r % m, Nat.mod_lt _ hm⟩,
        List.mem_finRange _, rfl⟩)
  intro g hg h hh
  have hex : ∀ p ∈ dihedralGroup m hm, ∃ r < m, ∃ refl, p = dihedralPerm m r refl hm := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;>
    · rcases List.mem_map.mp hp with ⟨r, _, rfl⟩; exact ⟨r.1, r.2, _, rfl⟩
  rcases hex g hg with ⟨r₁, hr₁, s₁, rfl⟩; rcases hex h hh with ⟨r₂, hr₂, s₂, rfl⟩
  cases s₁ <;> cases s₂
  · convert hmem (r₁ + r₂) false using 1
    ext x
    simp only [Equiv.Perm.mul_apply, dihedralPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  · convert hmem (r₁ + r₂) true using 1
    ext x
    simp only [Equiv.Perm.mul_apply, dihedralPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  · convert hmem (r₁ + (m - r₂)) true using 1
    ext x
    simp only [Equiv.Perm.mul_apply, dihedralPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    have hlt : (x.1 + r₂) % m < m := Nat.mod_lt _ hm
    have hq : m * ((x.1 + r₂) / m) + (x.1 + r₂) % m = x.1 + r₂ := Nat.div_add_mod _ _
    have hx : x.1 < m := x.2
    rw [Nat.mod_add_mod]
    have heq : r₁ + (m - (x.1 + r₂) % m) + m =
        r₁ + (m - r₂) + (m - x.1) + m * ((x.1 + r₂) / m) := by omega
    simpa [Nat.add_mod_right, Nat.add_mul_mod_self_left] using congrArg (· % m) heq
  · convert hmem (r₁ + (m - r₂)) false using 1
    ext x
    simp only [Equiv.Perm.mul_apply, dihedralPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    have hlt : (r₂ + (m - x.1)) % m < m := Nat.mod_lt _ hm
    have hq : m * ((r₂ + (m - x.1)) / m) + (r₂ + (m - x.1)) % m = r₂ + (m - x.1) :=
      Nat.div_add_mod _ _
    have hx : x.1 < m := x.2
    rw [Nat.add_mod_mod]
    have heq : r₁ + (m - (r₂ + (m - x.1)) % m) + m =
        x.1 + (r₁ + (m - r₂)) + m * ((r₂ + (m - x.1)) / m) := by omega
    simpa [Nat.add_mod_right, Nat.add_mul_mod_self_left] using congrArg (· % m) heq

/-- Underlying index map of the simultaneous dihedral action on two `5`-blocks and fixed `10`. -/
@[expose] def perm11Fun (r : ℕ) (refl : Bool) (x : ℕ) : ℕ :=
  if x < 5 then (if refl then (r + (5 - x)) % 5 else (x + r) % 5)
  else if x < 10 then 5 + (if refl then (r + (5 - (x - 5))) % 5 else (x - 5 + r) % 5)
  else x

/-- Permutation of `Fin 11` acting simultaneously as `D_5` on `{0..4}` and `{5..9}`, fixing `10`. -/
@[expose] def perm11 (r : ℕ) (refl : Bool) : Equiv.Perm (Fin 11) where
  toFun x := ⟨perm11Fun r refl x.1, by dsimp [perm11Fun]; split_ifs <;> omega⟩
  invFun x :=
    ⟨perm11Fun (if refl then r else 5 - r % 5) refl x.1, by
      dsimp [perm11Fun]; split_ifs <;> omega⟩
  left_inv x := by
    ext; dsimp [perm11Fun]
    cases refl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
  right_inv x := by
    ext; dsimp [perm11Fun]
    cases refl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

/-- Order-10 dihedral group acting on `Fin 11` for the `T_{3,3}(11)` covering. -/
@[expose] def group11 : List (Equiv.Perm (Fin 11)) :=
  ((List.finRange 5).map fun r ↦ perm11 r.1 false) ++
  ((List.finRange 5).map fun r ↦ perm11 r.1 true)

/-- `group11` is closed under multiplication. -/
lemma group11_closed : ∀ g ∈ group11, ∀ h ∈ group11, g * h ∈ group11 := by
  have hmem : ∀ r refl, perm11 (r % 5) refl ∈ group11 := fun r refl ↦ by
    cases refl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r % 5, Nat.mod_lt _ (by omega)⟩,
        List.mem_finRange _, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨r % 5, Nat.mod_lt _ (by omega)⟩,
        List.mem_finRange _, rfl⟩)
  intro g hg h hh
  have hex : ∀ p ∈ group11, ∃ r < 5, ∃ refl, p = perm11 r refl := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp <;>
    · rcases List.mem_map.mp hp with ⟨r, _, rfl⟩; exact ⟨r.1, r.2, _, rfl⟩
  rcases hex g hg with ⟨r₁, hr₁, s₁, rfl⟩; rcases hex h hh with ⟨r₂, hr₂, s₂, rfl⟩
  cases s₁ <;> cases s₂
  · convert hmem (r₁ + r₂) false using 1
    ext x
    simp only [Equiv.Perm.mul_apply, perm11, Equiv.coe_fn_mk, perm11Fun, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> omega
  · convert hmem (r₁ + r₂) true using 1
    ext x
    simp only [Equiv.Perm.mul_apply, perm11, Equiv.coe_fn_mk, perm11Fun, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> omega
  · convert hmem (r₁ + (5 - r₂)) true using 1
    ext x
    simp only [Equiv.Perm.mul_apply, perm11, Equiv.coe_fn_mk, perm11Fun, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> omega
  · convert hmem (r₁ + (5 - r₂)) false using 1
    ext x
    simp only [Equiv.Perm.mul_apply, perm11, Equiv.coe_fn_mk, perm11Fun, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> omega

/-- Multiplier `2^e mod 7` for the index-2 subgroup of `AGL(1, 7)`. -/
@[expose] def agl7Mul (e : ℕ) : ℕ := if e % 3 = 0 then 1 else if e % 3 = 1 then 2 else 4

/-- Inverse multiplier `2^(-e) mod 7` for the index-2 subgroup of `AGL(1, 7)`. -/
@[expose] def agl7Inv (e : ℕ) : ℕ := if e % 3 = 0 then 1 else if e % 3 = 1 then 4 else 2

/-- Affine transformation `x ↦ 2^e x + b (mod 7)` on `Fin 7`. -/
@[expose] def permAgl7 (e b : ℕ) : Equiv.Perm (Fin 7) where
  toFun x := ⟨(agl7Mul e * x.1 + b) % 7, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(agl7Inv e * (x.1 + (7 - b % 7))) % 7, Nat.mod_lt _ (by omega)⟩
  left_inv x := by ext; simp only [agl7Mul, agl7Inv]; split_ifs <;> omega
  right_inv x := by ext; simp only [agl7Mul, agl7Inv]; split_ifs <;> omega

/-- Order-21 affine subgroup of `AGL(1, 7)` for the `T_{4,4}(7)` covering. -/
@[expose] def groupAgl7 : List (Equiv.Perm (Fin 7)) :=
  (List.finRange 3).flatMap fun e ↦ (List.finRange 7).map fun b ↦ permAgl7 e.1 b.1

/-- `groupAgl7` is closed under multiplication. -/
lemma groupAgl7_closed : ∀ g ∈ groupAgl7, ∀ h ∈ groupAgl7, g * h ∈ groupAgl7 := by
  intro g hg h hh
  simp only [groupAgl7, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg hh ⊢
  rcases hg with ⟨e₁, b₁, rfl⟩; rcases hh with ⟨e₂, b₂, rfl⟩
  refine ⟨⟨(e₁.1 + e₂.1) % 3, Nat.mod_lt _ (by omega)⟩,
    ⟨(agl7Mul e₁.1 * b₂.1 + b₁.1) % 7, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext x; simp only [Equiv.Perm.mul_apply, permAgl7, Equiv.coe_fn_mk, agl7Mul]; split_ifs <;> omega

/-- Underlying index map shifting `3`-blocks `{0..2}`, `{3..5}` and `2`-block `{6..7}`
simultaneously. -/
@[expose] def perm8Fun (r x : ℕ) : ℕ :=
  if x < 3 then (x + r) % 3 else if x < 6 then 3 + (x - 3 + r) % 3 else 6 + (x - 6 + r) % 2

/-- Order-6 cyclic permutation on `Fin 8` acting on `(3, 3, 2)`-blocks. -/
@[expose] def perm8 (r : ℕ) : Equiv.Perm (Fin 8) where
  toFun x := ⟨perm8Fun r x.1, by dsimp [perm8Fun]; split_ifs <;> omega⟩
  invFun x := ⟨perm8Fun (6 - r % 6) x.1, by dsimp [perm8Fun]; split_ifs <;> omega⟩
  left_inv x := by ext; dsimp [perm8Fun]; split_ifs <;> omega
  right_inv x := by ext; dsimp [perm8Fun]; split_ifs <;> omega

/-- Order-6 group acting on `Fin 8` for the `T_{4,4}(8)` covering. -/
@[expose] def group8 : List (Equiv.Perm (Fin 8)) :=
  (List.finRange 6).map fun r ↦ perm8 r.1

/-- `group8` is closed under multiplication. -/
lemma group8_closed : ∀ g ∈ group8, ∀ h ∈ group8, g * h ∈ group8 := by
  intro g hg h hh
  simp only [group8, List.mem_map, List.mem_finRange, true_and] at hg hh ⊢
  rcases hg with ⟨r₁, rfl⟩; rcases hh with ⟨r₂, rfl⟩
  refine ⟨⟨(r₁.1 + r₂.1) % 6, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext x; simp only [Equiv.Perm.mul_apply, perm8, Equiv.coe_fn_mk, perm8Fun]; split_ifs <;> omega

/-- Underlying index map rotating `{0..5}` by `r`, `{6..7}` by `s`, and fixing `8`. -/
@[expose] def perm9Fun (r s x : ℕ) : ℕ :=
  if x < 6 then (x + r) % 6 else if x < 8 then 6 + (x - 6 + s) % 2 else x

/-- Permutation of `Fin 9` rotating `{0..5}` by `r` and `{6..7}` by `s`, fixing `8`. -/
@[expose] def perm9 (r s : ℕ) : Equiv.Perm (Fin 9) where
  toFun x := ⟨perm9Fun r s x.1, by dsimp [perm9Fun]; split_ifs <;> omega⟩
  invFun x := ⟨perm9Fun (6 - r % 6) (2 - s % 2) x.1, by dsimp [perm9Fun]; split_ifs <;> omega⟩
  left_inv x := by ext; dsimp [perm9Fun]; split_ifs <;> omega
  right_inv x := by ext; dsimp [perm9Fun]; split_ifs <;> omega

/-- Order-12 group `C_6 × C_2` acting on `Fin 9` for the `T_{4,4}(9)` covering. -/
@[expose] def group9 : List (Equiv.Perm (Fin 9)) :=
  (List.finRange 6).flatMap fun r ↦ (List.finRange 2).map fun s ↦ perm9 r.1 s.1

/-- `group9` is closed under multiplication. -/
lemma group9_closed : ∀ g ∈ group9, ∀ h ∈ group9, g * h ∈ group9 := by
  intro g hg h hh
  simp only [group9, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg hh ⊢
  rcases hg with ⟨r₁, s₁, rfl⟩; rcases hh with ⟨r₂, s₂, rfl⟩
  refine ⟨⟨(r₁.1 + r₂.1) % 6, Nat.mod_lt _ (by omega)⟩,
    ⟨(s₁.1 + s₂.1) % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext x; simp only [Equiv.Perm.mul_apply, perm9, Equiv.coe_fn_mk, perm9Fun]; split_ifs <;> omega

end Papers.arxiv_2203_02283
