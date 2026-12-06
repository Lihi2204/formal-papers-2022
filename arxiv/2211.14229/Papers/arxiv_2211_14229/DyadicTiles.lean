module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.Parity

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Universal Dyadic Tiles, Caveman Tensor Products, and `c-Ulam` at Powers of Two

Caveman operations, tensor products, universal dyadic tiles `tileE₁`, `tileE₂`, `tileO₁`, `tileO₂`
on `Fin (2 ^ d) × Fin (2 ^ d)`, and `\label{culam-power-of-two}`
(`namespace Papers.arxiv_2211_14229`).

## Main declarations
* `cavemanFunAdd`, `cavemanBlockAdd`, `cavemanBlockSMul`, `cavemanGridTensor`,
  `cavemanBlockTensor`, `maxZeroPairBit`, `culamModPowTwo`, `culamModPowTwoSucc`,
  `culamModPowTwo_eq_tileE₁`, `culamModPowTwoSucc_eq_tileO₁`,
  `tileE₁_eq_one_of_add_eq_two_pow_sub_two`.
* `tileE₁` (`tileE₁_ne_zero_of_add_lt`, `tileE₁_swap`), `tileE₂` (`tileE₂_def`), `tileO₁`
  (`tileO₁_def`, `tileO₁_apply`, `tileO₁_eq_tileO₂_of_lt_even`, `tileO₁_eq_zero_of_even_odd`,
  `tileO₁_eq_two_of_lt_even`), `tileO₂` (`tileO₂_def`, `tileO₂_eq_one_of_odd`, `tileO₂_swap`).

## Source correspondence
* `introduction.tex`, `main-thm.tex`, `appendix.tex` §A.2: caveman tensor product, `\eone[d],
  \etwo[d], \oone[d], \otwo[d]`, `\label{culam-power-of-two}`.

## Formalization notes
None (`culamModPowTwoSucc_eq_tileO₁` holds unconditionally for `0 < d`, including `d = 2`).
-/

public section

namespace Papers.arxiv_2211_14229

/-! ### Caveman pointwise operations and tensor products -/

/-- Pointwise caveman sum of two functions `α → β → Fin 3`. -/
def cavemanFunAdd {α β : Type*} (f g : α → β → Fin 3) : α → β → Fin 3 :=
  fun x z ↦ cavemanAdd (f x z) (g x z)

/-- Definitional expansion of `cavemanFunAdd`. -/
theorem cavemanFunAdd_def {α β : Type*} (f g : α → β → Fin 3) :
    cavemanFunAdd f g = fun x z ↦ cavemanAdd (f x z) (g x z) := by rfl

/-- Pointwise evaluation of `cavemanFunAdd`. -/
@[simp] theorem cavemanFunAdd_apply {α β : Type*} (f g : α → β → Fin 3) (x : α) (z : β) :
    cavemanFunAdd f g x z = cavemanAdd (f x z) (g x z) := by rfl

/-- Commutativity of `cavemanFunAdd`. -/
theorem cavemanFunAdd_comm {α β : Type*} (f g : α → β → Fin 3) :
    cavemanFunAdd f g = cavemanFunAdd g f := funext fun _ ↦ funext fun _ ↦ cavemanAdd_comm _ _

/-- Associativity of `cavemanFunAdd`. -/
theorem cavemanFunAdd_assoc {α β : Type*} (f g h : α → β → Fin 3) :
    cavemanFunAdd (cavemanFunAdd f g) h = cavemanFunAdd f (cavemanFunAdd g h) :=
  funext fun _ ↦ funext fun _ ↦ cavemanAdd_assoc _ _ _

/-- Pointwise caveman sum of two blocks on `Fin (2 ^ d) × Fin (2 ^ d)`. -/
def cavemanBlockAdd {d : ℕ} (f g : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) :
    Fin (2 ^ d) × Fin (2 ^ d) → Fin 3 := fun p ↦ cavemanAdd (f p) (g p)

/-- Definitional expansion of `cavemanBlockAdd`. -/
theorem cavemanBlockAdd_def {d : ℕ} (f g : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) :
    cavemanBlockAdd f g = fun p ↦ cavemanAdd (f p) (g p) := by rfl

/-- Pointwise evaluation of `cavemanBlockAdd`. -/
@[simp] theorem cavemanBlockAdd_apply {d : ℕ} (f g : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3)
    (p : Fin (2 ^ d) × Fin (2 ^ d)) : cavemanBlockAdd f g p = cavemanAdd (f p) (g p) := by rfl

/-- Caveman scalar multiplication of a block on `Fin (2 ^ d) × Fin (2 ^ d)` by `c : Fin 3`. -/
def cavemanBlockSMul {d : ℕ} (c : Fin 3) (f : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) :
    Fin (2 ^ d) × Fin (2 ^ d) → Fin 3 := fun p ↦ cavemanMul c (f p)

/-- Definitional expansion of `cavemanBlockSMul`. -/
theorem cavemanBlockSMul_def {d : ℕ} (c : Fin 3) (f : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) :
    cavemanBlockSMul c f = fun p ↦ cavemanMul c (f p) := by rfl

/-- Pointwise evaluation of `cavemanBlockSMul`. -/
@[simp] theorem cavemanBlockSMul_apply {d : ℕ} (c : Fin 3)
    (f : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    cavemanBlockSMul c f p = cavemanMul c (f p) := by rfl

/-- Caveman grid tensor product `M ⊗̂ N` of `M : ℕ → ℕ → Fin 3` and `N : B_d → Fin 3`. -/
def cavemanGridTensor (d : ℕ) (M : ℕ → ℕ → Fin 3)
    (N : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) : ℕ → ℕ → Fin 3 := fun x z ↦
  cavemanMul (M (x / 2 ^ d) (z / 2 ^ d)) (N (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
    ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩))

/-- Definitional expansion of `cavemanGridTensor`. -/
theorem cavemanGridTensor_def (d : ℕ) (M : ℕ → ℕ → Fin 3)
    (N : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) : cavemanGridTensor d M N = fun x z ↦
    cavemanMul (M (x / 2 ^ d) (z / 2 ^ d)) (N (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
      ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)) := by rfl

/-- Pointwise evaluation of `cavemanGridTensor`. -/
@[simp] theorem cavemanGridTensor_apply (d : ℕ) (M : ℕ → ℕ → Fin 3)
    (N : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) (x z : ℕ) : cavemanGridTensor d M N x z =
    cavemanMul (M (x / 2 ^ d) (z / 2 ^ d)) (N (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
      ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)) := by rfl

/-- Caveman block tensor product `M ⊗̂ N` of `2 ^ m × 2 ^ m` and `2 ^ d × 2 ^ d` blocks. -/
def cavemanBlockTensor {m d : ℕ} (M : Fin (2 ^ m) × Fin (2 ^ m) → Fin 3)
    (N : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) : Fin (2 ^ (m + d)) × Fin (2 ^ (m + d)) → Fin 3 :=
  fun p ↦ cavemanMul
    (M (⟨p.1.val / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact p.1.isLt)⟩,
        ⟨p.2.val / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact p.2.isLt)⟩))
    (N (⟨p.1.val % 2 ^ d, Nat.mod_lt p.1.val (Nat.two_pow_pos d)⟩,
        ⟨p.2.val % 2 ^ d, Nat.mod_lt p.2.val (Nat.two_pow_pos d)⟩))

/-- Definitional expansion of `cavemanBlockTensor`. -/
theorem cavemanBlockTensor_def {m d : ℕ} (M : Fin (2 ^ m) × Fin (2 ^ m) → Fin 3)
    (N : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) : cavemanBlockTensor M N = fun p ↦ cavemanMul
    (M (⟨p.1.val / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact p.1.isLt)⟩,
        ⟨p.2.val / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact p.2.isLt)⟩))
    (N (⟨p.1.val % 2 ^ d, Nat.mod_lt p.1.val (Nat.two_pow_pos d)⟩,
        ⟨p.2.val % 2 ^ d, Nat.mod_lt p.2.val (Nat.two_pow_pos d)⟩)) := by rfl

/-- Pointwise evaluation of `cavemanBlockTensor`. -/
@[simp] theorem cavemanBlockTensor_apply {m d : ℕ} (M : Fin (2 ^ m) × Fin (2 ^ m) → Fin 3)
    (N : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3) (p : Fin (2 ^ (m + d)) × Fin (2 ^ (m + d))) :
    cavemanBlockTensor M N p = cavemanMul
      (M (⟨p.1.val / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact p.1.isLt)⟩,
          ⟨p.2.val / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact p.2.isLt)⟩))
      (N (⟨p.1.val % 2 ^ d, Nat.mod_lt p.1.val (Nat.two_pow_pos d)⟩,
          ⟨p.2.val % 2 ^ d, Nat.mod_lt p.2.val (Nat.two_pow_pos d)⟩)) := by rfl

/-! ### Bit-position index `maxZeroPairBit` and universal dyadic tiles -/

private theorem two_pow_eq_two_mul {d : ℕ} (hd : 0 < d) : 2 ^ d = 2 * 2 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [Nat.add_one_sub_one, pow_succ']

/-- A natural number satisfies `x % 2 ^ (e + 1) < 2 ^ e` iff bit `e` of `x` is `false`. -/
theorem mod_pow_succ_lt_iff_testBit_eq_false (x e : ℕ) :
    x % 2 ^ (e + 1) < 2 ^ e ↔ x.testBit e = false := by
  have hlt := Nat.mod_lt x (Nat.two_pow_pos e)
  rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ e) with h | h <;> simp [h, hlt]

private theorem two_pow_sub_one_le_add_of_forall_testBit {m u v : ℕ}
    (h : ∀ i < m, u.testBit i = true ∨ v.testBit i = true) : 2 ^ m - 1 ≤ u + v := by
  have hsub : Finset.range m ⊆ Finset.equivBitIndices (u ||| v) := fun i hi ↦ by
    simpa [Nat.testBit_lor] using h i (Finset.mem_range.mp hi)
  have hge : 2 ^ m - 1 ≤ u ||| v := calc
    2 ^ m - 1 = Finset.equivBitIndices.symm (Finset.range m) := by
        rw [← Finset.equivBitIndices_two_pow_sub_one m, Equiv.symm_apply_apply]
    _ ≤ ∑ i ∈ Finset.equivBitIndices (u ||| v), 2 ^ i := Finset.sum_le_sum_of_subset hsub
    _ = u ||| v := Equiv.symm_apply_apply Finset.equivBitIndices (u ||| v)
  have := Nat.lor_add_land u v; omega

/-- Whenever `x + z < 2 ^ d - 1`, there exists `e < d` where `x` and `z` both have bit `0`. -/
theorem exists_lt_zeroPairBit_of_add_lt {d x z : ℕ} (h : x + z < 2 ^ d - 1) :
    ∃ e < d, x % 2 ^ (e + 1) < 2 ^ e ∧ z % 2 ^ (e + 1) < 2 ^ e := by
  by_contra hnot; simp only [mod_pow_succ_lt_iff_testBit_eq_false] at hnot; push Not at hnot
  have := two_pow_sub_one_le_add_of_forall_testBit (m := d) (u := x) (v := z) fun e he ↦
    by_cases (fun hx : x.testBit e = true ↦ Or.inl hx) fun hx ↦
      Or.inr (Bool.eq_true_of_not_eq_false (hnot e he (Bool.eq_false_iff.mpr hx)))
  omega

/-- Largest bit index `e < d` at which both `x` and `z` have binary digit `0`. -/
def maxZeroPairBit : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, x, z =>
    if x % 2 ^ (d + 1) < 2 ^ d ∧ z % 2 ^ (d + 1) < 2 ^ d then d else maxZeroPairBit d x z

/-- Base case `maxZeroPairBit 0 x z = 0`. -/
@[simp] theorem maxZeroPairBit_zero (x z : ℕ) : maxZeroPairBit 0 x z = 0 := by rfl

/-- Recursive step of `maxZeroPairBit`. -/
theorem maxZeroPairBit_succ (d x z : ℕ) : maxZeroPairBit (d + 1) x z =
    if x % 2 ^ (d + 1) < 2 ^ d ∧ z % 2 ^ (d + 1) < 2 ^ d then d else maxZeroPairBit d x z := by
  rfl

/-- Definitional expansion of `maxZeroPairBit`. -/
theorem maxZeroPairBit_def (d x z : ℕ) : maxZeroPairBit d x z = match d with
    | 0 => 0
    | d' + 1 => if x % 2 ^ (d' + 1) < 2 ^ d' ∧ z % 2 ^ (d' + 1) < 2 ^ d' then d'
      else maxZeroPairBit d' x z := by cases d <;> rfl

/-- For `0 < d`, `maxZeroPairBit d x z < d`. -/
theorem maxZeroPairBit_lt : ∀ {d : ℕ} (x z : ℕ), 0 < d → maxZeroPairBit d x z < d
  | 0, _, _, hd => by omega
  | 1, _, _, _ => by simp [maxZeroPairBit_succ]
  | d + 2, x, z, _ => by
    rw [maxZeroPairBit_succ]; split_ifs; · omega
    exact Nat.lt_trans (maxZeroPairBit_lt x z (by omega)) (by omega)

/-- Characterization of `maxZeroPairBit d x z` whenever a joint `0`-bit below `d` exists. -/
theorem maxZeroPairBit_spec :
    ∀ {d x z : ℕ}, (∃ e < d, x % 2 ^ (e + 1) < 2 ^ e ∧ z % 2 ^ (e + 1) < 2 ^ e) →
      maxZeroPairBit d x z < d ∧ x % 2 ^ (maxZeroPairBit d x z + 1) < 2 ^ maxZeroPairBit d x z ∧
        z % 2 ^ (maxZeroPairBit d x z + 1) < 2 ^ maxZeroPairBit d x z ∧
        ∀ f, maxZeroPairBit d x z < f → f < d →
          ¬ (x % 2 ^ (f + 1) < 2 ^ f ∧ z % 2 ^ (f + 1) < 2 ^ f)
  | 0, _, _, ⟨_, he, _⟩ => by omega
  | d + 1, x, z, ⟨e, he, hxe, hze⟩ => by
    rw [maxZeroPairBit_succ]; split_ifs with h
    · exact ⟨Nat.lt_succ_self d, h.1, h.2, fun _ _ _ _ ↦ by omega⟩
    · have hed : e < d := lt_of_le_of_ne (Nat.le_of_lt_succ he) fun heq ↦ h (heq ▸ ⟨hxe, hze⟩)
      obtain ⟨hlt, h1, h2, hmax⟩ := maxZeroPairBit_spec ⟨e, hed, hxe, hze⟩
      exact ⟨Nat.lt_succ_of_lt hlt, h1, h2, fun f hf1 hf2 hc ↦
        (lt_or_eq_of_le (Nat.le_of_lt_succ hf2)).elim
          (fun hfd ↦ hmax f hf1 hfd hc) (fun heq ↦ h (heq ▸ hc))⟩

/-- Joint `0`-bit and maximality properties of `maxZeroPairBit d x z` when `x + z < 2 ^ d - 1`. -/
theorem maxZeroPairBit_of_add_lt {d x z : ℕ} (h : x + z < 2 ^ d - 1) :
    maxZeroPairBit d x z < d ∧ x % 2 ^ (maxZeroPairBit d x z + 1) < 2 ^ maxZeroPairBit d x z ∧
      z % 2 ^ (maxZeroPairBit d x z + 1) < 2 ^ maxZeroPairBit d x z ∧
      ∀ f, maxZeroPairBit d x z < f → f < d →
        ¬ (x % 2 ^ (f + 1) < 2 ^ f ∧ z % 2 ^ (f + 1) < 2 ^ f) :=
  maxZeroPairBit_spec (exists_lt_zeroPairBit_of_add_lt h)

/-- Uniqueness characterization of `maxZeroPairBit d x z`. -/
theorem maxZeroPairBit_eq_of_isGreatest :
    ∀ {d x z e : ℕ}, e < d → x % 2 ^ (e + 1) < 2 ^ e → z % 2 ^ (e + 1) < 2 ^ e →
      (∀ f, e < f → f < d → ¬ (x % 2 ^ (f + 1) < 2 ^ f ∧ z % 2 ^ (f + 1) < 2 ^ f)) →
      maxZeroPairBit d x z = e
  | 0, _, _, _, he, _, _, _ => by omega
  | d + 1, x, z, e, he, hx, hz, hmax => by
    rw [maxZeroPairBit_succ]; split_ifs with h
    · by_contra; exact hmax d (by omega) (Nat.lt_succ_self d) h
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hed | rfl <;>
        [exact maxZeroPairBit_eq_of_isGreatest hed hx hz fun f h1 h2 ↦
          hmax f h1 (Nat.lt_succ_of_lt h2); exact absurd ⟨hx, hz⟩ h]

/-- Symmetry of `maxZeroPairBit` in `x` and `z`. -/
theorem maxZeroPairBit_comm : ∀ d x z : ℕ, maxZeroPairBit d x z = maxZeroPairBit d z x
  | 0, _, _ => by rfl
  | d + 1, x, z => by simp only [maxZeroPairBit_succ, and_comm, maxZeroPairBit_comm d x z]

/-- Universal dyadic tile `E₁[d] : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3`. -/
def tileE₁ (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : Fin 3 :=
  if 2 ^ d - 1 ≤ p.1.val + p.2.val then 0 else
    let e := maxZeroPairBit d p.1.val p.2.val
    if p.1.val % 2 ^ e + p.2.val % 2 ^ e < 2 ^ e - 1 then 2 else 1

/-- Definitional expansion of `tileE₁`. -/
theorem tileE₁_def (d : ℕ) : tileE₁ d = fun p ↦ if 2 ^ d - 1 ≤ p.1.val + p.2.val then 0 else
    let e := maxZeroPairBit d p.1.val p.2.val
    if p.1.val % 2 ^ e + p.2.val % 2 ^ e < 2 ^ e - 1 then 2 else 1 := by rfl

/-- Pointwise expansion of `tileE₁`. -/
theorem tileE₁_apply (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    tileE₁ d p = if 2 ^ d - 1 ≤ p.1.val + p.2.val then 0 else
      let e := maxZeroPairBit d p.1.val p.2.val
      if p.1.val % 2 ^ e + p.2.val % 2 ^ e < 2 ^ e - 1 then 2 else 1 := by rfl

/-- Universal dyadic tile `E₂[d] : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3`, identically `1`. -/
def tileE₂ (d : ℕ) (_ : Fin (2 ^ d) × Fin (2 ^ d)) : Fin 3 := 1

/-- Definitional expansion of `tileE₂`. -/
theorem tileE₂_def (d : ℕ) : tileE₂ d = fun _ ↦ 1 := by rfl

/-- Pointwise evaluation of `tileE₂`. -/
@[simp] theorem tileE₂_apply (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : tileE₂ d p = 1 := by rfl

/-- Universal dyadic tile `O₁[d] : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3`. -/
def tileO₁ (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : Fin 3 :=
  if 2 ^ d - 2 ≤ p.1.val + p.2.val then 0
  else if (p.1.val + p.2.val) % 2 = 0 then (if p.1.val % 2 = 1 then 0 else 2) else tileE₁ d p

/-- Definitional expansion of `tileO₁`. -/
theorem tileO₁_def (d : ℕ) : tileO₁ d = fun p ↦ if 2 ^ d - 2 ≤ p.1.val + p.2.val then 0
    else if (p.1.val + p.2.val) % 2 = 0 then (if p.1.val % 2 = 1 then 0 else 2)
    else tileE₁ d p := by rfl

/-- Pointwise expansion of `tileO₁`. -/
theorem tileO₁_apply (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    tileO₁ d p = if 2 ^ d - 2 ≤ p.1.val + p.2.val then 0
      else if (p.1.val + p.2.val) % 2 = 0 then (if p.1.val % 2 = 1 then 0 else 2)
      else tileE₁ d p := by rfl

/-- Universal dyadic tile `O₂[d] : Fin (2 ^ d) × Fin (2 ^ d) → Fin 3`. -/
def tileO₂ (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : Fin 3 :=
  if (p.1.val + p.2.val) % 2 = 0 then (if p.1.val % 2 = 1 then 0 else 2) else 1

/-- Definitional expansion of `tileO₂`. -/
theorem tileO₂_def (d : ℕ) : tileO₂ d = fun p ↦
    if (p.1.val + p.2.val) % 2 = 0 then (if p.1.val % 2 = 1 then 0 else 2) else 1 := by rfl

/-- Pointwise evaluation of `tileO₂`. -/
@[simp] theorem tileO₂_apply (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : tileO₂ d p =
    if (p.1.val + p.2.val) % 2 = 0 then (if p.1.val % 2 = 1 then 0 else 2) else 1 := by rfl

/-- When `2 ^ d - 1 ≤ p.1.val + p.2.val`, `tileE₁ d p = 0`. -/
@[simp] theorem tileE₁_eq_zero_of_le {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (h : 2 ^ d - 1 ≤ p.1.val + p.2.val) : tileE₁ d p = 0 := by
  rw [tileE₁_apply, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- Characterization of `tileE₁ d p = 0`. -/
theorem tileE₁_eq_zero_iff {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)} :
    tileE₁ d p = 0 ↔ 2 ^ d - 1 ≤ p.1.val + p.2.val := by
  rw [tileE₁_apply]; dsimp only; split_ifs with h1 <;>
    first | exact iff_of_true rfl h1 | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

/-- Below `2 ^ d - 1`, `tileE₁ d p ≠ 0`. -/
theorem tileE₁_ne_zero_of_add_lt {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (h : p.1.val + p.2.val < 2 ^ d - 1) : tileE₁ d p ≠ 0 := by
  rw [ne_eq, tileE₁_eq_zero_iff]; omega

/-- Characterization of `tileE₁ d p = 2`. -/
theorem tileE₁_eq_two_iff {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)} :
    tileE₁ d p = 2 ↔ p.1.val + p.2.val < 2 ^ d - 1 ∧
      p.1.val % 2 ^ maxZeroPairBit d p.1.val p.2.val +
        p.2.val % 2 ^ maxZeroPairBit d p.1.val p.2.val <
        2 ^ maxZeroPairBit d p.1.val p.2.val - 1 := by
  rw [tileE₁_apply]; dsimp only; split_ifs with h1 h2 <;>
    first | exact iff_of_true rfl ⟨by omega, h2⟩ |
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩

/-- Characterization of `tileE₁ d p = 1`. -/
theorem tileE₁_eq_one_iff {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)} :
    tileE₁ d p = 1 ↔ p.1.val + p.2.val < 2 ^ d - 1 ∧
      2 ^ maxZeroPairBit d p.1.val p.2.val - 1 ≤
        p.1.val % 2 ^ maxZeroPairBit d p.1.val p.2.val +
          p.2.val % 2 ^ maxZeroPairBit d p.1.val p.2.val := by
  rw [tileE₁_apply]; dsimp only; split_ifs with h1 h2 <;>
    first | exact iff_of_true rfl ⟨by omega, by omega⟩ |
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩

/-- Symmetry of `tileE₁` under swapping coordinates. -/
theorem tileE₁_swap (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    tileE₁ d (p.2, p.1) = tileE₁ d p := by simp only [tileE₁_apply, maxZeroPairBit_comm, add_comm]

/-- When `2 ^ d - 2 ≤ p.1.val + p.2.val`, `tileO₁ d p = 0`. -/
@[simp] theorem tileO₁_eq_zero_of_le {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (h : 2 ^ d - 2 ≤ p.1.val + p.2.val) : tileO₁ d p = 0 := by
  rw [tileO₁_apply, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- For `0 < d` and odd `p.1.val + p.2.val`, `tileO₁ d p = tileE₁ d p`. -/
@[simp] theorem tileO₁_eq_tileE₁_of_odd {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (hd : 0 < d) (hodd : Odd (p.1.val + p.2.val)) : tileO₁ d p = tileE₁ d p := by
  have := two_pow_eq_two_mul hd; have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  by_cases hle : 2 ^ d - 2 ≤ p.1.val + p.2.val
  · have := Nat.odd_iff.mp hodd; rw [tileO₁_eq_zero_of_le hle, tileE₁_eq_zero_of_le (by omega)]
  · simp [tileO₁_apply, hle, Nat.odd_iff.mp hodd]

/-- When `p.1.val + p.2.val < 2 ^ d - 2` and sum is even, `tileO₁ d p = tileO₂ d p`. -/
theorem tileO₁_eq_tileO₂_of_lt_even {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (hlt : p.1.val + p.2.val < 2 ^ d - 2) (hev : (p.1.val + p.2.val) % 2 = 0) :
    tileO₁ d p = tileO₂ d p := by
  rw [tileO₁_apply, tileO₂_apply]; simp [show ¬ 2 ^ d - 2 ≤ p.1.val + p.2.val by omega, hev]

/-- When `p.1.val + p.2.val` is even and `p.1.val` is odd, `tileO₁ d p = 0`. -/
theorem tileO₁_eq_zero_of_even_odd {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (hev : (p.1.val + p.2.val) % 2 = 0) (hx : p.1.val % 2 = 1) : tileO₁ d p = 0 := by
  rw [tileO₁_apply]; by_cases hle : 2 ^ d - 2 ≤ p.1.val + p.2.val <;> simp [hle, hev, hx]

/-- When `p.1.val + p.2.val < 2 ^ d - 2` and both coordinates are even, `tileO₁ d p = 2`. -/
theorem tileO₁_eq_two_of_lt_even {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (hlt : p.1.val + p.2.val < 2 ^ d - 2) (hev : (p.1.val + p.2.val) % 2 = 0)
    (hx : p.1.val % 2 = 0) : tileO₁ d p = 2 := by
  rw [tileO₁_apply]; simp [show ¬ 2 ^ d - 2 ≤ p.1.val + p.2.val by omega, hev, hx]

/-- Symmetry of `tileO₁` under swapping coordinates. -/
theorem tileO₁_swap (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    tileO₁ d (p.2, p.1) = tileO₁ d p := by
  simp only [tileO₁_apply, add_comm p.2.val p.1.val, tileE₁_swap]
  split_ifs <;> first | rfl | omega

/-- When `p.1.val + p.2.val` is odd, `tileO₂ d p = 1`. -/
theorem tileO₂_eq_one_of_odd {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (hodd : Odd (p.1.val + p.2.val)) : tileO₂ d p = 1 := by
  rw [tileO₂_apply]; simp [Nat.odd_iff.mp hodd]

/-- `tileO₂ d (x, z)` agrees with `culam 1 x.val z.val`. -/
theorem tileO₂_eq_culam_one (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    tileO₂ d p = culam 1 p.1.val p.2.val := by
  rw [tileO₂_apply, culam_one_eq_if]; split_ifs <;> first | rfl | omega

/-- Symmetry of `tileO₂` under swapping coordinates. -/
theorem tileO₂_swap (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    tileO₂ d (p.2, p.1) = tileO₂ d p := by
  rw [tileO₂_eq_culam_one, tileO₂_eq_culam_one, culam_comm]

/-! ### Bitwise decomposition helpers and `tileE₁` on `x + z = 2 ^ d - 2` -/

private theorem land_two_mul_eq_zero_iff (x a : ℕ) : x &&& (2 * a) = 0 ↔ (x / 2) &&& a = 0 := by
  rw [show 2 * a = Nat.bit false a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]; simp
private theorem two_mul_land_eq_zero_iff (a z : ℕ) : (2 * a) &&& z = 0 ↔ a &&& (z / 2) = 0 := by
  rw [Nat.land_comm, land_two_mul_eq_zero_iff, Nat.land_comm]
private theorem land_two_mul_add_one_eq_zero_iff (x a : ℕ) :
    x &&& (2 * a + 1) = 0 ↔ x % 2 = 0 ∧ (x / 2) &&& a = 0 := by
  rw [show 2 * a + 1 = Nat.bit true a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]
  rw [Nat.bit_eq_zero_iff, Bool.and_true, Nat.mod_two_of_bodd]; cases x.bodd <;> simp
private theorem two_mul_add_one_land_eq_zero_iff (a z : ℕ) :
    (2 * a + 1) &&& z = 0 ↔ z % 2 = 0 ∧ a &&& (z / 2) = 0 := by
  rw [Nat.land_comm, land_two_mul_add_one_eq_zero_iff, Nat.land_comm]
private theorem land_add_one_of_even {a z : ℕ} (ha : a % 2 = 0) (hz : z % 2 = 0) :
    (a + 1) &&& z = 0 ↔ a &&& z = 0 := by
  rw [show a + 1 = 2 * (a / 2) + 1 by omega, two_mul_add_one_land_eq_zero_iff,
    show a = 2 * (a / 2) by omega, two_mul_land_eq_zero_iff]; simp [hz]
private theorem land_two_pow_mul_two_mul_add_one_eq_zero_iff (x e u : ℕ) :
    x &&& (2 ^ e * (2 * u + 1)) = 0 ↔ x % 2 ^ (e + 1) < 2 ^ e ∧ (x / 2 ^ (e + 1)) &&& u = 0 := by
  have hpow : ∀ e x u, x &&& (2 ^ e * u) = 0 ↔ (x / 2 ^ e) &&& u = 0 := fun e ↦ by
    induction e with | zero => simp | succ e ih =>
    intro x u; rw [pow_succ', mul_assoc, land_two_mul_eq_zero_iff, ih, Nat.div_div_eq_div_mul,
      ← pow_succ']
  rw [hpow, land_two_mul_add_one_eq_zero_iff, Nat.div_div_eq_div_mul, ← pow_succ,
    mod_pow_succ_lt_iff_testBit_eq_false, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ e) with h | h <;> simp [h]
private theorem div_pow_succ_lt {d e x : ℕ} (he : e < d) (hx : x < 2 ^ d) :
    x / 2 ^ (e + 1) < 2 ^ (d - e - 1) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (e + 1)), mul_comm, ← pow_add,
    show e + 1 + (d - e - 1) = d by omega]; exact hx
private theorem land_sub_self_two_pow_sub_one {m v : ℕ} (hv : v < 2 ^ m) :
    (2 ^ m - 1 - v) &&& v = 0 := by
  have hc : (2 ^ m - 1 - v + v).popcount = (2 ^ m - 1 - v).popcount + v.popcount := by
    rw [show 2 ^ m - 1 - v + v = 2 ^ m - 1 by omega, Nat.popcount_two_pow_sub_one]
    exact (Nat.popcount_two_pow_sub_one_sub hv).symm
  exact Nat.popcount_add_eq_iff_land_eq_zero.mp hc
private theorem two_pow_mul_sub_one {d e : ℕ} (he : e < d) :
    2 ^ (e + 1) * (2 ^ (d - e - 1) - 1) = 2 ^ d - 2 ^ (e + 1) := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add, show e + 1 + (d - e - 1) = d by omega]
private theorem land_eq_zero_of_mem_splits_sub_one {m u v a : ℕ}
    (hu : u < 2 ^ m) (ha : a ∈ oneOneSplits u (2 ^ m - 1) v) : u &&& v = 0 := by
  obtain ⟨ha_le, hua, hva⟩ := mem_oneOneSplits_iff.mp ha
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.eq_iff_testBit_eq]; intro i; rw [Nat.testBit_land, Nat.zero_testBit]
  by_cases him : i < m
  · have hb : ((2 ^ m - 1 - a) ||| a).testBit i = true := by
      rw [← Nat.add_eq_lor_iff.mpr (land_sub_self_two_pow_sub_one (by omega)),
        show 2 ^ m - 1 - a + a = 2 ^ m - 1 by omega, Nat.testBit_two_pow_sub_one]; simp [him]
    have h1 := congrArg (·.testBit i) hua; have h2 := congrArg (·.testBit i) hva
    simp only [Nat.testBit_lor, Nat.testBit_land, Nat.zero_testBit, Bool.or_eq_true,
      Bool.and_eq_false_iff] at hb h1 h2; rcases hb with hb1 | ha1 <;> simp_all
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide)
      (by omega)))]; simp
private theorem add_le_two_pow_sub_two_of_zeroPair_land_zero {d e x z : ℕ} (he : e < d)
    (hx : x < 2 ^ d) (hz : z < 2 ^ d) (hxe : x % 2 ^ (e + 1) < 2 ^ e)
    (hze : z % 2 ^ (e + 1) < 2 ^ e)
    (hland : (x / 2 ^ (e + 1)) &&& (z / 2 ^ (e + 1)) = 0) : x + z ≤ 2 ^ d - 2 := by
  have hmul : 2 ^ (e + 1) * (x / 2 ^ (e + 1) + z / 2 ^ (e + 1)) ≤ 2 ^ d - 2 ^ (e + 1) := by
    rw [← two_pow_mul_sub_one he]; apply Nat.mul_le_mul_left; rw [Nat.add_eq_lor_iff.mpr hland]
    have := Nat.or_lt_two_pow (div_pow_succ_lt he hx) (div_pow_succ_lt he hz); omega
  have := Nat.div_add_mod x (2 ^ (e + 1)); have := Nat.div_add_mod z (2 ^ (e + 1))
  have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have : 2 ^ (e + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  have : 2 ^ (e + 1) = 2 * 2 ^ e := pow_succ' 2 e; rw [Nat.mul_add] at hmul; omega
private theorem oneOneSplits_two_pow_sub_one_eq_singleton {m u v : ℕ}
    (hu : u < 2 ^ m) (hv : v < 2 ^ m) (hsum : u + v = 2 ^ m - 1) :
    oneOneSplits u (2 ^ m - 1) v = {v} := by
  have huv : u &&& v = 0 := by
    rw [← show 2 ^ m - 1 - v = u by omega]; exact land_sub_self_two_pow_sub_one hv
  ext a; simp only [mem_oneOneSplits_iff, Finset.mem_singleton]; constructor
  · rintro ⟨_, hua, hva⟩
    have := Nat.one_le_two_pow (n := m)
    have h1 := Nat.or_lt_two_pow hu (by omega : a < 2 ^ m)
    have h2 := Nat.or_lt_two_pow (by omega : 2 ^ m - 1 - a < 2 ^ m) hv
    rw [← Nat.add_eq_lor_iff.mpr hua] at h1; rw [← Nat.add_eq_lor_iff.mpr hva] at h2; omega
  · rintro rfl; exact ⟨by omega, huv, land_sub_self_two_pow_sub_one hv⟩
private theorem add_div_two_pow_maxZeroPairBit {d x z : ℕ}
    (hx : x < 2 ^ d) (hz : z < 2 ^ d) (hsum : x + z < 2 ^ d - 1) :
    let e := maxZeroPairBit d x z
    x / 2 ^ (e + 1) < 2 ^ (d - e - 1) ∧ z / 2 ^ (e + 1) < 2 ^ (d - e - 1) ∧
      x / 2 ^ (e + 1) + z / 2 ^ (e + 1) = 2 ^ (d - e - 1) - 1 ∧
      (x / 2 ^ (e + 1)) &&& (z / 2 ^ (e + 1)) = 0 := by
  obtain ⟨he, _, _, hmax⟩ := maxZeroPairBit_of_add_lt hsum; set e := maxZeroPairBit d x z
  have hx'' := div_pow_succ_lt he hx; have hz'' := div_pow_succ_lt he hz
  have hle := two_pow_sub_one_le_add_of_forall_testBit (m := d - e - 1)
    (u := x / 2 ^ (e + 1)) (v := z / 2 ^ (e + 1)) fun j hj ↦ by
      have hnf := hmax (e + 1 + j) (by omega) (by omega)
      simp only [mod_pow_succ_lt_iff_testBit_eq_false] at hnf
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show j + (e + 1) = e + 1 + j by omega]
      cases h : x.testBit (e + 1 + j) <;> simp_all
  have hlt : x / 2 ^ (e + 1) + z / 2 ^ (e + 1) < 2 ^ (d - e - 1) := by
    by_contra hge
    have hm := Nat.mul_le_mul_left (2 ^ (e + 1)) (not_lt.mp hge)
    have hp : 2 ^ (e + 1) * 2 ^ (d - e - 1) = 2 ^ d := by
      rw [← pow_add, show e + 1 + (d - e - 1) = d by omega]
    have := Nat.mul_div_le x (2 ^ (e + 1)); have := Nat.mul_div_le z (2 ^ (e + 1))
    rw [hp, Nat.mul_add] at hm; omega
  exact ⟨hx'', hz'', by omega, by
    rw [← show 2 ^ (d - e - 1) - 1 - z / 2 ^ (e + 1) = x / 2 ^ (e + 1) by omega]
    exact land_sub_self_two_pow_sub_one hz''⟩

/-- On the subdiagonal `p.1.val + p.2.val = 2 ^ d - 2` (`0 < d`), `tileE₁ d p = 1`. -/
theorem tileE₁_eq_one_of_add_eq_two_pow_sub_two {d : ℕ} {p : Fin (2 ^ d) × Fin (2 ^ d)}
    (hd : 0 < d) (hsum : p.1.val + p.2.val = 2 ^ d - 2) : tileE₁ d p = 1 := by
  have : 2 ≤ 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
  have hlt : p.1.val + p.2.val < 2 ^ d - 1 := by omega
  rw [tileE₁_eq_one_iff]; refine ⟨hlt, ?_⟩
  obtain ⟨he, hxe, hze, _⟩ := maxZeroPairBit_of_add_lt hlt
  obtain ⟨_, _, hdiv_sum, _⟩ := add_div_two_pow_maxZeroPairBit p.1.isLt p.2.isLt hlt
  set e := maxZeroPairBit d p.1.val p.2.val
  have hmod : ∀ u, u % 2 ^ (e + 1) < 2 ^ e → u % 2 ^ (e + 1) = u % 2 ^ e := fun u hu ↦ by
    rw [← Nat.mod_eq_of_lt hu, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ e))]
  have := hmod _ hxe; have := hmod _ hze
  have hmul := congrArg (2 ^ (e + 1) * ·) hdiv_sum
  rw [two_pow_mul_sub_one he, Nat.mul_add] at hmul
  have := Nat.div_add_mod p.1.val (2 ^ (e + 1)); have := Nat.div_add_mod p.2.val (2 ^ (e + 1))
  have : 2 ^ (e + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  have : 2 ^ (e + 1) = 2 * 2 ^ e := pow_succ' 2 e; omega

/-! ### Modified `culam` at `2 ^ d` and `2 ^ d + 1` -/

/-- Modified `c-Ulam` at `2 ^ d` on `Fin (2 ^ d) × Fin (2 ^ d)`: counts `0 < a < 2 ^ d` splits. -/
def culamModPowTwo (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : Fin 3 :=
  ⟨min ((oneOneSplits p.1.val (2 ^ d) p.2.val).filter fun a ↦ 0 < a ∧ a < 2 ^ d).card 2, by omega⟩

/-- Definitional expansion of `culamModPowTwo`. -/
theorem culamModPowTwo_def (d : ℕ) : culamModPowTwo d = fun p ↦ ⟨min ((oneOneSplits p.1.val
    (2 ^ d) p.2.val).filter fun a ↦ 0 < a ∧ a < 2 ^ d).card 2, by omega⟩ := by rfl

/-- Pointwise expansion of `culamModPowTwo`. -/
theorem culamModPowTwo_apply (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : culamModPowTwo d p =
    ⟨min ((oneOneSplits p.1.val (2 ^ d) p.2.val).filter fun a ↦ 0 < a ∧ a < 2 ^ d).card 2,
      by omega⟩ := by rfl

/-- Underlying `ℕ` value of `culamModPowTwo d p`. -/
@[simp] theorem culamModPowTwo_val (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    (culamModPowTwo d p).val = min ((oneOneSplits p.1.val (2 ^ d) p.2.val).filter
      fun a ↦ 0 < a ∧ a < 2 ^ d).card 2 := by rfl

/-- Modified `c-Ulam` at `2 ^ d + 1` on `Fin (2 ^ d) × Fin (2 ^ d)` (`1 < a < 2 ^ d` splits). -/
def culamModPowTwoSucc (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) : Fin 3 :=
  ⟨min ((oneOneSplits p.1.val (2 ^ d + 1) p.2.val).filter fun a ↦ 1 < a ∧ a < 2 ^ d).card 2,
    by omega⟩

/-- Definitional expansion of `culamModPowTwoSucc`. -/
theorem culamModPowTwoSucc_def (d : ℕ) : culamModPowTwoSucc d = fun p ↦ ⟨min ((oneOneSplits
    p.1.val (2 ^ d + 1) p.2.val).filter fun a ↦ 1 < a ∧ a < 2 ^ d).card 2, by omega⟩ := by rfl

/-- Pointwise expansion of `culamModPowTwoSucc`. -/
theorem culamModPowTwoSucc_apply (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    culamModPowTwoSucc d p = ⟨min ((oneOneSplits p.1.val (2 ^ d + 1) p.2.val).filter
      fun a ↦ 1 < a ∧ a < 2 ^ d).card 2, by omega⟩ := by rfl

/-- Underlying `ℕ` value of `culamModPowTwoSucc d p`. -/
@[simp] theorem culamModPowTwoSucc_val (d : ℕ) (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    (culamModPowTwoSucc d p).val = min ((oneOneSplits p.1.val (2 ^ d + 1) p.2.val).filter
      fun a ↦ 1 < a ∧ a < 2 ^ d).card 2 := by rfl

private theorem exists_two_pow_mul_odd_of_lt : ∀ {d a : ℕ}, 0 < a → a < 2 ^ d →
    ∃ e a'', e < d ∧ a'' < 2 ^ (d - e - 1) ∧ a = 2 ^ e * (2 * a'' + 1)
  | 0, _, ha0, had => by simp at had; omega
  | d + 1, a, _, had => by
    rw [pow_succ'] at had
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
    · obtain ⟨e', a'', he', ha'', heq⟩ := exists_two_pow_mul_odd_of_lt (d := d) (by omega)
        (by omega : a / 2 < 2 ^ d)
      exact ⟨e' + 1, a'', by omega, by simpa using ha'',
        by rw [pow_succ', mul_assoc, ← heq]; omega⟩
    · exact ⟨0, a / 2, Nat.succ_pos d, by simpa using (by omega : a / 2 < 2 ^ d),
        by rw [pow_zero, one_mul]; omega⟩
private theorem two_pow_mul_odd_inj {e₁ a₁ e₂ a₂ : ℕ}
    (h : 2 ^ e₁ * (2 * a₁ + 1) = 2 ^ e₂ * (2 * a₂ + 1)) : e₁ = e₂ ∧ a₁ = a₂ := by
  wlog hle : e₁ ≤ e₂ generalizing e₁ a₁ e₂ a₂
  · have h' := this h.symm (by omega); exact ⟨h'.1.symm, h'.2.symm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [pow_add, mul_assoc] at h
  have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e₁) h
  rcases k with _ | k
  · simp at hc; exact ⟨rfl, by omega⟩
  · rw [pow_succ', mul_assoc] at hc; have := congrArg (· % 2) hc; omega
private theorem two_pow_mul_odd_mem_splits_iff {d x z e a'' : ℕ}
    (he : e < d) (ha'' : a'' < 2 ^ (d - e - 1)) :
    2 ^ e * (2 * a'' + 1) ∈ (oneOneSplits x (2 ^ d) z).filter (fun a ↦ 0 < a ∧ a < 2 ^ d) ↔
      x % 2 ^ (e + 1) < 2 ^ e ∧ z % 2 ^ (e + 1) < 2 ^ e ∧
        a'' ∈ oneOneSplits (x / 2 ^ (e + 1)) (2 ^ (d - e - 1) - 1) (z / 2 ^ (e + 1)) := by
  have hm : 2 ^ e * (2 * 2 ^ (d - e - 1)) = 2 ^ d := by
    rw [← pow_succ', ← pow_add, show e + (d - e - 1 + 1) = d by omega]
  have ha_lt : 2 ^ e * (2 * a'' + 1) < 2 ^ d := by
    rw [← hm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos e)
  have ha_pos : 0 < 2 ^ e * (2 * a'' + 1) := Nat.mul_pos (Nat.two_pow_pos e) (Nat.succ_pos _)
  have hsub : 2 ^ d - 2 ^ e * (2 * a'' + 1) = 2 ^ e * (2 * (2 ^ (d - e - 1) - 1 - a'') + 1) := by
    have : 1 ≤ 2 ^ (d - e - 1) := Nat.one_le_two_pow; rw [← hm, ← Nat.mul_sub]; congr 1; omega
  rw [Finset.mem_filter, mem_oneOneSplits_iff, mem_oneOneSplits_iff, hsub,
    land_two_pow_mul_two_mul_add_one_eq_zero_iff, Nat.land_comm _ z,
    land_two_pow_mul_two_mul_add_one_eq_zero_iff, Nat.land_comm (z / 2 ^ (e + 1))]
  simp only [ha_pos, ha_lt, ha_lt.le, and_self, and_true,
    show a'' ≤ 2 ^ (d - e - 1) - 1 by omega, true_and]
  tauto
private theorem witness_mem_interior_pow_two {d e x z : ℕ} (he : e < d) (hz : z < 2 ^ d)
    (hxe : x % 2 ^ (e + 1) < 2 ^ e) (hze : z % 2 ^ (e + 1) < 2 ^ e)
    (hland : (x / 2 ^ (e + 1)) &&& (z / 2 ^ (e + 1)) = 0) : 2 ^ e * (2 * (z / 2 ^ (e + 1)) + 1) ∈
      (oneOneSplits x (2 ^ d) z).filter (fun a ↦ 0 < a ∧ a < 2 ^ d) := by
  have hz'' := div_pow_succ_lt he hz; rw [two_pow_mul_odd_mem_splits_iff he hz'']
  exact ⟨hxe, hze, mem_oneOneSplits_iff.mpr ⟨by omega, hland, land_sub_self_two_pow_sub_one hz''⟩⟩
private theorem filter_interior_pow_two_eq_empty_of_le {d x z : ℕ}
    (hx : x < 2 ^ d) (hz : z < 2 ^ d) (hsum : 2 ^ d - 1 ≤ x + z) :
    (oneOneSplits x (2 ^ d) z).filter (fun a ↦ 0 < a ∧ a < 2 ^ d) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; have ha' := Finset.mem_filter.mp ha
  obtain ⟨e, a'', he, ha'', rfl⟩ := exists_two_pow_mul_odd_of_lt ha'.2.1 ha'.2.2
  rw [two_pow_mul_odd_mem_splits_iff he ha''] at ha; obtain ⟨hxe, hze, hmem⟩ := ha
  have := add_le_two_pow_sub_two_of_zeroPair_land_zero he hx hz hxe hze
    (land_eq_zero_of_mem_splits_sub_one (div_pow_succ_lt he hx) hmem); omega
private theorem land_mod_div_eq_zero {e f x z : ℕ}
    (h : (x / 2 ^ (f + 1)) &&& (z / 2 ^ (f + 1)) = 0) :
    ((x % 2 ^ e) / 2 ^ (f + 1)) &&& ((z % 2 ^ e) / 2 ^ (f + 1)) = 0 := by
  rw [Nat.eq_iff_testBit_eq]; intro j; have hb := congrArg (·.testBit j) h
  simp only [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow] at hb ⊢
  by_cases hj : j + (f + 1) < e <;> simp [hj, hb]
private theorem land_div_patch_eq_zero {e f x z : ℕ} (hxe : x % 2 ^ (e + 1) < 2 ^ e)
    (hlo : ((x % 2 ^ e) / 2 ^ (f + 1)) &&& ((z % 2 ^ e) / 2 ^ (f + 1)) = 0)
    (hhi : (x / 2 ^ (e + 1)) &&& (z / 2 ^ (e + 1)) = 0) :
    (x / 2 ^ (f + 1)) &&& (z / 2 ^ (f + 1)) = 0 := by
  rw [Nat.eq_iff_testBit_eq]; intro j
  simp only [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_div_two_pow]
  by_cases hj : j + (f + 1) < e
  · simpa [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, hj] using congrArg (·.testBit j) hlo
  · rcases eq_or_lt_of_le (by omega : e ≤ j + (f + 1)) with heq | hgt
    · rw [← heq, (mod_pow_succ_lt_iff_testBit_eq_false x e).mp hxe, Bool.false_and]
    · simpa [Nat.testBit_div_two_pow, show j + (f + 1) - (e + 1) + (e + 1) = j + (f + 1) by omega]
        using congrArg (·.testBit (j + (f + 1) - (e + 1))) hhi

/-- Part 1 of `\label{culam-power-of-two}`: for `0 < d`, `culamModPowTwo d = tileE₁ d`. -/
theorem culamModPowTwo_eq_tileE₁ {d : ℕ} (_hd : 0 < d) : culamModPowTwo d = tileE₁ d := by
  funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  rw [culamModPowTwo_apply, tileE₁_apply]; dsimp only; set e := maxZeroPairBit d x z
  apply Fin.ext; dsimp only
  by_cases hge : 2 ^ d - 1 ≤ x + z <;> simp only [hge, ↓reduceIte]
  · rw [filter_interior_pow_two_eq_empty_of_le hx hz hge]; simp
  · have hlt : x + z < 2 ^ d - 1 := by omega
    obtain ⟨he, hxe, hze, hmax⟩ := maxZeroPairBit_of_add_lt hlt
    obtain ⟨hx'', hz'', hdiv_sum, hland_e⟩ := add_div_two_pow_maxZeroPairBit hx hz hlt
    have hmem_e := witness_mem_interior_pow_two he hz hxe hze hland_e
    by_cases hlt_e : x % 2 ^ e + z % 2 ^ e < 2 ^ e - 1 <;> simp only [hlt_e, ↓reduceIte]
    · obtain ⟨hf, _, _, _⟩ := maxZeroPairBit_of_add_lt hlt_e
      obtain ⟨_, _, _, hland_f⟩ := add_div_two_pow_maxZeroPairBit
        (Nat.mod_lt x (Nat.two_pow_pos e)) (Nat.mod_lt z (Nat.two_pow_pos e)) hlt_e
      set f := maxZeroPairBit e (x % 2 ^ e) (z % 2 ^ e)
      have hpow_f : 2 ^ (f + 1) ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
      have hmem_f := witness_mem_interior_pow_two (by omega : f < d) hz
        (by rwa [← Nat.mod_mod_of_dvd x hpow_f]) (by rwa [← Nat.mod_mod_of_dvd z hpow_f])
        (land_div_patch_eq_zero hxe hland_f hland_e)
      have hcard := Finset.one_lt_card.mpr ⟨_, hmem_f, _, hmem_e,
        fun h ↦ by have := (two_pow_mul_odd_inj h).1; omega⟩
      simp [Nat.min_eq_right (Nat.succ_le_of_lt hcard)]
    · have hS_eq : ((oneOneSplits x (2 ^ d) z).filter fun a ↦ 0 < a ∧ a < 2 ^ d) =
          {2 ^ e * (2 * (z / 2 ^ (e + 1)) + 1)} := by
        ext a; rw [Finset.mem_singleton]; refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ hmem_e⟩
        obtain ⟨f, a'', hf, ha'', rfl⟩ := exists_two_pow_mul_odd_of_lt
          (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
        rw [two_pow_mul_odd_mem_splits_iff hf ha''] at ha; obtain ⟨hxf, hzf, ha''_mem⟩ := ha
        have hland_f := land_eq_zero_of_mem_splits_sub_one (div_pow_succ_lt hf hx) ha''_mem
        have hfe : f = e := le_antisymm (by by_contra; exact hmax f (by omega) hf ⟨hxf, hzf⟩)
          (by by_contra; have hp : 2 ^ (f + 1) ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
              have := add_le_two_pow_sub_two_of_zeroPair_land_zero (by omega)
                (Nat.mod_lt x (Nat.two_pow_pos e)) (Nat.mod_lt z (Nat.two_pow_pos e))
                (by rwa [Nat.mod_mod_of_dvd x hp]) (by rwa [Nat.mod_mod_of_dvd z hp])
                (land_mod_div_eq_zero hland_f)
              have : 2 ≤ 2 ^ e := Nat.one_lt_pow (by omega) (by decide); omega)
        subst hfe; rw [oneOneSplits_two_pow_sub_one_eq_singleton hx'' hz'' hdiv_sum,
          Finset.mem_singleton] at ha''_mem; rw [ha''_mem]
      simp [hS_eq]

private theorem land_two_pow_of_lt {d u : ℕ} (hu : u < 2 ^ d) : u &&& 2 ^ d = 0 := by
  rw [Nat.eq_iff_testBit_eq]; intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hid : d = i <;> [(subst hid; simp [Nat.testBit_eq_false_of_lt hu]); simp [hid]]
private theorem two_pow_add_one_land_eq_zero_iff {d u : ℕ} (hd : 0 < d) (hu : u < 2 ^ d) :
    (2 ^ d + 1) &&& u = 0 ↔ u % 2 = 0 := by
  have := two_pow_eq_two_mul hd
  rw [show 2 ^ d + 1 = 2 * 2 ^ (d - 1) + 1 by omega, two_mul_add_one_land_eq_zero_iff,
    Nat.land_comm _ (u / 2), land_two_pow_of_lt (by omega : u / 2 < 2 ^ (d - 1))]; simp
private theorem card_oneOneSplits_pow_two_eq_interior_add_two {d x z : ℕ}
    (hd : 0 < d) (hx : x < 2 ^ d) (hz : z < 2 ^ d) : (oneOneSplits x (2 ^ d) z).card =
      ((oneOneSplits x (2 ^ d) z).filter fun a ↦ 0 < a ∧ a < 2 ^ d).card + 2 := by
  have : 2 ≤ 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
  rw [← Finset.card_filter_add_card_filter_not (s := oneOneSplits x (2 ^ d) z)
    (fun a ↦ 0 < a ∧ a < 2 ^ d)]; congr 1
  have hbd : ((oneOneSplits x (2 ^ d) z).filter fun a ↦ ¬ (0 < a ∧ a < 2 ^ d)) = {0, 2 ^ d} := by
    ext a; simp only [Finset.mem_filter, mem_oneOneSplits_iff, Finset.mem_insert,
      Finset.mem_singleton]
    have h0z : 2 ^ d &&& z = 0 := by rw [Nat.land_comm]; exact land_two_pow_of_lt hz
    exact ⟨fun ⟨_, _⟩ ↦ by omega, fun h ↦ by
      rcases h with rfl | rfl <;> simp [land_two_pow_of_lt hx, h0z, (by omega : 0 < 2 ^ d)]⟩
  rw [hbd, Finset.card_pair (by omega)]
private theorem card_oneOneSplits_pow_two_succ_eq_interior_add_two {d x z : ℕ}
    (hd : 0 < d) (hx : x < 2 ^ d) (hz : z < 2 ^ d) (hodd : Odd (x + z)) :
    (oneOneSplits x (2 ^ d + 1) z).card =
      ((oneOneSplits x (2 ^ d + 1) z).filter fun a ↦ 1 < a ∧ a < 2 ^ d).card + 2 := by
  have hpow2 : 2 ≤ 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
  rw [← Finset.card_filter_add_card_filter_not (s := oneOneSplits x (2 ^ d + 1) z)
    (fun a ↦ 1 < a ∧ a < 2 ^ d)]; congr 1
  have hz_mod : z % 2 = 0 ↔ x % 2 ≠ 0 := by rw [Nat.odd_iff] at hodd; omega
  have h0 : 0 ∈ oneOneSplits x (2 ^ d + 1) z ↔ z % 2 = 0 := by
    simp [mem_oneOneSplits_iff, two_pow_add_one_land_eq_zero_iff hd hz]
  have h1 : 1 ∈ oneOneSplits x (2 ^ d + 1) z ↔ x % 2 = 0 := by
    simp [mem_oneOneSplits_iff, Nat.land_comm _ z, land_two_pow_of_lt hz, Nat.and_one_is_mod]
  have hd0 : 2 ^ d ∈ oneOneSplits x (2 ^ d + 1) z ↔ z % 2 = 0 := by
    simp [mem_oneOneSplits_iff, land_two_pow_of_lt hx, Nat.land_comm 1 z, Nat.and_one_is_mod]
  have hd1 : 2 ^ d + 1 ∈ oneOneSplits x (2 ^ d + 1) z ↔ x % 2 = 0 := by
    simp [mem_oneOneSplits_iff, Nat.land_comm x, two_pow_add_one_land_eq_zero_iff hd hx]
  have hsub : ((oneOneSplits x (2 ^ d + 1) z).filter fun a ↦ ¬ (1 < a ∧ a < 2 ^ d)) =
      if x % 2 = 0 then {1, 2 ^ d + 1} else {0, 2 ^ d} := by
    ext a; simp only [Finset.mem_filter]; split_ifs with hx2 <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;>
      exact ⟨fun ⟨ha, _⟩ ↦ by
        have := (mem_oneOneSplits_iff.mp ha).1
        rcases show a = 0 ∨ a = 1 ∨ a = 2 ^ d ∨ a = 2 ^ d + 1 by omega with
          rfl | rfl | rfl | rfl <;> simp_all,
        fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by simp_all, by omega⟩⟩
  rw [hsub]; split_ifs <;> exact Finset.card_pair (by omega)
private theorem card_filter_interior_pow_two_succ_of_even {d x z : ℕ}
    (hd : 0 < d) (hx2 : x % 2 = 0) (hz2 : z % 2 = 0) :
    ((oneOneSplits x (2 ^ d + 1) z).filter fun a ↦ 1 < a ∧ a < 2 ^ d).card =
      2 * ((oneOneSplits (x / 2) (2 ^ (d - 1)) (z / 2)).filter
        fun a' ↦ 0 < a' ∧ a' < 2 ^ (d - 1)).card := by
  have hpow := two_pow_eq_two_mul hd
  let T := (oneOneSplits x (2 ^ d + 1) z).filter fun a ↦ 1 < a ∧ a < 2 ^ d
  let S' := (oneOneSplits (x / 2) (2 ^ (d - 1)) (z / 2)).filter
    fun a' ↦ 0 < a' ∧ a' < 2 ^ (d - 1)
  have h_iff : ∀ a, a ∈ T ↔ a / 2 ∈ S' := fun a ↦ by
    simp only [T, S', Finset.mem_filter, mem_oneOneSplits_iff]
    by_cases ha_lt : a < 2 ^ d
    · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
      · conv_lhs => rw [show a = 2 * (a / 2) by omega]
        rw [land_two_mul_eq_zero_iff, show 2 ^ d + 1 - 2 * (a / 2) =
            (2 ^ d - 2 * (a / 2)) + 1 by omega, land_add_one_of_even (by omega) hz2,
          show 2 ^ d - 2 * (a / 2) = 2 * (2 ^ (d - 1) - a / 2) by omega,
          two_mul_land_eq_zero_iff]; omega
      · conv_lhs => rw [show a = 2 * (a / 2) + 1 by omega]
        rw [land_two_mul_add_one_eq_zero_iff, show 2 ^ d + 1 - (2 * (a / 2) + 1) =
            2 * (2 ^ (d - 1) - a / 2) by omega, two_mul_land_eq_zero_iff, hx2]; omega
    · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hT : T = S'.biUnion fun a' ↦ {2 * a', 2 * a' + 1} := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, h_iff]
    exact ⟨fun h ↦ ⟨a / 2, h, by omega⟩, fun ⟨a', ha', ha⟩ ↦ by
      rcases ha with rfl | rfl <;> simpa [show (2 * a' + 1) / 2 = a' by omega] using ha'⟩
  change T.card = 2 * S'.card
  rw [hT, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_iff_ne.mpr fun u hu v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv; omega,
    Finset.sum_congr rfl fun a' _ ↦ Finset.card_pair (by omega : 2 * a' ≠ 2 * a' + 1),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Part 2 of `\label{culam-power-of-two}`: for `0 < d`, `culamModPowTwoSucc d = tileO₁ d`. -/
theorem culamModPowTwoSucc_eq_tileO₁ {d : ℕ} (hd : 0 < d) :
    culamModPowTwoSucc d = tileO₁ d := by
  funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  rcases Nat.even_or_odd (x + z) with hev | hodd
  · rw [culamModPowTwoSucc_apply, tileO₁_apply]; dsimp only
    have hpow := two_pow_eq_two_mul hd; have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    have hev2 : (x + z) % 2 = 0 := Nat.even_iff.mp hev
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2
    · have hx_sub : x / 2 < 2 ^ (d - 1) := by omega
      have hz_sub : z / 2 < 2 ^ (d - 1) := by omega
      apply Fin.ext; dsimp only
      rw [card_filter_interior_pow_two_succ_of_even hd hx2 (by omega : z % 2 = 0)]
      by_cases hge : 2 ^ d - 2 ≤ x + z
      · rw [filter_interior_pow_two_eq_empty_of_le hx_sub hz_sub (by omega)]; simp [hge]
      · have hd1 : 0 < d - 1 := by
          by_contra; have : d = 1 := (by omega); subst this; simp at hge
        have hne0 := tileE₁_ne_zero_of_add_lt (d := d - 1)
          (p := (⟨x / 2, hx_sub⟩, ⟨z / 2, hz_sub⟩)) (by dsimp; omega)
        rw [← congrFun (culamModPowTwo_eq_tileE₁ hd1) _, ne_eq, Fin.ext_iff,
          culamModPowTwo_val] at hne0; dsimp only at hne0
        simp [hge, hev2, hx2, Nat.min_eq_right (by omega : 2 ≤ 2 * ((oneOneSplits (x / 2)
          (2 ^ (d - 1)) (z / 2)).filter fun a' ↦ 0 < a' ∧ a' < 2 ^ (d - 1)).card)]
    · have hempty : ((oneOneSplits x (2 ^ d + 1) z).filter fun a ↦ 1 < a ∧ a < 2 ^ d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
        obtain ⟨_, hxa, hza⟩ := mem_oneOneSplits_iff.mp (Finset.mem_filter.mp ha).1
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · rw [show 2 ^ d + 1 - a = 2 * ((2 ^ d + 1 - a) / 2) + 1 by omega,
            two_mul_add_one_land_eq_zero_iff] at hza; omega
        · rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxa; omega
      apply Fin.ext; dsimp only; rw [hempty, Finset.card_empty]
      by_cases hge : 2 ^ d - 2 ≤ x + z <;> simp [hge, hev2, hx2]
  · rw [tileO₁_eq_tileE₁_of_odd hd hodd, ← congrFun (culamModPowTwo_eq_tileE₁ hd)
      (⟨x, hx⟩, ⟨z, hz⟩), culamModPowTwoSucc_apply, culamModPowTwo_apply]
    have hcc := culamCount_eq_sub_one_of_odd (y := 2 ^ d + 1)
      ⟨2 ^ (d - 1), by have := two_pow_eq_two_mul hd; omega⟩ hodd
    rw [Nat.add_one_sub_one, culamCount_def, culamCount_def,
      card_oneOneSplits_pow_two_eq_interior_add_two hd hx hz,
      card_oneOneSplits_pow_two_succ_eq_interior_add_two hd hx hz hodd] at hcc
    apply Fin.ext; dsimp only; congr 1; omega

/-! ### Non-vacuity and concrete witnesses -/

/-- Non-vacuity witness at `d = 2`: `tileE₁ 2` attains all three values `0, 1, 2`. -/
theorem tileE₁_two_witnesses :
    tileE₁ 2 (0, 0) = 2 ∧ culamModPowTwo 2 (0, 0) = 2 ∧ tileE₁ 2 (0, 2) = 1 ∧
      culamModPowTwo 2 (0, 2) = 1 ∧ tileE₁ 2 (2, 1) = 0 ∧ culamModPowTwo 2 (2, 1) = 0 := by
  rw [← culamModPowTwo_eq_tileE₁ (d := 2) (by decide)]
  simp only [culamModPowTwo_apply, and_self]; decide

/-- Non-vacuity witness at `d = 2, 3`: `tileO₁` attains `0, 1, 2` (including `2 ^ 2 + 1 = 5`). -/
theorem tileO₁_two_and_three_witnesses :
    tileO₁ 2 (0, 0) = 2 ∧ culamModPowTwoSucc 2 (0, 0) = 2 ∧
      tileO₁ 2 (0, 1) = 1 ∧ culamModPowTwoSucc 2 (0, 1) = 1 ∧
      tileO₁ 2 (1, 1) = 0 ∧ culamModPowTwoSucc 3 (1, 1) = 0 ∧ tileO₁ 3 (1, 1) = 0 := by
  rw [← culamModPowTwoSucc_eq_tileO₁ (d := 2) (by decide),
    ← culamModPowTwoSucc_eq_tileO₁ (d := 3) (by decide)]
  simp only [culamModPowTwoSucc_apply, and_self]; decide

end Papers.arxiv_2211_14229
