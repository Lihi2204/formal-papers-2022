module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.FibonacciPerms

/-!
# Structural Characterization of `Av(A₁)` and `Av(A₂)` (`arXiv:2203.11416`)

Complete direct-sum decompositions of permutations avoiding `A₁ = {231, 312, 4321, 21543}` and
`A₂ = {231, 321, 4123, 21534}` in terms of increasing prefixes, length-`3` blocks `321` or
`312`, and Fibonacci suffixes in `Av(231, 312, 321)`, proved under standard Lean axioms.

## Main declarations

- **Monotone permutations and length-`3` blocks**: `strictMono_perm_iff_eq_one`, `perm321Block`,
  `perm312Block`, `perm321Block_def`, `perm312Block_def`, `perm321Block_eq_revPerm`,
  `val_perm321Block`, `val_perm312Block`, `invCount_perm321Block`, `invCount_perm312Block`.
- **Glued block constructors**: `glueA1Block`, `glueA2Block`, `glueA1Block_def`,
  `glueA2Block_def`, entry-value formulas (`val_glueA1Block_*`, `val_glueA2Block_*`),
  `invCount_glueA1Block`, `invCount_glueA2Block`, `glueA1Block_not_mem_avFib`,
  `glueA2Block_not_mem_avFib`, `glueA1Block_mem_avA1_iff`, `glueA2Block_mem_avA2_iff`,
  `glueA1Block_inj`, `glueA2Block_inj`.
- **Structural characterizations and equivalences**: `mem_avA1_iff_avFib_or_glue`,
  `mem_avA1_iff_structure`, `avA1DecompEquiv`, `avA1DecompEquiv_symm_inl`,
  `avA1DecompEquiv_symm_inr`, `mem_avA2_iff_avFib_or_glue`, `mem_avA2_iff_structure`,
  `avA2DecompEquiv`, `avA2DecompEquiv_symm_inl`, `avA2DecompEquiv_symm_inr`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Theorem 2.2 (unlabeled theorem on `Av(A₁)`): `mem_avA1_iff_structure`,
  `mem_avA1_iff_avFib_or_glue`, and `avA1DecompEquiv`.
- Theorem 2.3 (`\label{A2Structure}` on `Av(A₂)`): `mem_avA2_iff_structure`,
  `mem_avA2_iff_avFib_or_glue`, and `avA2DecompEquiv`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm

/-! ### 1. Monotone permutations and length-`3` blocks -/

section MonotoneAndBlocks

private lemma id_le_of_strictMono_perm {m : ℕ} {π : Perm (Fin m)} (hπ : StrictMono π)
    (i : Fin m) : i ≤ π i := by
  obtain ⟨k, hk⟩ := i; induction k with
  | zero => exact Fin.le_def.mpr (Nat.zero_le _)
  | succ r ih =>
    have hr := Nat.lt_of_succ_lt hk
    exact Fin.le_def.mpr <| Nat.succ_le_of_lt <| lt_of_le_of_lt (Fin.le_def.mp (ih hr))
      (hπ (Fin.lt_def.mpr (Nat.lt_succ_self r) : (⟨r, hr⟩ : Fin m) < ⟨r + 1, hk⟩))

/-- A permutation of `Fin m` is strictly monotone if and only if it is the identity `1`. -/
theorem strictMono_perm_iff_eq_one {m : ℕ} (π : Perm (Fin m)) : StrictMono π ↔ π = 1 := by
  refine ⟨fun hπ ↦ Equiv.ext fun i ↦ ?_, fun h ↦ h ▸ strictMono_id⟩
  have hsymm : StrictMono π.symm := fun a b hab ↦ lt_of_not_ge fun hge ↦
    not_le_of_gt hab <| by simpa only [Equiv.apply_symm_apply] using hπ.monotone hge
  exact le_antisymm (by simpa using hπ.monotone (id_le_of_strictMono_perm hsymm i))
    (id_le_of_strictMono_perm hπ i)

/-- The permutation `321` realized as an element of `Perm (Fin 3)`. -/
def perm321Block : Perm (Fin 3) := castPerm PatternPerm.size_perm321 PatternPerm.perm321.perm
/-- The permutation `312` realized as an element of `Perm (Fin 3)`. -/
def perm312Block : Perm (Fin 3) := castPerm PatternPerm.size_perm312 PatternPerm.perm312.perm
/-- Definitional unfolding of `perm321Block`. -/
theorem perm321Block_def :
    perm321Block = castPerm PatternPerm.size_perm321 PatternPerm.perm321.perm := by rfl
/-- Definitional unfolding of `perm312Block`. -/
theorem perm312Block_def :
    perm312Block = castPerm PatternPerm.size_perm312 PatternPerm.perm312.perm := by rfl
/-- `perm321Block` coincides with the reversal permutation `Fin.revPerm` on `Fin 3`. -/
theorem perm321Block_eq_revPerm : perm321Block = (Fin.revPerm : Perm (Fin 3)) := by
  ext i; rw [perm321Block_def, val_castPerm]; fin_cases i <;> decide
/-- Entry values of `perm321Block`. -/
@[simp] theorem val_perm321Block (i : Fin 3) : (perm321Block i).val = 2 - i.val := by
  rw [perm321Block_eq_revPerm]; fin_cases i <;> rfl
/-- Entry values of `perm312Block` at `0, 1, 2`. -/
theorem val_perm312Block :
    (perm312Block 0).val = 2 ∧ (perm312Block 1).val = 0 ∧ (perm312Block 2).val = 1 := by
  rw [perm312Block_def, val_castPerm, val_castPerm, val_castPerm]; decide
/-- `perm321Block` has `3` inversions. -/
@[simp] theorem invCount_perm321Block : invCount perm321Block = 3 := by
  rw [perm321Block_eq_revPerm, invCount_revPerm]; decide
/-- `perm312Block` has `2` inversions. -/
@[simp] theorem invCount_perm312Block : invCount perm312Block = 2 := by
  rw [perm312Block_def, invCount_castPerm, invCount_def]; decide

end MonotoneAndBlocks

/-! ### 2. Glued block constructors for `Av(A₁)` and `Av(A₂)` -/

section GluedConstructors

/-- Glued permutation `1_m ⊕ 321 ⊕ τ` in `Perm (Fin n)` along `h : m + 3 + t = n`. -/
def glueA1Block {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) : Perm (Fin n) :=
  castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) perm321Block) τ)
/-- Glued permutation `1_m ⊕ 312 ⊕ τ` in `Perm (Fin n)` along `h : m + 3 + t = n`. -/
def glueA2Block {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) : Perm (Fin n) :=
  castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) perm312Block) τ)
/-- Definitional unfolding of `glueA1Block`. -/
theorem glueA1Block_def {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) : glueA1Block h τ =
    castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) perm321Block) τ) := by rfl
/-- Definitional unfolding of `glueA2Block`. -/
theorem glueA2Block_def {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) : glueA2Block h τ =
    castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) perm312Block) τ) := by rfl

private lemma val_glueThree_mid {n m t : ℕ} (h : m + 3 + t = n) (β : Perm (Fin 3))
    (τ : Perm (Fin t)) {x : Fin n} (r : Fin 3) (hx : x.val = m + r.val) :
    (castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ) x).val = m + (β r).val := by
  rw [val_castPerm, val_permDirectSum_lt _ _ (by simp; omega),
    val_permDirectSum_ge _ _ (by simp; omega)]
  exact congrArg (m + ·) (congrArg Fin.val (congrArg β (Fin.ext (by simp [hx]))))

private lemma val_glueThree_lt {n m t : ℕ} (h : m + 3 + t = n) (β : Perm (Fin 3))
    (τ : Perm (Fin t)) {x : Fin n} (hx : x.val < m) :
    (castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ) x).val = x.val := by
  rw [val_castPerm, val_permDirectSum_lt _ _ (by simp; omega), val_permDirectSum_lt _ _ hx]; rfl

private lemma val_glueThree_ge {n m t : ℕ} (h : m + 3 + t = n) (β : Perm (Fin 3))
    (τ : Perm (Fin t)) {x : Fin n} (hx : m + 3 ≤ x.val) :
    (castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ) x).val =
      m + 3 + (τ ⟨x.val - (m + 3), by have := x.isLt; omega⟩).val := by
  rw [val_castPerm, val_permDirectSum_ge _ _ hx]; rfl

/-- Value of `glueA1Block h τ x` on the increasing prefix `x.val < m`. -/
theorem val_glueA1Block_lt {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) {x : Fin n}
    (hx : x.val < m) : (glueA1Block h τ x).val = x.val := val_glueThree_lt h _ τ hx
/-- Value of `glueA1Block h τ x` at `x.val = m`. -/
theorem val_glueA1Block_eq_m {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) {x : Fin n}
    (hx : x.val = m) : (glueA1Block h τ x).val = m + 2 := by
  rw [glueA1Block_def, val_glueThree_mid h perm321Block τ 0 hx, val_perm321Block]; rfl
/-- Value of `glueA1Block h τ x` at `x.val = m + 1`. -/
theorem val_glueA1Block_eq_m_add_one {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t))
    {x : Fin n} (hx : x.val = m + 1) : (glueA1Block h τ x).val = m + 1 := by
  rw [glueA1Block_def, val_glueThree_mid h perm321Block τ 1 hx, val_perm321Block]; rfl
/-- Value of `glueA1Block h τ x` at `x.val = m + 2`. -/
theorem val_glueA1Block_eq_m_add_two {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t))
    {x : Fin n} (hx : x.val = m + 2) : (glueA1Block h τ x).val = m := by
  rw [glueA1Block_def, val_glueThree_mid h perm321Block τ 2 hx, val_perm321Block]; rfl
/-- Value of `glueA1Block h τ x` on the Fibonacci suffix `m + 3 ≤ x.val`. -/
theorem val_glueA1Block_ge {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) {x : Fin n}
    (hx : m + 3 ≤ x.val) :
    (glueA1Block h τ x).val = m + 3 + (τ ⟨x.val - (m + 3), by have := x.isLt; omega⟩).val :=
  val_glueThree_ge h _ τ hx
/-- Value of `glueA2Block h τ x` on the increasing prefix `x.val < m`. -/
theorem val_glueA2Block_lt {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) {x : Fin n}
    (hx : x.val < m) : (glueA2Block h τ x).val = x.val := val_glueThree_lt h _ τ hx
/-- Value of `glueA2Block h τ x` at `x.val = m`. -/
theorem val_glueA2Block_eq_m {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) {x : Fin n}
    (hx : x.val = m) : (glueA2Block h τ x).val = m + 2 := by
  rw [glueA2Block_def, val_glueThree_mid h perm312Block τ 0 hx, val_perm312Block.1]
/-- Value of `glueA2Block h τ x` at `x.val = m + 1`. -/
theorem val_glueA2Block_eq_m_add_one {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t))
    {x : Fin n} (hx : x.val = m + 1) : (glueA2Block h τ x).val = m := by
  rw [glueA2Block_def, val_glueThree_mid h perm312Block τ 1 hx, val_perm312Block.2.1]; rfl
/-- Value of `glueA2Block h τ x` at `x.val = m + 2`. -/
theorem val_glueA2Block_eq_m_add_two {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t))
    {x : Fin n} (hx : x.val = m + 2) : (glueA2Block h τ x).val = m + 1 := by
  rw [glueA2Block_def, val_glueThree_mid h perm312Block τ 2 hx, val_perm312Block.2.2]
/-- Value of `glueA2Block h τ x` on the Fibonacci suffix `m + 3 ≤ x.val`. -/
theorem val_glueA2Block_ge {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) {x : Fin n}
    (hx : m + 3 ≤ x.val) :
    (glueA2Block h τ x).val = m + 3 + (τ ⟨x.val - (m + 3), by have := x.isLt; omega⟩).val :=
  val_glueThree_ge h _ τ hx
/-- Inversion count of `glueA1Block h τ`. -/
@[simp] theorem invCount_glueA1Block {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) :
    invCount (glueA1Block h τ) = 3 + invCount τ := by simp [glueA1Block_def, invCount_permDirectSum]
/-- Inversion count of `glueA2Block h τ`. -/
@[simp] theorem invCount_glueA2Block {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) :
    invCount (glueA2Block h τ) = 2 + invCount τ := by simp [glueA2Block_def, invCount_permDirectSum]

/-- `glueA1Block h τ` is never a Fibonacci permutation. -/
theorem glueA1Block_not_mem_avFib {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) :
    glueA1Block h τ ∉ avFib n := by
  rw [glueA1Block_def, castPerm_mem_avFib_iff, permDirectSum_mem_avFib_iff,
    permDirectSum_mem_avFib_iff]; rintro ⟨⟨_, h321⟩, _⟩
  exact (avoidsPattern_perm321_iff perm321Block).mp (mem_avFib_iff.mp h321).2.2 0 1 2
    (by decide) (by decide) (by simp [Fin.lt_def])
/-- `glueA2Block h τ` is never a Fibonacci permutation. -/
theorem glueA2Block_not_mem_avFib {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) :
    glueA2Block h τ ∉ avFib n := by
  rw [glueA2Block_def, castPerm_mem_avFib_iff, permDirectSum_mem_avFib_iff,
    permDirectSum_mem_avFib_iff]; rintro ⟨⟨_, h312⟩, _⟩; rcases val_perm312Block with ⟨h0, h1, h2⟩
  exact (avoidsPattern_perm312_iff perm312Block).mp (mem_avFib_iff.mp h312).2.1 0 1 2
    (by decide) (by decide) (by simp [Fin.lt_def, h0, h1, h2])

private lemma glueThree_mem_av_iff {m t : ℕ} (β : Perm (Fin 3)) (τ : Perm (Fin t))
    {R : ℕ → ℕ → ℕ → Prop} (h0 : (β 0).val = 2) (h1 : (β 1).val < 2)
    (hshift : ∀ a b c : ℕ, R (m + 3 + a) (m + 3 + b) (m + 3 + c) ↔ R a b c) {Pτ P4 P5 : Prop}
    (hPτ : Pτ ↔ ∀ a b c : Fin t, a < b → b < c → ¬ R (τ a).val (τ b).val (τ c).val)
    (h4_imp : (∀ i j k l : Fin (m + 3 + t), i < j → j < k → k < l →
      let ω := permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ
      ω l < ω i → ¬ R (ω i).val (ω j).val (ω k).val) → P4)
    (h5_of : P5 → ∀ i j k l r : Fin (m + 3 + t), i < j → j < k → k < l → l < r →
      let ω := permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ
      ω j < ω i → ω i < ω l → ω i < ω r → ¬ R (ω k).val (ω l).val (ω r).val)
    (h5_imp : (∀ i j k l r : Fin (m + 3 + t), i < j → j < k → k < l → l < r →
      let ω := permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ
      ω j < ω i → ω r < ω k → ¬ R (ω k).val (ω l).val (ω r).val) → P5) : (P4 ∧ P5) ↔ Pτ := by
  let L := permDirectSum (1 : Perm (Fin m)) β
  have hinv {u v : Fin (m + 3 + t)} (huv : u < v)
      (hi : permDirectSum L τ v < permDirectSum L τ u) :
      (m ≤ u.val ∧ v.val < m + 3) ∨ m + 3 ≤ u.val := by
    by_cases hu3 : m + 3 ≤ u.val; · exact Or.inr hu3
    have hv3 : v.val < m + 3 := by
      by_contra hge; have hi_v := Fin.lt_def.mp hi
      rw [val_permDirectSum_ge L τ (by omega), val_permDirectSum_lt L τ (by omega)] at hi_v
      have := (L ⟨u.val, by omega⟩).isLt; omega
    refine Or.inl ⟨?_, hv3⟩; by_contra hum; have := Fin.lt_def.mp huv; have hi_v := Fin.lt_def.mp hi
    rw [val_permDirectSum_lt L τ (by omega : u.val < m + 3), val_permDirectSum_lt L τ hv3,
      val_permDirectSum_lt (1 : Perm (Fin m)) β (x := ⟨u.val, by omega⟩) (by simp; omega)]
      at hi_v
    by_cases hvm : v.val < m
    · rw [val_permDirectSum_lt (1 : Perm (Fin m)) β (x := ⟨v.val, hv3⟩) hvm] at hi_v
      simp at hi_v; omega
    · rw [val_permDirectSum_ge (1 : Perm (Fin m)) β (x := ⟨v.val, hv3⟩) (by simp; omega)] at hi_v
      dsimp at hi_v; omega
  have hsuff {i j k : Fin (m + 3 + t)} (hij : i < j) (hjk : j < k) (hi : m + 3 ≤ i.val)
      (hτ : Pτ) (hR : R (permDirectSum L τ i).val (permDirectSum L τ j).val
        (permDirectSum L τ k).val) : False := by
    have hj := le_trans hi (le_of_lt hij); have hk := le_trans hj (le_of_lt hjk)
    rw [val_permDirectSum_ge L τ hi, val_permDirectSum_ge L τ hj,
      val_permDirectSum_ge L τ hk, hshift] at hR
    exact hPτ.mp hτ ⟨i.val - (m + 3), by have := i.isLt; omega⟩
      ⟨j.val - (m + 3), by have := j.isLt; omega⟩ ⟨k.val - (m + 3), by have := k.isLt; omega⟩
      (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega))
      (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hjk; omega)) hR
  refine ⟨fun ⟨_, h5⟩ ↦ hPτ.mpr fun a b c hab hbc hRabc ↦ ?_, fun hτ ↦ ⟨?_, ?_⟩⟩
  · have hi0 : (permDirectSum L τ ⟨m, by omega⟩).val = m + 2 := by
      simpa [L, castPerm_rfl, h0] using val_glueThree_mid rfl β τ (x := ⟨m, by omega⟩) 0 rfl
    have hj0 : (permDirectSum L τ ⟨m + 1, by omega⟩).val = m + (β 1).val := by
      simpa [L, castPerm_rfl] using val_glueThree_mid rfl β τ (x := ⟨m + 1, by omega⟩) 1 rfl
    have hlt (u : Fin t) : permDirectSum L τ ⟨m, by omega⟩ <
        permDirectSum L τ (Fin.natAdd (m + 3) u) := Fin.lt_def.mpr <| by
      change (permDirectSum L τ ⟨m, by omega⟩).val <
        (permDirectSum L τ (Fin.natAdd (m + 3) u)).val
      rw [hi0, permDirectSum_natAdd, Fin.val_natAdd]; omega
    exact h5_of h5 ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.natAdd (m + 3) a)
      (Fin.natAdd (m + 3) b) (Fin.natAdd (m + 3) c) (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by simp; omega)) ((Fin.natAdd_lt_natAdd_iff (m + 3)).mpr hab)
      ((Fin.natAdd_lt_natAdd_iff (m + 3)).mpr hbc) (Fin.lt_def.mpr <| by
        change (permDirectSum L τ ⟨m + 1, by omega⟩).val < _; rw [hi0, hj0]; omega)
      (hlt b) (hlt c) (by simpa [permDirectSum_natAdd] using (hshift _ _ _).mpr hRabc)
  · exact h4_imp fun i j k l hij hjk hkl hli hR ↦ hsuff hij hjk
      ((hinv (hij.trans (hjk.trans hkl)) hli).resolve_left fun ⟨_, _⟩ ↦ by
        have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjk
        have := Fin.lt_def.mp hkl; omega) hτ hR
  · exact h5_imp fun i j k l r hij hjk hkl hlr hji hrk hR ↦ hsuff hkl hlr
      ((hinv (hkl.trans hlr) hrk).resolve_left fun ⟨_, _⟩ ↦ by
        have := (hinv hij hji).elim And.left (by omega)
        have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjk
        have := Fin.lt_def.mp hkl; have := Fin.lt_def.mp hlr; omega) hτ hR

private lemma avoids_directSum_prefix_iff {m t : ℕ} {β : Perm (Fin 3)} {τ : Perm (Fin t)}
    {p : PatternPerm} (hp : p = perm231 ∨ p = perm312 ∨ p = perm321) (hβ : β.AvoidsPattern p) :
    (permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ).AvoidsPattern p ↔
      τ.AvoidsPattern p := by
  have h1 : (1 : Perm (Fin m)).AvoidsPattern p := by
    rcases mem_avFib_iff.mp (one_mem_avFib m) with ⟨a, b, c⟩
    rcases hp with rfl | rfl | rfl <;> assumption
  rcases hp with rfl | rfl | rfl <;> simp only [avoidsPattern_perm231_permDirectSum_iff,
    avoidsPattern_perm312_permDirectSum_iff, avoidsPattern_perm321_permDirectSum_iff] <;>
    exact ⟨And.right, fun h ↦ ⟨⟨h1, hβ⟩, h⟩⟩

/-- `glueA1Block h τ` belongs to `avA1 n` if and only if `τ ∈ avFib t`. -/
theorem glueA1Block_mem_avA1_iff {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) :
    glueA1Block h τ ∈ avA1 n ↔ τ ∈ avFib t := by
  have hav : perm321Block.AvoidsPattern perm231 ∧ perm321Block.AvoidsPattern perm312 := by
    rw [perm321Block_eq_revPerm]; decide
  let ω := permDirectSum (permDirectSum (1 : Perm (Fin m)) perm321Block) τ
  have h1 := avoids_directSum_prefix_iff (m := m) (τ := τ) (Or.inl rfl) hav.1
  have h2 := avoids_directSum_prefix_iff (m := m) (τ := τ) (Or.inr (Or.inl rfl)) hav.2
  have h45 : (ω.AvoidsPattern perm4321 ∧ ω.AvoidsPattern perm21543) ↔ τ.AvoidsPattern perm321 :=
    glueThree_mem_av_iff perm321Block τ (by simp) (by simp) (R := fun a b c ↦ c < b ∧ b < a)
      (fun _ _ _ ↦ by omega) (avoidsPattern_perm321_iff τ)
      (fun h4 ↦ (avoidsPattern_perm4321_iff _).mpr fun i j k l hij hjk hkl ⟨hlk, hkj, hji⟩ ↦
        h4 i j k l hij hjk hkl (hlk.trans (hkj.trans hji)) ⟨hkj, hji⟩)
      (fun h5 i j k l r hij hjk hkl hlr hji _ hir hrc ↦ (avoidsPattern_perm21543_iff _).mp h5
        i j k l r hij hjk hkl hlr ⟨hji, hir, Fin.lt_def.mpr hrc.1, Fin.lt_def.mpr hrc.2⟩)
      (fun h5 ↦ (avoidsPattern_perm21543_iff _).mpr
        fun i j k l r hij hjk hkl hlr ⟨hji, _, hrl, hlk⟩ ↦
          h5 i j k l r hij hjk hkl hlr hji (hrl.trans hlk) ⟨hrl, hlk⟩)
  rw [glueA1Block_def, castPerm_mem_avA1_iff, mem_avA1_iff, mem_avFib_iff]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h1.mp a, h2.mp b, h45.mp ⟨c, d⟩⟩,
    fun ⟨a, b, c⟩ ↦ ⟨h1.mpr a, h2.mpr b, (h45.mpr c).1, (h45.mpr c).2⟩⟩

/-- `glueA2Block h τ` belongs to `avA2 n` if and only if `τ ∈ avFib t`. -/
theorem glueA2Block_mem_avA2_iff {n m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)) :
    glueA2Block h τ ∈ avA2 n ↔ τ ∈ avFib t := by
  have hav : perm312Block.AvoidsPattern perm231 ∧ perm312Block.AvoidsPattern perm321 := by
    rw [perm312Block_def, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]; decide
  let ω := permDirectSum (permDirectSum (1 : Perm (Fin m)) perm312Block) τ
  have h1 := avoids_directSum_prefix_iff (m := m) (τ := τ) (Or.inl rfl) hav.1
  have h2 := avoids_directSum_prefix_iff (m := m) (τ := τ) (Or.inr (Or.inr rfl)) hav.2
  have h45 : (ω.AvoidsPattern perm4123 ∧ ω.AvoidsPattern perm21534) ↔ τ.AvoidsPattern perm312 :=
    glueThree_mem_av_iff perm312Block τ val_perm312Block.1
      (by have := val_perm312Block.2.1; omega) (R := fun a b c ↦ b < c ∧ c < a)
      (fun _ _ _ ↦ by omega) (avoidsPattern_perm312_iff τ)
      (fun h4 ↦ (avoidsPattern_perm4123_iff _).mpr fun i j k l hij hjk hkl ⟨hjk_v, hkl_v, hli_v⟩ ↦
        h4 i j k l hij hjk hkl hli_v ⟨hjk_v, hkl_v.trans hli_v⟩)
      (fun h5 i j k l r hij hjk hkl hlr hji hil _ hrc ↦ (avoidsPattern_perm21534_iff _).mp h5
        i j k l r hij hjk hkl hlr ⟨hji, hil, Fin.lt_def.mpr hrc.1, Fin.lt_def.mpr hrc.2⟩)
      (fun h5 ↦ (avoidsPattern_perm21534_iff _).mpr
        fun i j k l r hij hjk hkl hlr ⟨hji, _, hlr_v, hrk⟩ ↦
          h5 i j k l r hij hjk hkl hlr hji hrk ⟨hlr_v, hrk⟩)
  rw [glueA2Block_def, castPerm_mem_avA2_iff, mem_avA2_iff, mem_avFib_iff]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h1.mp a, h45.mp ⟨c, d⟩, h2.mp b⟩,
    fun ⟨a, b, c⟩ ↦ ⟨h1.mpr a, h2.mpr c, (h45.mpr b).1, (h45.mpr b).2⟩⟩

private lemma glueThree_inj {n m₁ t₁ m₂ t₂ : ℕ} {h₁ : m₁ + 3 + t₁ = n}
    {h₂ : m₂ + 3 + t₂ = n} {β : Perm (Fin 3)} (hβ0 : (β 0).val = 2)
    {τ₁ : Perm (Fin t₁)} {τ₂ : Perm (Fin t₂)}
    (heq : castPerm h₁ (permDirectSum (permDirectSum (1 : Perm (Fin m₁)) β) τ₁) =
      castPerm h₂ (permDirectSum (permDirectSum (1 : Perm (Fin m₂)) β) τ₂)) :
    m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht τ₁ = τ₂ := by
  have hneq {a b ta tb : ℕ} (ha : a + 3 + ta = n) (hb : b + 3 + tb = n)
      (σa : Perm (Fin ta)) (σb : Perm (Fin tb)) (hlt : a < b) :
      castPerm ha (permDirectSum (permDirectSum (1 : Perm (Fin a)) β) σa) ≠
        castPerm hb (permDirectSum (permDirectSum (1 : Perm (Fin b)) β) σb) := fun e ↦ by
    have hv1 := val_glueThree_mid ha β σa (x := (⟨a, by omega⟩ : Fin n)) 0 rfl
    rw [e, val_castPerm, val_permDirectSum_lt _ _ (by simp; omega),
      val_permDirectSum_lt _ _ (by simp [hlt]), hβ0] at hv1; dsimp at hv1; omega
  have hm : m₁ = m₂ := lt_trichotomy m₁ m₂ |>.elim (fun hlt ↦ absurd heq (hneq h₁ h₂ τ₁ τ₂ hlt))
    (fun h ↦ h.elim id fun hgt ↦ absurd heq.symm (hneq h₂ h₁ τ₂ τ₁ hgt))
  subst hm; have ht : t₁ = t₂ := by omega
  subst ht; have hh : h₁ = h₂ := Subsingleton.elim _ _; subst hh
  exact ⟨rfl, rfl, by rw [castPerm_rfl, (permDirectSum_injective (castPerm_injective h₁ heq)).2]⟩

/-- Global injectivity of `glueA1Block` in the parameters `(m, t, τ)`. -/
theorem glueA1Block_inj {n m₁ t₁ m₂ t₂ : ℕ} {h₁ : m₁ + 3 + t₁ = n} {h₂ : m₂ + 3 + t₂ = n}
    {τ₁ : Perm (Fin t₁)} {τ₂ : Perm (Fin t₂)} (heq : glueA1Block h₁ τ₁ = glueA1Block h₂ τ₂) :
    m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht τ₁ = τ₂ := glueThree_inj (val_perm321Block 0) heq

/-- Global injectivity of `glueA2Block` in the parameters `(m, t, τ)`. -/
theorem glueA2Block_inj {n m₁ t₁ m₂ t₂ : ℕ} {h₁ : m₁ + 3 + t₁ = n} {h₂ : m₂ + 3 + t₂ = n}
    {τ₁ : Perm (Fin t₁)} {τ₂ : Perm (Fin t₂)} (heq : glueA2Block h₁ τ₁ = glueA2Block h₂ τ₂) :
    m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht τ₁ = τ₂ := glueThree_inj val_perm312Block.1 heq

end GluedConstructors

/-! ### 3. Structural characterizations and canonical equivalences -/

section StructuralTheorems

private lemma reconstruct_glueThree {n : ℕ} (ω : Perm (Fin n)) (β : Perm (Fin 3))
    (hβ0 : (β 0).val = 2) {i j k a b : Fin n} (hij : i < j) (hjk : j < k)
    (hab : ω a < ω b) (hbi : ω b < ω i) (ha_or : a = j ∨ a = k) (hb_or : b = j ∨ b = k)
    (hno : ∀ u : Fin n, ¬ (ω a < ω u ∧ ω u < ω b) ∧ ¬ (ω b < ω u ∧ ω u < ω i))
    (hpos : (∀ u : Fin n, u ≠ i → u ≠ j → u ≠ k → ω u < ω a ∨ ω i < ω u) →
      ∀ u : Fin n, i < u → u < k → u = j)
    (hleft_avoid : ∀ x : Fin n, x < i → ω i < ω x → False)
    (hright_avoid : ∀ x : Fin n, k < x → ω x < ω a → False)
    (hleft_mono_avoid : ∀ x y : Fin n, x < y → y.val < i.val → ω x < ω a → ω y < ω x → False)
    (hvals : (ω b).val = (ω a).val + 1 → (ω i).val = (ω b).val + 1 →
      (ω j).val = (ω a).val + (β 1).val ∧ (ω k).val = (ω a).val + (β 2).val) :
    ∃ (t : ℕ) (h : i.val + 3 + t = n) (τ : Perm (Fin t)),
      ω = castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin i.val)) β) τ) := by
  have hstep {p q : Fin n} (hpq : ω p < ω q) (hgap : ∀ u : Fin n, ¬ (ω p < ω u ∧ ω u < ω q)) :
      (ω q).val = (ω p).val + 1 := by
    have := Fin.lt_def.mp hpq; by_contra hne
    let u := ω.symm ⟨(ω p).val + 1, by have := (ω q).isLt; omega⟩
    have hu : (ω u).val = (ω p).val + 1 := by simp [u]
    exact hgap u ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  have h1 := hstep hab fun u ↦ (hno u).1; have h2 := hstep hbi fun u ↦ (hno u).2
  rcases hvals h1 h2 with ⟨hvj, hvk⟩; have hvi : (ω i).val = (ω a).val + 2 := by omega
  have hout : ∀ u : Fin n, u ≠ i → u ≠ j → u ≠ k → ω u < ω a ∨ ω i < ω u := fun u hi hj hk ↦ by
    have hua : u ≠ a := by rcases ha_or with rfl | rfl <;> assumption
    have hub : u ≠ b := by rcases hb_or with rfl | rfl <;> assumption
    have := Fin.val_ne_of_ne (ω.injective.ne hua); have := Fin.val_ne_of_ne (ω.injective.ne hub)
    have := Fin.val_ne_of_ne (ω.injective.ne hi)
    exact (lt_or_gt_of_ne ‹(ω u).val ≠ (ω a).val›).imp Fin.lt_def.mpr
      fun _ ↦ Fin.lt_def.mpr (by omega)
  have hleft (x : Fin n) (hxi : x < i) : ω x < ω a :=
    (hout x (ne_of_lt hxi) (ne_of_lt (hxi.trans hij))
      (ne_of_lt (hxi.trans (hij.trans hjk)))).resolve_right (hleft_avoid x hxi)
  have hright (x : Fin n) (hkx : k < x) : (ω a).val + 2 < (ω x).val := by
    have := Fin.lt_def.mp <| (hout x (ne_of_gt ((hij.trans hjk).trans hkx))
      (ne_of_gt (hjk.trans hkx)) (ne_of_gt hkx)).resolve_left (hright_avoid x hkx); omega
  have hnext {p q : Fin n} (hpq : p < q) (hgap : ∀ u : Fin n, p < u → u < q → False) :
      q.val = p.val + 1 := by
    have := Fin.lt_def.mp hpq; by_contra hne
    exact hgap ⟨p.val + 1, by have := q.isLt; omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))
  have hj_pos : j.val = i.val + 1 := hnext hij fun u h1 h2 ↦
    lt_irrefl _ (hpos hout u h1 (h2.trans hjk) ▸ h2)
  have hk_pos : k.val = i.val + 2 := by
    have := hnext hjk fun u h1 h2 ↦ lt_irrefl _ (hpos hout u (hij.trans h1) h2 ▸ h1); omega
  have hva : (ω a).val = i.val := by
    rw [← Fin.card_Iio (ω a), ← Fin.card_Iio i]
    refine Finset.card_bij (fun y _ ↦ ω.symm y) (fun y hy ↦ Finset.mem_Iio.mpr ?_)
      (fun _ _ _ _ e ↦ ω.symm.injective e)
      (fun x hx ↦ ⟨ω x, Finset.mem_Iio.mpr (hleft x (Finset.mem_Iio.mp hx)), ω.symm_apply_apply x⟩)
    by_contra hge; have hge' : i.val ≤ (ω.symm y).val := Fin.le_def.mp (not_lt.mp hge)
    have hlt := Fin.lt_def.mp (Finset.mem_Iio.mp hy); rw [← Equiv.apply_symm_apply ω y] at hlt
    by_cases hxk : (ω.symm y).val ≤ k.val
    · rcases (by omega : (ω.symm y).val = i.val ∨ (ω.symm y).val = j.val ∨
        (ω.symm y).val = k.val) with h' | h' | h' <;>
        [rw [show ω.symm y = i from Fin.ext h'] at hlt;
         rw [show ω.symm y = j from Fin.ext h'] at hlt;
         rw [show ω.symm y = k from Fin.ext h'] at hlt] <;> omega
    · have := hright (ω.symm y) (Fin.lt_def.mpr (by omega)); omega
  have hmid (r : Fin 3) : (ω ⟨i.val + r.val, by have := k.isLt; omega⟩).val = i.val + (β r).val :=
    match r with
    | ⟨0, _⟩ => by rw [show (⟨i.val + 0, _⟩ : Fin n) = i from Fin.ext (by simp), hvi, hva,
        show (⟨0, _⟩ : Fin 3) = 0 from rfl, hβ0]
    | ⟨1, _⟩ => by rw [show (⟨i.val + 1, _⟩ : Fin n) = j from Fin.ext hj_pos.symm, hvj, hva]; rfl
    | ⟨2, _⟩ => by rw [show (⟨i.val + 2, _⟩ : Fin n) = k from Fin.ext hk_pos.symm, hvk, hva]; rfl
  let t := n - (i.val + 3); have h : i.val + 3 + t = n := by have := k.isLt; omega
  let ω' : Perm (Fin (i.val + 3 + t)) := castPerm h.symm ω
  have hL1 (u : Fin (i.val + 3)) : (ω' (Fin.castAdd t u)).val < i.val + 3 := by
    rw [val_castPerm]; by_cases hum : u.val < i.val
    · rw [show (Fin.castAdd t u).cast h = ⟨u.val, by omega⟩ from Fin.ext rfl]
      have := Fin.lt_def.mp (hleft ⟨u.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))); omega
    · let r : Fin 3 := ⟨u.val - i.val, by omega⟩
      rw [show (Fin.castAdd t u).cast h = ⟨i.val + r.val, by omega⟩ from
        Fin.ext (by simp [r]; omega), hmid r]; have := (β r).isLt; omega
  have hR1 (v : Fin t) : i.val + 3 ≤ (ω' (Fin.natAdd (i.val + 3) v)).val := by
    rw [val_castPerm]
    have := hright ((Fin.natAdd (i.val + 3) v).cast h) (Fin.lt_def.mpr (by simp; omega)); omega
  let L := splitPermLeft (i.val + 3) t ω' hL1 hR1; let τ := splitPermRight (i.val + 3) t ω' hL1 hR1
  have hidx (r : Fin 3) :
      (Fin.castAdd t (Fin.natAdd i.val r)).cast h = ⟨i.val + r.val, by omega⟩ := Fin.ext (by simp)
  have hL2 (u : Fin i.val) : (L (Fin.castAdd 3 u)).val < i.val := by
    rw [val_splitPermLeft, val_castPerm, show (Fin.castAdd t (Fin.castAdd 3 u)).cast h =
      ⟨u.val, by omega⟩ from Fin.ext rfl]
    have := Fin.lt_def.mp (hleft ⟨u.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))); omega
  have hR2 (r : Fin 3) : i.val ≤ (L (Fin.natAdd i.val r)).val := by
    rw [val_splitPermLeft, val_castPerm, hidx r, hmid r]; omega
  have hπ : splitPermLeft i.val 3 L hL2 hR2 = 1 :=
    (strictMono_perm_iff_eq_one _).mp fun x y hxy ↦ by
      rw [Fin.lt_def, val_splitPermLeft, val_splitPermLeft, val_splitPermLeft, val_splitPermLeft,
        val_castPerm, val_castPerm]
      have hxy' : (⟨x.val, by omega⟩ : Fin n) < ⟨y.val, by omega⟩ :=
        Fin.lt_def.mpr (Fin.lt_def.mp hxy)
      exact Fin.lt_def.mp ((lt_or_gt_of_ne (ω.injective.ne (Fin.ne_of_lt hxy'))).resolve_right
        (hleft_mono_avoid _ _ hxy' y.isLt (hleft _ (Fin.lt_def.mpr (by dsimp; omega)))))
  have hσ : splitPermRight i.val 3 L hL2 hR2 = β := Equiv.ext fun r ↦ Fin.ext <| by
    rw [val_splitPermRight, val_splitPermLeft, val_castPerm, hidx r, hmid r]; omega
  exact ⟨t, h, τ, by
    rw [← show ω' = permDirectSum (permDirectSum (1 : Perm (Fin i.val)) β) τ by
      rw [← hπ, ← hσ, permDirectSum_splitPerm, permDirectSum_splitPerm],
      castPerm_castPerm, castPerm_rfl]⟩

private lemma exists_glueA1Block_of_contains_perm321 {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω ∈ avA1 n) (h321 : ω.ContainsPattern perm321) :
    ∃ (m t : ℕ) (h : m + 3 + t = n) (τ : Perm (Fin t)), τ ∈ avFib t ∧ ω = glueA1Block h τ := by
  rcases mem_avA1_iff.mp hω with ⟨h231, h312, h4321, h21543⟩
  rcases (containsPattern_perm321_iff ω).mp h321 with ⟨i, j, k, hij, hjk, hkj_v, hji_v⟩
  have hc (u : Fin n) (hku : ω k < ω u) (hui : ω u < ω i) (huj : u ≠ j) : False := by
    rcases lt_or_gt_of_ne (fun e ↦ (ne_of_lt hui) (congrArg ω e)) with hu_i | hi_u
    · exact (avoidsPattern_perm231_iff ω).mp h231 u i k hu_i (hij.trans hjk) ⟨hku, hui⟩
    · rcases lt_or_gt_of_ne (fun e ↦ (ne_of_gt hku) (congrArg ω e)) with hu_k | hk_u
      · rcases lt_or_gt_of_ne huj with hu_j | hj_u <;>
          rcases lt_or_gt_of_ne (ω.injective.ne huj) with hvu | huv
        · exact (avoidsPattern_perm312_iff ω).mp h312 i u j hi_u hu_j ⟨hvu, hji_v⟩
        · exact (avoidsPattern_perm4321_iff ω).mp h4321 i u j k hi_u hu_j hjk ⟨hkj_v, huv, hui⟩
        · exact (avoidsPattern_perm4321_iff ω).mp h4321 i j u k hij hj_u hu_k ⟨hku, hvu, hji_v⟩
        · exact (avoidsPattern_perm231_iff ω).mp h231 j u k hj_u hu_k ⟨hkj_v, huv⟩
      · exact (avoidsPattern_perm312_iff ω).mp h312 i k u (hij.trans hjk) hk_u ⟨hku, hui⟩
  rcases reconstruct_glueThree ω perm321Block (val_perm321Block 0) hij hjk hkj_v hji_v
    (Or.inr rfl) (Or.inl rfl)
    (fun u ↦ ⟨fun ⟨h1, h2⟩ ↦ hc u h1 (h2.trans hji_v) (fun e ↦ (ne_of_lt h2) (congrArg ω e)),
      fun ⟨h1, h2⟩ ↦ hc u (hkj_v.trans h1) h2 (fun e ↦ (ne_of_gt h1) (congrArg ω e))⟩)
    (fun hout u hiu huk ↦ by
      by_contra huj; rcases hout u (ne_of_gt hiu) huj (ne_of_lt huk) with hlt | hgt
      · exact (avoidsPattern_perm312_iff ω).mp h312 i u k hiu huk ⟨hlt, hkj_v.trans hji_v⟩
      · exact (avoidsPattern_perm231_iff ω).mp h231 i u k hiu huk ⟨hkj_v.trans hji_v, hgt⟩)
    (fun x hxi hgt ↦
      (avoidsPattern_perm4321_iff ω).mp h4321 x i j k hxi hij hjk ⟨hkj_v, hji_v, hgt⟩)
    (fun x hkx hlt ↦
      (avoidsPattern_perm4321_iff ω).mp h4321 i j k x hij hjk hkx ⟨hlt, hkj_v, hji_v⟩)
    (fun x y hxy hyi hx hgt ↦ (avoidsPattern_perm21543_iff ω).mp h21543 x y i j k hxy
      (Fin.lt_def.mpr hyi) hij hjk ⟨hgt, hx, hkj_v, hji_v⟩)
    (fun _ _ ↦ ⟨by simp; omega, by simp⟩) with ⟨t, h, τ, hω_eq⟩
  rw [← glueA1Block_def] at hω_eq
  exact ⟨i.val, t, h, τ, by rwa [hω_eq, glueA1Block_mem_avA1_iff] at hω, hω_eq⟩

private lemma exists_glueA2Block_of_contains_perm312 {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω ∈ avA2 n) (h312 : ω.ContainsPattern perm312) :
    ∃ (m t : ℕ) (h : m + 3 + t = n) (τ : Perm (Fin t)), τ ∈ avFib t ∧ ω = glueA2Block h τ := by
  rcases mem_avA2_iff.mp hω with ⟨h231, h321, h4123, h21534⟩
  rcases (containsPattern_perm312_iff ω).mp h312 with ⟨i, j, k, hij, hjk, hjk_v, hki_v⟩
  have hc (u : Fin n) (hju : ω j < ω u) (hui : ω u < ω i) (huk : u ≠ k) : False := by
    rcases lt_or_gt_of_ne (fun e ↦ (ne_of_lt hui) (congrArg ω e)) with hu_i | hi_u
    · exact (avoidsPattern_perm231_iff ω).mp h231 u i j hu_i hij ⟨hju, hui⟩
    · rcases lt_or_gt_of_ne (fun e ↦ (ne_of_gt hju) (congrArg ω e)) with hu_j | hj_u
      · exact (avoidsPattern_perm321_iff ω).mp h321 i u j hi_u hu_j ⟨hju, hui⟩
      · rcases lt_or_gt_of_ne huk with hu_k | hk_u <;>
          rcases lt_or_gt_of_ne (ω.injective.ne huk) with hvu | huv
        · exact (avoidsPattern_perm4123_iff ω).mp h4123 i j u k hij hj_u hu_k ⟨hju, hvu, hki_v⟩
        · exact (avoidsPattern_perm321_iff ω).mp h321 i u k hi_u hu_k ⟨huv, hui⟩
        · exact (avoidsPattern_perm321_iff ω).mp h321 i k u (hij.trans hjk) hk_u ⟨hvu, hki_v⟩
        · exact (avoidsPattern_perm4123_iff ω).mp h4123 i j k u hij hjk hk_u ⟨hjk_v, huv, hui⟩
  rcases val_perm312Block with ⟨hb0, hb1, hb2⟩
  rcases reconstruct_glueThree ω perm312Block hb0 hij hjk hjk_v hki_v (Or.inl rfl) (Or.inr rfl)
    (fun u ↦ ⟨fun ⟨h1, h2⟩ ↦ hc u h1 (h2.trans hki_v) (fun e ↦ (ne_of_lt h2) (congrArg ω e)),
      fun ⟨h1, h2⟩ ↦ hc u (hjk_v.trans h1) h2 (fun e ↦ (ne_of_gt h1) (congrArg ω e))⟩)
    (fun hout u hiu huk ↦ by
      by_contra huj; rcases hout u (ne_of_gt hiu) huj (ne_of_lt huk) with hlt | hgt
      · rcases lt_or_gt_of_ne huj with hu_j | hj_u
        · exact (avoidsPattern_perm4123_iff ω).mp h4123 i u j k hiu hu_j hjk ⟨hlt, hjk_v, hki_v⟩
        · exact (avoidsPattern_perm321_iff ω).mp h321 i j u hij hj_u ⟨hlt, hjk_v.trans hki_v⟩
      · exact (avoidsPattern_perm231_iff ω).mp h231 i u k hiu huk ⟨hki_v, hgt⟩)
    (fun x hxi hgt ↦ (avoidsPattern_perm321_iff ω).mp h321 x i j hxi hij ⟨hjk_v.trans hki_v, hgt⟩)
    (fun x hkx hlt ↦ (avoidsPattern_perm321_iff ω).mp h321 i j x hij (hjk.trans hkx)
      ⟨hlt, hjk_v.trans hki_v⟩)
    (fun x y hxy hyi hx hgt ↦ (avoidsPattern_perm21534_iff ω).mp h21534 x y i j k hxy
      (Fin.lt_def.mpr hyi) hij hjk ⟨hgt, hx, hjk_v, hki_v⟩)
    (fun _ _ ↦ ⟨by omega, by omega⟩) with ⟨t, h, τ, hω_eq⟩
  rw [← glueA2Block_def] at hω_eq
  exact ⟨i.val, t, h, τ, by rwa [hω_eq, glueA2Block_mem_avA2_iff] at hω, hω_eq⟩

private lemma or_glue_iff_structure {n : ℕ} (β : Perm (Fin 3)) (ω : Perm (Fin n)) :
    (ω ∈ avFib n ∨ ∃ (m t : ℕ) (h : m + 3 + t = n) (τ : Perm (Fin t)),
      τ ∈ avFib t ∧ ω = castPerm h (permDirectSum (permDirectSum (1 : Perm (Fin m)) β) τ)) ↔
      ∃ (m s t : ℕ) (h : m + s + t = n) (π : Perm (Fin m)) (σ : Perm (Fin s))
        (τ : Perm (Fin t)), StrictMono π ∧ ((s = 0 ∧ σ = 1) ∨ ∃ hs : s = 3, castPerm hs σ = β) ∧
        τ ∈ avFib t ∧ ω = castPerm h (permDirectSum (permDirectSum π σ) τ) := by
  refine ⟨?_, ?_⟩
  · rintro (hfib | ⟨m, t, h, τ, hτ, rfl⟩)
    · exact ⟨0, 0, n, by omega, 1, 1, ω, strictMono_id, Or.inl ⟨rfl, rfl⟩, hfib, by
        ext x; rw [val_castPerm, val_permDirectSum_ge _ _ (Nat.zero_le _)]; simp⟩
    · exact ⟨m, 3, t, h, 1, β, τ, strictMono_id, Or.inr ⟨rfl, castPerm_rfl _⟩, hτ, rfl⟩
  · rintro ⟨m, s, t, h, π, σ, τ, hπ, hσ, hτ, rfl⟩
    rw [(strictMono_perm_iff_eq_one π).mp hπ]
    rcases hσ with ⟨rfl, rfl⟩ | ⟨hs, hσ3⟩
    · left; rw [castPerm_mem_avFib_iff, permDirectSum_mem_avFib_iff, permDirectSum_mem_avFib_iff]
      exact ⟨⟨one_mem_avFib m, one_mem_avFib 0⟩, hτ⟩
    · subst hs; rw [castPerm_rfl] at hσ3; subst hσ3; exact Or.inr ⟨m, t, h, τ, hτ, rfl⟩

/-- A permutation belongs to `avA1 n` if and only if it is Fibonacci or has the glued form
`glueA1Block h τ` for some `τ ∈ avFib t`. -/
theorem mem_avA1_iff_avFib_or_glue {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avA1 n ↔ ω ∈ avFib n ∨
      ∃ (m t : ℕ) (h : m + 3 + t = n) (τ : Perm (Fin t)), τ ∈ avFib t ∧ ω = glueA1Block h τ := by
  refine ⟨fun hω ↦ ?_, fun h ↦ h.elim (fun hfib ↦ avFib_subset_avA1 n hfib)
    fun ⟨_, _, h, τ, hτ, e⟩ ↦ e ▸ (glueA1Block_mem_avA1_iff h τ).mpr hτ⟩
  by_cases h321 : ω.AvoidsPattern perm321
  · rcases mem_avA1_iff.mp hω with ⟨h231, h312, _, _⟩
    exact Or.inl (mem_avFib_iff.mpr ⟨h231, h312, h321⟩)
  · rw [avoidsPattern_iff, not_not] at h321
    exact Or.inr (exists_glueA1Block_of_contains_perm321 hω h321)

/-- Structural characterization of `Av_n(A₁)`: `ω ∈ avA1 n` if and only if `ω = π ⊕ σ ⊕ τ` with
`π` strictly increasing, `σ` empty or `321`, and `τ` Fibonacci. -/
theorem mem_avA1_iff_structure {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avA1 n ↔
      ∃ (m s t : ℕ) (h : m + s + t = n) (π : Perm (Fin m)) (σ : Perm (Fin s))
        (τ : Perm (Fin t)), StrictMono π ∧
          ((s = 0 ∧ σ = 1) ∨ ∃ hs : s = 3, castPerm hs σ = perm321Block) ∧
          τ ∈ avFib t ∧ ω = castPerm h (permDirectSum (permDirectSum π σ) τ) :=
  (mem_avA1_iff_avFib_or_glue ω).trans (or_glue_iff_structure perm321Block ω)

/-- A permutation belongs to `avA2 n` if and only if it is Fibonacci or has the glued form
`glueA2Block h τ` for some `τ ∈ avFib t`. -/
theorem mem_avA2_iff_avFib_or_glue {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avA2 n ↔ ω ∈ avFib n ∨
      ∃ (m t : ℕ) (h : m + 3 + t = n) (τ : Perm (Fin t)), τ ∈ avFib t ∧ ω = glueA2Block h τ := by
  refine ⟨fun hω ↦ ?_, fun h ↦ h.elim (fun hfib ↦ avFib_subset_avA2 n hfib)
    fun ⟨_, _, h, τ, hτ, e⟩ ↦ e ▸ (glueA2Block_mem_avA2_iff h τ).mpr hτ⟩
  by_cases h312 : ω.AvoidsPattern perm312
  · rcases mem_avA2_iff.mp hω with ⟨h231, h321, _, _⟩
    exact Or.inl (mem_avFib_iff.mpr ⟨h231, h312, h321⟩)
  · rw [avoidsPattern_iff, not_not] at h312
    exact Or.inr (exists_glueA2Block_of_contains_perm312 hω h312)

/-- Structural characterization of `Av_n(A₂)`: `ω ∈ avA2 n` if and only if `ω = π ⊕ σ ⊕ τ` with
`π` strictly increasing, `σ` empty or `312`, and `τ` Fibonacci. -/
theorem mem_avA2_iff_structure {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avA2 n ↔
      ∃ (m s t : ℕ) (h : m + s + t = n) (π : Perm (Fin m)) (σ : Perm (Fin s))
        (τ : Perm (Fin t)), StrictMono π ∧
          ((s = 0 ∧ σ = 1) ∨ ∃ hs : s = 3, castPerm hs σ = perm312Block) ∧
          τ ∈ avFib t ∧ ω = castPerm h (permDirectSum (permDirectSum π σ) τ) :=
  (mem_avA2_iff_avFib_or_glue ω).trans (or_glue_iff_structure perm312Block ω)

private def decompInv {n : ℕ} {S : Finset (Perm (Fin n))} (hfib_sub : avFib n ⊆ S)
    (glue : ∀ {m t : ℕ}, m + 3 + t = n → Perm (Fin t) → Perm (Fin n))
    (hglue_mem : ∀ {m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)), glue h τ ∈ S ↔ τ ∈ avFib t) :
    avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) → S :=
  Sum.elim (fun τ ↦ ⟨τ.1, hfib_sub τ.2⟩)
    (fun p ↦ ⟨glue (by have := p.1.2; omega : (n - 3 - p.1.1) + 3 + p.1.1 = n) p.2.1,
      (hglue_mem _ _).mpr p.2.2⟩)

private lemma decompInv_bijective {n : ℕ} {S : Finset (Perm (Fin n))} (hfib_sub : avFib n ⊆ S)
    (glue : ∀ {m t : ℕ}, m + 3 + t = n → Perm (Fin t) → Perm (Fin n))
    (hglue_mem : ∀ {m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)), glue h τ ∈ S ↔ τ ∈ avFib t)
    (hglue_not_fib : ∀ {m t : ℕ} (h : m + 3 + t = n) (τ : Perm (Fin t)), glue h τ ∉ avFib n)
    (hglue_inj : ∀ {m₁ t₁ m₂ t₂ : ℕ} {h₁ : m₁ + 3 + t₁ = n} {h₂ : m₂ + 3 + t₂ = n}
      {τ₁ : Perm (Fin t₁)} {τ₂ : Perm (Fin t₂)},
      glue h₁ τ₁ = glue h₂ τ₂ → m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht τ₁ = τ₂)
    (hchar : ∀ ω : Perm (Fin n), ω ∈ S ↔ ω ∈ avFib n ∨
      ∃ (m t : ℕ) (h : m + 3 + t = n) (τ : Perm (Fin t)), τ ∈ avFib t ∧ ω = glue h τ) :
    Function.Bijective (decompInv hfib_sub glue hglue_mem) := by
  refine ⟨?_, ?_⟩
  · rintro (τ₁ | ⟨⟨t₁, ht₁⟩, ⟨τ₁, hτ₁⟩⟩) (τ₂ | ⟨⟨t₂, ht₂⟩, ⟨τ₂, hτ₂⟩⟩) heq
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : S → Perm (Fin n)) heq))
    · exact False.elim (hglue_not_fib _ τ₂ (congrArg (Subtype.val : S → Perm (Fin n)) heq ▸ τ₁.2))
    · exact False.elim (hglue_not_fib _ τ₁
        ((congrArg (Subtype.val : S → Perm (Fin n)) heq).symm ▸ τ₂.2))
    · rcases (hglue_inj (congrArg (Subtype.val : S → Perm (Fin n)) heq)).2 with ⟨ht, hτ⟩
      dsimp at ht hτ; subst ht; rw [castPerm_rfl] at hτ; subst hτ; rfl
  · rintro ⟨ω, hω⟩; rcases (hchar ω).mp hω with hfib | ⟨m, t, h, τ, hτ, rfl⟩
    · exact ⟨Sum.inl ⟨ω, hfib⟩, rfl⟩
    · have ht : t + 3 ≤ n := by omega
      have hm : m = n - 3 - t := by omega
      subst hm; exact ⟨Sum.inr ⟨⟨t, ht⟩, ⟨τ, hτ⟩⟩, rfl⟩

/-- Canonical disjoint-union decomposition equivalence for `avA1 n`. -/
noncomputable def avA1DecompEquiv (n : ℕ) :
    avA1 n ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :=
  (Equiv.ofBijective _ (decompInv_bijective (avFib_subset_avA1 n) (fun h τ ↦ glueA1Block h τ)
    glueA1Block_mem_avA1_iff glueA1Block_not_mem_avFib glueA1Block_inj
    mem_avA1_iff_avFib_or_glue)).symm
/-- Inverse of `avA1DecompEquiv n` on the Fibonacci summand `Sum.inl τ`. -/
@[simp] theorem avA1DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    ((avA1DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = τ.1 := by
  change (decompInv (avFib_subset_avA1 n) (fun h τ ↦ glueA1Block h τ)
    glueA1Block_mem_avA1_iff (Sum.inl τ)).1 = τ.1; rfl
/-- Inverse of `avA1DecompEquiv n` on the glued summand `Sum.inr p`. -/
@[simp] theorem avA1DecompEquiv_symm_inr (n : ℕ) (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    ((avA1DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) =
      glueA1Block (by have := p.1.2; omega : (n - 3 - p.1.1) + 3 + p.1.1 = n) p.2.1 := by
  change (decompInv (avFib_subset_avA1 n) (fun h τ ↦ glueA1Block h τ)
    glueA1Block_mem_avA1_iff (Sum.inr p)).1 = _; rfl
/-- Canonical disjoint-union decomposition equivalence for `avA2 n`. -/
noncomputable def avA2DecompEquiv (n : ℕ) :
    avA2 n ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :=
  (Equiv.ofBijective _ (decompInv_bijective (avFib_subset_avA2 n) (fun h τ ↦ glueA2Block h τ)
    glueA2Block_mem_avA2_iff glueA2Block_not_mem_avFib glueA2Block_inj
    mem_avA2_iff_avFib_or_glue)).symm
/-- Inverse of `avA2DecompEquiv n` on the Fibonacci summand `Sum.inl τ`. -/
@[simp] theorem avA2DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    ((avA2DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = τ.1 := by
  change (decompInv (avFib_subset_avA2 n) (fun h τ ↦ glueA2Block h τ)
    glueA2Block_mem_avA2_iff (Sum.inl τ)).1 = τ.1; rfl
/-- Inverse of `avA2DecompEquiv n` on the glued summand `Sum.inr p`. -/
@[simp] theorem avA2DecompEquiv_symm_inr (n : ℕ) (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    ((avA2DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) =
      glueA2Block (by have := p.1.2; omega : (n - 3 - p.1.1) + 3 + p.1.1 = n) p.2.1 := by
  change (decompInv (avFib_subset_avA2 n) (fun h τ ↦ glueA2Block h τ)
    glueA2Block_mem_avA2_iff (Sum.inr p)).1 = _; rfl

end StructuralTheorems

end Papers.arxiv_2203_11416
