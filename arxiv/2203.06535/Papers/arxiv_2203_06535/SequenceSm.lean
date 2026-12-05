module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2203_06535.Conditions
public import Papers.arxiv_2203_06535.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# The Appendix Sequence of Ordered Semigroups `S_m`

This module formalizes the Appendix construction of the sequence of finite ordered semigroups
`S_m` (`m ≥ 2`) from Ondřej Klíma and Jonatan Kolegar, *Well Quasi-Orders Arising from Finite
Ordered Semigroups* (`arXiv:2203.06535`, `main.tex:1059-1117`).

## Main definitions

* `Sm`: the finite ordered semigroup `S_m` (`m ≥ 2`), consisting of `0` and the factors of
  `(a_1 ... a_m)^∞` of length `1 ≤ |x| ≤ 2m - 1`, equipped with the repaired order (`|y| ≤ 2m - 1`).
* `smLiteralLe`: the literal order from `main.tex:1086` restricting non-zero factors to length
  `< 2m - 1`.

## Main results

* `sm_conj_isIdempotentElem`: every conjugate `a_i ... a_m a_1 ... a_{i-1}` is idempotent.
* `sm_cyclicOmegaCond_iff_not_dvd`: `S_m` satisfies `(eq:pologrupaSm)` for tuples of length `n + 1`
  if and only if `m ∤ n + 1` (`main.tex:1115-1116`).
* `sm_not_isCongenial`: `S_m` is not congenial for any `m ≥ 2`.
* `no_uniform_bound_for_cor_pologrupove`: no uniform finite bound on tuple length characterizes
  congeniality in Corollary `cor:pologrupove` (`main.tex:748-750`, `main.tex:1115-1116`).
* `sm_literal_order_not_mulRightMono` and `sm_literal_order_fails_eq_pologrupaSm`: Case-1
  counterexamples for the literal `< 2m - 1` bound at `main.tex:1086`.
-/

public section

namespace Papers.arxiv_2203_06535

section SequenceSm

/-- Length reduction function on factors of `(a_1 ... a_m)^∞`: keeps lengths `< m` unchanged and
reduces lengths `≥ m` into `[m, 2m - 1]` preserving the residue modulo `m`. -/
@[expose] def smReduceLen (m L : ℕ) : ℕ :=
  if L < m then L else m + L % m

private theorem smReduceLen_pos {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) :
    1 ≤ smReduceLen m L := by
  unfold smReduceLen
  split_ifs <;> omega

private theorem smReduceLen_lt {m L : ℕ} (hm : 2 ≤ m) :
    smReduceLen m L < 2 * m := by
  unfold smReduceLen
  split_ifs
  · omega
  · have := Nat.mod_lt L (by omega : 0 < m); omega

private theorem smReduceLen_mod (m L : ℕ) :
    smReduceLen m L % m = L % m := by
  unfold smReduceLen
  split_ifs
  · rfl
  · rw [Nat.add_mod_left, Nat.mod_mod]

private theorem smReduceLen_add_left (m L₁ L₂ : ℕ) :
    smReduceLen m (smReduceLen m L₁ + L₂) = smReduceLen m (L₁ + L₂) := by
  unfold smReduceLen
  by_cases h1 : L₁ < m
  · simp [h1]
  · have hge1 : ¬(m + L₁ % m + L₂ < m) := by omega
    have hge2 : ¬(L₁ + L₂ < m) := by omega
    simp only [h1, hge1, hge2, ↓reduceIte]
    congr 1
    rw [Nat.add_assoc, Nat.add_mod_left, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem smReduceLen_add_right (m L₁ L₂ : ℕ) :
    smReduceLen m (L₁ + smReduceLen m L₂) = smReduceLen m (L₁ + L₂) := by
  rw [Nat.add_comm, smReduceLen_add_left, Nat.add_comm]

private theorem smReduceLen_eq_self {m L : ℕ} (hL : L < 2 * m) :
    smReduceLen m L = L := by
  unfold smReduceLen
  split_ifs with h
  · rfl
  · have hmod : L % m = L - m := by
      have hdecomp : L = (L - m) + 1 * m := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The finite ordered semigroup `S_m` for `m ≥ 2` (`main.tex:1061-1095`): `zero` together with
factors `fac start lenSub1` of `(a_1 ... a_m)^∞` starting at `start : Fin m` of length
`lenSub1.val + 1 ≤ 2m - 1`. -/
inductive Sm (m : ℕ) (hm : 2 ≤ m) : Type
  | zero
  | fac (start : Fin m) (lenSub1 : Fin (2 * m - 1))

instance instDecidableEqSm (m : ℕ) (hm : 2 ≤ m) : DecidableEq (Sm m hm)
  | .zero, .zero => isTrue rfl
  | .zero, .fac _ _ => isFalse (by rintro ⟨⟩)
  | .fac _ _, .zero => isFalse (by rintro ⟨⟩)
  | .fac s₁ l₁, .fac s₂ l₂ =>
    if hs : s₁ = s₂ then
      if hl : l₁ = l₂ then isTrue (by rw [hs, hl])
      else isFalse (fun h ↦ hl (by cases h; rfl))
    else isFalse (fun h ↦ hs (by cases h; rfl))

/-- Map `Sm m hm` into `Option (Fin m × Fin (2 * m - 1))`. -/
private def Sm.toOption {m : ℕ} {hm : 2 ≤ m} :
    Sm m hm → Option (Fin m × Fin (2 * m - 1))
  | .zero => none
  | .fac s l => some (s, l)

/-- Map `Option (Fin m × Fin (2 * m - 1))` back into `Sm m hm`. -/
private def Sm.ofOption {m : ℕ} {hm : 2 ≤ m} :
    Option (Fin m × Fin (2 * m - 1)) → Sm m hm
  | none => .zero
  | some (s, l) => .fac s l

/-- Canonical equivalence between `Sm m hm` and `Option (Fin m × Fin (2 * m - 1))`. -/
def smEquivOption (m : ℕ) (hm : 2 ≤ m) :
    Sm m hm ≃ Option (Fin m × Fin (2 * m - 1)) where
  toFun := Sm.toOption
  invFun := Sm.ofOption
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeSm (m : ℕ) (hm : 2 ≤ m) : Fintype (Sm m hm) :=
  Fintype.ofEquiv _ (smEquivOption m hm).symm

/-- Multiplication on `S_m` (`main.tex:1064-1081`). -/
@[expose] def Sm.mul {m : ℕ} {hm : 2 ≤ m} : Sm m hm → Sm m hm → Sm m hm
  | .zero, _ => .zero
  | _, .zero => .zero
  | .fac s₁ l₁, .fac s₂ l₂ =>
    if (s₁.val + (l₁.val + 1)) % m = s₂.val then
      .fac s₁ ⟨smReduceLen m ((l₁.val + 1) + (l₂.val + 1)) - 1, by
        have h1 := smReduceLen_pos hm (L := (l₁.val + 1) + (l₂.val + 1)) (by omega)
        have h2 := smReduceLen_lt hm (L := (l₁.val + 1) + (l₂.val + 1))
        omega⟩
    else .zero

instance instSemigroupWithZeroSm (m : ℕ) (hm : 2 ≤ m) : SemigroupWithZero (Sm m hm) where
  mul := Sm.mul
  mul_assoc x y z := by
    cases x with
    | zero => rfl
    | fac s₁ l₁ =>
      cases y with
      | zero => rfl
      | fac s₂ l₂ =>
        cases z with
        | zero =>
          change Sm.mul (Sm.mul _ _) .zero = .zero
          cases Sm.mul (.fac s₁ l₁) (.fac s₂ l₂) <;> rfl
        | fac s₃ l₃ =>
          change Sm.mul (Sm.mul (.fac s₁ l₁) (.fac s₂ l₂)) (.fac s₃ l₃) =
            Sm.mul (.fac s₁ l₁) (Sm.mul (.fac s₂ l₂) (.fac s₃ l₃))
          by_cases h12 : (s₁.val + (l₁.val + 1)) % m = s₂.val
          · have hred_mod : (s₁.val + (smReduceLen m (l₁.val + 1 + (l₂.val + 1)) - 1 + 1)) % m =
                (s₂.val + (l₂.val + 1)) % m := by
              have hpos := smReduceLen_pos hm (L := l₁.val + 1 + (l₂.val + 1)) (by omega)
              rw [Nat.sub_add_cancel hpos, Nat.add_mod, smReduceLen_mod, ← Nat.add_mod,
                ← Nat.add_assoc, Nat.add_mod (s₁.val + (l₁.val + 1)), h12, Nat.add_mod_mod]
            by_cases h23 : (s₂.val + (l₂.val + 1)) % m = s₃.val
            · have h13 : (s₁.val + (smReduceLen m (l₁.val + 1 + (l₂.val + 1)) - 1 + 1)) % m =
                  s₃.val := hred_mod.trans h23
              simp only [Sm.mul, h12, h23, h13, ↓reduceIte]
              congr 1
              apply Fin.ext
              dsimp only
              have hp1 := smReduceLen_pos hm (L := l₁.val + 1 + (l₂.val + 1)) (by omega)
              have hp2 := smReduceLen_pos hm (L := l₂.val + 1 + (l₃.val + 1)) (by omega)
              rw [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hp2, smReduceLen_add_left,
                smReduceLen_add_right, Nat.add_assoc]
            · have h13 : ¬((s₁.val + (smReduceLen m (l₁.val + 1 + (l₂.val + 1)) - 1 + 1)) % m =
                  s₃.val) := fun h ↦ h23 (hred_mod.symm.trans h)
              simp only [Sm.mul, h12, h23, h13, ↓reduceIte]
          · by_cases h23 : (s₂.val + (l₂.val + 1)) % m = s₃.val
            · simp only [Sm.mul, h12, h23, ↓reduceIte]
            · simp only [Sm.mul, h12, h23, ↓reduceIte]
  zero := .zero
  zero_mul _ := rfl
  mul_zero x := by cases x <;> rfl

/-- The `i`-th generator `a_i` of `S_m` (factor of length 1 starting at `i`). -/
@[expose] def Sm.gen {m : ℕ} {hm : 2 ≤ m} (i : Fin m) : Sm m hm :=
  .fac i ⟨0, by omega⟩

/-- The `i`-th idempotent conjugate `(a_i ... a_m a_1 ... a_{i-1})` of length `m` in `S_m`. -/
@[expose] def Sm.conj {m : ℕ} {hm : 2 ≤ m} (i : Fin m) : Sm m hm :=
  .fac i ⟨m - 1, by omega⟩

/-- The conjugate `a_i ... a_m a_1 ... a_{i-1}` is idempotent in `S_m` (`main.tex:1068`). -/
theorem sm_conj_isIdempotentElem {m : ℕ} {hm : 2 ≤ m} (i : Fin m) :
    IsIdempotentElem (Sm.conj (hm := hm) i) := by
  rw [IsIdempotentElem]
  change Sm.mul (.fac i ⟨m - 1, _⟩) (.fac i ⟨m - 1, _⟩) = .fac i ⟨m - 1, _⟩
  have hmod : (i.val + (m - 1 + 1)) % m = i.val := by
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  simp only [Sm.mul, hmod, ↓reduceIte]
  congr 1
  apply Fin.ext
  dsimp only
  have hlen : m - 1 + 1 + (m - 1 + 1) = 2 * m := by omega
  rw [hlen]
  simp only [smReduceLen, show ¬(2 * m < m) by omega, ↓reduceIte,
    Nat.mul_mod_left, Nat.add_zero]

/-- Repaired partial order on `S_m` (`main.tex:1085-1094` with factor lengths `≤ 2m - 1`):
`x ≤ y` iff `x = y`, or `y = 0`, or `x = fac s l₁`, `y = fac s l₂` with `1 < |x| < m` and
`|y| = m + |x|` (equivalently `x` is both prefix and suffix of `y` with `1 < |x| < m ≤ |y|`). -/
@[expose] def Sm.le {m : ℕ} {hm : 2 ≤ m} (x y : Sm m hm) : Prop :=
  x = y ∨ y = .zero ∨
    ∃ (s : Fin m) (l₁ l₂ : Fin (2 * m - 1)),
      x = .fac s l₁ ∧ y = .fac s l₂ ∧ 0 < l₁.val ∧ l₁.val + 1 < m ∧ l₂.val = m + l₁.val

instance instPartialOrderSm (m : ℕ) (hm : 2 ≤ m) : PartialOrder (Sm m hm) where
  le := Sm.le
  le_refl _ := Or.inl rfl
  le_trans x y z h1 h2 := by
    rcases h1 with rfl | rfl | ⟨s, l₁, l₂, rfl, rfl, hpos, hlt, hsum⟩
    · exact h2
    · rcases h2 with rfl | rfl | ⟨_, _, _, h0, _⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · cases h0
    · rcases h2 with rfl | rfl | ⟨s', l₁', l₂', hfeq, rfl, _, hlt', _⟩
      · exact Or.inr (Or.inr ⟨s, l₁, l₂, rfl, rfl, hpos, hlt, hsum⟩)
      · exact Or.inr (Or.inl rfl)
      · cases hfeq; omega
  le_antisymm x y h1 h2 := by
    rcases h1 with rfl | rfl | ⟨s, l₁, l₂, rfl, rfl, _, _, hsum⟩
    · rfl
    · rcases h2 with rfl | h | ⟨_, _, _, h0, _⟩
      · rfl
      · exact h
      · cases h0
    · rcases h2 with h | h | ⟨_, _, _, h1', h2', _, _, hsum'⟩
      · exact h.symm
      · cases h
      · cases h1'; cases h2'; omega

instance instMulLeftMonoSm (m : ℕ) (hm : 2 ≤ m) : MulLeftMono (Sm m hm) where
  elim := by
    intro a x y hxy
    rcases hxy with rfl | rfl | ⟨s, l₁, l₂, rfl, rfl, hpos, hlt, hsum⟩
    · exact le_rfl
    · exact Or.inr (Or.inl (mul_zero a))
    · cases a with
      | zero => exact Or.inl rfl
      | fac sa la =>
        change Sm.le (Sm.mul (.fac sa la) (.fac s l₁)) (Sm.mul (.fac sa la) (.fac s l₂))
        by_cases hmatch : (sa.val + (la.val + 1)) % m = s.val
        · simp only [Sm.mul, hmatch, ↓reduceIte]
          by_cases hsum_lt : (la.val + 1) + (l₁.val + 1) < m
          · right; right
            have hr1 : smReduceLen m (la.val + 1 + (l₁.val + 1)) = la.val + 1 + (l₁.val + 1) :=
              smReduceLen_eq_self (by omega)
            have hr2 : smReduceLen m (la.val + 1 + (l₂.val + 1)) =
                m + (la.val + 1 + (l₁.val + 1)) := by
              rw [smReduceLen_eq_self (by omega)]
              omega
            refine ⟨sa, _, _, rfl, rfl, ?_, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; omega
          · left
            congr 1
            apply Fin.ext
            dsimp only
            congr 1
            unfold smReduceLen
            have hge2 : ¬(la.val + 1 + (l₂.val + 1) < m) := by omega
            simp only [hsum_lt, hge2, ↓reduceIte]
            congr 1
            have heq : la.val + 1 + (l₂.val + 1) = (la.val + 1 + (l₁.val + 1)) + m := by omega
            rw [heq, Nat.add_mod_right]
        · simp only [Sm.mul, hmatch, ↓reduceIte]
          exact Or.inl rfl

instance instMulRightMonoSm (m : ℕ) (hm : 2 ≤ m) : MulRightMono (Sm m hm) where
  elim := by
    intro a x y hxy
    rcases hxy with rfl | rfl | ⟨s, l₁, l₂, rfl, rfl, hpos, hlt, hsum⟩
    · exact le_rfl
    · exact Or.inr (Or.inl (zero_mul a))
    · cases a with
      | zero => exact Or.inl rfl
      | fac sa la =>
        change Sm.le (Sm.mul (.fac s l₁) (.fac sa la)) (Sm.mul (.fac s l₂) (.fac sa la))
        have hmod_eq : (s.val + (l₂.val + 1)) % m = (s.val + (l₁.val + 1)) % m := by
          have : s.val + (l₂.val + 1) = (s.val + (l₁.val + 1)) + m := by omega
          rw [this, Nat.add_mod_right]
        by_cases hmatch : (s.val + (l₁.val + 1)) % m = sa.val
        · have hmatch2 : (s.val + (l₂.val + 1)) % m = sa.val := hmod_eq.trans hmatch
          simp only [Sm.mul, hmatch, hmatch2, ↓reduceIte]
          by_cases hsum_lt : (l₁.val + 1) + (la.val + 1) < m
          · right; right
            have hr1 : smReduceLen m (l₁.val + 1 + (la.val + 1)) = l₁.val + 1 + (la.val + 1) :=
              smReduceLen_eq_self (by omega)
            have hr2 : smReduceLen m (l₂.val + 1 + (la.val + 1)) =
                m + (l₁.val + 1 + (la.val + 1)) := by
              rw [smReduceLen_eq_self (by omega)]
              omega
            refine ⟨s, _, _, rfl, rfl, ?_, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; omega
          · left
            congr 1
            apply Fin.ext
            dsimp only
            congr 1
            unfold smReduceLen
            have hge2 : ¬(l₂.val + 1 + (la.val + 1) < m) := by omega
            simp only [hsum_lt, hge2, ↓reduceIte]
            congr 1
            have heq : l₂.val + 1 + (la.val + 1) = (l₁.val + 1 + (la.val + 1)) + m := by omega
            rw [heq, Nat.add_mod_right]
        · have hmatch2 : ¬((s.val + (l₂.val + 1)) % m = sa.val) := fun h ↦
            hmatch (hmod_eq.symm.trans h)
          simp only [Sm.mul, hmatch, hmatch2, ↓reduceIte]
          exact Or.inl rfl

/-- Helper: computing a nonempty `subprod` in `S_m` when it is nonzero. -/
private theorem sm_subprod_spec {m : ℕ} {hm : 2 ≤ m} {n : ℕ} (f : Fin n → Sm m hm)
    (i j : ℕ) (hij : i ≤ j) (hjn : j < n) (hne : subprod f i j hij hjn ≠ 0) :
    ∃ (p : Fin n → Fin m) (l : Fin n → Fin (2 * m - 1)),
      (∀ k (_hk1 : i ≤ k) (hk2 : k ≤ j),
        f ⟨k, by omega⟩ = .fac (p ⟨k, by omega⟩) (l ⟨k, by omega⟩)) ∧
      (∀ k (_hk1 : i ≤ k) (hk2 : k < j),
        ((p ⟨k, by omega⟩).val + ((l ⟨k, by omega⟩).val + 1)) % m = (p ⟨k + 1, by omega⟩).val) ∧
      subprod f i j hij hjn =
        .fac (p ⟨i, by omega⟩)
          ⟨smReduceLen m ((List.finRange (j - i + 1)).map
              (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum - 1, by
            have hsum_pos : 1 ≤ ((List.finRange (j - i + 1)).map
                (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum := by
              rw [List.finRange_succ, List.map_cons, List.sum_cons]; omega
            have h1 := smReduceLen_pos hm hsum_pos
            have h2 := smReduceLen_lt hm (L := ((List.finRange (j - i + 1)).map
              (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum)
            omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [Nat.add_zero, subprod_self] at hne ⊢
    cases hf : f ⟨i, hjn⟩ with
    | zero => exact absurd hf hne
    | fac p₀ l₀ =>
      refine ⟨fun _ ↦ p₀, fun _ ↦ l₀, ?_, fun k hk1 hk2 ↦ by omega, ?_⟩
      · intro k hk1 hk2
        have hkeq : k = i := by omega
        subst hkeq; exact hf
      · congr 1
        apply Fin.ext
        dsimp only
        have hsub0 : i - i = 0 := Nat.sub_self i
        rw [hsub0]
        simp only [List.finRange_succ, List.finRange_zero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [smReduceLen_eq_self (by omega)]
        omega
  | succ d ih =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr f rfl h1 hij (by omega) hjn (by omega),
      subprod_succ f i (i + d) (by omega) (by omega)] at hne ⊢
    have hprev_ne : subprod f i (i + d) (by omega) (by omega) ≠ 0 := fun h0 ↦
      hne (by rw [h0, zero_mul])
    have hlast_ne : f ⟨i + d + 1, by omega⟩ ≠ 0 := fun h0 ↦
      hne (by rw [h0, mul_zero])
    obtain ⟨p, l, hfac, hstep, hprod⟩ := ih (by omega) (by omega) hprev_ne
    cases hflast : f ⟨i + d + 1, by omega⟩ with
    | zero => exact absurd hflast hlast_ne
    | fac p_end l_end =>
      let p' : Fin n → Fin m := fun k ↦ if k.val = i + d + 1 then p_end else p k
      let l' : Fin n → Fin (2 * m - 1) := fun k ↦ if k.val = i + d + 1 then l_end else l k
      rw [hprod, hflast] at hne
      rw [hprod]
      set S_prev := ((List.finRange (i + d - i + 1)).map
        (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum
      have hS_prev_eq : S_prev = ((List.finRange (d + 1)).map
          (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum := by
        apply congrArg List.sum
        apply List.ext_getElem
        · simp
        · intro k hk₁ hk₂
          simp
      have hS_prev_pos : 1 ≤ S_prev := by
        rw [hS_prev_eq, List.finRange_succ, List.map_cons, List.sum_cons]
        omega
      have hmatch : ((p ⟨i, by omega⟩).val + (smReduceLen m S_prev - 1 + 1)) % m = p_end.val := by
        by_contra hnm
        apply hne
        change Sm.mul (.fac _ _) (.fac _ _) = .zero
        dsimp only [S_prev] at hnm
        simp only [Sm.mul, hnm, ↓reduceIte]
      have hend_mod : ∀ r (hr : r ≤ d),
          ((p ⟨i, by omega⟩).val + ((List.finRange (r + 1)).map
            (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum) % m =
          ((p ⟨i + r, by omega⟩).val + ((l ⟨i + r, by omega⟩).val + 1)) % m := by
        intro r
        induction r with
        | zero =>
          intro _
          simp [List.finRange_succ]
        | succ r ihr =>
          intro hr
          have hsum_step :
              ((List.finRange (r + 1 + 1)).map
                (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum =
              ((List.finRange (r + 1)).map
                (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1)).sum +
                ((l ⟨i + (r + 1), by omega⟩).val + 1) := by
            have hlist :
                (List.finRange (r + 1 + 1)).map (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1) =
                (List.finRange (r + 1)).map (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1) ++
                  [(l ⟨i + (r + 1), by omega⟩).val + 1] := by
              apply List.ext_getElem
              · simp
              · intro k hk₁ hk₂
                simp only [List.length_map, List.length_finRange] at hk₁
                by_cases hk : k < r + 1
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · have hkeq : k = r + 1 := by omega
                  subst hkeq
                  rw [List.getElem_append_right (by simp)]
                  simp
            rw [hlist, List.sum_append, List.sum_singleton]
          rw [hsum_step, ← Nat.add_assoc, Nat.add_mod, ihr (by omega),
            hstep (i + r) (by omega) (by omega), Nat.add_mod_mod]
          congr 2
      have hstep_last : ((p ⟨i + d, by omega⟩).val + ((l ⟨i + d, by omega⟩).val + 1)) % m =
          p_end.val := by
        rw [← hend_mod d le_rfl, ← hS_prev_eq, Nat.add_mod, ← smReduceLen_mod m S_prev,
          ← Nat.add_mod]
        have := hmatch
        rw [Nat.sub_add_cancel (smReduceLen_pos hm hS_prev_pos)] at this
        exact this
      refine ⟨p', l', ?_, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hkeq : k = i + d + 1
        · subst hkeq
          simp only [p', l', ↓reduceIte]
          exact hflast
        · simp only [p', l', hkeq, ↓reduceIte]
          exact hfac k hk1 (by omega)
      · intro k hk1 hk2
        by_cases hkeq : k = i + d
        · subst hkeq
          have hne1 : ¬(i + d = i + d + 1) := by omega
          simp only [p', l', hne1, ↓reduceIte]
          exact hstep_last
        · have hne1 : ¬(k = i + d + 1) := by omega
          have hne2 : ¬(k + 1 = i + d + 1) := by omega
          simp only [p', l', hne1, hne2, ↓reduceIte]
          exact hstep k hk1 (by omega)
      · change Sm.mul (.fac (p ⟨i, by omega⟩) _) (.fac p_end l_end) = _
        have hmatch' := hmatch
        dsimp only [S_prev] at hmatch'
        simp only [Sm.mul, hmatch', ↓reduceIte]
        have hne0 : ¬(i = i + d + 1) := by omega
        simp only [p', hne0, ↓reduceIte]
        congr 1
        apply Fin.ext
        dsimp only
        rw [Nat.sub_add_cancel (smReduceLen_pos hm hS_prev_pos), smReduceLen_add_left]
        congr 2
        have hsum_full :
            ((List.finRange (i + (d + 1) - i + 1)).map
              (fun t ↦ (l' ⟨i + t.val, by omega⟩).val + 1)).sum =
            S_prev + (l_end.val + 1) := by
          have hlist :
              (List.finRange (i + (d + 1) - i + 1)).map
                (fun t ↦ (l' ⟨i + t.val, by omega⟩).val + 1) =
              (List.finRange (i + d - i + 1)).map
                (fun t ↦ (l ⟨i + t.val, by omega⟩).val + 1) ++ [l_end.val + 1] := by
            apply List.ext_getElem
            · simp
            · intro k hk₁ hk₂
              simp only [List.length_map, List.length_finRange] at hk₁
              by_cases hk : k < d + 1
              · rw [List.getElem_append_left (by simp; omega)]
                simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, l']
                have hnek : ¬(i + k = i + d + 1) := by omega
                simp [hnek]
              · have hkeq : k = d + 1 := by omega
                subst hkeq
                rw [List.getElem_append_right (by simp)]
                simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
                  List.getElem_singleton, l']
                have heqk : i + (d + 1) = i + d + 1 := by omega
                simp [heqk]
          rw [hlist, List.sum_append, List.sum_singleton]
        exact hsum_full.symm

/-- **Appendix Theorem (`main.tex:1100-1116`)**: `S_m` (`m ≥ 2`) satisfies condition
`(eq:pologrupaSm)` for tuples of length `n + 1` if and only if `m` does not divide `n + 1`. -/
theorem sm_cyclicOmegaCond_iff_not_dvd (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (∀ s : Fin (n + 1) → Sm m hm,
      ∃ i : Fin (n + 1), s i ≤ s i * omegaPow (cyclicProd s i)) ↔ ¬(m ∣ (n + 1)) := by
  constructor
  · intro hcond hdvd
    let s : Fin (n + 1) → Sm m hm := fun k ↦ Sm.gen ⟨k.val % m, Nat.mod_lt _ (by omega)⟩
    obtain ⟨i, hi⟩ := hcond s
    have hcyc_val : ∀ r (hr : r ≤ n),
        subprod (fun t : Fin (n + 1) ↦ s ⟨(i.val + 1 + t.val) % (n + 1),
            Nat.mod_lt _ (Nat.succ_pos n)⟩) 0 r (Nat.zero_le r) (by omega) =
          .fac ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
            ⟨smReduceLen m (r + 1) - 1, by
              have := smReduceLen_pos hm (L := r + 1) (by omega)
              have := smReduceLen_lt hm (L := r + 1)
              omega⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [subprod_self]
        have hmod_step : ((i.val + 1 + 0) % (n + 1)) % m = (i.val + 1) % m := by
          rw [Nat.add_zero]
          exact Nat.mod_mod_of_dvd _ hdvd
        simp only [s, Sm.gen]
        congr 1
        · exact Fin.ext hmod_step
        · exact Fin.ext (by simp [smReduceLen_eq_self (show 1 < 2 * m by omega)])
      | succ r ihr =>
        intro hr
        rw [subprod_succ _ 0 r (Nat.zero_le r) (by omega), ihr (by omega)]
        have hmod_next : ((i.val + 1 + (r + 1)) % (n + 1)) % m = (i.val + 1 + (r + 1)) % m :=
          Nat.mod_mod_of_dvd _ hdvd
        have hmatch : ((i.val + 1) % m + (smReduceLen m (r + 1) - 1 + 1)) % m =
            ((i.val + 1 + (r + 1)) % (n + 1)) % m := by
          rw [hmod_next, Nat.sub_add_cancel (smReduceLen_pos hm (L := r + 1) (by omega)),
            Nat.add_mod, Nat.mod_mod, smReduceLen_mod, ← Nat.add_mod]
        change Sm.mul (.fac _ _) (.fac _ _) = _
        simp only [Sm.mul, hmatch, ↓reduceIte]
        congr 1
        apply Fin.ext
        dsimp only
        rw [Nat.sub_add_cancel (smReduceLen_pos hm (L := r + 1) (by omega)),
          smReduceLen_add_left]
    have hcyc_eq :
        cyclicProd s i = Sm.conj (hm := hm) ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      rw [cyclicProd_eq_subprod, hcyc_val n le_rfl]
      unfold Sm.conj
      congr 1
      apply Fin.ext
      dsimp only
      have hge : ¬(n + 1 < m) := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
        have : m * 1 ≤ m * q := Nat.mul_le_mul_left m hq_pos
        omega
      have hmod0 : (n + 1) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [smReduceLen, hge, hmod0]
    rw [hcyc_eq, omegaPow_eq_self_of_isIdempotentElem (sm_conj_isIdempotentElem _)] at hi
    have hprod : s i * Sm.conj (hm := hm) ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
        .fac ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ ⟨m, by omega⟩ := by
      change Sm.mul (.fac _ _) (.fac _ _) = _
      have hmatch : (i.val % m + (0 + 1)) % m = (i.val + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp only [Sm.mul, hmatch, ↓reduceIte]
      congr 1
      apply Fin.ext
      dsimp only
      have hsum : 0 + 1 + (m - 1 + 1) = m + 1 := by omega
      rw [hsum, smReduceLen_eq_self (by omega)]
      omega
    rw [hprod] at hi
    rcases hi with heq | h0 | ⟨_, l₁, _, h1, _, hpos, _, _⟩
    · cases heq; omega
    · cases h0
    · cases h1; dsimp only at hpos; omega
  · intro hndvd s
    by_cases hzero : ∃ i : Fin (n + 1), s i * omegaPow (cyclicProd s i) = 0
    · obtain ⟨i, hi⟩ := hzero
      exact ⟨i, by rw [hi]; exact Or.inr (Or.inl rfl)⟩
    · push Not at hzero
      have hcyc0_ne : cyclicProd s 0 ≠ 0 := by
        intro h0
        apply hzero 0
        rw [h0, omegaPow_eq_self_of_isIdempotentElem (zero_mul (0 : Sm m hm)), mul_zero]
      have hcyc0_sub : subprod
          (fun t : Fin (n + 1) ↦ s ⟨((0 : Fin (n + 1)).val + 1 + t.val) % (n + 1),
            Nat.mod_lt _ (Nat.succ_pos n)⟩)
          0 n (Nat.zero_le n) (Nat.lt_succ_self n) ≠ 0 :=
        (cyclicProd_eq_subprod s 0).symm ▸ hcyc0_ne
      obtain ⟨p, l, hfac, _, hprod0⟩ :=
        sm_subprod_spec _ 0 n (Nat.zero_le n) (Nat.lt_succ_self n) hcyc0_sub
      rw [← cyclicProd_eq_subprod s 0] at hprod0
      set L := ((List.finRange (n - 0 + 1)).map
        (fun t ↦ (l ⟨0 + t.val, by omega⟩).val + 1)).sum
      have hL_pos : 1 ≤ L := by
        have hL_eq : L = ((List.finRange (n + 1)).map
            (fun t ↦ (l ⟨0 + t.val, by omega⟩).val + 1)).sum := rfl
        rw [hL_eq, List.finRange_succ, List.map_cons, List.sum_cons]
        omega
      have hcyc0_sq_ne : cyclicProd s 0 * cyclicProd s 0 ≠ 0 := by
        intro hsq0
        apply hzero 0
        obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (cyclicProd s 0)
        have hom0 : omegaPow (cyclicProd s 0) = 0 := by
          have hidem := omegaPow_isIdempotentElem (cyclicProd s 0)
          cases hkv : k.val with
          | zero => exact absurd hkv k.pos.ne'
          | succ r =>
            cases r with
            | zero =>
              have h1 : k = 1 := Subtype.ext hkv
              rw [h1, powPNat_one] at hk
              rw [← hk] at hidem ⊢
              exact hidem.eq.symm.trans hsq0
            | succ r' =>
              have hpow0 : ∀ t : ℕ, powSucc (cyclicProd s 0) (t + 1) = 0 := by
                intro t
                induction t with
                | zero => exact hsq0
                | succ t iht => rw [powSucc_succ, iht, zero_mul]
              rw [← hk, powPNat_eq_powSucc, show k.val - 1 = r' + 1 by omega]
              exact hpow0 r'
        rw [hom0, mul_zero]
      have hdvd_L : m ∣ L := by
        rw [hprod0] at hcyc0_sq_ne
        have hmatch : ((p ⟨0, by omega⟩).val + (smReduceLen m L - 1 + 1)) % m =
            (p ⟨0, by omega⟩).val := by
          by_contra hnm
          apply hcyc0_sq_ne
          change Sm.mul (.fac _ _) (.fac _ _) = .zero
          dsimp only [L] at hnm
          simp only [Sm.mul, hnm, ↓reduceIte]
        rw [Nat.sub_add_cancel (smReduceLen_pos hm hL_pos), Nat.add_mod,
          smReduceLen_mod, ← Nat.add_mod] at hmatch
        have hmod0 : L % m = 0 := by
          have hp_lt := (p ⟨0, by omega⟩).isLt
          have hL_lt := Nat.mod_lt L (by omega : 0 < m)
          have h1 : ((p ⟨0, by omega⟩).val + L % m) % m = (p ⟨0, by omega⟩).val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmatch
          by_cases hsum : (p ⟨0, by omega⟩).val + L % m < m
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have h2 : (p ⟨0, by omega⟩).val + L % m =
                ((p ⟨0, by omega⟩).val + L % m - m) + 1 * m := by omega
            rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h1
            omega
        exact Nat.dvd_of_mod_eq_zero hmod0
      have hex_gt1 : ∃ t : Fin (n + 1), 0 < (l t).val := by
        by_contra hall
        push Not at hall
        have hL_eq : L = n + 1 := by
          have hmap : (List.finRange (n - 0 + 1)).map
              (fun t ↦ (l ⟨0 + t.val, by omega⟩).val + 1) = List.replicate (n + 1) 1 := by
            apply List.ext_getElem
            · simp
            · intro k hk₁ hk₂
              simp only [List.length_map, List.length_finRange] at hk₁
              simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
                List.getElem_replicate]
              have := hall ⟨0 + k, by omega⟩
              omega
          change ((List.finRange (n - 0 + 1)).map _).sum = n + 1
          rw [hmap, List.sum_replicate]
          simp
        exact hndvd (hL_eq ▸ hdvd_L)
      obtain ⟨t, ht_pos⟩ := hex_gt1
      -- Index `i` in `s` matching position `t` in the rotated tuple of `cyclicProd s 0`
      let i : Fin (n + 1) := ⟨(0 + 1 + t.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      have hsi : s i = .fac (p t) (l t) := hfac t.val (Nat.zero_le _) (by omega)
      have hcyci_ne : cyclicProd s i ≠ 0 := by
        intro h0
        apply hzero i
        rw [h0, omegaPow_eq_self_of_isIdempotentElem (zero_mul (0 : Sm m hm)), mul_zero]
      have hcyci_sub : subprod
          (fun r : Fin (n + 1) ↦ s ⟨(i.val + 1 + r.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
          0 n (Nat.zero_le n) (Nat.lt_succ_self n) ≠ 0 := by
        rwa [← cyclicProd_eq_subprod]
      obtain ⟨pi, li, hfaci, _, hprodi⟩ :=
        sm_subprod_spec _ 0 n (Nat.zero_le n) (Nat.lt_succ_self n) hcyci_sub
      rw [← cyclicProd_eq_subprod] at hprodi
      have hli_eq : ∀ k : Fin (n + 1),
          li k = l ⟨(t.val + 1 + k.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
        intro k
        have h1 := hfaci k.val (Nat.zero_le _) (by omega)
        have hidx_eq : (i.val + 1 + k.val) % (n + 1) =
            (0 + 1 + (t.val + 1 + k.val) % (n + 1)) % (n + 1) := by
          dsimp only [i]
          conv_lhs => rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have h2 := hfac ((t.val + 1 + k.val) % (n + 1)) (Nat.zero_le _)
          (Nat.le_of_lt_succ (Nat.mod_lt (t.val + 1 + k.val) (Nat.succ_pos n)))
        have hsame : s ⟨(i.val + 1 + k.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
            s ⟨(0 + 1 + (t.val + 1 + k.val) % (n + 1)) % (n + 1),
              Nat.mod_lt _ (Nat.succ_pos n)⟩ :=
          congrArg s (Fin.ext hidx_eq)
        simp only [Fin.val_zero] at h2
        dsimp only at h1 h2
        rw [h1, h2] at hsame
        injection hsame
      have hsum_li : ((List.finRange (n - 0 + 1)).map
          (fun r ↦ (li ⟨0 + r.val, by omega⟩).val + 1)).sum = L := by
        have hsum_fin : ∀ g : Fin (n + 1) → ℕ,
            ((List.finRange (n - 0 + 1)).map (fun r ↦ g ⟨0 + r.val, by omega⟩)).sum =
              ∑ r : Fin (n + 1), g r := by
          intro g
          rw [Fin.sum_univ_def]
          congr 1
          apply List.ext_getElem
          · simp
          · intro k hk₁ hk₂
            simp only [List.getElem_map, List.getElem_finRange]
            congr 1
            exact Fin.ext (Nat.zero_add k)
        change _ = ((List.finRange (n - 0 + 1)).map
          (fun r ↦ (l ⟨0 + r.val, by omega⟩).val + 1)).sum
        rw [hsum_fin (fun r ↦ (li r).val + 1), hsum_fin (fun r ↦ (l r).val + 1)]
        let rot : Fin (n + 1) ≃ Fin (n + 1) :=
          { toFun := fun k ↦ ⟨(t.val + 1 + k.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
            invFun := fun k ↦
              ⟨(k.val + (n + 1 - (t.val + 1) % (n + 1))) % (n + 1),
                Nat.mod_lt _ (Nat.succ_pos n)⟩
            left_inv := fun k ↦ by
              apply Fin.ext; dsimp only
              have hlt := Nat.mod_lt (t.val + 1) (Nat.succ_pos n)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hsum : t.val + 1 + k.val + (n + 1 - (t.val + 1) % (n + 1)) =
                  k.val + ((t.val + 1) / (n + 1) + 1) * (n + 1) := by
                have := Nat.div_add_mod (t.val + 1) (n + 1)
                rw [Nat.mul_comm] at this
                rw [Nat.add_mul, one_mul]; omega
              rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
            right_inv := fun k ↦ by
              apply Fin.ext; dsimp only
              have hlt := Nat.mod_lt (t.val + 1) (Nat.succ_pos n)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hsum : t.val + 1 + (k.val + (n + 1 - (t.val + 1) % (n + 1))) =
                  k.val + ((t.val + 1) / (n + 1) + 1) * (n + 1) := by
                have := Nat.div_add_mod (t.val + 1) (n + 1)
                rw [Nat.mul_comm] at this
                rw [Nat.add_mul, one_mul]; omega
              rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt] }
        rw [Fintype.sum_equiv rot (fun r ↦ (li r).val + 1) (fun r ↦ (l r).val + 1)
          (fun r ↦ by rw [hli_eq r]; rfl)]
      have hcyci_conj : cyclicProd s i = Sm.conj (hm := hm) (pi ⟨0, by omega⟩) := by
        rw [hprodi]
        unfold Sm.conj
        congr 1
        apply Fin.ext
        dsimp only
        rw [hsum_li]
        have hge : ¬(L < m) := by
          obtain ⟨q, hq⟩ := hdvd_L
          have hq_pos : 1 ≤ q := by
            by_contra h0
            have hq0 : q = 0 := by omega
            rw [hq0, mul_zero] at hq
            omega
          have : m * 1 ≤ m * q := Nat.mul_le_mul_left m hq_pos
          omega
        simp [smReduceLen, hge, Nat.mod_eq_zero_of_dvd hdvd_L]
      have hprod_ne : s i * omegaPow (cyclicProd s i) ≠ 0 := hzero i
      have hom_eq := omegaPow_eq_self_of_isIdempotentElem
        (sm_conj_isIdempotentElem (hm := hm) (pi ⟨0, by omega⟩))
      rw [hcyci_conj, hom_eq, hsi] at hprod_ne
      have hmatch_i : ((p t).val + ((l t).val + 1)) % m = (pi ⟨0, by omega⟩).val := by
        by_contra hnm
        apply hprod_ne
        change Sm.mul (.fac _ _) (.fac _ _) = .zero
        simp only [Sm.mul, hnm, ↓reduceIte]
      refine ⟨i, ?_⟩
      rw [hsi, hcyci_conj, omegaPow_eq_self_of_isIdempotentElem (sm_conj_isIdempotentElem _)]
      change Sm.le (.fac (p t) (l t)) (Sm.mul (.fac (p t) (l t)) (.fac (pi ⟨0, by omega⟩) _))
      simp only [Sm.mul, hmatch_i, ↓reduceIte]
      by_cases hlt_m : (l t).val + 1 < m
      · right; right
        have hr : smReduceLen m ((l t).val + 1 + (m - 1 + 1)) = m + ((l t).val + 1) := by
          rw [smReduceLen_eq_self (by omega)]
          omega
        refine ⟨p t, l t, _, rfl, rfl, ht_pos, hlt_m, ?_⟩
        dsimp only; omega
      · left
        congr 1
        apply Fin.ext
        dsimp only
        have hr : smReduceLen m ((l t).val + 1 + (m - 1 + 1)) = (l t).val + 1 := by
          rw [Nat.sub_add_cancel (by omega)]
          unfold smReduceLen
          have hge : ¬((l t).val + 1 + m < m) := by omega
          simp only [hge, ↓reduceIte, Nat.add_mod_right]
          have hmod : ((l t).val + 1) % m = (l t).val + 1 - m := by
            have h1 : (l t).val + 1 = ((l t).val + 1 - m) + 1 * m := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        omega

/-- Every `S_m` (`m ≥ 2`) is not congenial (`main.tex:1115-1116`). -/
theorem sm_not_isCongenial (m : ℕ) (hm : 2 ≤ m) : ¬IsCongenial (Sm m hm) := by
  intro hcong
  have hcond := (isCongenial_iff_forall_cyclic_omegaPow (S := Sm m hm)).mp hcong (m - 1)
  have hndvd := (sm_cyclicOmegaCond_iff_not_dvd m hm (m - 1)).mp hcond
  have hm1 : m - 1 + 1 = m := by omega
  exact hndvd (hm1 ▸ dvd_refl m)

/-- **Appendix Consequence (`main.tex:748-750`, `main.tex:1115-1116`)**: no uniform finite bound
`N` on the tuple length in Corollary `cor:pologrupove` suffices to characterize congeniality. -/
theorem no_uniform_bound_for_cor_pologrupove (N : ℕ) :
    ∃ (m : ℕ) (hm : 2 ≤ m),
      (∀ n : ℕ, n + 1 ≤ N → ∀ s : Fin (n + 1) → Sm m hm,
        ∃ i : Fin (n + 1), s i ≤ s i * omegaPow (cyclicProd s i)) ∧
      ¬IsCongenial (Sm m hm) := by
  refine ⟨max 2 (N + 1), le_max_left 2 (N + 1), ?_, sm_not_isCongenial _ _⟩
  intro n hn
  rw [sm_cyclicOmegaCond_iff_not_dvd]
  intro hdvd
  have hle : max 2 (N + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
  omega

/-- Literal order definition at `main.tex:1086-1093`, which inadvertently writes "length smaller
than `2m - 1`" (excluding factors of maximal length `2m - 1`). -/
@[expose] def smLiteralLe {m : ℕ} {hm : 2 ≤ m} (x y : Sm m hm) : Prop :=
  x = y ∨ y = .zero ∨
    ∃ (s : Fin m) (l₁ l₂ : Fin (2 * m - 1)),
      x = .fac s l₁ ∧ y = .fac s l₂ ∧
      l₁.val + 1 < 2 * m - 1 ∧ l₂.val + 1 < 2 * m - 1 ∧
      0 < l₁.val ∧ l₁.val + 1 < m ∧ l₂.val = m + l₁.val

/-- **Case-1 counterexample to literal `main.tex:1086`** (stability failure at `m = 4`): with the
strict bound `|y| < 2m - 1`, `a₁a₂ ≤ a₁a₂a₃a₄a₁a₂` holds (lengths `2, 6 < 7`), yet right
multiplication by `a₃` yields `a₁a₂a₃` and `a₁a₂a₃a₄a₁a₂a₃` (length `7 ≮ 7`), breaking
right-monotonicity. -/
theorem sm_literal_order_not_mulRightMono :
    ∃ x y z : Sm 4 (by decide), smLiteralLe x y ∧ ¬smLiteralLe (x * z) (y * z) := by
  let x : Sm 4 (by decide) := .fac 0 ⟨1, by decide⟩
  let y : Sm 4 (by decide) := .fac 0 ⟨5, by decide⟩
  let z : Sm 4 (by decide) := .fac 2 ⟨0, by decide⟩
  refine ⟨x, y, z, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨0, ⟨1, by decide⟩, ⟨5, by decide⟩, rfl, rfl, by decide, by decide,
      by decide, by decide, rfl⟩)
  · have hxz : x * z = .fac 0 ⟨2, by decide⟩ := rfl
    have hyz : y * z = .fac 0 ⟨6, by decide⟩ := rfl
    rw [hxz, hyz]
    rintro (h | h | ⟨_, _, _, _, h2, _, hlt, _, _, _⟩)
    · simp at h
    · simp at h
    · cases h2; exact absurd hlt (by decide)

/-- **Case-1 counterexample to literal `main.tex:1086`** (`(eq:pologrupaSm)` failure at `m = 3,
n = 2`): with the strict bound `|y| < 2m - 1 = 5`, the pair `(a₁a₂, a₃)` violates
`(eq:pologrupaSm)` even though `3 ∤ 2`. -/
theorem sm_literal_order_fails_eq_pologrupaSm :
    ∃ s : Fin 2 → Sm 3 (by decide),
      ∀ i : Fin 2, ¬smLiteralLe (s i) (s i * omegaPow (cyclicProd s i)) := by
  let s : Fin 2 → Sm 3 (by decide) := fun
    | ⟨0, _⟩ => .fac 0 ⟨1, by decide⟩
    | ⟨1, _⟩ => .fac 2 ⟨0, by decide⟩
  refine ⟨s, fun i ↦ ?_⟩
  match i with
  | ⟨0, _⟩ =>
    have hcyc : cyclicProd s 0 = Sm.conj (hm := by decide) (2 : Fin 3) := by
      rw [cyclicProd_two_zero]; rfl
    change ¬smLiteralLe (s 0) (s 0 * omegaPow (cyclicProd s 0))
    rw [hcyc, omegaPow_eq_self_of_isIdempotentElem (sm_conj_isIdempotentElem _)]
    have hprod : s 0 * Sm.conj (2 : Fin 3) = .fac 0 ⟨4, by decide⟩ := rfl
    rw [hprod]
    rintro (h | h | ⟨_, _, _, _, h2, _, hlt, _, _, _⟩)
    · simp [s] at h
    · simp at h
    · cases h2; exact absurd hlt (by decide)
  | ⟨1, _⟩ =>
    have hcyc : cyclicProd s 1 = Sm.conj (hm := by decide) (0 : Fin 3) := by
      rw [cyclicProd_two_one]; rfl
    change ¬smLiteralLe (s 1) (s 1 * omegaPow (cyclicProd s 1))
    rw [hcyc, omegaPow_eq_self_of_isIdempotentElem (sm_conj_isIdempotentElem _)]
    have hprod : s 1 * Sm.conj (0 : Fin 3) = .fac 2 ⟨3, by decide⟩ := rfl
    rw [hprod]
    rintro (h | h | ⟨_, _, _, h1, _, _, _, hpos, _, _⟩)
    · simp [s] at h
    · simp at h
    · change Sm.fac 2 ⟨0, by decide⟩ = Sm.fac _ _ at h1
      injection h1 with _ h1'
      rw [← h1'] at hpos
      exact absurd hpos (by decide)

end SequenceSm

end Papers.arxiv_2203_06535
