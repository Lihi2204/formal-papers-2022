module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem: II", arXiv:2203.16469, https://arxiv.org/abs/2203.16469. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16469.Defs
public import Papers.arxiv_2203_16469.ThreeSquaresAutomaton

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Gaps and Runs in $S$ and $\bar{S}$

This module formalizes Section 3 of Rob Burns, *Factorials and Legendre's three-square
theorem: II* (`arXiv:2203.16469`), classifying all gap sizes in $S$ and $\bar{S}$, all run
lengths in $\bar{S}$, the first occurrences of the two last-appearing gaps $42$ and $33$ in
$\bar{S}$, and the universal upper bound $42$ on gaps in every fiber $\bar{S}_{(x,y,z)}$.

## Main declarations

- `Papers.arxiv_2203_16469.sGapSet`, `Papers.arxiv_2203_16469.sbarGapSet`:
  the finite sets of gap lengths $\{1, 2, 3, 4\}$ and
  $\{1, \dots, 23, 25, 26, 28, 30, 31, 33, 34, 35, 37, 38, 42\}$.
- `Papers.arxiv_2203_16469.blockState`, `Papers.arxiv_2203_16469.blockTheta`,
  `Papers.arxiv_2203_16469.Theta_mul_64_add`, `Papers.arxiv_2203_16469.validBlockStep`,
  `Papers.arxiv_2203_16469.validBlockStep_succ`:
  the length-$64$ block decomposition of $\Theta(n)$ into $32$ block states and $128$ valid
  consecutive block-state transitions.
- `Papers.arxiv_2203_16469.isGap_s_iff`, `Papers.arxiv_2203_16469.isGap_sbar_iff`,
  `Papers.arxiv_2203_16469.isRun_sbar_iff`:
  complete classification of gaps in $S$, gaps in $\bar{S}$, and runs in $\bar{S}$.
- `Papers.arxiv_2203_16469.gap_42_starts_at_23268`,
  `Papers.arxiv_2203_16469.gap_33_starts_at_153828`,
  `Papers.arxiv_2203_16469.digits_two_153828`,
  `Papers.arxiv_2203_16469.first_gap_42_eq_23268`,
  `Papers.arxiv_2203_16469.first_gap_33_eq_153828`,
  `Papers.arxiv_2203_16469.forall_other_sbar_gap_occurs_before_23268`,
  `Papers.arxiv_2203_16469.isGap_sbarTriple_le_42`:
  first-occurrence properties for the gaps $42$ and $33$ and the bound $\le 42$ on all fibers
  $\bar{S}_{(x,y,z)}$.

## Source correspondence

- `factorial-Part2.tex`:
  - : `isRun_sbar_iff`.
  - : `sGapSet`, `sbarGapSet`, `isGap_s_iff`, `isGap_sbar_iff`.
  - Remark following : `gap_42_starts_at_23268`, `gap_33_starts_at_153828`,
    `digits_two_153828`, `first_gap_42_eq_23268`, `first_gap_33_eq_153828`,
    `forall_other_sbar_gap_occurs_before_23268`, `isGap_sbarTriple_le_42`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_16469

/-! ### Explicit gap sets -/

section GapSets

/-- The finite set of gap lengths occurring in $S$. -/
def sGapSet : Finset ℕ :=
  {1, 2, 3, 4}

/-- Defining formula for `sGapSet`. -/
theorem sGapSet_def : sGapSet = {1, 2, 3, 4} := by
  rfl

/-- The finite set of gap lengths occurring in $\bar{S}$. -/
def sbarGapSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    25, 26, 28, 30, 31, 33, 34, 35, 37, 38, 42}

/-- Defining formula for `sbarGapSet`. -/
theorem sbarGapSet_def :
    sbarGapSet =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
        25, 26, 28, 30, 31, 33, 34, 35, 37, 38, 42} := by
  rfl

end GapSets

/-! ### Length-64 block decomposition and 128-pair transition rule -/

section BlockDecomposition

/-- Conversion of a Boolean parity triple to $(\mathbb{Z}/2\mathbb{Z})^3$. -/
def boolTripleToZMod2 (t : Bool × Bool × Bool) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (boolToZMod2 t.1, boolToZMod2 t.2.1, boolToZMod2 t.2.2)

/-- Defining formula for `boolTripleToZMod2`. -/
theorem boolTripleToZMod2_def (t : Bool × Bool × Bool) :
    boolTripleToZMod2 t = (boolToZMod2 t.1, boolToZMod2 t.2.1, boolToZMod2 t.2.2) := by
  rfl

private lemma boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [boolToZMod2_def] at h
  · simp [boolToZMod2_def] at h
  · rfl

private lemma boolToZMod2_surjective : Function.Surjective boolToZMod2 := by
  intro z
  fin_cases z
  · exact ⟨false, by rw [boolToZMod2_def]; rfl⟩
  · exact ⟨true, by rw [boolToZMod2_def]; rfl⟩

/-- `boolTripleToZMod2` is injective. -/
theorem boolTripleToZMod2_injective : Function.Injective boolTripleToZMod2 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  rw [boolTripleToZMod2_def, boolTripleToZMod2_def, Prod.mk.injEq, Prod.mk.injEq] at h
  exact Prod.ext (boolToZMod2_injective h.1)
    (Prod.ext (boolToZMod2_injective h.2.1) (boolToZMod2_injective h.2.2))

/-- `boolTripleToZMod2` is surjective. -/
theorem boolTripleToZMod2_surjective : Function.Surjective boolTripleToZMod2 := by
  rintro ⟨z1, z2, z3⟩
  obtain ⟨b1, rfl⟩ := boolToZMod2_surjective z1
  obtain ⟨b2, rfl⟩ := boolToZMod2_surjective z2
  obtain ⟨b3, rfl⟩ := boolToZMod2_surjective z3
  exact ⟨(b1, b2, b3), rfl⟩

private lemma natCast_zmod2_eq_bool (k : ℕ) : (k : ZMod 2) = boolToZMod2 (k % 2 == 1) := by
  have hk : k % 2 < 2 := Nat.mod_lt k (by decide)
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hcast : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2, Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add]
  rw [hcast, boolToZMod2_def]
  interval_cases (k % 2) <;> decide

private lemma bool_parity_add (a b : ℕ) :
    ((a + b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
  have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
  rw [hmod]
  interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide

private lemma parity_succ_eq_not (n : ℕ) : ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
  have hn : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hmod : (n + 1) % 2 = (n % 2 + 1) % 2 := by omega
  rw [hmod]
  interval_cases (n % 2) <;> decide

private lemma isWin34_eq_ite (w : ℕ) :
    ((if w = 3 ∨ w = 4 then 1 else 0) % 2 == 1) = (w == 3 || w == 4) := by
  by_cases h : w = 3 ∨ w = 4
  · rcases h with rfl | rfl <;> decide
  · have h3 : (w == 3) = false := beq_false_of_ne fun h3 ↦ h (Or.inl h3)
    have h4 : (w == 4) = false := beq_false_of_ne fun h4 ↦ h (Or.inr h4)
    simp only [h, ↓reduceIte, h3, h4, Bool.or_self]
    rfl

private lemma isWin56_eq_ite (w : ℕ) :
    ((if w = 5 ∨ w = 6 then 1 else 0) % 2 == 1) = (w == 5 || w == 6) := by
  by_cases h : w = 5 ∨ w = 6
  · rcases h with rfl | rfl <;> decide
  · have h5 : (w == 5) = false := beq_false_of_ne fun h5 ↦ h (Or.inl h5)
    have h6 : (w == 6) = false := beq_false_of_ne fun h6 ↦ h (Or.inr h6)
    simp only [h, ↓reduceIte, h5, h6, Bool.or_self]
    rfl

/-- State summarizing a length-$64$ block $[64m, 64m + 64)$: the parities of $m + \gamma(m)$,
$\alpha_3(m)$, $\alpha_5(m)$, and the residue $m \bmod 4$. -/
def blockState (m : ℕ) : Bool × Bool × Bool × Fin 4 :=
  ((m + gamma m) % 2 == 1, alpha3 m % 2 == 1, alpha5 m % 2 == 1, Fin.ofNat 4 m)

/-- Defining formula for `blockState`. -/
theorem blockState_def (m : ℕ) :
    blockState m =
      ((m + gamma m) % 2 == 1, alpha3 m % 2 == 1, alpha5 m % 2 == 1, Fin.ofNat 4 m) := by
  rfl

/-- Computable parity triple $\Theta(64m + u)$ as a function of `blockState m` and offset
$u \in \mathrm{Fin}\, 64$. -/
def blockTheta (st : Bool × Bool × Bool × Fin 4) (u : Fin 64) : Bool × Bool × Bool :=
  let (g, a3, a5, r) := st
  let uv := u.val
  let rv := r.val
  let dg := (uv / 2 + uv / 4 + uv / 8 + uv / 16 + uv / 32) % 2 == 1
  let w0 := uv % 8
  let w1 := (uv / 2) % 8
  let w2 := (uv / 4) % 8
  let w3 := (uv / 8) % 8
  let w4 := (4 * rv + uv / 16) % 8
  let w5 := (2 * rv + uv / 32) % 8
  let p34 := fun w ↦ w == 3 || w == 4
  let p56 := fun w ↦ w == 5 || w == 6
  let da3 := xor (p34 w0) (xor (p34 w1) (xor (p34 w2) (xor (p34 w3) (xor (p34 w4) (p34 w5)))))
  let da5 := xor (p56 w0) (xor (p56 w1) (xor (p56 w2) (xor (p56 w3) (xor (p56 w4) (p56 w5)))))
  (xor g dg, xor a3 da3, xor a5 da5)

/-- Defining formula for `blockTheta`. -/
theorem blockTheta_def (g a3 a5 : Bool) (r : Fin 4) (u : Fin 64) :
    blockTheta (g, a3, a5, r) u =
      let uv := u.val
      let rv := r.val
      let dg := (uv / 2 + uv / 4 + uv / 8 + uv / 16 + uv / 32) % 2 == 1
      let w0 := uv % 8
      let w1 := (uv / 2) % 8
      let w2 := (uv / 4) % 8
      let w3 := (uv / 8) % 8
      let w4 := (4 * rv + uv / 16) % 8
      let w5 := (2 * rv + uv / 32) % 8
      let p34 := fun w ↦ w == 3 || w == 4
      let p56 := fun w ↦ w == 5 || w == 6
      let da3 :=
        xor (p34 w0) (xor (p34 w1) (xor (p34 w2) (xor (p34 w3) (xor (p34 w4) (p34 w5)))))
      let da5 :=
        xor (p56 w0) (xor (p56 w1) (xor (p56 w2) (xor (p56 w3) (xor (p56 w4) (p56 w5)))))
      (xor g dg, xor a3 da3, xor a5 da5) := by
  rfl

private lemma gamma_lt_64 {u : ℕ} (hu : u < 64) :
    gamma u = u / 2 + u / 4 + u / 8 + u / 16 + u / 32 := by
  have h1 := gamma_eq_div_two_add u
  have h2 := gamma_eq_div_two_add (u / 2)
  have h3 := gamma_eq_div_two_add (u / 4)
  have h4 := gamma_eq_div_two_add (u / 8)
  have h5 := gamma_eq_div_two_add (u / 16)
  rw [show u / 2 / 2 = u / 4 by omega] at h2
  rw [show u / 4 / 2 = u / 8 by omega] at h3
  rw [show u / 8 / 2 = u / 16 by omega] at h4
  rw [show u / 16 / 2 = u / 32 by omega] at h5
  have hd5 : u / 32 < 2 := by omega
  have hg5 : gamma (u / 32) = 0 := by interval_cases (u / 32) <;> simp
  omega

private lemma bool_xor_rev6 (a b0 b1 b2 b3 b4 b5 : Bool) :
    xor (xor (xor (xor (xor (xor a b5) b4) b3) b2) b1) b0 =
      xor a (xor b0 (xor b1 (xor b2 (xor b3 (xor b4 b5))))) := by
  cases a <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private lemma winCount_mul_64_add_mod2 {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    {pB : ℕ → Bool}
    (hstep : ∀ n, f n = f (n / 2) + if P (n % 8) then 1 else 0)
    (hpB : ∀ w, ((if P w then 1 else 0) % 2 == 1) = pB w)
    (m : ℕ) (u : Fin 64) :
    (f (64 * m + u.val) % 2 == 1) =
      xor (f m % 2 == 1)
        (xor (pB (u.val % 8)) (xor (pB ((u.val / 2) % 8))
          (xor (pB ((u.val / 4) % 8)) (xor (pB ((u.val / 8) % 8))
            (xor (pB ((4 * (m % 4) + u.val / 16) % 8))
              (pB ((2 * (m % 4) + u.val / 32) % 8))))))) := by
  have hu : u.val < 64 := u.isLt
  have h0 := hstep (64 * m + u.val)
  have h1 := hstep (32 * m + u.val / 2)
  have h2 := hstep (16 * m + u.val / 4)
  have h3 := hstep (8 * m + u.val / 8)
  have h4 := hstep (4 * m + u.val / 16)
  have h5 := hstep (2 * m + u.val / 32)
  rw [show (64 * m + u.val) / 2 = 32 * m + u.val / 2 by omega,
    show (64 * m + u.val) % 8 = u.val % 8 by omega] at h0
  rw [show (32 * m + u.val / 2) / 2 = 16 * m + u.val / 4 by omega,
    show (32 * m + u.val / 2) % 8 = (u.val / 2) % 8 by omega] at h1
  rw [show (16 * m + u.val / 4) / 2 = 8 * m + u.val / 8 by omega,
    show (16 * m + u.val / 4) % 8 = (u.val / 4) % 8 by omega] at h2
  rw [show (8 * m + u.val / 8) / 2 = 4 * m + u.val / 16 by omega,
    show (8 * m + u.val / 8) % 8 = (u.val / 8) % 8 by omega] at h3
  rw [show (4 * m + u.val / 16) / 2 = 2 * m + u.val / 32 by omega,
    show (4 * m + u.val / 16) % 8 = (4 * (m % 4) + u.val / 16) % 8 by omega] at h4
  rw [show (2 * m + u.val / 32) / 2 = m by omega,
    show (2 * m + u.val / 32) % 8 = (2 * (m % 4) + u.val / 32) % 8 by omega] at h5
  rw [h0, h1, h2, h3, h4, h5]
  simp only [bool_parity_add, hpB]
  exact bool_xor_rev6 _ _ _ _ _ _ _

/-- Exact length-$64$ block evaluation formula for $\Theta$. -/
theorem Theta_mul_64_add (m : ℕ) (u : Fin 64) :
    Theta (64 * m + u.val) = boolTripleToZMod2 (blockTheta (blockState m) u) := by
  rw [Theta_def, boolTripleToZMod2_def, blockState_def, blockTheta_def]
  simp only [natCast_zmod2_eq_bool]
  have hg : (gamma (64 * m + u.val) % 2 == 1) =
      xor ((m + gamma m) % 2 == 1)
        ((u.val / 2 + u.val / 4 + u.val / 8 + u.val / 16 + u.val / 32) % 2 == 1) := by
    have h64 : 64 * m + u.val = m * 2 ^ 6 + u.val := by ring
    have hult : u.val < 2 ^ 6 := by have := u.isLt; omega
    rw [h64, gamma_mul_two_pow_add m 6 u.val hult, gamma_mul_two_pow m 6, gamma_lt_64 u.isLt]
    have hmod : (u.val / 2 + u.val / 4 + u.val / 8 + u.val / 16 + u.val / 32 +
        (m * (2 ^ 6 - 1) + gamma m)) % 2 =
        ((m + gamma m) + (u.val / 2 + u.val / 4 + u.val / 8 + u.val / 16 + u.val / 32)) % 2 := by
      omega
    rw [hmod, bool_parity_add]
  have ha3 := winCount_mul_64_add_mod2 alpha3_eq_div_two_add isWin34_eq_ite m u
  have ha5 := winCount_mul_64_add_mod2 alpha5_eq_div_two_add isWin56_eq_ite m u
  rw [hg, ha3, ha5]
  rfl

/-- Admissibility relation for consecutive length-$64$ block states
`(blockState m, blockState (m + 1))`. -/
def validBlockStep (st0 st1 : Bool × Bool × Bool × Fin 4) : Bool :=
  let (g0, a30, a50, r0) := st0
  let (g1, a31, a51, r1) := st1
  match r0.val with
  | 0 => r1 == 1 && g1 == !g0 && (xor a30 a31 == xor a50 a51)
  | 1 => r1 == 2 && g1 == g0
  | 2 => r1 == 3 && g1 == !g0 && (xor a30 a31 == !(xor a50 a51))
  | _ => r1 == 0

/-- Defining formula for `validBlockStep`. -/
theorem validBlockStep_def (g0 a30 a50 g1 a31 a51 : Bool) (r0 r1 : Fin 4) :
    validBlockStep (g0, a30, a50, r0) (g1, a31, a51, r1) =
      match r0.val with
      | 0 => r1 == 1 && g1 == !g0 && (xor a30 a31 == xor a50 a51)
      | 1 => r1 == 2 && g1 == g0
      | 2 => r1 == 3 && g1 == !g0 && (xor a30 a31 == !(xor a50 a51))
      | _ => r1 == 0 := by
  rfl

/-- Every consecutive pair `(blockState m, blockState (m + 1))` satisfies `validBlockStep`. -/
theorem validBlockStep_succ (m : ℕ) :
    validBlockStep (blockState m) (blockState (m + 1)) = true := by
  rw [blockState_def, blockState_def, validBlockStep_def]
  simp only [Fin.val_ofNat]
  have hm4 : m % 4 < 4 := Nat.mod_lt m (by decide)
  set q := m / 4
  have hmq : m = 4 * q + m % 4 := by omega
  interval_cases hr : m % 4
  · have hm : m = 4 * q := by omega
    have hr1 : Fin.ofNat 4 (m + 1) = (1 : Fin 4) := by ext; simp [hm]
    have hg : gamma (m + 1) = gamma m := by
      rw [hm, show 4 * q = 2 * (2 * q) by ring, gamma_two_mul, gamma_two_mul_add_one]
    have ha3_0 := alpha3_eq_div_two_add m
    have ha3_1 := alpha3_eq_div_two_add (m + 1)
    have ha5_0 := alpha5_eq_div_two_add m
    have ha5_1 := alpha5_eq_div_two_add (m + 1)
    rw [show m / 2 = 2 * q by omega] at ha3_0 ha5_0
    rw [show (m + 1) / 2 = 2 * q by omega] at ha3_1 ha5_1
    have hg1 : ((m + 1 + gamma (m + 1)) % 2 == 1) = !((m + gamma m) % 2 == 1) := by
      rw [hg, show m + 1 + gamma m = (m + gamma m) + 1 by omega, parity_succ_eq_not]
    have hq2 : q % 2 < 2 := Nat.mod_lt q (by decide)
    rw [hr1, hg1, ha3_0, ha3_1, ha5_0, ha5_1]
    simp only [beq_self_eq_true, Bool.true_and, bool_parity_add, isWin34_eq_ite, isWin56_eq_ite]
    interval_cases hq : q % 2
    · rw [show m % 8 = 0 by omega, show (m + 1) % 8 = 1 by omega]
      cases (alpha3 (2 * q) % 2 == 1) <;> cases (alpha5 (2 * q) % 2 == 1) <;> rfl
    · rw [show m % 8 = 4 by omega, show (m + 1) % 8 = 5 by omega]
      cases (alpha3 (2 * q) % 2 == 1) <;> cases (alpha5 (2 * q) % 2 == 1) <;> rfl
  · have hm : m = 4 * q + 1 := by omega
    have hr1 : Fin.ofNat 4 (m + 1) = (2 : Fin 4) := by
      ext; simp only [Fin.val_ofNat, hm]; omega
    have hg : gamma (m + 1) = gamma m + 1 := by
      rw [hm, show 4 * q + 1 = 2 * (2 * q) + 1 by ring,
        show 2 * (2 * q) + 1 + 1 = 2 * (2 * q + 1) by ring,
        gamma_two_mul_add_one, gamma_two_mul, gamma_two_mul, gamma_two_mul_add_one]
      omega
    have hg1 : ((m + 1 + gamma (m + 1)) % 2 == 1) = ((m + gamma m) % 2 == 1) := by
      rw [hg, show (m + 1 + (gamma m + 1)) % 2 = (m + gamma m) % 2 by omega]
    rw [hr1, hg1]
    simp
  · have hm : m = 4 * q + 2 := by omega
    have hr1 : Fin.ofNat 4 (m + 1) = (3 : Fin 4) := by
      ext; simp only [Fin.val_ofNat, hm]; omega
    have hg : gamma (m + 1) = gamma m := by
      rw [hm, show 4 * q + 2 = 2 * (2 * q + 1) by ring, gamma_two_mul, gamma_two_mul_add_one]
    have ha3_0 := alpha3_eq_div_two_add m
    have ha3_1 := alpha3_eq_div_two_add (m + 1)
    have ha5_0 := alpha5_eq_div_two_add m
    have ha5_1 := alpha5_eq_div_two_add (m + 1)
    rw [show m / 2 = 2 * q + 1 by omega] at ha3_0 ha5_0
    rw [show (m + 1) / 2 = 2 * q + 1 by omega] at ha3_1 ha5_1
    have hg1 : ((m + 1 + gamma (m + 1)) % 2 == 1) = !((m + gamma m) % 2 == 1) := by
      rw [hg, show m + 1 + gamma m = (m + gamma m) + 1 by omega, parity_succ_eq_not]
    have hq2 : q % 2 < 2 := Nat.mod_lt q (by decide)
    rw [hr1, hg1, ha3_0, ha3_1, ha5_0, ha5_1]
    simp only [beq_self_eq_true, Bool.true_and, bool_parity_add, isWin34_eq_ite, isWin56_eq_ite]
    interval_cases hq : q % 2
    · rw [show m % 8 = 2 by omega, show (m + 1) % 8 = 3 by omega]
      cases (alpha3 (2 * q + 1) % 2 == 1) <;> cases (alpha5 (2 * q + 1) % 2 == 1) <;> rfl
    · rw [show m % 8 = 6 by omega, show (m + 1) % 8 = 7 by omega]
      cases (alpha3 (2 * q + 1) % 2 == 1) <;> cases (alpha5 (2 * q + 1) % 2 == 1) <;> rfl
  · have hr1 : Fin.ofNat 4 (m + 1) = (0 : Fin 4) := by
      ext; simp only [Fin.val_ofNat, Fin.val_zero]; omega
    rw [hr1]
    rfl

private def xorTriple (s t : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor s.1 t.1, xor s.2.1 t.2.1, xor s.2.2 t.2.2)

private def xorState (s : Bool × Bool × Bool) (st : Bool × Bool × Bool × Fin 4) :
    Bool × Bool × Bool × Fin 4 :=
  (xor s.1 st.1, xor s.2.1 st.2.1, xor s.2.2 st.2.2.1, st.2.2.2)

private lemma blockTheta_eq_xor (g a3 a5 : Bool) (r : Fin 4) (u : Fin 64) :
    blockTheta (g, a3, a5, r) u =
      xorTriple (g, a3, a5) (blockTheta (false, false, false, r) u) := by
  simp only [blockTheta_def, xorTriple, Bool.false_xor]

private lemma blockTheta_xorState (s : Bool × Bool × Bool)
    (st : Bool × Bool × Bool × Fin 4) (u : Fin 64) :
    blockTheta (xorState s st) u = xorTriple s (blockTheta st u) := by
  rcases s with ⟨sg, s3, s5⟩
  rcases st with ⟨g, a3, a5, r⟩
  rw [xorState, blockTheta_eq_xor, blockTheta_eq_xor g a3 a5 r u]
  simp only [xorTriple, Bool.xor_assoc]

private lemma validBlockStep_xorState (s : Bool × Bool × Bool)
    (st0 st1 : Bool × Bool × Bool × Fin 4) :
    validBlockStep (xorState s st0) (xorState s st1) = validBlockStep st0 st1 := by
  rcases s with ⟨sg, s3, s5⟩
  rcases st0 with ⟨g0, a30, a50, r0⟩
  rcases st1 with ⟨g1, a31, a51, r1⟩
  simp only [xorState, validBlockStep_def]
  have h1 : (xor sg g1 == !xor sg g0) = (g1 == !g0) := by
    cases sg <;> cases g0 <;> cases g1 <;> rfl
  have h2 : (xor sg g1 == xor sg g0) = (g1 == g0) := by
    cases sg <;> cases g0 <;> cases g1 <;> rfl
  have h3 : xor (xor s3 a30) (xor s3 a31) = xor a30 a31 := by
    cases s3 <;> cases a30 <;> cases a31 <;> rfl
  have h4 : xor (xor s5 a50) (xor s5 a51) = xor a50 a51 := by
    cases s5 <;> cases a50 <;> cases a51 <;> rfl
  fin_cases r0 <;> simp [h1, h2, h3, h4]

private def mkBaseBlock (r : Fin 4) : ℕ → ℕ → List (Bool × Bool × Bool)
  | 0, _ => []
  | k + 1, i => blockTheta (false, false, false, r) (Fin.ofNat 64 i) :: mkBaseBlock r k (i + 1)

private def baseBlockList (r : Fin 4) : List (Bool × Bool × Bool) :=
  mkBaseBlock r 64 0

private lemma mkBaseBlock_length (r : Fin 4) : ∀ k i, (mkBaseBlock r k i).length = k
  | 0, _ => rfl
  | k + 1, i => by simp [mkBaseBlock, mkBaseBlock_length r k (i + 1)]

private lemma mkBaseBlock_getElem (r : Fin 4) :
    ∀ (k i j : ℕ) (hj : j < (mkBaseBlock r k i).length),
      (mkBaseBlock r k i)[j] = blockTheta (false, false, false, r) (Fin.ofNat 64 (i + j))
  | 0, _, _, hj => by simp [mkBaseBlock] at hj
  | k + 1, i, 0, _ => by simp [mkBaseBlock]
  | k + 1, i, j + 1, hj => by
      simp only [mkBaseBlock, List.getElem_cons_succ]
      rw [mkBaseBlock_getElem r k (i + 1) j (by simpa [mkBaseBlock] using hj)]
      congr 2
      omega

private lemma baseBlockList_length (r : Fin 4) : (baseBlockList r).length = 64 :=
  mkBaseBlock_length r 64 0

private lemma baseBlockList_getElem (r : Fin 4) {j : ℕ} (hj : j < 64) :
    (baseBlockList r)[j]'(by rw [baseBlockList_length]; exact hj) =
      blockTheta (false, false, false, r) ⟨j, hj⟩ :=
  (mkBaseBlock_getElem r 64 0 j (by rw [mkBaseBlock_length]; exact hj)).trans
    (by congr 1; ext; simp [Nat.mod_eq_of_lt hj])

private lemma baseBlockList_hits_all :
    ∀ (r : Fin 4) (t : Bool × Bool × Bool), (baseBlockList r).any (· == t) = true := by
  decide

/-- Every length-$64$ block state attains every Boolean parity triple. -/
theorem exists_blockTheta_eq (st : Bool × Bool × Bool × Fin 4) (t : Bool × Bool × Bool) :
    ∃ u : Fin 64, blockTheta st u = t := by
  rcases st with ⟨g, a3, a5, r⟩
  have h := baseBlockList_hits_all r (xorTriple (g, a3, a5) t)
  rw [List.any_eq_true] at h
  obtain ⟨v, hv, hbeq⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hj64 : j < 64 := by rwa [baseBlockList_length] at hj
  refine ⟨⟨j, hj64⟩, ?_⟩
  have heq : blockTheta (false, false, false, r) ⟨j, hj64⟩ = xorTriple (g, a3, a5) t := by
    rw [← baseBlockList_getElem r hj64]
    exact beq_iff_eq.mp hbeq
  rw [blockTheta_eq_xor, heq]
  rcases t with ⟨t1, t2, t3⟩
  simp only [xorTriple]
  cases g <;> cases a3 <;> cases a5 <;> cases t1 <;> cases t2 <;> cases t3 <;> rfl

/-- Every length-$64$ block $[64m, 64m + 64)$ hits every parity triple in
$(\mathbb{Z}/2\mathbb{Z})^3$. -/
theorem exists_Theta_in_block (m : ℕ) (t : ZMod 2 × ZMod 2 × ZMod 2) :
    ∃ u < 64, Theta (64 * m + u) = t := by
  obtain ⟨tb, rfl⟩ := boolTripleToZMod2_surjective t
  obtain ⟨u, hu⟩ := exists_blockTheta_eq (blockState m) tb
  exact ⟨u.val, u.isLt, by rw [Theta_mul_64_add, hu]⟩

end BlockDecomposition

/-! ### Upper bounds on gaps via the 128 valid consecutive block pairs -/

section UpperBounds

private def inSbarGapSet (g : ℕ) : Bool :=
  (1 ≤ g && g ≤ 23) || g == 25 || g == 26 || g == 28 || g == 30 || g == 31 ||
    g == 33 || g == 34 || g == 35 || g == 37 || g == 38 || g == 42

private lemma inSbarGapSet_iff (g : ℕ) : inSbarGapSet g = true ↔ g ∈ sbarGapSet := by
  rw [sbarGapSet_def]
  unfold inSbarGapSet
  by_cases hg : g ≤ 42
  · interval_cases g <;> decide
  · constructor
    · intro h
      have : g ≤ 42 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        omega
      omega
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega

private def scanBlock (hit : Bool × Bool × Bool → Bool) (Q : ℕ → ℕ → Bool) :
    List (Bool × Bool × Bool) → ℕ → Option ℕ → Option (Option ℕ)
  | [], _, prev => some prev
  | v :: vs, i, prev =>
      if hit v then
        let ok := match prev with
          | none => true
          | some u => if u < 64 then Q u (i - u) else true
        if ok then scanBlock hit Q vs (i + 1) (some i) else none
      else
        scanBlock hit Q vs (i + 1) prev

private lemma scanBlock_sound (hit : Bool × Bool × Bool → Bool) (Q : ℕ → ℕ → Bool)
    (p : ℕ → Bool) :
    ∀ (l : List (Bool × Bool × Bool)) (i : ℕ) (prev prev' : Option ℕ),
      (∀ k (hk : k < l.length), hit l[k] = p (i + k)) →
      scanBlock hit Q l i prev = some prev' →
      (∀ u g : ℕ, u < 64 → 0 < g → u + g < i + l.length →
        (i ≤ u ∨ (u < i ∧ i ≤ u + g ∧ prev = some u)) →
        p u = true → p (u + g) = true →
        (∀ j, 0 < j → j < g → p (u + j) = false) → Q u g = true) ∧
      (∀ u : ℕ, u < i + l.length → (i ≤ u ∨ (u < i ∧ prev = some u)) →
        p u = true → (∀ k, u < k → k < i + l.length → p k = false) → prev' = some u)
  | [], i, prev, prev', _, hscan => by
      simp only [scanBlock, Option.some.injEq] at hscan
      subst hscan
      refine ⟨fun u g _ hg hlt hinv _ _ _ ↦ by simp at hlt; omega, fun u hlt hinv _ _ ↦ ?_⟩
      simp at hlt
      rcases hinv with h | ⟨_, rfl⟩
      · omega
      · rfl
  | v :: vs, i, prev, prev', hget, hscan => by
      have hv : hit v = p i := by
        have h0 := hget 0 (Nat.zero_lt_succ _)
        change hit v = p (i + 0) at h0
        simpa only [add_zero] using h0
      have hget' : ∀ k (hk : k < vs.length), hit vs[k] = p (i + 1 + k) := by
        intro k hk
        have h1 := hget (k + 1) (Nat.succ_lt_succ hk)
        change hit vs[k] = p (i + (k + 1)) at h1
        rwa [show i + (k + 1) = i + 1 + k by omega] at h1
      simp only [scanBlock, hv] at hscan
      have hstep : ∀ ok : Bool,
          (if p i then (if ok then scanBlock hit Q vs (i + 1) (some i) else none)
            else scanBlock hit Q vs (i + 1) prev) = some prev' →
          (p i = true → ok = true) ∧
            scanBlock hit Q vs (i + 1) (if p i then some i else prev) = some prev' := by
        intro ok h
        cases hpi : p i
        · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ⟨False.elim, h⟩
        · cases hok : ok
          · simp [hpi, hok] at h
          · simp only [hpi, hok, ↓reduceIte] at h ⊢
            exact ⟨fun _ ↦ trivial, h⟩
      obtain ⟨hok, hrec⟩ := hstep _ hscan
      obtain ⟨ih1, ih2⟩ := scanBlock_sound hit Q p vs (i + 1) _ prev' hget' hrec
      refine ⟨fun u g hu hg hlt hinv hpu hpug hmid ↦ ?_,
        fun u hlt hinv hpu hnone ↦ ?_⟩
      · have hlt' : u + g < i + 1 + vs.length := by simp only [List.length_cons] at hlt; omega
        rcases hinv with hiu | ⟨hui, hiug, rfl⟩
        · by_cases hlt_u : i < u
          · exact ih1 u g hu hg hlt' (Or.inl (by omega)) hpu hpug hmid
          · have hieq : i = u := by omega
            subst hieq
            simp only [hpu, ↓reduceIte] at ih1
            exact ih1 i g hu hg hlt' (Or.inr ⟨by omega, by omega, rfl⟩) hpu hpug hmid
        · by_cases hlt_ug : i < u + g
          · have hpi : p i = false := by
              have := hmid (i - u) (by omega) (by omega)
              rwa [show u + (i - u) = i by omega] at this
            simp only [hpi, Bool.false_eq_true, ↓reduceIte] at ih1
            exact ih1 u g hu hg hlt' (Or.inr ⟨by omega, by omega, rfl⟩) hpu hpug hmid
          · have hieq : i = u + g := by omega
            subst hieq
            have hq := hok hpug
            simp only [hu, ↓reduceIte, Nat.add_sub_cancel_left] at hq
            exact hq
      · have hlt' : u < i + 1 + vs.length := by simp only [List.length_cons] at hlt; omega
        have hnone' : ∀ k, u < k → k < i + 1 + vs.length → p k = false :=
          fun k h1 h2 ↦ hnone k h1 (by simp only [List.length_cons]; omega)
        rcases hinv with hiu | ⟨hui, rfl⟩
        · by_cases hlt_u : i < u
          · exact ih2 u hlt' (Or.inl (by omega)) hpu hnone'
          · have hieq : i = u := by omega
            subst hieq
            simp only [hpu, ↓reduceIte] at ih2
            exact ih2 i hlt' (Or.inr ⟨by omega, rfl⟩) hpu hnone'
        · have hpi : p i = false := hnone i hui (by simp only [List.length_cons]; omega)
          simp only [hpi, Bool.false_eq_true, ↓reduceIte] at ih2
          exact ih2 u hlt' (Or.inr ⟨by omega, rfl⟩) hpu hnone'

private def checkTwoBlocks (hit0 hit1 : Bool × Bool × Bool → Bool) (Q : ℕ → ℕ → Bool)
    (b0 b1 : List (Bool × Bool × Bool)) : Bool :=
  match scanBlock hit0 Q b0 0 none with
  | none => false
  | some prev => (scanBlock hit1 Q b1 64 prev).isSome

private lemma checkTwoBlocks_sound (hit0 hit1 : Bool × Bool × Bool → Bool) (Q : ℕ → ℕ → Bool)
    (p : ℕ → Bool) {b0 b1 : List (Bool × Bool × Bool)}
    (hb0 : b0.length = 64) (hb1 : b1.length = 64)
    (hget0 : ∀ k (hk : k < 64), hit0 (b0[k]'(hb0 ▸ hk)) = p k)
    (hget1 : ∀ k (hk : k < 64), hit1 (b1[k]'(hb1 ▸ hk)) = p (64 + k))
    (hchk : checkTwoBlocks hit0 hit1 Q b0 b1 = true)
    {u g : ℕ} (hu : u < 64) (hg : 0 < g) (hug : u + g < 128)
    (hpu : p u = true) (hpug : p (u + g) = true)
    (hmid : ∀ j, 0 < j → j < g → p (u + j) = false) : Q u g = true := by
  unfold checkTwoBlocks at hchk
  cases h0 : scanBlock hit0 Q b0 0 none with
  | none => simp [h0] at hchk
  | some prev =>
      simp only [h0, Option.isSome_iff_exists] at hchk
      obtain ⟨prev', h1⟩ := hchk
      obtain ⟨s0a, s0b⟩ := scanBlock_sound hit0 Q p b0 0 none prev
        (fun k hk ↦ by simpa using hget0 k (hb0 ▸ hk)) h0
      obtain ⟨s1a, _⟩ := scanBlock_sound hit1 Q p b1 64 prev prev'
        (fun k hk ↦ hget1 k (hb1 ▸ hk)) h1
      by_cases hlt64 : u + g < 64
      · exact s0a u g hu hg (by omega) (Or.inl (Nat.zero_le u)) hpu hpug hmid
      · have hprev : prev = some u := s0b u (by omega) (Or.inl (Nat.zero_le u)) hpu
          (fun k hk1 hk2 ↦ by
            have := hmid (k - u) (by omega) (by omega)
            rwa [show u + (k - u) = k by omega] at this)
        exact s1a u g hu hg (by omega) (Or.inr ⟨hu, by omega, hprev⟩) hpu hpug hmid

private def checkPairBlocks (b0 b1 : List (Bool × Bool × Bool))
    (st0 st1 : Bool × Bool × Bool × Fin 4) : Bool :=
  let (g0, a30, a50, _) := st0
  let (g1, a31, a51, _) := st1
  let t0 := (g0, a30, !a50)
  let t1 := (g1, a31, !a51)
  let qSBar := fun u g ↦
    inSbarGapSet g &&
      (if g == 42 then
        u == 36 && st0 == (false, false, false, 3) && st1 == (true, true, false, 0)
      else true) &&
      (if g == 33 then
        u == 36 && st0 == (false, false, false, 3) && st1 == (true, false, false, 0)
      else true)
  checkTwoBlocks (· == t0) (· == t1) qSBar b0 b1 &&
    checkTwoBlocks (· != t0) (· != t1) (fun _ g ↦ g ≤ 4) b0 b1

private lemma checkPairProp_r0 :
    ∀ g0 a30 a50 a31 : Bool,
      checkPairBlocks (baseBlockList 0) (baseBlockList 1)
        (g0, a30, a50, 0) (!g0, a31, xor a50 (xor a30 a31), 1) = true := by
  decide

private lemma checkPairProp_r1 :
    ∀ g0 a30 a50 a31 a51 : Bool,
      checkPairBlocks (baseBlockList 1) (baseBlockList 2)
        (g0, a30, a50, 1) (g0, a31, a51, 2) = true := by
  decide

private lemma checkPairProp_r2 :
    ∀ g0 a30 a50 a31 : Bool,
      checkPairBlocks (baseBlockList 2) (baseBlockList 3)
        (g0, a30, a50, 2) (!g0, a31, !(xor a50 (xor a30 a31)), 3) = true := by
  decide

private lemma checkPairProp_r3 :
    ∀ g0 a30 a50 g1 a31 a51 : Bool,
      checkPairBlocks (baseBlockList 3) (baseBlockList 0)
        (g0, a30, a50, 3) (g1, a31, a51, 0) = true := by
  decide

private lemma checkPairProp_of_valid {st0 st1 : Bool × Bool × Bool × Fin 4}
    (hv : validBlockStep st0 st1 = true) :
    checkPairBlocks (baseBlockList st0.2.2.2) (baseBlockList st1.2.2.2) st0 st1 = true := by
  rcases st0 with ⟨g0, a30, a50, r0⟩
  rcases st1 with ⟨g1, a31, a51, r1⟩
  rw [validBlockStep_def] at hv
  fin_cases r0
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨rfl, rfl⟩, ha⟩
    have ha51 : a51 = xor a50 (xor a30 a31) := by
      cases a30 <;> cases a31 <;> cases a50 <;> cases a51 <;> simp_all
    subst ha51
    exact checkPairProp_r0 g0 a30 a50 a31
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨rfl, hg⟩
    subst hg
    exact checkPairProp_r1 g1 a30 a50 a31 a51
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨rfl, rfl⟩, ha⟩
    have ha51 : a51 = !(xor a50 (xor a30 a31)) := by
      cases a30 <;> cases a31 <;> cases a50 <;> cases a51 <;> simp_all
    subst ha51
    exact checkPairProp_r2 g0 a30 a50 a31
  · simp only [beq_iff_eq] at hv
    subst hv
    exact checkPairProp_r3 g0 a30 a50 g1 a31 a51

private def twoBlockTheta (st0 st1 : Bool × Bool × Bool × Fin 4) (k : ℕ) : Bool × Bool × Bool :=
  if h : k < 64 then blockTheta st0 ⟨k, h⟩
  else blockTheta st1 ⟨(k - 64) % 64, Nat.mod_lt _ (by decide)⟩

private lemma Theta_twoBlock {m k : ℕ} (hk : k < 128) :
    Theta (64 * m + k) =
      boolTripleToZMod2 (twoBlockTheta (blockState m) (blockState (m + 1)) k) := by
  unfold twoBlockTheta
  split_ifs with h
  · exact Theta_mul_64_add m ⟨k, h⟩
  · have hk' : k - 64 < 64 := by omega
    have hEq : 64 * m + k = 64 * (m + 1) + (k - 64) := by omega
    rw [hEq, Theta_mul_64_add (m + 1) ⟨k - 64, hk'⟩]
    congr 2; ext; simp [Nat.mod_eq_of_lt hk']

private lemma bool_xor_eq_sbar (g a3 a5 dg da3 da5 : Bool) :
    ((xor g dg, xor a3 da3, xor a5 da5) == (false, false, true)) =
      ((dg, da3, da5) == (g, a3, !a5)) := by
  cases g <;> cases a3 <;> cases a5 <;> cases dg <;> cases da3 <;> cases da5 <;> rfl

private lemma baseBlock_hit_sbar (g a3 a5 : Bool) (r : Fin 4) {k : ℕ} (hk : k < 64) :
    ((baseBlockList r)[k]'(by rw [baseBlockList_length]; exact hk) == (g, a3, !a5)) =
      (blockTheta (g, a3, a5, r) ⟨k, hk⟩ == (false, false, true)) := by
  rw [baseBlockList_getElem r hk, blockTheta_eq_xor g a3 a5 r, xorTriple]
  exact (bool_xor_eq_sbar g a3 a5 _ _ _).symm

private lemma sbar_twoBlock_gap_props {st0 st1 : Bool × Bool × Bool × Fin 4}
    (hv : validBlockStep st0 st1 = true) {u g : ℕ} (hu : u < 64) (hg : 0 < g) (hug : u + g < 128)
    (h0 : twoBlockTheta st0 st1 u = (false, false, true))
    (h1 : twoBlockTheta st0 st1 (u + g) = (false, false, true))
    (hmid : ∀ j, 0 < j → j < g → twoBlockTheta st0 st1 (u + j) ≠ (false, false, true)) :
    g ∈ sbarGapSet ∧
      (g = 42 → u = 36 ∧ st0 = (false, false, false, 3) ∧ st1 = (true, true, false, 0)) ∧
      (g = 33 → u = 36 ∧ st0 = (false, false, false, 3) ∧ st1 = (true, false, false, 0)) := by
  have hchk := checkPairProp_of_valid hv
  rcases st0 with ⟨g0, a30, a50, r0⟩
  rcases st1 with ⟨g1, a31, a51, r1⟩
  unfold checkPairBlocks at hchk
  simp only [Bool.and_eq_true] at hchk
  have hq := checkTwoBlocks_sound (· == (g0, a30, !a50)) (· == (g1, a31, !a51)) _
    (fun k ↦ twoBlockTheta (g0, a30, a50, r0) (g1, a31, a51, r1) k == (false, false, true))
    (baseBlockList_length r0) (baseBlockList_length r1)
    (fun k hk ↦ by
      rw [baseBlock_hit_sbar g0 a30 a50 r0 hk]; unfold twoBlockTheta; simp only [hk, ↓reduceDIte])
    (fun k hk ↦ by
      rw [baseBlock_hit_sbar g1 a31 a51 r1 hk]; unfold twoBlockTheta
      simp only [show ¬ (64 + k < 64) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt hk])
    hchk.1 hu hg hug (beq_iff_eq.mpr h0) (beq_iff_eq.mpr h1)
    (fun j hj0 hjg ↦ beq_false_of_ne (hmid j hj0 hjg))
  simp only [Bool.and_eq_true] at hq
  refine ⟨(inSbarGapSet_iff g).mp hq.1.1, ?_, ?_⟩
  · intro hg42
    have h42 := hq.1.2
    simp only [hg42, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h42
    exact ⟨h42.1.1, h42.1.2, h42.2⟩
  · intro hg33
    have h33 := hq.2
    simp only [hg33, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h33
    exact ⟨h33.1.1, h33.1.2, h33.2⟩

private lemma s_twoBlock_gap_le_4 {st0 st1 : Bool × Bool × Bool × Fin 4}
    (hv : validBlockStep st0 st1 = true) {u g : ℕ} (hu : u < 64) (hg : 0 < g) (hug : u + g < 128)
    (h0 : twoBlockTheta st0 st1 u ≠ (false, false, true))
    (h1 : twoBlockTheta st0 st1 (u + g) ≠ (false, false, true))
    (hmid : ∀ j, 0 < j → j < g → twoBlockTheta st0 st1 (u + j) = (false, false, true)) :
    g ≤ 4 := by
  have hchk := checkPairProp_of_valid hv
  rcases st0 with ⟨g0, a30, a50, r0⟩
  rcases st1 with ⟨g1, a31, a51, r1⟩
  unfold checkPairBlocks at hchk
  simp only [Bool.and_eq_true] at hchk
  have hq := checkTwoBlocks_sound (· != (g0, a30, !a50)) (· != (g1, a31, !a51)) (fun _ g ↦ g ≤ 4)
    (fun k ↦ twoBlockTheta (g0, a30, a50, r0) (g1, a31, a51, r1) k != (false, false, true))
    (baseBlockList_length r0) (baseBlockList_length r1)
    (fun k hk ↦ by
      simp only [bne, baseBlock_hit_sbar g0 a30 a50 r0 hk]
      unfold twoBlockTheta; simp only [hk, ↓reduceDIte])
    (fun k hk ↦ by
      simp only [bne, baseBlock_hit_sbar g1 a31 a51 r1 hk]
      unfold twoBlockTheta
      simp only [show ¬ (64 + k < 64) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt hk])
    hchk.2 hu hg hug (bne_iff_ne.mpr h0) (bne_iff_ne.mpr h1)
    (fun j hj0 hjg ↦ by simp [hmid j hj0 hjg])
  exact of_decide_eq_true hq

private lemma gap_end_lt_128_fiber {t : ZMod 2 × ZMod 2 × ZMod 2} {x g : ℕ}
    (hmid : ∀ j, 0 < j → j < g → x + j ∉ sbarTriple t) :
    x % 64 + g < 128 := by
  obtain ⟨v, hv, htv⟩ := exists_Theta_in_block (x / 64 + 1) t
  by_contra hge
  have hnot := hmid (64 - x % 64 + v) (by omega) (by omega)
  have heq : x + (64 - x % 64 + v) = 64 * (x / 64 + 1) + v := by omega
  rw [mem_sbarTriple_iff, heq] at hnot
  exact hnot htv

private lemma SBar_eq_sbarTriple : SBar = sbarTriple (0, 0, 1) := by
  ext n
  rw [mem_sbarTriple_iff]
  exact mem_sbar_iff_Theta n

/-- Every gap in any fiber $\bar{S}_{(x,y,z)}$ belongs to `sbarGapSet`. -/
theorem isGap_sbarTriple_mem_sbarGapSet {t : ZMod 2 × ZMod 2 × ZMod 2} {g : ℕ}
    (h : IsGap (sbarTriple t) g) : g ∈ sbarGapSet := by
  rw [isGap_iff] at h
  obtain ⟨hg, x, hx0, hxg, hmid⟩ := h
  obtain ⟨tb, rfl⟩ := boolTripleToZMod2_surjective t
  set m := x / 64
  set u := x % 64
  have hu : u < 64 := Nat.mod_lt x (by decide)
  have hug : u + g < 128 := gap_end_lt_128_fiber hmid
  have hxm : x = 64 * m + u := by omega
  set s : Bool × Bool × Bool := (tb.1, tb.2.1, !tb.2.2)
  set st0' := xorState s (blockState m)
  set st1' := xorState s (blockState (m + 1))
  have hv : validBlockStep st0' st1' = true := by
    rw [validBlockStep_xorState]; exact validBlockStep_succ m
  have hshift : ∀ k < 128,
      twoBlockTheta st0' st1' k =
        xorTriple s (twoBlockTheta (blockState m) (blockState (m + 1)) k) := by
    intro k _; unfold twoBlockTheta; split_ifs <;> exact blockTheta_xorState s _ _
  have hiff : ∀ v : Bool × Bool × Bool, xorTriple s v = (false, false, true) ↔ v = tb := by
    rintro ⟨v1, v2, v3⟩; rcases tb with ⟨b1, b2, b3⟩; simp only [s, xorTriple]
    cases b1 <;> cases b2 <;> cases b3 <;> cases v1 <;> cases v2 <;> cases v3 <;> decide
  have hx0' : twoBlockTheta st0' st1' u = (false, false, true) := by
    rw [hshift u (by omega), hiff]
    rw [mem_sbarTriple_iff, hxm, Theta_twoBlock (by omega)] at hx0
    exact boolTripleToZMod2_injective hx0
  have hxg' : twoBlockTheta st0' st1' (u + g) = (false, false, true) := by
    rw [hshift (u + g) hug, hiff]
    rw [mem_sbarTriple_iff, show x + g = 64 * m + (u + g) by omega, Theta_twoBlock hug] at hxg
    exact boolTripleToZMod2_injective hxg
  have hmid' : ∀ j, 0 < j → j < g → twoBlockTheta st0' st1' (u + j) ≠ (false, false, true) := by
    intro j hj0 hjg heq
    rw [hshift (u + j) (by omega), hiff] at heq
    have hnot := hmid j hj0 hjg
    rw [mem_sbarTriple_iff, show x + j = 64 * m + (u + j) by omega,
      Theta_twoBlock (by omega)] at hnot
    exact hnot (congrArg boolTripleToZMod2 heq)
  exact (sbar_twoBlock_gap_props hv hu hg hug hx0' hxg' hmid').1

/-- Every gap in $\bar{S}$ belongs to `sbarGapSet`. -/
theorem isGap_sbar_mem_sbarGapSet {g : ℕ} (h : IsGap SBar g) : g ∈ sbarGapSet := by
  rw [SBar_eq_sbarTriple] at h
  exact isGap_sbarTriple_mem_sbarGapSet h

/-- Every gap in any fiber $\bar{S}_{(x,y,z)}$ has length at most $42$. -/
theorem isGap_sbarTriple_le_42 (t : ZMod 2 × ZMod 2 × ZMod 2) (g : ℕ)
    (h : IsGap (sbarTriple t) g) : g ≤ 42 := by
  have hmem := isGap_sbarTriple_mem_sbarGapSet h
  have hle : ∀ a ∈ sbarGapSet, a ≤ 42 := by decide
  exact hle g hmem

/-- Every gap in $S$ belongs to `sGapSet`. -/
theorem isGap_s_mem_sGapSet {g : ℕ} (h : IsGap S g) : g ∈ sGapSet := by
  rw [isGap_iff] at h
  obtain ⟨hg, x, hx0, hxg, hmid⟩ := h
  set m := x / 64
  set u := x % 64
  have hu : u < 64 := Nat.mod_lt x (by decide)
  have htb01 : boolTripleToZMod2 (false, false, true) = (0, 0, 1) := by
    simp [boolTripleToZMod2_def, boolToZMod2_def]
  have hug : u + g < 128 := by
    obtain ⟨v, hv, htv⟩ := exists_Theta_in_block (m + 1) (0, 0, 0)
    by_contra hge
    have hnot := hmid (64 - u + v) (by omega) (by omega)
    rw [show x + (64 - u + v) = 64 * (m + 1) + v by omega] at hnot
    have hbar := mem_SBar_iff_not_mem_S.mpr hnot
    rw [mem_sbar_iff_Theta, htv] at hbar
    exact (by decide : ((0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) ≠ (0, 0, 1)) hbar
  have hmemS : ∀ k < 128, 64 * m + k ∈ S →
      twoBlockTheta (blockState m) (blockState (m + 1)) k ≠ (false, false, true) := by
    intro k hk hmem heq
    have hbar : 64 * m + k ∈ SBar := by
      rw [mem_sbar_iff_Theta, Theta_twoBlock hk, heq, htb01]
    exact mem_SBar_iff_not_mem_S.mp hbar hmem
  have hnotS : ∀ k < 128, 64 * m + k ∉ S →
      twoBlockTheta (blockState m) (blockState (m + 1)) k = (false, false, true) := by
    intro k hk hmem
    have hbar := (mem_sbar_iff_Theta _).mp (mem_SBar_iff_not_mem_S.mpr hmem)
    rw [Theta_twoBlock hk] at hbar
    exact boolTripleToZMod2_injective (hbar.trans htb01.symm)
  have hg4 := s_twoBlock_gap_le_4 (validBlockStep_succ m) hu hg hug
    (hmemS u (by omega) (by rwa [show 64 * m + u = x by omega]))
    (hmemS (u + g) hug (by rwa [show 64 * m + (u + g) = x + g by omega]))
    (fun j hj0 hjg ↦ hnotS (u + j) (by omega)
      (by rw [show 64 * m + (u + j) = x + j by omega]; exact hmid j hj0 hjg))
  rw [sGapSet_def]
  interval_cases g <;> decide

private lemma sbar_gap_42_or_33_block {x g : ℕ} (hg : 0 < g)
    (hx0 : x ∈ SBar) (hxg : x + g ∈ SBar) (hmid : ∀ j, 0 < j → j < g → x + j ∉ SBar) :
    (g = 42 → x % 64 = 36 ∧ blockState (x / 64) = (false, false, false, 3) ∧
      blockState (x / 64 + 1) = (true, true, false, 0)) ∧
    (g = 33 → x % 64 = 36 ∧ blockState (x / 64) = (false, false, false, 3) ∧
      blockState (x / 64 + 1) = (true, false, false, 0)) := by
  set m := x / 64
  set u := x % 64
  have hu : u < 64 := Nat.mod_lt x (by decide)
  have hug : u + g < 128 := gap_end_lt_128_fiber (SBar_eq_sbarTriple ▸ hmid)
  have htb01 : boolTripleToZMod2 (false, false, true) = (0, 0, 1) := by
    simp [boolTripleToZMod2_def, boolToZMod2_def]
  have hx0' : twoBlockTheta (blockState m) (blockState (m + 1)) u = (false, false, true) := by
    apply boolTripleToZMod2_injective
    rw [htb01, ← Theta_twoBlock (by omega), show 64 * m + u = x by omega]
    exact (mem_sbar_iff_Theta x).mp hx0
  have hxg' :
      twoBlockTheta (blockState m) (blockState (m + 1)) (u + g) = (false, false, true) := by
    apply boolTripleToZMod2_injective
    rw [htb01, ← Theta_twoBlock hug, show 64 * m + (u + g) = x + g by omega]
    exact (mem_sbar_iff_Theta (x + g)).mp hxg
  have hmid' : ∀ j, 0 < j → j < g →
      twoBlockTheta (blockState m) (blockState (m + 1)) (u + j) ≠ (false, false, true) := by
    intro j hj0 hjg heq
    have hbar : x + j ∈ SBar := by
      rw [mem_sbar_iff_Theta, show x + j = 64 * m + (u + j) by omega,
        Theta_twoBlock (by omega), heq, htb01]
    exact hmid j hj0 hjg hbar
  exact (sbar_twoBlock_gap_props (validBlockStep_succ m) hu hg hug hx0' hxg' hmid').2

end UpperBounds

/-! ### Fast binary evaluator, explicit witnesses, and main gap/run classification -/

section LowerBoundsAndMainTheorem

/-- Fuel-bounded structural binary evaluator for the parity triple $\Theta(n)$. -/
def evalThetaFuel : ℕ → ℕ → Bool × Bool × Bool
  | 0, _ => (false, false, false)
  | fuel + 1, n =>
      if n == 0 then (false, false, false)
      else
        let r := evalThetaFuel fuel (n / 2)
        let w := n % 8
        (xor r.1 ((n / 2) % 2 == 1),
          xor r.2.1 (w == 3 || w == 4),
          xor r.2.2 (w == 5 || w == 6))

/-- Fast computable binary evaluator for the parity triple $\Theta(n)$. -/
def evalThetaNat (n : ℕ) : Bool × Bool × Bool :=
  evalThetaFuel n n

/-- Defining formula for `evalThetaNat`. -/
theorem evalThetaNat_def (n : ℕ) : evalThetaNat n = evalThetaFuel n n := by
  rfl

private lemma evalThetaFuel_spec :
    ∀ (fuel n : ℕ), n < 2 ^ fuel →
      evalThetaFuel fuel n = (gamma n % 2 == 1, alpha3 n % 2 == 1, alpha5 n % 2 == 1)
  | 0, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0; simp [evalThetaFuel]
  | fuel + 1, n, hn => by
      rw [evalThetaFuel]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hbeq : (n == 0) = false := beq_false_of_ne hn0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
        rw [evalThetaFuel_spec fuel (n / 2) hhalf, gamma_eq_div_two_add n,
          alpha3_eq_div_two_add n, alpha5_eq_div_two_add n]
        simp only [bool_parity_add, isWin34_eq_ite, isWin56_eq_ite, Prod.mk.injEq, and_true]
        exact Bool.xor_comm _ _

/-- `evalThetaNat` computes the exact parity triple $\Theta(n)$. -/
theorem Theta_eq_evalThetaNat (n : ℕ) : Theta n = boolTripleToZMod2 (evalThetaNat n) := by
  rw [Theta_def, evalThetaNat_def, evalThetaFuel_spec n n Nat.lt_two_pow_self,
    boolTripleToZMod2_def]
  simp only [natCast_zmod2_eq_bool]

/-- Computable Boolean characterization of membership in $\bar{S}$. -/
theorem mem_SBar_iff_evalThetaNat (n : ℕ) : n ∈ SBar ↔ evalThetaNat n = (false, false, true) := by
  rw [mem_sbar_iff_Theta, Theta_eq_evalThetaNat]
  have h001 : (0, 0, 1) = boolTripleToZMod2 (false, false, true) := by
    simp [boolTripleToZMod2_def, boolToZMod2_def]
  rw [h001]
  exact boolTripleToZMod2_injective.eq_iff

/-- Computable Boolean characterization of membership in $S$. -/
theorem mem_S_iff_evalThetaNat (n : ℕ) : n ∈ S ↔ evalThetaNat n ≠ (false, false, true) := by
  rw [← not_iff_not, not_not, ← mem_SBar_iff_not_mem_S]
  exact mem_SBar_iff_evalThetaNat n

private def isSBarBool (n : ℕ) : Bool :=
  evalThetaNat n == (false, false, true)

private def checkGapBool (p : ℕ → Bool) (x g : ℕ) : Bool :=
  decide (0 < g) && p x && p (x + g) && (List.range (g - 1)).all (fun j ↦ !p (x + j + 1))

private lemma checkGapBool_isSBar_at {x g : ℕ} (h : checkGapBool isSBarBool x g = true) :
    0 < g ∧ x ∈ SBar ∧ x + g ∈ SBar ∧ ∀ j, 0 < j → j < g → x + j ∉ SBar := by
  unfold checkGapBool isSBarBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  refine ⟨h.1.1.1, (mem_SBar_iff_evalThetaNat x).mpr h.1.1.2,
    (mem_SBar_iff_evalThetaNat (x + g)).mpr h.1.2, fun j hj0 hjg hbar ↦ ?_⟩
  have hneq := h.2 (j - 1) (by omega)
  rw [show x + (j - 1) + 1 = x + j by omega] at hneq
  exact hneq ((mem_SBar_iff_evalThetaNat (x + j)).mp hbar)

private lemma checkGapBool_isS_at {x g : ℕ}
    (h : checkGapBool (fun n ↦ !isSBarBool n) x g = true) :
    0 < g ∧ x ∈ S ∧ x + g ∈ S ∧ ∀ j, 0 < j → j < g → x + j ∉ S := by
  unfold checkGapBool isSBarBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    Bool.not_not, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  refine ⟨h.1.1.1, (mem_S_iff_evalThetaNat x).mpr h.1.1.2,
    (mem_S_iff_evalThetaNat (x + g)).mpr h.1.2, fun j hj0 hjg hmem ↦ ?_⟩
  have heq := h.2 (j - 1) (by omega)
  rw [show x + (j - 1) + 1 = x + j by omega] at heq
  exact (mem_S_iff_evalThetaNat (x + j)).mp hmem heq

private def sWitnesses : List (ℕ × ℕ) :=
  [(1, 0), (2, 9), (3, 23), (4, 2446)]

private def sbarWitnesses : List (ℕ × ℕ) :=
  [(1, 24), (2, 10), (3, 167), (4, 222), (5, 49), (6, 54), (7, 107), (8, 172),
    (9, 142), (10, 97), (11, 333), (12, 12), (13, 78), (14, 789), (15, 2391),
    (16, 151), (17, 671), (18, 60), (19, 193), (20, 1451), (21, 121), (22, 279),
    (23, 25), (25, 898), (26, 19316), (28, 1892), (30, 1764), (31, 5807),
    (33, 153828), (34, 9572), (35, 612), (37, 4821), (38, 1124), (42, 23268)]

private lemma sWitnesses_ok :
    sWitnesses.all (fun p ↦ checkGapBool (fun n ↦ !isSBarBool n) p.2 p.1) = true := by
  decide

private lemma sbarWitnesses_ok :
    sbarWitnesses.all (fun p ↦ checkGapBool isSBarBool p.2 p.1) = true := by
  decide

private lemma sGapSet_subset_witnesses :
    ∀ g ∈ sGapSet, ∃ p ∈ sWitnesses, p.1 = g := by
  decide

private lemma sbarGapSet_subset_witnesses :
    ∀ g ∈ sbarGapSet, ∃ p ∈ sbarWitnesses, p.1 = g := by
  decide

/-- Complete classification of gap sizes in $S$: a natural number $g$ is a gap in $S$ if and only
if $g \in \{1, 2, 3, 4\}$. -/
theorem isGap_s_iff (g : ℕ) : IsGap S g ↔ g ∈ sGapSet := by
  refine ⟨isGap_s_mem_sGapSet, fun hg ↦ ?_⟩
  obtain ⟨⟨g', x⟩, hx, rfl⟩ := sGapSet_subset_witnesses g hg
  have hchk := List.all_eq_true.mp sWitnesses_ok (g', x) hx
  obtain ⟨hg0, hx0, hxg, hmid⟩ := checkGapBool_isS_at hchk
  rw [isGap_iff]
  exact ⟨hg0, x, hx0, hxg, hmid⟩

/-- Complete classification of gap sizes in $\bar{S}$: a natural number $g$ is a gap in $\bar{S}$
if and only if $g \in \{1, \dots, 23, 25, 26, 28, 30, 31, 33, 34, 35, 37, 38, 42\}$. -/
theorem isGap_sbar_iff (g : ℕ) : IsGap SBar g ↔ g ∈ sbarGapSet := by
  refine ⟨isGap_sbar_mem_sbarGapSet, fun hg ↦ ?_⟩
  obtain ⟨⟨g', x⟩, hx, rfl⟩ := sbarGapSet_subset_witnesses g hg
  have hchk := List.all_eq_true.mp sbarWitnesses_ok (g', x) hx
  obtain ⟨hg0, hx0, hxg, hmid⟩ := checkGapBool_isSBar_at hchk
  rw [isGap_iff]
  exact ⟨hg0, x, hx0, hxg, hmid⟩

/-- Complete classification of maximal run lengths in $\bar{S}$: a natural number $r$ is a run
length in $\bar{S}$ if and only if $r \in \{1, 2, 3\}$. -/
theorem isRun_sbar_iff (r : ℕ) : IsRun SBar r ↔ r ∈ ({1, 2, 3} : Finset ℕ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [isRun_sbar_iff_isGap_s hr, isGap_s_iff, sGapSet_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end LowerBoundsAndMainTheorem

/-! ### Extremal and last-appearing gaps in $\bar{S}$ -/

section ExtremalGaps

/-- A gap of length $42$ in $\bar{S}$ commences at $n = 23268$. -/
theorem gap_42_starts_at_23268 :
    23268 ∈ SBar ∧ 23268 + 42 ∈ SBar ∧ ∀ j, 0 < j → j < 42 → 23268 + j ∉ SBar :=
  (checkGapBool_isSBar_at (by decide : checkGapBool isSBarBool 23268 42 = true)).2

/-- A gap of length $33$ in $\bar{S}$ commences at $n = 153828$. -/
theorem gap_33_starts_at_153828 :
    153828 ∈ SBar ∧ 153828 + 33 ∈ SBar ∧ ∀ j, 0 < j → j < 33 → 153828 + j ∉ SBar :=
  (checkGapBool_isSBar_at (by decide : checkGapBool isSBarBool 153828 33 = true)).2

/-- Binary LSD expansion of $153828 = (100101100011100100)_2$. -/
theorem digits_two_153828 :
    Nat.digits 2 153828 = [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1] := by
  have hval : 153828 =
      Nat.ofDigits 2 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1] := rfl
  rw [hval]
  exact Nat.digits_ofDigits 2 (by decide) _ (by decide) (by decide)

private def evalBlockState (m : ℕ) : Bool × Bool × Bool × Fin 4 :=
  let t := evalThetaNat m
  (xor (m % 2 == 1) t.1, t.2.1, t.2.2, Fin.ofNat 4 m)

private lemma blockState_eq_evalBlockState (m : ℕ) : blockState m = evalBlockState m := by
  rw [blockState_def, evalBlockState, evalThetaNat_def,
    evalThetaFuel_spec m m Nat.lt_two_pow_self, bool_parity_add]

private lemma exists_odd_mul_two_pow :
    ∀ n : ℕ, 0 < n → ∃ c d : ℕ, n = (2 * d + 1) * 2 ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h2 : n % 2 = 0
    · obtain ⟨c, d, hc⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨c + 1, d, ?_⟩
      rw [show n = 2 * (n / 2) by omega, hc, pow_succ]
      ring
    · exact ⟨0, n / 2, by omega⟩

private lemma gamma_carry_step (d : ℕ) :
    ∀ c : ℕ, gamma (d * 2 ^ (c + 1) + 2 ^ c) = gamma (d * 2 ^ (c + 1) + (2 ^ c - 1)) + c
  | 0 => by
      simp only [zero_add, pow_zero, pow_one, Nat.sub_self, add_zero]
      rw [mul_comm d 2, gamma_two_mul_add_one, gamma_two_mul]
  | c + 1 => by
      have hp : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have h1 : d * 2 ^ (c + 2) + 2 ^ (c + 1) = 2 * (d * 2 ^ (c + 1) + 2 ^ c) := by
        rw [pow_succ, pow_succ]; ring
      have h2 : d * 2 ^ (c + 2) + (2 ^ (c + 1) - 1) =
          2 * (d * 2 ^ (c + 1) + (2 ^ c - 1)) + 1 := by
        have hpow1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ']
        have hpow2 : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by rw [pow_succ']
        omega
      rw [h1, h2, gamma_two_mul, gamma_two_mul_add_one, gamma_carry_step d c]
      omega

private lemma winCount_carry_m {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, f n = f (n / 2) + if P (n % 8) then 1 else 0) (h7 : ¬ P 7) (d : ℕ) :
    ∀ k : ℕ, f (d * 2 ^ (k + 3) + (2 ^ (k + 2) - 1)) = f (8 * d + 3)
  | 0 => by congr 1; ring
  | k + 1 => by
      have hp : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ 2 (by decide)
      have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
      have hdiv_eq : d * 2 ^ (k + 4) + (2 ^ (k + 3) - 1) =
          2 * (d * 2 ^ (k + 3) + (2 ^ (k + 2) - 1)) + 1 := by
        have hpow0 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ']
        have hpow1 : d * 2 ^ (k + 4) = 2 * (d * 2 ^ (k + 3)) := by rw [pow_succ']; ring
        omega
      have hmod_eq : d * 2 ^ (k + 4) + (2 ^ (k + 3) - 1) =
          8 * (2 * d * 2 ^ k + 2 ^ k - 1) + 7 := by
        have hpow1 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_succ', h8]; ring
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [hpow1, h8]
        zify [show 1 ≤ 8 * 2 ^ k by omega, show 1 ≤ 2 * d * 2 ^ k + 2 ^ k by omega]
        ring
      rw [hstep, show (d * 2 ^ (k + 4) + (2 ^ (k + 3) - 1)) / 2 =
          d * 2 ^ (k + 3) + (2 ^ (k + 2) - 1) by omega,
        show (d * 2 ^ (k + 4) + (2 ^ (k + 3) - 1)) % 8 = 7 by omega]
      simp only [h7, ↓reduceIte, add_zero]
      exact winCount_carry_m hstep h7 d k

private lemma winCount_carry_succ {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, f n = f (n / 2) + if P (n % 8) then 1 else 0) (h0 : ¬ P 0) (d : ℕ) :
    ∀ k : ℕ, f (d * 2 ^ (k + 3) + 2 ^ (k + 2)) = f (8 * d + 4)
  | 0 => by congr 1; ring
  | k + 1 => by
      have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
      have hdiv_eq : d * 2 ^ (k + 4) + 2 ^ (k + 3) =
          2 * (d * 2 ^ (k + 3) + 2 ^ (k + 2)) := by
        rw [pow_succ', pow_succ']; ring
      have hmod_eq : d * 2 ^ (k + 4) + 2 ^ (k + 3) = 8 * (2 * d * 2 ^ k + 2 ^ k) := by
        rw [pow_succ', h8]; ring
      rw [hstep, show (d * 2 ^ (k + 4) + 2 ^ (k + 3)) / 2 =
          d * 2 ^ (k + 3) + 2 ^ (k + 2) by omega,
        show (d * 2 ^ (k + 4) + 2 ^ (k + 3)) % 8 = 0 by omega]
      simp only [h0, ↓reduceIte, add_zero]
      exact winCount_carry_succ hstep h0 d k

private lemma carry_decomp_of_block3 {m : ℕ} {a31 : Bool}
    (h0 : blockState m = (false, false, false, 3))
    (h1 : blockState (m + 1) = (true, a31, false, 0)) :
    ∃ c d : ℕ, 2 ≤ c ∧ c % 2 = 0 ∧ m + 1 = (2 * d + 1) * 2 ^ c ∧
      (a31 = true → d % 4 = 1) ∧ (a31 = false → d % 4 = 0) := by
  rw [blockState_def, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h0 h1
  have hm4 : m % 4 = 3 := by simpa using congrArg Fin.val h0.2.2.2
  obtain ⟨c, d, hcd⟩ := exists_odd_mul_two_pow (m + 1) (by omega)
  have hc2 : 2 ≤ c := by
    by_contra hlt
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  have hm1_eq : m + 1 = d * 2 ^ (k + 3) + 2 ^ (k + 2) := by rw [hcd, pow_succ']; ring
  have hm_eq : m = d * 2 ^ (k + 3) + (2 ^ (k + 2) - 1) := by
    have hp : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hg : gamma (m + 1) = gamma m + (k + 2) := by
    rw [hm1_eq, hm_eq]; exact gamma_carry_step d (k + 2)
  have hge0 : (m + gamma m) % 2 = 0 := by
    have := h0.1; simp only [beq_eq_false_iff_ne] at this; omega
  have hge1 : (m + 1 + gamma (m + 1)) % 2 = 1 := beq_iff_eq.mp h1.1
  have ha3m : alpha3 m = alpha3 (2 * d) + 1 := by
    rw [hm_eq,
      winCount_carry_m (P := fun w ↦ w = 3 ∨ w = 4) alpha3_eq_div_two_add (by decide) d k,
      alpha3_eq_div_two_add (8 * d + 3), show (8 * d + 3) / 2 = 4 * d + 1 by omega,
      show (8 * d + 3) % 8 = 3 by omega, alpha3_eq_div_two_add (4 * d + 1),
      show (4 * d + 1) / 2 = 2 * d by omega]
    have hnot : ¬ ((4 * d + 1) % 8 = 3 ∨ (4 * d + 1) % 8 = 4) := by omega
    simp only [true_or, ↓reduceIte, hnot, add_zero]
  have ha3s : alpha3 (m + 1) = alpha3 (2 * d + 1) + 1 := by
    rw [hm1_eq,
      winCount_carry_succ (P := fun w ↦ w = 3 ∨ w = 4) alpha3_eq_div_two_add (by decide) d k,
      alpha3_eq_div_two_add (8 * d + 4), show (8 * d + 4) / 2 = 4 * d + 2 by omega,
      show (8 * d + 4) % 8 = 4 by omega, alpha3_eq_div_two_add (4 * d + 2),
      show (4 * d + 2) / 2 = 2 * d + 1 by omega]
    have hnot : ¬ ((4 * d + 2) % 8 = 3 ∨ (4 * d + 2) % 8 = 4) := by omega
    simp only [or_true, ↓reduceIte, hnot, add_zero]
  have ha5m : alpha5 m = alpha5 (2 * d) + if d % 2 = 1 then 1 else 0 := by
    rw [hm_eq,
      winCount_carry_m (P := fun w ↦ w = 5 ∨ w = 6) alpha5_eq_div_two_add (by decide) d k,
      alpha5_eq_div_two_add (8 * d + 3), show (8 * d + 3) / 2 = 4 * d + 1 by omega,
      show (8 * d + 3) % 8 = 3 by omega, alpha5_eq_div_two_add (4 * d + 1),
      show (4 * d + 1) / 2 = 2 * d by omega]
    have hiff : ((4 * d + 1) % 8 = 5 ∨ (4 * d + 1) % 8 = 6) ↔ d % 2 = 1 := by omega
    have h3 : ¬ (3 = 5 ∨ 3 = 6) := by decide
    simp only [h3, ↓reduceIte, add_zero, hiff]
  have ha5s : alpha5 (m + 1) = alpha5 (2 * d + 1) + if d % 2 = 1 then 1 else 0 := by
    rw [hm1_eq,
      winCount_carry_succ (P := fun w ↦ w = 5 ∨ w = 6) alpha5_eq_div_two_add (by decide) d k,
      alpha5_eq_div_two_add (8 * d + 4), show (8 * d + 4) / 2 = 4 * d + 2 by omega,
      show (8 * d + 4) % 8 = 4 by omega, alpha5_eq_div_two_add (4 * d + 2),
      show (4 * d + 2) / 2 = 2 * d + 1 by omega]
    have hiff : ((4 * d + 2) % 8 = 5 ∨ (4 * d + 2) % 8 = 6) ↔ d % 2 = 1 := by omega
    have h4 : ¬ (4 = 5 ∨ 4 = 6) := by decide
    simp only [h4, ↓reduceIte, add_zero, hiff]
  have ha3_0 :
      alpha3 (2 * d) = alpha3 d + if (2 * d) % 8 = 3 ∨ (2 * d) % 8 = 4 then 1 else 0 := by
    simpa [Nat.mul_div_cancel_left d (by decide : 0 < 2)] using alpha3_eq_div_two_add (2 * d)
  have ha3_1 : alpha3 (2 * d + 1) =
      alpha3 d + if (2 * d + 1) % 8 = 3 ∨ (2 * d + 1) % 8 = 4 then 1 else 0 := by
    simpa [show (2 * d + 1) / 2 = d by omega] using alpha3_eq_div_two_add (2 * d + 1)
  have ha5_0 :
      alpha5 (2 * d) = alpha5 d + if (2 * d) % 8 = 5 ∨ (2 * d) % 8 = 6 then 1 else 0 := by
    simpa [Nat.mul_div_cancel_left d (by decide : 0 < 2)] using alpha5_eq_div_two_add (2 * d)
  have ha5_1 : alpha5 (2 * d + 1) =
      alpha5 d + if (2 * d + 1) % 8 = 5 ∨ (2 * d + 1) % 8 = 6 then 1 else 0 := by
    simpa [show (2 * d + 1) / 2 = d by omega] using alpha5_eq_div_two_add (2 * d + 1)
  have ha30_ev : alpha3 m % 2 = 0 := by
    have := h0.2.1; simp only [beq_eq_false_iff_ne] at this; omega
  have ha50_ev : alpha5 m % 2 = 0 := by
    have := h0.2.2.1; simp only [beq_eq_false_iff_ne] at this; omega
  have ha51_ev : alpha5 (m + 1) % 2 = 0 := by
    have := h1.2.2.1; simp only [beq_eq_false_iff_ne] at this; omega
  have hd4 : d % 4 < 4 := Nat.mod_lt d (by decide)
  refine ⟨k + 2, d, by omega, by omega, hcd, ?_, ?_⟩
  · intro ht; subst ht
    have ha31_od : alpha3 (m + 1) % 2 = 1 := beq_iff_eq.mp h1.2.1
    interval_cases hr : d % 4
    · rw [show (2 * d) % 8 = 0 by omega] at ha3_0 ha5_0
      rw [show (2 * d + 1) % 8 = 1 by omega] at ha3_1 ha5_1
      norm_num at ha3_0 ha3_1 ha5_0 ha5_1; omega
    · rfl
    · rw [show (2 * d) % 8 = 4 by omega] at ha3_0 ha5_0
      rw [show (2 * d + 1) % 8 = 5 by omega] at ha3_1 ha5_1
      norm_num at ha3_0 ha3_1 ha5_0 ha5_1; omega
    · rw [show (2 * d) % 8 = 6 by omega] at ha3_0 ha5_0
      rw [show (2 * d + 1) % 8 = 7 by omega] at ha3_1 ha5_1
      norm_num at ha3_0 ha3_1 ha5_0 ha5_1; omega
  · intro hf; subst hf
    have ha31_ev : alpha3 (m + 1) % 2 = 0 := by
      have := h1.2.1; simp only [beq_eq_false_iff_ne] at this; omega
    interval_cases hr : d % 4
    · rfl
    · rw [show (2 * d) % 8 = 2 by omega] at ha3_0 ha5_0
      rw [show (2 * d + 1) % 8 = 3 by omega] at ha3_1 ha5_1
      norm_num at ha3_0 ha3_1 ha5_0 ha5_1; omega
    · rw [show (2 * d) % 8 = 4 by omega] at ha3_0 ha5_0
      rw [show (2 * d + 1) % 8 = 5 by omega] at ha3_1 ha5_1
      norm_num at ha3_0 ha3_1 ha5_0 ha5_1; omega
    · rw [show (2 * d) % 8 = 6 by omega] at ha3_0 ha5_0
      rw [show (2 * d + 1) % 8 = 7 by omega] at ha3_1 ha5_1
      norm_num at ha3_0 ha3_1 ha5_0 ha5_1; omega

private lemma gap42_cand_c2 :
    ∀ k : Fin 11, evalBlockState (32 * k.val + 11) ≠ (false, false, false, 3) := by
  decide

private lemma gap42_cand_c4 :
    ∀ k : Fin 3, evalBlockState (128 * k.val + 47) ≠ (false, false, false, 3) := by
  decide

private lemma gap42_cand_c6 :
    evalBlockState 191 ≠ (false, false, false, 3) := by
  decide

/-- The first gap of length $42$ in $\bar{S}$ starts at $n = 23268$. -/
theorem first_gap_42_eq_23268 :
    ∀ x < 23268, ¬ (x ∈ SBar ∧ x + 42 ∈ SBar ∧ ∀ j, 0 < j → j < 42 → x + j ∉ SBar) := by
  rintro x hx ⟨hx0, hx42, hmid⟩
  obtain ⟨hu, hst0, hst1⟩ := (sbar_gap_42_or_33_block (by decide) hx0 hx42 hmid).1 rfl
  set m := x / 64
  have hm : m < 363 := by omega
  obtain ⟨c, d, hc2, hceven, hcd, hd1, _⟩ := carry_decomp_of_block3 hst0 hst1
  have hd4 : d % 4 = 1 := hd1 rfl
  set k := d / 4
  rw [show 2 * d + 1 = 8 * k + 3 by omega] at hcd
  have hc8 : c < 8 := by
    by_contra hge
    have hp : 2 ^ 8 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 * 2 ^ 8 ≤ (8 * k + 3) * 2 ^ c := Nat.mul_le_mul (by omega) hp
    omega
  rw [blockState_eq_evalBlockState] at hst0
  rcases (show c = 2 ∨ c = 4 ∨ c = 6 by omega) with rfl | rfl | rfl
  · exact gap42_cand_c2 ⟨k, by omega⟩ ((show m = 32 * k + 11 by omega) ▸ hst0)
  · exact gap42_cand_c4 ⟨k, by omega⟩ ((show m = 128 * k + 47 by omega) ▸ hst0)
  · exact gap42_cand_c6 ((show m = 191 by omega) ▸ hst0)

private lemma gap33_cand_c2 :
    ∀ k : Fin 75, evalBlockState (32 * k.val + 3) ≠ (false, false, false, 3) := by
  decide

private lemma gap33_cand_c4 :
    ∀ k : Fin 19, evalBlockState (128 * k.val + 15) ≠ (false, false, false, 3) := by
  decide

private lemma gap33_cand_c6 :
    ∀ k : Fin 5, evalBlockState (512 * k.val + 63) ≠ (false, false, false, 3) := by
  decide

private lemma gap33_cand_c8 :
    ∀ k : Fin 2, evalBlockState (2048 * k.val + 255) ≠ (false, false, false, 3) := by
  decide

private lemma gap33_cand_c10 :
    evalBlockState 1023 ≠ (false, false, false, 3) := by
  decide

/-- The first gap of length $33$ in $\bar{S}$ starts at $n = 153828$. -/
theorem first_gap_33_eq_153828 :
    ∀ x < 153828, ¬ (x ∈ SBar ∧ x + 33 ∈ SBar ∧ ∀ j, 0 < j → j < 33 → x + j ∉ SBar) := by
  rintro x hx ⟨hx0, hx33, hmid⟩
  obtain ⟨hu, hst0, hst1⟩ := (sbar_gap_42_or_33_block (by decide) hx0 hx33 hmid).2 rfl
  set m := x / 64
  have hm : m < 2403 := by omega
  obtain ⟨c, d, hc2, hceven, hcd, _, hd0⟩ := carry_decomp_of_block3 hst0 hst1
  have hd4 : d % 4 = 0 := hd0 rfl
  set k := d / 4
  rw [show 2 * d + 1 = 8 * k + 1 by omega] at hcd
  have hc12 : c < 12 := by
    by_contra hge
    have hp : 2 ^ 12 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 1 * 2 ^ 12 ≤ (8 * k + 1) * 2 ^ c := Nat.mul_le_mul (by omega) hp
    omega
  rw [blockState_eq_evalBlockState] at hst0
  rcases (show c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact gap33_cand_c2 ⟨k, by omega⟩ ((show m = 32 * k + 3 by omega) ▸ hst0)
  · exact gap33_cand_c4 ⟨k, by omega⟩ ((show m = 128 * k + 15 by omega) ▸ hst0)
  · exact gap33_cand_c6 ⟨k, by omega⟩ ((show m = 512 * k + 63 by omega) ▸ hst0)
  · exact gap33_cand_c8 ⟨k, by omega⟩ ((show m = 2048 * k + 255 by omega) ▸ hst0)
  · exact gap33_cand_c10 ((show m = 1023 by omega) ▸ hst0)

private lemma sbarWitnesses_other_lt :
    sbarWitnesses.all (fun p ↦ p.1 == 42 || p.1 == 33 || decide (p.2 < 23268)) = true := by
  decide

/-- Every gap length in $\bar{S}$ other than $42$ and $33$ occurs strictly before $23268$. -/
theorem forall_other_sbar_gap_occurs_before_23268 :
    ∀ g ∈ sbarGapSet, g ≠ 42 → g ≠ 33 →
      ∃ x < 23268, x ∈ SBar ∧ x + g ∈ SBar ∧ ∀ j, 0 < j → j < g → x + j ∉ SBar := by
  intro g hg h42 h33
  obtain ⟨⟨g', x⟩, hx, rfl⟩ := sbarGapSet_subset_witnesses g hg
  have hchk := List.all_eq_true.mp sbarWitnesses_ok (g', x) hx
  have hlt := List.all_eq_true.mp sbarWitnesses_other_lt (g', x) hx
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hlt
  have hxlt : x < 23268 := by
    rcases hlt with (rfl | rfl) | hxlt
    · exact False.elim (h42 rfl)
    · exact False.elim (h33 rfl)
    · exact hxlt
  obtain ⟨_, hx0, hxg, hmid⟩ := checkGapBool_isSBar_at hchk
  exact ⟨x, hxlt, hx0, hxg, hmid⟩

end ExtremalGaps

end Papers.arxiv_2203_16469
