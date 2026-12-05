module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.ShockMeasures
public import Papers.arxiv_2211_02844.ShockSpectral

/-!
# N-Particle Shock Exclusion Process, Reversibility, and Irreducibility

Continuous-time `N`-particle shock exclusion process on
`Papers.arxiv_2211_02844.ShockConfig L N` with reflecting boundaries (`arXiv:2211.02844v1`,
Sections 2.5, 3, and 4.2):

1. **Shock jump rates, Kronecker formulas, and generator (`Def:shockprocess`)**:
   auxiliary boundary-extended positions `Papers.arxiv_2211_02844.shockExtPos`, left and right
   shock hop rates `Papers.arxiv_2211_02844.shockLeftRate` and
   `Papers.arxiv_2211_02844.shockRightRate` matched to the Kronecker-delta formulas
   `\eref{wil}`–`\eref{wir}`, total particle rate `Papers.arxiv_2211_02844.shockTotalRate`
   (`\eref{wishockasep}`), conservative jump kernel `Papers.arxiv_2211_02844.shockJumpKernel`,
   single-shock and total generators `Papers.arxiv_2211_02844.shockGenLocal` and
   `Papers.arxiv_2211_02844.shockGen` (`\eref{shockgen}`, `\eref{shockgenlocal}`), intensity
   matrix `Papers.arxiv_2211_02844.shockMatrix` (`\eref{shockasepQ}`), Markov generator
   property, bulk-density rate parametrizations `Papers.arxiv_2211_02844.shockLeftRates`,
   `Papers.arxiv_2211_02844.shockRightRates`, and `Papers.arxiv_2211_02844.shockAsyms`, and
   single-shock reduction to the biased random walk (`Rem:RW`).
2. **Reversibility and stationary distribution (`Prop:revshockproc`)**: unnormalized reversible
   weights `Papers.arxiv_2211_02844.shockRevWeight` (`\eref{revshockmeasN}`), detailed balance
   `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix`, bulk and shock-stable
   specializations, normalized stationary distribution `Papers.arxiv_2211_02844.shockRevDist`,
   and the current-ratio product formula
   `Papers.arxiv_2211_02844.shockRevWeight_eq_current_ratio` repairing `\eref{invmeasN}`.
3. **Irreducibility, combinatorial cardinality, and witnesses**: off-diagonal irreducibility
   `Papers.arxiv_2211_02844.isIrreducible_offDiagPart_shockMatrix` on `1 ≤ N < L`, exact
   binomial cardinality `Papers.arxiv_2211_02844.card_shockConfig` (`Nat.choose L N`) via
   `Papers.arxiv_2211_02844.shockConfigFinsetEquiv`, joint non-vacuity witness at
   `L = 3, N = 2, r = 4, ℓ = 1`, and sharpness counterexample at `N = L = 2`.

## Main declarations
- **Rates, kernel, generator, and intensity matrix**: `Papers.arxiv_2211_02844.shockExtPos`,
  `Papers.arxiv_2211_02844.canHopLeft_iff_extPos`,
  `Papers.arxiv_2211_02844.canHopRight_iff_extPos`,
  `Papers.arxiv_2211_02844.shockLeftRate`,
  `Papers.arxiv_2211_02844.shockLeftRate_eq_kronecker`,
  `Papers.arxiv_2211_02844.shockRightRate`,
  `Papers.arxiv_2211_02844.shockRightRate_eq_kronecker`,
  `Papers.arxiv_2211_02844.shockTotalRate`, `Papers.arxiv_2211_02844.shockJumpKernel`,
  `Papers.arxiv_2211_02844.hasNonnegOffDiag_shockJumpKernel`,
  `Papers.arxiv_2211_02844.shockJumpKernel_hopLeft`,
  `Papers.arxiv_2211_02844.shockJumpKernel_hopRight`,
  `Papers.arxiv_2211_02844.shockJumpKernel_eq_zero_of_ne`,
  `Papers.arxiv_2211_02844.shockGenLocal`, `Papers.arxiv_2211_02844.shockGen`,
  `Papers.arxiv_2211_02844.shockGen_eq_sum_shockGenLocal`,
  `Papers.arxiv_2211_02844.shockMatrix`, `Papers.arxiv_2211_02844.shockMatrix_mulVec`,
  `Papers.arxiv_2211_02844.shockMatrix_apply`,
  `Papers.arxiv_2211_02844.isMarkovGenerator_shockMatrix`.
- **Bulk-density parametrization and random walk reduction**:
  `Papers.arxiv_2211_02844.shockLeftRates`, `Papers.arxiv_2211_02844.shockRightRates`,
  `Papers.arxiv_2211_02844.shockAsyms`,
  `Papers.arxiv_2211_02844.shockAsyms_sq_mul_shockLeftRates_of_bulk`,
  `Papers.arxiv_2211_02844.shockAsyms_sq_mul_shockLeftRates`,
  `Papers.arxiv_2211_02844.shockMatrix_one_eq_rwMatrix`,
  `Papers.arxiv_2211_02844.shockGen_one_eq_rwGen`.
- **Reversibility and stationarity**: `Papers.arxiv_2211_02844.shockRevWeight`,
  `Papers.arxiv_2211_02844.shockRevWeight_hopLeft`,
  `Papers.arxiv_2211_02844.shockRevWeight_hopRight`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix_of_bulk`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix_of_isShockStable`,
  `Papers.arxiv_2211_02844.shockRevDist`, `Papers.arxiv_2211_02844.isProbDist_shockRevDist`,
  `Papers.arxiv_2211_02844.shockRevDist_pos`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix_shockRevDist`,
  `Papers.arxiv_2211_02844.vecMul_shockMatrix_shockRevDist`,
  `Papers.arxiv_2211_02844.shockRevWeight_eq_current_ratio`.
- **Irreducibility, cardinality, and witnesses**:
  `Papers.arxiv_2211_02844.isIrreducible_offDiagPart_shockMatrix`,
  `Papers.arxiv_2211_02844.shockConfigFinsetEquiv`,
  `Papers.arxiv_2211_02844.card_shockConfig`,
  `Papers.arxiv_2211_02844.shockProcess_nonvacuity_witness`,
  `Papers.arxiv_2211_02844.shockMatrix_two_two_not_isIrreducible`.

## Source correspondence
`main.tex`:
- `\label{Def:shockprocess}`, `\label{shockgenlocal}` (ll. 1168–1217):
  `Papers.arxiv_2211_02844.shockExtPos`, `Papers.arxiv_2211_02844.shockLeftRate`,
  `Papers.arxiv_2211_02844.shockRightRate`, `Papers.arxiv_2211_02844.shockTotalRate`,
  `Papers.arxiv_2211_02844.shockJumpKernel`, `Papers.arxiv_2211_02844.shockGenLocal`,
  `Papers.arxiv_2211_02844.shockGen`,
  `Papers.arxiv_2211_02844.shockGen_eq_sum_shockGenLocal`.
- `\label{Rem:RW}` (ll. 1220–1247): `Papers.arxiv_2211_02844.shockMatrix_one_eq_rwMatrix`,
  `Papers.arxiv_2211_02844.shockGen_one_eq_rwGen`.
- `\label{Prop:revshockproc}`, `\label{revshockmeasN}` (ll. 1268–1282):
  `Papers.arxiv_2211_02844.shockRevWeight`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix_of_bulk`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix_of_isShockStable`,
  `Papers.arxiv_2211_02844.shockRevDist`,
  `Papers.arxiv_2211_02844.vecMul_shockMatrix_shockRevDist`.
- `\label{invmeasN}` (l. 1458): `Papers.arxiv_2211_02844.shockRevWeight_eq_current_ratio`.
- `\label{shockasepQ}` (ll. 1919–1946): `Papers.arxiv_2211_02844.shockMatrix`,
  `Papers.arxiv_2211_02844.shockMatrix_apply`,
  `Papers.arxiv_2211_02844.shockRevWeight_hopLeft`,
  `Papers.arxiv_2211_02844.shockRevWeight_hopRight`.

## Formalization notes
None in the shock exclusion process definitions, intensity matrix, or reversibility proposition of
this module (for `\label{invmeasN}`, `Papers.arxiv_2211_02844.shockRevWeight_eq_current_ratio`
gives the exact current-ratio product without the doubled exponent `2` and shifted index `j_1` in
the source; see `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Shock jump rates, Kronecker formulas, jump kernel, and generator -/

section ShockRatesAndGenerator
/-- Auxiliary boundary-extended shock positions in `ℤ`: `x_0 = -1`, `x_{i+1} = (x.pos i).val` for
`i : Fin N`, and `x_{N+1} = L` (`Def:shockmeas`, Section 2.5). -/
def shockExtPos {L N : ℕ} (x : ShockConfig L N) (k : Fin (N + 2)) : ℤ :=
  if h0 : k.val = 0 then -1
  else if hN : k.val = N + 1 then (L : ℤ)
  else ((x.pos ⟨k.val - 1, by omega⟩).val : ℤ)
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockExtPos`. -/
lemma shockExtPos_def {L N : ℕ} (x : ShockConfig L N) (k : Fin (N + 2)) :
    shockExtPos x k =
      if h0 : k.val = 0 then -1
      else if hN : k.val = N + 1 then (L : ℤ)
      else ((x.pos ⟨k.val - 1, by omega⟩).val : ℤ) := rfl
/-- Left boundary sentinel `shockExtPos x 0 = -1`. -/
@[simp, grind =]
lemma shockExtPos_zero {L N : ℕ} (x : ShockConfig L N) : shockExtPos x 0 = -1 := by
  rw [shockExtPos_def]; simp
/-- Right boundary sentinel `shockExtPos x (Fin.last (N + 1)) = L`. -/
@[simp, grind =]
lemma shockExtPos_last {L N : ℕ} (x : ShockConfig L N) :
    shockExtPos x (Fin.last (N + 1)) = (L : ℤ) := by
  rw [shockExtPos_def]; simp

/-- Interior value `shockExtPos x i.castSucc.succ = (x.pos i).val`. -/
@[simp, grind =]
lemma shockExtPos_interior {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    shockExtPos x i.castSucc.succ = ((x.pos i).val : ℤ) := by
  rw [shockExtPos_def]
  have h1 : i.castSucc.succ.val ≠ 0 := by simp
  have h2 : i.castSucc.succ.val ≠ N + 1 := by simp; omega
  rw [dite_eq_right h1, dite_eq_right h2]
  simp

/-- Strict monotonicity of boundary-extended positions `Papers.arxiv_2211_02844.shockExtPos`. -/
theorem shockExtPos_strictMono {L N : ℕ} (x : ShockConfig L N) :
    StrictMono (shockExtPos x) := by
  intro a b hab
  rw [shockExtPos_def, shockExtPos_def]
  have hab_lt : a.val < b.val := Fin.lt_def.mp hab
  have ha_lt : a.val < N + 2 := a.isLt
  have hb_lt : b.val < N + 2 := b.isLt
  by_cases ha0 : a.val = 0
  · have hb0 : b.val ≠ 0 := by omega
    rw [dite_eq_left ha0, dite_eq_right hb0]
    by_cases hbN : b.val = N + 1
    · rw [dite_eq_left hbN]; omega
    · rw [dite_eq_right hbN]
      have hnn : (0 : ℤ) ≤ (x.pos ⟨b.val - 1, by omega⟩).val := Int.natCast_nonneg _
      linarith
  · have hb0 : b.val ≠ 0 := by omega
    rw [dite_eq_right ha0, dite_eq_right hb0]
    by_cases haN : a.val = N + 1
    · omega
    · rw [dite_eq_right haN]
      by_cases hbN : b.val = N + 1
      · rw [dite_eq_left hbN]
        exact_mod_cast (x.pos ⟨a.val - 1, by omega⟩).isLt
      · rw [dite_eq_right hbN]
        have hlt : (⟨a.val - 1, by omega⟩ : Fin N) < ⟨b.val - 1, by omega⟩ := by
          change a.val - 1 < b.val - 1; omega
        exact_mod_cast x.strictMono hlt

/-- `Papers.arxiv_2211_02844.CanHopLeft x i` matches the Kronecker-exclusion condition
`x_i ≠ x_{i-1} + 1 ∧ x_i ≠ x_{i+1}` in boundary-extended coordinates (`\eref{wil}`). -/
theorem canHopLeft_iff_extPos {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    CanHopLeft x i ↔
      shockExtPos x i.castSucc.succ ≠ shockExtPos x i.castSucc.castSucc + 1 ∧
        shockExtPos x i.castSucc.succ ≠ shockExtPos x i.succ.succ := by
  have hlt1 : shockExtPos x i.castSucc.castSucc < shockExtPos x i.castSucc.succ :=
    shockExtPos_strictMono x (by change i.val < i.val + 1; omega)
  have hlt2 : shockExtPos x i.castSucc.succ < shockExtPos x i.succ.succ :=
    shockExtPos_strictMono x (by change i.val + 1 < i.val + 2; omega)
  have hne2 : shockExtPos x i.castSucc.succ ≠ shockExtPos x i.succ.succ := hlt2.ne
  rw [shockExtPos_interior] at hlt1 hne2 ⊢
  constructor
  · intro h
    refine ⟨?_, hne2⟩
    by_cases hi0 : i.val = 0
    · have h0 : i.castSucc.castSucc = 0 := Fin.ext (by simp [hi0])
      rw [h0, shockExtPos_zero]
      have hpos : 0 < (x.pos i).val := h.1
      omega
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hprev := h.2 hi_pos
      have hL : shockExtPos x i.castSucc.castSucc =
          ((x.pos ⟨i.val - 1, by omega⟩).val : ℤ) := by
        have heq : i.castSucc.castSucc =
            (⟨i.val - 1, by omega⟩ : Fin N).castSucc.succ := Fin.ext (by simp; omega)
        rw [heq, shockExtPos_interior]
      rw [hL]
      omega
  · rintro ⟨hne1, _⟩
    refine ⟨?_, fun hi_pos ↦ ?_⟩
    · by_cases hi0 : i.val = 0
      · have h0 : i.castSucc.castSucc = 0 := Fin.ext (by simp [hi0])
        rw [h0, shockExtPos_zero] at hne1
        omega
      · have hlt := x.strictMono (show (⟨0, by omega⟩ : Fin N) < i from
          Fin.lt_def.mpr (Nat.pos_of_ne_zero hi0))
        exact Nat.zero_lt_of_lt hlt
    · have hL : shockExtPos x i.castSucc.castSucc =
          ((x.pos ⟨i.val - 1, by omega⟩).val : ℤ) := by
        have heq : i.castSucc.castSucc =
            (⟨i.val - 1, by omega⟩ : Fin N).castSucc.succ := Fin.ext (by simp; omega)
        rw [heq, shockExtPos_interior]
      rw [hL] at hlt1 hne1
      omega

/-- `Papers.arxiv_2211_02844.CanHopRight x i` matches the Kronecker-exclusion condition
`x_i ≠ x_{i+1} - 1 ∧ x_i ≠ x_{i-1}` in boundary-extended coordinates (`\eref{wir}`). -/
theorem canHopRight_iff_extPos {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    CanHopRight x i ↔
      shockExtPos x i.castSucc.succ ≠ shockExtPos x i.succ.succ - 1 ∧
        shockExtPos x i.castSucc.succ ≠ shockExtPos x i.castSucc.castSucc := by
  have hlt1 : shockExtPos x i.castSucc.castSucc < shockExtPos x i.castSucc.succ :=
    shockExtPos_strictMono x (by change i.val < i.val + 1; omega)
  have hlt2 : shockExtPos x i.castSucc.succ < shockExtPos x i.succ.succ :=
    shockExtPos_strictMono x (by change i.val + 1 < i.val + 2; omega)
  have hne1 : shockExtPos x i.castSucc.succ ≠ shockExtPos x i.castSucc.castSucc := hlt1.ne'
  rw [shockExtPos_interior] at hlt2 hne1 ⊢
  constructor
  · intro h
    refine ⟨?_, hne1⟩
    by_cases hiN : i.val + 1 = N
    · have hlast : i.succ.succ = Fin.last (N + 1) := Fin.ext (by simp [hiN])
      rw [hlast, shockExtPos_last]
      have hltL : (x.pos i).val + 1 < L := h.1
      omega
    · have hi_lt : i.val + 1 < N := by omega
      have hnext := h.2 hi_lt
      have hR : shockExtPos x i.succ.succ = ((x.pos ⟨i.val + 1, hi_lt⟩).val : ℤ) := by
        have heq : i.succ.succ = (⟨i.val + 1, hi_lt⟩ : Fin N).castSucc.succ :=
          Fin.ext (by simp)
        rw [heq, shockExtPos_interior]
      rw [hR]
      omega
  · rintro ⟨hne2, _⟩
    refine ⟨?_, fun hi_lt ↦ ?_⟩
    · by_cases hiN : i.val + 1 = N
      · have hlast : i.succ.succ = Fin.last (N + 1) := Fin.ext (by simp [hiN])
        rw [hlast, shockExtPos_last] at hlt2 hne2
        omega
      · have hlt := x.strictMono (show i < ⟨N - 1, by omega⟩ from
          Fin.lt_def.mpr (by dsimp; omega))
        have hltL : (x.pos ⟨N - 1, by omega⟩).val < L := (x.pos _).isLt
        omega
    · have hR : shockExtPos x i.succ.succ = ((x.pos ⟨i.val + 1, hi_lt⟩).val : ℤ) := by
        have heq : i.succ.succ = (⟨i.val + 1, hi_lt⟩ : Fin N).castSucc.succ :=
          Fin.ext (by simp)
        rw [heq, shockExtPos_interior]
      rw [hR] at hlt2 hne2
      omega

/-- State-dependent left jump rate `w_i^ℓ(x)` of shock `i` (`\eref{wil}`). -/
def shockLeftRate {N : ℕ} (dL : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N) : ℝ :=
  if CanHopLeft x i then dL i else 0
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockLeftRate`. -/
lemma shockLeftRate_def {N : ℕ} (dL : Fin N → ℝ) {L : ℕ} :
    shockLeftRate dL (L := L) = fun x i ↦ if CanHopLeft x i then dL i else 0 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockLeftRate`. -/
@[simp, grind =]
lemma shockLeftRate_apply {N : ℕ} (dL : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N) :
    shockLeftRate dL x i = if CanHopLeft x i then dL i else 0 := rfl
/-- Nonnegativity of `Papers.arxiv_2211_02844.shockLeftRate` when `0 ≤ dL i`. -/
lemma shockLeftRate_nonneg {N : ℕ} {dL : Fin N → ℝ} {L : ℕ} (x : ShockConfig L N) {i : Fin N}
    (hdL : 0 ≤ dL i) : 0 ≤ shockLeftRate dL x i := by
  rw [shockLeftRate_apply]; split_ifs <;> [exact hdL; exact le_rfl]

/-- Kronecker-delta match `\eref{wil}` for `Papers.arxiv_2211_02844.shockLeftRate`. -/
theorem shockLeftRate_eq_kronecker {N : ℕ} (dL : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N)
    (i : Fin N) :
    shockLeftRate dL x i =
      dL i *
        (1 - if shockExtPos x i.castSucc.succ = shockExtPos x i.castSucc.castSucc + 1
          then (1 : ℝ) else 0) *
        (1 - if shockExtPos x i.castSucc.succ = shockExtPos x i.succ.succ
          then (1 : ℝ) else 0) := by
  rw [shockLeftRate_apply]
  by_cases h : CanHopLeft x i
  · obtain ⟨h1, h2⟩ := (canHopLeft_iff_extPos x i).mp h
    rw [ite_eq_left h, ite_eq_right h1, ite_eq_right h2]
    ring
  · have hlt2 : shockExtPos x i.castSucc.succ < shockExtPos x i.succ.succ :=
      shockExtPos_strictMono x (by change i.val + 1 < i.val + 2; omega)
    have hnot := (canHopLeft_iff_extPos x i).not.mp h
    rw [not_and_or, not_ne_iff, not_ne_iff] at hnot
    have heq1 : shockExtPos x i.castSucc.succ = shockExtPos x i.castSucc.castSucc + 1 :=
      hnot.resolve_right hlt2.ne
    rw [ite_eq_right h, ite_eq_left heq1]
    ring

/-- State-dependent right jump rate `w_i^r(x)` of shock `i` (`\eref{wir}`). -/
def shockRightRate {N : ℕ} (dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N) : ℝ :=
  if CanHopRight x i then dR i else 0
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockRightRate`. -/
lemma shockRightRate_def {N : ℕ} (dR : Fin N → ℝ) {L : ℕ} :
    shockRightRate dR (L := L) = fun x i ↦ if CanHopRight x i then dR i else 0 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockRightRate`. -/
@[simp, grind =]
lemma shockRightRate_apply {N : ℕ} (dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N) :
    shockRightRate dR x i = if CanHopRight x i then dR i else 0 := rfl
/-- Nonnegativity of `Papers.arxiv_2211_02844.shockRightRate` when `0 ≤ dR i`. -/
lemma shockRightRate_nonneg {N : ℕ} {dR : Fin N → ℝ} {L : ℕ} (x : ShockConfig L N) {i : Fin N}
    (hdR : 0 ≤ dR i) : 0 ≤ shockRightRate dR x i := by
  rw [shockRightRate_apply]; split_ifs <;> [exact hdR; exact le_rfl]

/-- Kronecker-delta match `\eref{wir}` for `Papers.arxiv_2211_02844.shockRightRate`. -/
theorem shockRightRate_eq_kronecker {N : ℕ} (dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N)
    (i : Fin N) :
    shockRightRate dR x i =
      dR i *
        (1 - if shockExtPos x i.castSucc.succ = shockExtPos x i.succ.succ - 1
          then (1 : ℝ) else 0) *
        (1 - if shockExtPos x i.castSucc.succ = shockExtPos x i.castSucc.castSucc
          then (1 : ℝ) else 0) := by
  rw [shockRightRate_apply]
  by_cases h : CanHopRight x i
  · obtain ⟨h1, h2⟩ := (canHopRight_iff_extPos x i).mp h
    rw [ite_eq_left h, ite_eq_right h1, ite_eq_right h2]
    ring
  · have hlt1 : shockExtPos x i.castSucc.castSucc < shockExtPos x i.castSucc.succ :=
      shockExtPos_strictMono x (by change i.val < i.val + 1; omega)
    have hnot := (canHopRight_iff_extPos x i).not.mp h
    rw [not_and_or, not_ne_iff, not_ne_iff] at hnot
    have heq1 : shockExtPos x i.castSucc.succ = shockExtPos x i.succ.succ - 1 :=
      hnot.resolve_right hlt1.ne'
    rw [ite_eq_right h, ite_eq_left heq1]
    ring

/-- Individual shock departure rate `w_i(x) = w_i^ℓ(x) + w_i^r(x)` (`\eref{wishockasep}`). -/
def shockTotalRate {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N) : ℝ :=
  shockLeftRate dL x i + shockRightRate dR x i
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockTotalRate`. -/
lemma shockTotalRate_def {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} :
    shockTotalRate dL dR (L := L) = fun x i ↦ shockLeftRate dL x i + shockRightRate dR x i := rfl
/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockTotalRate`. -/
@[simp, grind =]
lemma shockTotalRate_apply {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N)
    (i : Fin N) :
    shockTotalRate dL dR x i = shockLeftRate dL x i + shockRightRate dR x i := rfl

private lemma hopLeft_injective_index {L N : ℕ} {x : ShockConfig L N} {i j : Fin N}
    (hi : CanHopLeft x i) (hj : CanHopLeft x j) (heq : hopLeft x i hi = hopLeft x j hj) :
    i = j := by
  by_contra hne
  have hv := congrArg Fin.val (congrFun (congrArg ShockConfig.pos heq) i)
  rw [hopLeft_pos_self, hopLeft_pos_ne x hj hne] at hv
  have hi_pos : 0 < (x.pos i).val := hi.1
  dsimp at hv
  omega

private lemma hopRight_injective_index {L N : ℕ} {x : ShockConfig L N} {i j : Fin N}
    (hi : CanHopRight x i) (hj : CanHopRight x j) (heq : hopRight x i hi = hopRight x j hj) :
    i = j := by
  by_contra hne
  have hv := congrArg Fin.val (congrFun (congrArg ShockConfig.pos heq) i)
  rw [hopRight_pos_self, hopRight_pos_ne x hj hne] at hv
  dsimp at hv
  omega

private lemma hopLeft_ne_hopRight {L N : ℕ} {x : ShockConfig L N} {i j : Fin N}
    (hi : CanHopLeft x i) (hj : CanHopRight x j) :
    hopLeft x i hi ≠ hopRight x j hj := by
  intro heq
  have hv := congrArg Fin.val (congrFun (congrArg ShockConfig.pos heq) i)
  by_cases hij : i = j
  · subst hij
    rw [hopLeft_pos_self, hopRight_pos_self] at hv
    have hi_pos : 0 < (x.pos i).val := hi.1
    dsimp at hv
    omega
  · rw [hopLeft_pos_self, hopRight_pos_ne x hj hij] at hv
    have hi_pos : 0 < (x.pos i).val := hi.1
    dsimp at hv
    omega

private lemma exists_hopLeft_iff_exists_hopRight {L N : ℕ} (x x' : ShockConfig L N) (i : Fin N) :
    (∃ h : CanHopLeft x' i, x = hopLeft x' i h) ↔
      (∃ h' : CanHopRight x i, x' = hopRight x i h') := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨canHopRight_hopLeft x' i h, (hopRight_hopLeft x' i h).symm⟩
  · rintro ⟨h', rfl⟩
    exact ⟨canHopLeft_hopRight x i h', (hopLeft_hopRight x i h').symm⟩

private lemma exists_hopRight_iff_exists_hopLeft {L N : ℕ} (x x' : ShockConfig L N) (i : Fin N) :
    (∃ h : CanHopRight x' i, x = hopRight x' i h) ↔
      (∃ h' : CanHopLeft x i, x' = hopLeft x i h') :=
  (exists_hopLeft_iff_exists_hopRight x' x i).symm

/-- Conservative off-diagonal jump rate kernel of the `N`-particle shock exclusion process on
`ShockConfig L N` (`Def:shockprocess`, `\eref{shockasepQ}`). -/
def shockJumpKernel {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x x' : ShockConfig L N) : ℝ :=
  ∑ i : Fin N,
    ((if h : CanHopLeft x i then if x' = hopLeft x i h then dL i else 0 else 0) +
      (if h : CanHopRight x i then if x' = hopRight x i h then dR i else 0 else 0))
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockJumpKernel`. -/
lemma shockJumpKernel_def {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x x' : ShockConfig L N) :
    shockJumpKernel dL dR x x' =
      ∑ i : Fin N,
        ((if h : CanHopLeft x i then if x' = hopLeft x i h then dL i else 0 else 0) +
          (if h : CanHopRight x i then if x' = hopRight x i h then dR i else 0 else 0)) := rfl

/-- Diagonal entries of `Papers.arxiv_2211_02844.shockJumpKernel` vanish. -/
@[simp, grind =]
lemma shockJumpKernel_self {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) :
    shockJumpKernel dL dR x x = 0 := by
  rw [shockJumpKernel_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hL : (if h : CanHopLeft x i then if x = hopLeft x i h then dL i else 0 else 0) = 0 := by
    split_ifs with h1 h2
    · exact False.elim ((hopLeft_ne_self x i h1) h2.symm)
    · rfl
    · rfl
  have hR : (if h : CanHopRight x i then if x = hopRight x i h then dR i else 0 else 0) = 0 := by
    split_ifs with h1 h2
    · exact False.elim ((hopRight_ne_self x i h1) h2.symm)
    · rfl
    · rfl
  rw [hL, hR, add_zero]

/-- Off-diagonal nonnegativity of `Papers.arxiv_2211_02844.shockJumpKernel` for `0 ≤ dL, dR`. -/
theorem hasNonnegOffDiag_shockJumpKernel {N : ℕ} {dL dR : Fin N → ℝ} {L : ℕ}
    (hdL : ∀ i, 0 ≤ dL i) (hdR : ∀ i, 0 ≤ dR i) :
    HasNonnegOffDiag (shockJumpKernel dL dR (L := L)) := by
  intro x x' _
  rw [shockJumpKernel_def]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · split_ifs <;> [exact hdL i; exact le_rfl; exact le_rfl]
  · split_ifs <;> [exact hdR i; exact le_rfl; exact le_rfl]

/-- Value of `Papers.arxiv_2211_02844.shockJumpKernel` at left-hop target `hopLeft x i h`. -/
@[simp, grind =]
theorem shockJumpKernel_hopLeft {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N)
    (i : Fin N) (h : CanHopLeft x i) :
    shockJumpKernel dL dR x (hopLeft x i h) = dL i := by
  rw [shockJumpKernel_def, Finset.sum_eq_single i]
  · rw [dite_eq_left h, ite_eq_left rfl]
    have hR : (if hr : CanHopRight x i then
        if hopLeft x i h = hopRight x i hr then dR i else 0 else 0) = 0 := by
      split_ifs with hr hEq
      · exact False.elim (hopLeft_ne_hopRight h hr hEq)
      · rfl
      · rfl
    rw [hR, add_zero]
  · intro j _ hji
    have hL : (if hj : CanHopLeft x j then
        if hopLeft x i h = hopLeft x j hj then dL j else 0 else 0) = 0 := by
      split_ifs with hj hEq
      · exact False.elim (hji (hopLeft_injective_index h hj hEq).symm)
      · rfl
      · rfl
    have hR : (if hj : CanHopRight x j then
        if hopLeft x i h = hopRight x j hj then dR j else 0 else 0) = 0 := by
      split_ifs with hj hEq
      · exact False.elim (hopLeft_ne_hopRight h hj hEq)
      · rfl
      · rfl
    rw [hL, hR, add_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Value of `Papers.arxiv_2211_02844.shockJumpKernel` at right-hop target `hopRight x i h`. -/
@[simp, grind =]
theorem shockJumpKernel_hopRight {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N)
    (i : Fin N) (h : CanHopRight x i) :
    shockJumpKernel dL dR x (hopRight x i h) = dR i := by
  rw [shockJumpKernel_def, Finset.sum_eq_single i]
  · rw [dite_eq_left h, ite_eq_left rfl]
    have hL : (if hl : CanHopLeft x i then
        if hopRight x i h = hopLeft x i hl then dL i else 0 else 0) = 0 := by
      split_ifs with hl hEq
      · exact False.elim (hopLeft_ne_hopRight hl h hEq.symm)
      · rfl
      · rfl
    rw [hL, zero_add]
  · intro j _ hji
    have hL : (if hj : CanHopLeft x j then
        if hopRight x i h = hopLeft x j hj then dL j else 0 else 0) = 0 := by
      split_ifs with hj hEq
      · exact False.elim (hopLeft_ne_hopRight hj h hEq.symm)
      · rfl
      · rfl
    have hR : (if hj : CanHopRight x j then
        if hopRight x i h = hopRight x j hj then dR j else 0 else 0) = 0 := by
      split_ifs with hj hEq
      · exact False.elim (hji (hopRight_injective_index h hj hEq).symm)
      · rfl
      · rfl
    rw [hL, hR, add_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
/-- Vanishing of `Papers.arxiv_2211_02844.shockJumpKernel` away from single-shock hops. -/
theorem shockJumpKernel_eq_zero_of_ne {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} {x x' : ShockConfig L N}
    (hL : ∀ i (h : CanHopLeft x i), x' ≠ hopLeft x i h)
    (hR : ∀ i (h : CanHopRight x i), x' ≠ hopRight x i h) :
    shockJumpKernel dL dR x x' = 0 := by
  rw [shockJumpKernel_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have tL : (if h : CanHopLeft x i then if x' = hopLeft x i h then dL i else 0 else 0) = 0 := by
    split_ifs with h1 h2
    · exact False.elim (hL i h1 h2)
    · rfl
    · rfl
  have tR : (if h : CanHopRight x i then if x' = hopRight x i h then dR i else 0 else 0) = 0 := by
    split_ifs with h1 h2
    · exact False.elim (hR i h1 h2)
    · rfl
    · rfl
  rw [tL, tR, add_zero]

/-- Single-particle hopping generator `ℳ_i` of shock `i` (`\eref{shockgenlocal}`). -/
def shockGenLocal {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (i : Fin N)
    (f : ShockConfig L N → ℝ) (x : ShockConfig L N) : ℝ :=
  (if h : CanHopLeft x i then dL i * (f (hopLeft x i h) - f x) else 0) +
    (if h : CanHopRight x i then dR i * (f (hopRight x i h) - f x) else 0)
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockGenLocal`. -/
lemma shockGenLocal_def {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (i : Fin N)
    (f : ShockConfig L N → ℝ) :
    shockGenLocal dL dR i f = fun x ↦
      (if h : CanHopLeft x i then dL i * (f (hopLeft x i h) - f x) else 0) +
        (if h : CanHopRight x i then dR i * (f (hopRight x i h) - f x) else 0) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockGenLocal`. -/
@[simp, grind =]
lemma shockGenLocal_apply {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (i : Fin N)
    (f : ShockConfig L N → ℝ) (x : ShockConfig L N) :
    shockGenLocal dL dR i f x =
      (if h : CanHopLeft x i then dL i * (f (hopLeft x i h) - f x) else 0) +
        (if h : CanHopRight x i then dR i * (f (hopRight x i h) - f x) else 0) := rfl

/-- Markov generator `ℳ` of the `N`-particle shock exclusion process (`Def:shockprocess`,
`\eref{shockgen}`). -/
noncomputable def shockGen {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (f : ShockConfig L N → ℝ)
    (x : ShockConfig L N) : ℝ :=
  jumpGenerator (shockJumpKernel dL dR) f x
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockGen`. -/
lemma shockGen_def {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (f : ShockConfig L N → ℝ) :
    shockGen dL dR f = jumpGenerator (shockJumpKernel dL dR) f := rfl

/-- Decomposition `\eref{shockgen}` of `Papers.arxiv_2211_02844.shockGen` into single-shock
generators `Papers.arxiv_2211_02844.shockGenLocal`. -/
theorem shockGen_eq_sum_shockGenLocal {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ}
    (f : ShockConfig L N → ℝ) (x : ShockConfig L N) :
    shockGen dL dR f x = ∑ i : Fin N, shockGenLocal dL dR i f x := by
  rw [shockGen_def, jumpGenerator_apply]
  have hrew : ∀ x' : ShockConfig L N,
      shockJumpKernel dL dR x x' * (f x' - f x) =
        ∑ i : Fin N,
          ((if h : CanHopLeft x i then
              if x' = hopLeft x i h then dL i * (f x' - f x) else 0 else 0) +
            (if h : CanHopRight x i then
              if x' = hopRight x i h then dR i * (f x' - f x) else 0 else 0)) := by
    intro x'
    rw [shockJumpKernel_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_mul]
    congr 1
    · by_cases hL : CanHopLeft x i
      · rw [dite_eq_left hL, dite_eq_left hL]
        by_cases hx' : x' = hopLeft x i hL <;> simp [hx']
      · rw [dite_eq_right hL, dite_eq_right hL, zero_mul]
    · by_cases hR : CanHopRight x i
      · rw [dite_eq_left hR, dite_eq_left hR]
        by_cases hx' : x' = hopRight x i hR <;> simp [hx']
      · rw [dite_eq_right hR, dite_eq_right hR, zero_mul]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib, shockGenLocal_apply]
  congr 1
  · by_cases hL : CanHopLeft x i
    · simp [hL]
    · simp [hL]
  · by_cases hR : CanHopRight x i
    · simp [hR]
    · simp [hR]

/-- Intensity matrix `Q` of the `N`-particle shock exclusion process on `ShockConfig L N`
(`Def:shockprocess`, `\eref{shockasepQ}`). -/
noncomputable def shockMatrix {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) :
    Matrix (ShockConfig L N) (ShockConfig L N) ℝ :=
  jumpRateMatrix (shockJumpKernel dL dR)
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockMatrix`. -/
lemma shockMatrix_def {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) :
    shockMatrix dL dR L = jumpRateMatrix (shockJumpKernel dL dR) := rfl

/-- Column action of `Papers.arxiv_2211_02844.shockMatrix` matches
`Papers.arxiv_2211_02844.shockGen`. -/
theorem shockMatrix_mulVec {N : ℕ} (dL dR : Fin N → ℝ) {L : ℕ} (f : ShockConfig L N → ℝ) :
    shockMatrix dL dR L *ᵥ f = shockGen dL dR f := by
  rw [shockMatrix_def, shockGen_def, jumpRateMatrix_mulVec]

/-- Entrywise intensity formula `\eref{shockasepQ}` for `Papers.arxiv_2211_02844.shockMatrix`. -/
theorem shockMatrix_apply {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) (x x' : ShockConfig L N) :
    shockMatrix dL dR L x x' =
      ∑ i : Fin N,
        ((if h : CanHopLeft x i then
            dL i * ((if x' = hopLeft x i h then (1 : ℝ) else 0) - if x' = x then 1 else 0)
          else 0) +
          (if h : CanHopRight x i then
            dR i * ((if x' = hopRight x i h then (1 : ℝ) else 0) - if x' = x then 1 else 0)
          else 0)) := by
  by_cases hxx' : x = x'
  · subst hxx'
    rw [shockMatrix_def, jumpRateMatrix_diag]
    have hsum : ∑ z ∈ Finset.univ.erase x, shockJumpKernel dL dR x z =
        ∑ z : ShockConfig L N, shockJumpKernel dL dR x z := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), shockJumpKernel_self, zero_add]
    rw [hsum]
    have hk : ∀ z : ShockConfig L N, shockJumpKernel dL dR x z =
        ∑ i : Fin N,
          ((if h : CanHopLeft x i then if z = hopLeft x i h then dL i else 0 else 0) +
            (if h : CanHopRight x i then if z = hopRight x i h then dR i else 0 else 0)) :=
      fun z ↦ shockJumpKernel_def dL dR x z
    simp_rw [hk]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, neg_add]
    congr 1
    · by_cases hL : CanHopLeft x i
      · simp [hL, (hopLeft_ne_self x i hL).symm]
      · simp [hL]
    · by_cases hR : CanHopRight x i
      · simp [hR, (hopRight_ne_self x i hR).symm]
      · simp [hR]
  · rw [shockMatrix_def, jumpRateMatrix_of_ne _ hxx', shockJumpKernel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnx : x' ≠ x := Ne.symm hxx'
    rw [ite_eq_right hnx]
    congr 1
    · by_cases hL : CanHopLeft x i
      · rw [dite_eq_left hL, dite_eq_left hL]
        by_cases hx' : x' = hopLeft x i hL <;> simp [hx']
      · rw [dite_eq_right hL, dite_eq_right hL]
    · by_cases hR : CanHopRight x i
      · rw [dite_eq_left hR, dite_eq_left hR]
        by_cases hx' : x' = hopRight x i hR <;> simp [hx']
      · rw [dite_eq_right hR, dite_eq_right hR]
/-- Off-diagonal left-hop entry of `Papers.arxiv_2211_02844.shockMatrix`. -/
theorem shockMatrix_hopLeft {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) {x : ShockConfig L N}
    {i : Fin N} (h : CanHopLeft x i) :
    shockMatrix dL dR L x (hopLeft x i h) = dL i := by
  rw [shockMatrix_def, jumpRateMatrix_of_ne _ (hopLeft_ne_self x i h).symm,
    shockJumpKernel_hopLeft]
/-- Off-diagonal right-hop entry of `Papers.arxiv_2211_02844.shockMatrix`. -/
theorem shockMatrix_hopRight {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) {x : ShockConfig L N}
    {i : Fin N} (h : CanHopRight x i) :
    shockMatrix dL dR L x (hopRight x i h) = dR i := by
  rw [shockMatrix_def, jumpRateMatrix_of_ne _ (hopRight_ne_self x i h).symm,
    shockJumpKernel_hopRight]
/-- Vanishing of `Papers.arxiv_2211_02844.shockMatrix` at non-adjacent distinct configurations. -/
theorem shockMatrix_eq_zero_of_ne {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) {x x' : ShockConfig L N}
    (hne : x ≠ x') (hL : ∀ i (h : CanHopLeft x i), x' ≠ hopLeft x i h)
    (hR : ∀ i (h : CanHopRight x i), x' ≠ hopRight x i h) :
    shockMatrix dL dR L x x' = 0 := by
  rw [shockMatrix_def, jumpRateMatrix_of_ne _ hne, shockJumpKernel_eq_zero_of_ne dL dR hL hR]
/-- Diagonal entry of `Papers.arxiv_2211_02844.shockMatrix` equals
`-∑ i, shockTotalRate dL dR x i`. -/
theorem shockMatrix_diag {N : ℕ} (dL dR : Fin N → ℝ) (L : ℕ) (x : ShockConfig L N) :
    shockMatrix dL dR L x x = -∑ i : Fin N, shockTotalRate dL dR x i := by
  rw [shockMatrix_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shockTotalRate_apply, shockLeftRate_apply, shockRightRate_apply]
  by_cases hL : CanHopLeft x i <;> by_cases hR : CanHopRight x i
  · simp [hL, hR, (hopLeft_ne_self x i hL).symm, (hopRight_ne_self x i hR).symm]; ring
  · simp [hL, hR, (hopLeft_ne_self x i hL).symm]
  · simp [hL, hR, (hopRight_ne_self x i hR).symm]
  · simp [hL, hR]

/-- `Papers.arxiv_2211_02844.shockMatrix dL dR L` is a Markov generator when `∀ i, 0 ≤ dL i` and
`∀ i, 0 ≤ dR i`. -/
theorem isMarkovGenerator_shockMatrix {N : ℕ} {dL dR : Fin N → ℝ} {L : ℕ}
    (hdL : ∀ i, 0 ≤ dL i) (hdR : ∀ i, 0 ≤ dR i) :
    (shockMatrix dL dR L).IsMarkovGenerator :=
  (isMarkovGenerator_jumpRateMatrix_iff _).mpr (hasNonnegOffDiag_shockJumpKernel hdL hdR)

/-- Bulk-density left shock jump rates `i ↦ shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ)`
(`\eref{dildef}`). -/
noncomputable def shockLeftRates (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ)
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockLeftRates`. -/
lemma shockLeftRates_def (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) :
    shockLeftRates r ℓ ρ = fun i ↦ shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockLeftRates`. -/
@[simp, grind =]
lemma shockLeftRates_apply (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) (i : Fin N) :
    shockLeftRates r ℓ ρ i = shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ) := rfl

/-- Bulk-density right shock jump rates `i ↦ shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ)`
(`\eref{dirdef}`). -/
noncomputable def shockRightRates (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ)
/-- Definitional expansion of `Papers.arxiv_2211_02844.shockRightRates`. -/
lemma shockRightRates_def (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) :
    shockRightRates r ℓ ρ = fun i ↦ shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockRightRates`. -/
@[simp, grind =]
lemma shockRightRates_apply (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) (i : Fin N) :
    shockRightRates r ℓ ρ i = shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ) := rfl

/-- Bulk-density shock hopping asymmetries `i ↦ shockAsym r ℓ (ρ i.castSucc) (ρ i.succ)`
(`Prop:revshockproc`). -/
noncomputable def shockAsyms (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  shockAsym r ℓ (ρ i.castSucc) (ρ i.succ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockAsyms`. -/
lemma shockAsyms_def (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) :
    shockAsyms r ℓ ρ = fun i ↦ shockAsym r ℓ (ρ i.castSucc) (ρ i.succ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockAsyms`. -/
@[simp, grind =]
lemma shockAsyms_apply (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) (i : Fin N) :
    shockAsyms r ℓ ρ i = shockAsym r ℓ (ρ i.castSucc) (ρ i.succ) := rfl

/-- Positivity of `Papers.arxiv_2211_02844.shockLeftRates` under `IsShockStable r ℓ ρ`
(`0 < r, 0 < ℓ, r ≠ ℓ`). -/
theorem shockLeftRates_pos {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) (i : Fin N) :
    0 < shockLeftRates r ℓ ρ i :=
  shockJumpLeft_pos hr hℓ hne (hs i)

/-- Nonnegativity of `Papers.arxiv_2211_02844.shockLeftRates` under `IsShockStable r ℓ ρ`
(`0 < r, 0 < ℓ, r ≠ ℓ`). -/
theorem shockLeftRates_nonneg {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) (i : Fin N) :
    0 ≤ shockLeftRates r ℓ ρ i :=
  (shockLeftRates_pos hr hℓ hne hs i).le

/-- Positivity of `Papers.arxiv_2211_02844.shockRightRates` under `IsShockStable r ℓ ρ`
(`0 < r, 0 < ℓ, r ≠ ℓ`). -/
theorem shockRightRates_pos {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) (i : Fin N) :
    0 < shockRightRates r ℓ ρ i :=
  shockJumpRight_pos hr hℓ hne (hs i)

/-- Nonnegativity of `Papers.arxiv_2211_02844.shockRightRates` under `IsShockStable r ℓ ρ`
(`0 < r, 0 < ℓ, r ≠ ℓ`). -/
theorem shockRightRates_nonneg {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) (i : Fin N) :
    0 ≤ shockRightRates r ℓ ρ i :=
  (shockRightRates_pos hr hℓ hne hs i).le

private lemma shockJumpRight_div_shockJumpLeft_of_bulk {r ℓ ρPrev ρNext : ℝ} (hne : r ≠ ℓ)
    (h0a : 0 < ρPrev) (h0b : ρPrev < 1) (h1a : 0 < ρNext) (h1b : ρNext < 1)
    (hstep : ρNext ≠ ρPrev) :
    shockJumpRight r ℓ ρPrev ρNext / shockJumpLeft r ℓ ρPrev ρNext =
      asepCurrent r ℓ ρNext / asepCurrent r ℓ ρPrev ∧
      0 < shockJumpRight r ℓ ρPrev ρNext / shockJumpLeft r ℓ ρPrev ρNext ∧
      shockJumpLeft r ℓ ρPrev ρNext ≠ 0 := by
  have hrl : r - ℓ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : ρNext - ρPrev ≠ 0 := sub_ne_zero.mpr hstep
  have hs0 : 1 - ρPrev ≠ 0 := (sub_pos.mpr h0b).ne'
  have hs1 : 1 - ρNext ≠ 0 := (sub_pos.mpr h1b).ne'
  have hc0 : asepCurrent r ℓ ρPrev ≠ 0 := by
    rw [asepCurrent_def]; exact mul_ne_zero (mul_ne_zero hrl h0a.ne') hs0
  have hdL : shockJumpLeft r ℓ ρPrev ρNext ≠ 0 := by
    rw [shockJumpLeft_def]; exact div_ne_zero hc0 hdiff
  have hdiv : shockJumpRight r ℓ ρPrev ρNext / shockJumpLeft r ℓ ρPrev ρNext =
      asepCurrent r ℓ ρNext / asepCurrent r ℓ ρPrev := by
    rw [shockJumpRight_def, shockJumpLeft_def]
    field_simp
  have hpos_rat : 0 < asepCurrent r ℓ ρNext / asepCurrent r ℓ ρPrev := by
    rw [asepCurrent_def, asepCurrent_def]
    have hsimp : (r - ℓ) * ρNext * (1 - ρNext) / ((r - ℓ) * ρPrev * (1 - ρPrev)) =
        (ρNext * (1 - ρNext)) / (ρPrev * (1 - ρPrev)) := by
      field_simp
    rw [hsimp]
    exact div_pos (mul_pos h1a (sub_pos.mpr h1b)) (mul_pos h0a (sub_pos.mpr h0b))
  exact ⟨hdiv, hdiv ▸ hpos_rat, hdL⟩

/-- Positivity of `Papers.arxiv_2211_02844.shockAsyms` for distinct interior bulk densities
`ρ j ∈ (0, 1)` when `r ≠ ℓ`. -/
theorem shockAsyms_pos_of_bulk {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hne : r ≠ ℓ)
    (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1) (hstep : ∀ i : Fin N, ρ i.succ ≠ ρ i.castSucc) (i : Fin N) :
    0 < shockAsyms r ℓ ρ i := by
  rw [shockAsyms_apply, shockAsym_def]
  exact Real.sqrt_pos.mpr (shockJumpRight_div_shockJumpLeft_of_bulk hne (hρ i.castSucc).1
    (hρ i.castSucc).2 (hρ i.succ).1 (hρ i.succ).2 (hstep i)).2.1

/-- Positivity of `Papers.arxiv_2211_02844.shockAsyms` under `IsShockStable r ℓ ρ`
(`0 < r, 0 < ℓ, r ≠ ℓ`). -/
theorem shockAsyms_pos {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) (i : Fin N) :
    0 < shockAsyms r ℓ ρ i := by
  rw [shockAsyms_apply]; exact shockAsym_pos hr hℓ hne (hs i)

/-- Identity `d_i^2 * d_i^ℓ = d_i^r` for arbitrary distinct interior bulk densities `ρ j ∈ (0, 1)`
when `r ≠ ℓ`. -/
theorem shockAsyms_sq_mul_shockLeftRates_of_bulk {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ}
    (hne : r ≠ ℓ) (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (hstep : ∀ i : Fin N, ρ i.succ ≠ ρ i.castSucc) (i : Fin N) :
    shockAsyms r ℓ ρ i ^ 2 * shockLeftRates r ℓ ρ i = shockRightRates r ℓ ρ i := by
  have hcore := shockJumpRight_div_shockJumpLeft_of_bulk hne (hρ i.castSucc).1
    (hρ i.castSucc).2 (hρ i.succ).1 (hρ i.succ).2 (hstep i)
  rw [shockAsyms_apply, shockLeftRates_apply, shockRightRates_apply, shockAsym_def,
    Real.sq_sqrt hcore.2.1.le, div_mul_cancel₀ _ hcore.2.2]

/-- Identity `d_i^2 * d_i^ℓ = d_i^r` under `IsShockStable r ℓ ρ` (`0 < r, 0 < ℓ, r ≠ ℓ`). -/
theorem shockAsyms_sq_mul_shockLeftRates {N : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ} (hr : 0 < r)
    (hℓ : 0 < ℓ) (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) (i : Fin N) :
    shockAsyms r ℓ ρ i ^ 2 * shockLeftRates r ℓ ρ i = shockRightRates r ℓ ρ i := by
  rw [shockAsyms_apply, shockLeftRates_apply, shockRightRates_apply, shockAsym_sq hr hℓ hne (hs i)]
  exact div_mul_cancel₀ _ (shockJumpLeft_pos hr hℓ hne (hs i)).ne'

/-- Single-shock reduction (`Rem:RW`): reindexing `shockMatrix dL dR L` under
`shockConfigOneEquiv L` equals the reflecting biased random-walk matrix `rwMatrix (dL 0) (dR 0) L`.
-/
theorem shockMatrix_one_eq_rwMatrix (dL dR : Fin 1 → ℝ) (L : ℕ) :
    Matrix.reindex (shockConfigOneEquiv L) (shockConfigOneEquiv L) (shockMatrix dL dR L) =
      rwMatrix (dL 0) (dR 0) L := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, shockMatrix_apply, Fin.sum_univ_one,
    rwMatrix_apply]
  let x := (shockConfigOneEquiv L).symm u
  let y := (shockConfigOneEquiv L).symm v
  have hx0 : x.pos 0 = u := shockConfigOneEquiv_symm_apply L u 0
  have hy0 : y.pos 0 = v := shockConfigOneEquiv_symm_apply L v 0
  have hxy_iff : y = x ↔ v = u := by
    constructor
    · intro h; rw [← hy0, ← hx0, h]
    · intro h; ext i; rw [Subsingleton.elim i 0, hy0, hx0, h]
  have hCL_iff : CanHopLeft x 0 ↔ u.val ≠ 0 := by
    refine ⟨fun h ↦ ?_, fun hu ↦ ⟨by rw [hx0]; omega, fun h0 ↦ absurd h0 (by simp)⟩⟩
    have := h.1; rw [hx0] at this; omega
  have hCR_iff : CanHopRight x 0 ↔ u.val + 1 ≠ L := by
    refine ⟨fun h ↦ ?_, fun hu ↦ ⟨by rw [hx0]; have := u.isLt; omega, fun h1 ↦ absurd h1 (by simp)⟩⟩
    have := h.1; rw [hx0] at this; omega
  have hLpart : (if h : CanHopLeft x 0 then
        dL 0 * ((if y = hopLeft x 0 h then (1 : ℝ) else 0) - if y = x then 1 else 0)
      else 0) =
      dL 0 * (if u.val = 0 then 0 else 1) *
        ((if v.val + 1 = u.val then (1 : ℝ) else 0) - if v = u then 1 else 0) := by
    by_cases hu : u.val = 0
    · have hnot : ¬ CanHopLeft x 0 := fun h ↦ hCL_iff.mp h hu
      rw [dite_eq_right hnot, ite_eq_left hu, mul_zero, zero_mul]
    · have hCL : CanHopLeft x 0 := hCL_iff.mpr hu
      have hhl_iff : y = hopLeft x 0 hCL ↔ v.val + 1 = u.val := by
        constructor
        · intro heq
          have hv := congrArg Fin.val (congrFun (congrArg ShockConfig.pos heq) 0)
          rw [hopLeft_pos_self] at hv
          dsimp at hv
          rw [hx0, hy0] at hv
          omega
        · intro hv
          refine ShockConfig.ext (funext fun i ↦ ?_)
          rw [Subsingleton.elim i 0, hopLeft_pos_self, hy0]
          exact Fin.ext (by dsimp; rw [hx0]; omega)
      rw [dite_eq_left hCL, ite_eq_right hu, mul_one]
      simp only [hhl_iff, hxy_iff]
  have hRpart : (if h : CanHopRight x 0 then
        dR 0 * ((if y = hopRight x 0 h then (1 : ℝ) else 0) - if y = x then 1 else 0)
      else 0) =
      dR 0 * (if u.val + 1 = L then 0 else 1) *
        ((if v.val = u.val + 1 then (1 : ℝ) else 0) - if v = u then 1 else 0) := by
    by_cases hu : u.val + 1 = L
    · have hnot : ¬ CanHopRight x 0 := fun h ↦ hCR_iff.mp h hu
      rw [dite_eq_right hnot, ite_eq_left hu, mul_zero, zero_mul]
    · have hCR : CanHopRight x 0 := hCR_iff.mpr hu
      have hhr_iff : y = hopRight x 0 hCR ↔ v.val = u.val + 1 := by
        constructor
        · intro heq
          have hv := congrArg Fin.val (congrFun (congrArg ShockConfig.pos heq) 0)
          rw [hopRight_pos_self] at hv
          dsimp at hv
          rw [hx0, hy0] at hv
          exact hv
        · intro hv
          refine ShockConfig.ext (funext fun i ↦ ?_)
          rw [Subsingleton.elim i 0, hopRight_pos_self, hy0]
          exact Fin.ext (by dsimp; rw [hx0]; exact hv)
      rw [dite_eq_left hCR, ite_eq_right hu, mul_one]
      simp only [hhr_iff, hxy_iff]
  change _ + _ = _
  rw [hLpart, hRpart]

/-- Single-shock generator reduction (`Rem:RW`): `shockGen dL dR f` at `N = 1` agrees with
`rwGen (dL 0) (dR 0)`. -/
theorem shockGen_one_eq_rwGen (dL dR : Fin 1 → ℝ) {L : ℕ} (f : ShockConfig L 1 → ℝ) (u : Fin L) :
    shockGen dL dR f ((shockConfigOneEquiv L).symm u) =
      rwGen (dL 0) (dR 0) (fun k ↦ f ((shockConfigOneEquiv L).symm k)) u := by
  let g : Fin L → ℝ := fun k ↦ f ((shockConfigOneEquiv L).symm k)
  have hf : f = g ∘ shockConfigOneEquiv L := by
    ext x
    change f x = f ((shockConfigOneEquiv L).symm (shockConfigOneEquiv L x))
    rw [Equiv.symm_apply_apply]
  have hL := congrFun (shockMatrix_mulVec dL dR f) ((shockConfigOneEquiv L).symm u)
  rw [← hL, ← rwMatrix_mulVec, hf]
  have hre : rwMatrix (dL 0) (dR 0) L =
      Matrix.reindex (shockConfigOneEquiv L) (shockConfigOneEquiv L) (shockMatrix dL dR L) :=
    (shockMatrix_one_eq_rwMatrix dL dR L).symm
  rw [hre, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine (Equiv.sum_comp (shockConfigOneEquiv L).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply,
    Equiv.apply_symm_apply]
end ShockRatesAndGenerator

/-! ### 2. Reversibility and stationary distribution (`Prop:revshockproc`) -/

section ReversibilityAndStationarity
/-- Unnormalized reversible measure weight `π(x) = ∏_{i} d_i^{2 x_i}` of the `N`-particle shock
exclusion process (`Prop:revshockproc`, `\eref{revshockmeasN}`). -/
def shockRevWeight {N : ℕ} (d : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) : ℝ :=
  ∏ i : Fin N, d i ^ (2 * (x.pos i).val)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockRevWeight`. -/
lemma shockRevWeight_def {N : ℕ} (d : Fin N → ℝ) {L : ℕ} :
    shockRevWeight d (L := L) = fun x ↦ ∏ i : Fin N, d i ^ (2 * (x.pos i).val) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockRevWeight`. -/
@[simp, grind =]
lemma shockRevWeight_apply {N : ℕ} (d : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) :
    shockRevWeight d x = ∏ i : Fin N, d i ^ (2 * (x.pos i).val) := rfl

/-- Nonnegativity of `Papers.arxiv_2211_02844.shockRevWeight d x` for `d : Fin N → ℝ`. -/
theorem shockRevWeight_nonneg {N : ℕ} (d : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) :
    0 ≤ shockRevWeight d x := by
  rw [shockRevWeight_apply]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  rw [mul_comm 2 (x.pos i).val, pow_mul]
  exact sq_nonneg (d i ^ (x.pos i).val)

/-- Strict positivity of `Papers.arxiv_2211_02844.shockRevWeight d x` when `∀ i, d i ≠ 0`. -/
theorem shockRevWeight_pos_of_ne_zero {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0) {L : ℕ}
    (x : ShockConfig L N) : 0 < shockRevWeight d x := by
  rw [shockRevWeight_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [mul_comm 2 (x.pos i).val, pow_mul]
  exact sq_pos_of_ne_zero (pow_ne_zero _ (hd i))

/-- Strict positivity of `Papers.arxiv_2211_02844.shockRevWeight d x` when `∀ i, 0 < d i`. -/
theorem shockRevWeight_pos {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {L : ℕ}
    (x : ShockConfig L N) : 0 < shockRevWeight d x :=
  shockRevWeight_pos_of_ne_zero (fun i ↦ (hd i).ne') x

/-- Left-hop weight scaling identity `π(x) = d_i^2 * π(x^{i-})` (`Prop:revshockproc`). -/
theorem shockRevWeight_hopLeft {N : ℕ} (d : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N)
    (h : CanHopLeft x i) :
    shockRevWeight d x = d i ^ 2 * shockRevWeight d (hopLeft x i h) := by
  rw [shockRevWeight_apply, shockRevWeight_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, d j ^ (2 * ((hopLeft x i h).pos j).val) =
      ∏ j ∈ Finset.univ.erase i, d j ^ (2 * (x.pos j).val) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hopLeft_pos_ne x h (Finset.ne_of_mem_erase hj)]
  have hi_pos : 0 < (x.pos i).val := h.1
  have hexp : 2 * (x.pos i).val = 2 + 2 * ((hopLeft x i h).pos i).val := by
    rw [hopLeft_pos_self]; dsimp; omega
  rw [hrest, hexp, pow_add, mul_assoc]

/-- Right-hop weight scaling identity `π(x^{i+}) = d_i^2 * π(x)` (`Prop:revshockproc`). -/
theorem shockRevWeight_hopRight {N : ℕ} (d : Fin N → ℝ) {L : ℕ} (x : ShockConfig L N) (i : Fin N)
    (h : CanHopRight x i) :
    shockRevWeight d (hopRight x i h) = d i ^ 2 * shockRevWeight d x := by
  have hL := shockRevWeight_hopLeft d (hopRight x i h) i (canHopLeft_hopRight x i h)
  rw [hopLeft_hopRight] at hL
  exact hL

/-- **Proposition (`Prop:revshockproc`)**: the `N`-particle shock exclusion process with rates
`(dL, dR)` is reversible with respect to `Papers.arxiv_2211_02844.shockRevWeight d` whenever
`∀ i, d i ^ 2 * dL i = dR i`. -/
theorem isReversibleMeasure_shockMatrix {N L : ℕ} {dL dR d : Fin N → ℝ}
    (hd : ∀ i, d i ^ 2 * dL i = dR i) :
    IsReversibleMeasure (shockMatrix dL dR L) (shockRevWeight d) := by
  rw [isReversibleMeasure_iff]
  intro x x'
  by_cases hxx' : x = x'
  · subst hxx'; rfl
  · by_cases hL : ∃ i : Fin N, ∃ h : CanHopLeft x i, x' = hopLeft x i h
    · obtain ⟨i, hi, rfl⟩ := hL
      have hR' : shockMatrix dL dR L (hopLeft x i hi) x = dR i := by
        simpa [hopRight_hopLeft] using
          shockMatrix_hopRight dL dR L (canHopRight_hopLeft x i hi)
      rw [shockMatrix_hopLeft dL dR L hi, hR', shockRevWeight_hopLeft d x i hi]
      calc d i ^ 2 * shockRevWeight d (hopLeft x i hi) * dL i
          = shockRevWeight d (hopLeft x i hi) * (d i ^ 2 * dL i) := by ring
        _ = shockRevWeight d (hopLeft x i hi) * dR i := by rw [hd i]
    · by_cases hR : ∃ i : Fin N, ∃ h : CanHopRight x i, x' = hopRight x i h
      · obtain ⟨i, hi, rfl⟩ := hR
        have hL' : shockMatrix dL dR L (hopRight x i hi) x = dL i := by
          simpa [hopLeft_hopRight] using
            shockMatrix_hopLeft dL dR L (canHopLeft_hopRight x i hi)
        rw [shockMatrix_hopRight dL dR L hi, hL', shockRevWeight_hopRight d x i hi]
        calc shockRevWeight d x * dR i
            = shockRevWeight d x * (d i ^ 2 * dL i) := by rw [hd i]
          _ = d i ^ 2 * shockRevWeight d x * dL i := by ring
      · push Not at hL hR
        have hL' : ∀ i (h : CanHopLeft x' i), x ≠ hopLeft x' i h := fun i hi heq ↦
          let ⟨h', heq'⟩ := (exists_hopLeft_iff_exists_hopRight x x' i).mp ⟨hi, heq⟩
          hR i h' heq'
        have hR' : ∀ i (h : CanHopRight x' i), x ≠ hopRight x' i h := fun i hi heq ↦
          let ⟨h', heq'⟩ := (exists_hopRight_iff_exists_hopLeft x x' i).mp ⟨hi, heq⟩
          hL i h' heq'
        rw [shockMatrix_eq_zero_of_ne dL dR L hxx' hL hR,
          shockMatrix_eq_zero_of_ne dL dR L (Ne.symm hxx') hL' hR', mul_zero, mul_zero]

/-- Reversibility of the bulk-parametrized shock exclusion process for arbitrary distinct bulk
densities `ρ j ∈ (0, 1)` when `r ≠ ℓ` (`Prop:revshockproc`). -/
theorem isReversibleMeasure_shockMatrix_of_bulk {N L : ℕ} {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ}
    (hne : r ≠ ℓ) (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (hstep : ∀ i : Fin N, ρ i.succ ≠ ρ i.castSucc) :
    IsReversibleMeasure (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
      (shockRevWeight (shockAsyms r ℓ ρ)) :=
  isReversibleMeasure_shockMatrix (shockAsyms_sq_mul_shockLeftRates_of_bulk hne hρ hstep)

/-- Reversibility of the bulk-parametrized shock exclusion process under `IsShockStable r ℓ ρ`
when `0 < r, 0 < ℓ, r ≠ ℓ` (`Prop:revshockproc`). -/
theorem isReversibleMeasure_shockMatrix_of_isShockStable {N L : ℕ} {r ℓ : ℝ}
    {ρ : Fin (N + 1) → ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ) (hs : IsShockStable r ℓ ρ) :
    IsReversibleMeasure (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
      (shockRevWeight (shockAsyms r ℓ ρ)) :=
  isReversibleMeasure_shockMatrix (shockAsyms_sq_mul_shockLeftRates hr hℓ hne hs)

/-- Normalized reversible stationary distribution `π^*(x) = (∑ y, π(y))⁻¹ * π(x)` of the
`N`-particle shock exclusion process on `ShockConfig L N`. -/
noncomputable def shockRevDist {N : ℕ} (d : Fin N → ℝ) (L : ℕ) (x : ShockConfig L N) : ℝ :=
  (∑ y : ShockConfig L N, shockRevWeight d y)⁻¹ * shockRevWeight d x

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockRevDist`. -/
lemma shockRevDist_def {N : ℕ} (d : Fin N → ℝ) (L : ℕ) :
    shockRevDist d L = fun x : ShockConfig L N ↦
      (∑ y : ShockConfig L N, shockRevWeight d y)⁻¹ * shockRevWeight d x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockRevDist`. -/
@[simp, grind =]
lemma shockRevDist_apply {N : ℕ} (d : Fin N → ℝ) (L : ℕ) (x : ShockConfig L N) :
    shockRevDist d L x = (∑ y : ShockConfig L N, shockRevWeight d y)⁻¹ * shockRevWeight d x := rfl

/-- Strict positivity of the partition sum `∑ y : ShockConfig L N, shockRevWeight d y` when
`N ≤ L` and `∀ i, d i ≠ 0`. -/
theorem sum_shockRevWeight_pos_of_ne_zero {N L : ℕ} (hNL : N ≤ L) {d : Fin N → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    0 < ∑ y : ShockConfig L N, shockRevWeight d y := by
  obtain ⟨y₀⟩ := (nonempty_shockConfig_iff L N).mpr hNL
  exact Finset.sum_pos' (fun y _ ↦ shockRevWeight_nonneg d y)
    ⟨y₀, Finset.mem_univ y₀, shockRevWeight_pos_of_ne_zero hd y₀⟩

/-- Strict positivity of the partition sum `∑ y : ShockConfig L N, shockRevWeight d y` when
`N ≤ L` and `∀ i, 0 < d i`. -/
theorem sum_shockRevWeight_pos {N L : ℕ} (hNL : N ≤ L) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    0 < ∑ y : ShockConfig L N, shockRevWeight d y :=
  sum_shockRevWeight_pos_of_ne_zero hNL fun i ↦ (hd i).ne'

/-- `Papers.arxiv_2211_02844.shockRevDist d L` is a probability distribution on
`ShockConfig L N` when `N ≤ L` and `∀ i, d i ≠ 0`. -/
theorem isProbDist_shockRevDist_of_ne_zero {N L : ℕ} (hNL : N ≤ L) {d : Fin N → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    IsProbDist (shockRevDist d L) := by
  rw [isProbDist_iff]
  have hsum_pos : 0 < ∑ y : ShockConfig L N, shockRevWeight d y :=
    sum_shockRevWeight_pos_of_ne_zero hNL hd
  refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (shockRevWeight_nonneg d x), ?_⟩
  simp only [shockRevDist_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hsum_pos.ne'

/-- `Papers.arxiv_2211_02844.shockRevDist d L` is a probability distribution on
`ShockConfig L N` when `N ≤ L` and `∀ i, 0 < d i`. -/
theorem isProbDist_shockRevDist {N L : ℕ} (hNL : N ≤ L) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    IsProbDist (shockRevDist d L) :=
  isProbDist_shockRevDist_of_ne_zero hNL fun i ↦ (hd i).ne'

/-- Strict positivity of `Papers.arxiv_2211_02844.shockRevDist d L x` when `∀ i, 0 < d i`. -/
theorem shockRevDist_pos {N L : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (x : ShockConfig L N) :
    0 < shockRevDist d L x := by
  have hNL : N ≤ L := (nonempty_shockConfig_iff L N).mp ⟨x⟩
  rw [shockRevDist_apply]
  exact mul_pos (inv_pos.mpr (sum_shockRevWeight_pos hNL hd)) (shockRevWeight_pos hd x)

/-- `Papers.arxiv_2211_02844.shockRevDist d L` is reversible for
`Papers.arxiv_2211_02844.shockMatrix dL dR L` when `∀ i, d i ^ 2 * dL i = dR i`. -/
theorem isReversibleMeasure_shockMatrix_shockRevDist {N L : ℕ} {dL dR d : Fin N → ℝ}
    (hd : ∀ i, d i ^ 2 * dL i = dR i) :
    IsReversibleMeasure (shockMatrix dL dR L) (shockRevDist d L) := by
  rw [isReversibleMeasure_iff]
  intro x y
  simp only [shockRevDist_apply, mul_assoc]
  congr 1
  exact (isReversibleMeasure_iff _ _).mp (isReversibleMeasure_shockMatrix hd) x y

/-- Stationarity `shockRevDist d L ᵥ* shockMatrix dL dR L = 0` whenever `0 ≤ dL`, `0 ≤ dR`, and
`∀ i, d i ^ 2 * dL i = dR i`. -/
theorem vecMul_shockMatrix_shockRevDist {N L : ℕ} {dL dR d : Fin N → ℝ}
    (hdL : ∀ i, 0 ≤ dL i) (hdR : ∀ i, 0 ≤ dR i) (hd : ∀ i, d i ^ 2 * dL i = dR i) :
    shockRevDist d L ᵥ* shockMatrix dL dR L = 0 :=
  (isReversibleMeasure_shockMatrix_shockRevDist hd).vecMul_eq_zero
    (isMarkovGenerator_shockMatrix hdL hdR)

private lemma prod_div_zpow_telescope {m : ℕ} {j : Fin (m + 2) → ℝ} (hj : ∀ k, j k ≠ 0)
    (a : Fin (m + 1) → ℤ) :
    (∏ i : Fin (m + 1), (j i.succ / j i.castSucc) ^ a i) =
      (j 0) ^ (-a ⟨0, Nat.succ_pos m⟩) *
        (∏ i : Fin m,
          (j ⟨i.val + 1, by omega⟩) ^
            (a ⟨i.val, by omega⟩ - a ⟨i.val + 1, by omega⟩)) *
        (j (Fin.last (m + 1))) ^ (a ⟨m, Nat.lt_succ_self m⟩) := by
  have hsplit : ∀ i : Fin (m + 1),
      (j i.succ / j i.castSucc) ^ a i = j i.succ ^ a i * j i.castSucc ^ (-a i) := fun i ↦ by
    rw [div_zpow, div_eq_mul_inv, ← _root_.zpow_neg]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin (m + 1), j i.succ ^ a i) =
      (∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ a ⟨i.val, by omega⟩) *
        j (Fin.last (m + 1)) ^ a ⟨m, Nat.lt_succ_self m⟩ := by
    rw [Fin.prod_univ_castSucc]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    rw [hlast]
    rfl
  have h2 : (∏ i : Fin (m + 1), j i.castSucc ^ (-a i)) =
      j 0 ^ (-a ⟨0, Nat.succ_pos m⟩) *
        ∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ (-a ⟨i.val + 1, by omega⟩) := by
    rw [Fin.prod_univ_succ]
    congr 1
  rw [h1, h2]
  have hcomb : (∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ a ⟨i.val, by omega⟩) *
      (∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ (-a ⟨i.val + 1, by omega⟩)) =
      ∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ (a ⟨i.val, by omega⟩ - a ⟨i.val + 1, by omega⟩) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_add₀ (hj ⟨i.val + 1, by omega⟩), sub_eq_add_neg]
  calc
    (∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ a ⟨i.val, by omega⟩) *
        j (Fin.last (m + 1)) ^ a ⟨m, Nat.lt_succ_self m⟩ *
        (j 0 ^ (-a ⟨0, Nat.succ_pos m⟩) *
          ∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ (-a ⟨i.val + 1, by omega⟩))
        = j 0 ^ (-a ⟨0, Nat.succ_pos m⟩) *
            ((∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ a ⟨i.val, by omega⟩) *
              ∏ i : Fin m, j ⟨i.val + 1, by omega⟩ ^ (-a ⟨i.val + 1, by omega⟩)) *
            j (Fin.last (m + 1)) ^ a ⟨m, Nat.lt_succ_self m⟩ := by ring
    _ = _ := by rw [hcomb]

/-- Current-ratio telescoping formula for
`Papers.arxiv_2211_02844.shockRevWeight (shockAsyms r ℓ ρ) x` when `1 ≤ N`, `r ≠ ℓ`,
`∀ j, 0 < ρ j ∧ ρ j < 1`, and `∀ i, ρ i.succ ≠ ρ i.castSucc` (repaired `\eref{invmeasN}`). -/
theorem shockRevWeight_eq_current_ratio {N L : ℕ} (hN : 1 ≤ N) {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ}
    (hne : r ≠ ℓ) (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (hstep : ∀ i : Fin N, ρ i.succ ≠ ρ i.castSucc) (x : ShockConfig L N) :
    shockRevWeight (shockAsyms r ℓ ρ) x =
      (asepCurrent r ℓ (ρ 0)) ^ (-((x.pos ⟨0, hN⟩).val : ℤ)) *
        (∏ i : Fin (N - 1),
          (asepCurrent r ℓ (ρ ⟨i.val + 1, by omega⟩)) ^
            (((x.pos ⟨i.val, by omega⟩).val : ℤ) -
              ((x.pos ⟨i.val + 1, by omega⟩).val : ℤ))) *
        (asepCurrent r ℓ (ρ (Fin.last N))) ^ ((x.pos ⟨N - 1, by omega⟩).val : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  have hcur_ne : ∀ k : Fin (m + 2), asepCurrent r ℓ (ρ k) ≠ 0 := fun k ↦ by
    rw [asepCurrent_def]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (hρ k).1.ne') (sub_pos.mpr (hρ k).2).ne'
  have hterm : ∀ i : Fin (m + 1),
      shockAsyms r ℓ ρ i ^ (2 * (x.pos i).val) =
        (asepCurrent r ℓ (ρ i.succ) / asepCurrent r ℓ (ρ i.castSucc)) ^
          ((x.pos i).val : ℤ) := fun i ↦ by
    have hcore := shockJumpRight_div_shockJumpLeft_of_bulk hne (hρ i.castSucc).1
      (hρ i.castSucc).2 (hρ i.succ).1 (hρ i.succ).2 (hstep i)
    rw [pow_mul, shockAsyms_apply, shockAsym_def, Real.sq_sqrt hcore.2.1.le, hcore.1,
      zpow_natCast]
  rw [shockRevWeight_apply]
  simp_rw [hterm]
  exact prod_div_zpow_telescope hcur_ne fun i ↦ ((x.pos i).val : ℤ)
end ReversibilityAndStationarity

/-! ### 3. Irreducibility and combinatorial cardinality -/

section IrreducibilityAndCardinality
private lemma pow_add_pos_shock {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ A i j) {m n : ℕ} {i k j : S}
    (hm : 0 < (A ^ m) i k) (hn : 0 < (A ^ n) k j) : 0 < (A ^ (m + n)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun l _ ↦ mul_nonneg (pow_apply_nonneg hnn m i l) (pow_apply_nonneg hnn n l j))
    ⟨k, Finset.mem_univ k, mul_pos hm hn⟩

/-- Off-diagonal irreducibility of `Papers.arxiv_2211_02844.shockMatrix dL dR L` when
`1 ≤ N < L`, `∀ i, 0 < dL i`, and `∀ i, 0 < dR i`. -/
theorem isIrreducible_offDiagPart_shockMatrix {N L : ℕ} (hN : 1 ≤ N) (hNL : N < L)
    {dL dR : Fin N → ℝ} (hdL : ∀ i, 0 < dL i) (hdR : ∀ i, 0 < dR i) :
    (shockMatrix dL dR L).offDiagPart.IsIrreducible := by
  let A := (shockMatrix dL dR L).offDiagPart
  have hQ := isMarkovGenerator_shockMatrix (L := L) (fun i ↦ (hdL i).le) (fun i ↦ (hdR i).le)
  have hnn : ∀ x y : ShockConfig L N, 0 ≤ A x y := fun x y ↦ by
    dsimp only [A]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Matrix.offDiagPart_apply_of_ne _ hxy]; exact hQ.offDiag hxy
  have hstepL : ∀ x : ShockConfig L N, ∀ i : Fin N, ∀ h : CanHopLeft x i,
      0 < A x (hopLeft x i h) := fun x i h ↦ by
    dsimp only [A]
    rw [Matrix.offDiagPart_apply_of_ne _ (hopLeft_ne_self x i h).symm, shockMatrix_hopLeft]
    exact hdL i
  have hstepR : ∀ x : ShockConfig L N, ∀ i : Fin N, ∀ h : CanHopRight x i,
      0 < A x (hopRight x i h) := fun x i h ↦ by
    dsimp only [A]
    rw [Matrix.offDiagPart_apply_of_ne _ (hopRight_ne_self x i h).symm, shockMatrix_hopRight]
    exact hdR i
  have hsym : ∀ x y : ShockConfig L N, 0 < A x y → 0 < A y x := by
    intro x y hpos
    by_cases hxy : x = y
    · subst hxy; dsimp only [A] at hpos; rw [Matrix.offDiagPart_apply_diag] at hpos
      exact False.elim (lt_irrefl 0 hpos)
    have hker : 0 < shockJumpKernel dL dR x y := by
      dsimp only [A] at hpos
      rwa [Matrix.offDiagPart_apply_of_ne _ hxy, shockMatrix_def, jumpRateMatrix_of_ne _ hxy]
        at hpos
    by_cases hL : ∃ i : Fin N, ∃ h : CanHopLeft x i, y = hopLeft x i h
    · obtain ⟨i, hi, rfl⟩ := hL
      exact hstepR (hopLeft x i hi) i (canHopRight_hopLeft x i hi) |>.trans_eq
        (congrArg (A (hopLeft x i hi)) (hopRight_hopLeft x i hi))
    · by_cases hR : ∃ i : Fin N, ∃ h : CanHopRight x i, y = hopRight x i h
      · obtain ⟨i, hi, rfl⟩ := hR
        exact hstepL (hopRight x i hi) i (canHopLeft_hopRight x i hi) |>.trans_eq
          (congrArg (A (hopRight x i hi)) (hopLeft_hopRight x i hi))
      · push Not at hL hR
        rw [shockJumpKernel_eq_zero_of_ne dL dR hL hR] at hker
        exact False.elim (lt_irrefl 0 hker)
  let x₀ : ShockConfig L N := ⟨Fin.castLE hNL.le, fun _ _ hab ↦ hab⟩
  let pot : ShockConfig L N → ℕ := fun x ↦ ∑ i : Fin N, (x.pos i).val
  have hto0 : ∀ x : ShockConfig L N, ∃ m : ℕ, 0 < (A ^ m) x x₀ := by
    have hrec : ∀ w : ℕ, ∀ x : ShockConfig L N, pot x = w → ∃ m : ℕ, 0 < (A ^ m) x x₀ := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro x hw
        by_cases hbase : ∀ i : Fin N, (x.pos i).val = i.val
        · have heq : x = x₀ := by ext i; exact hbase i
          subst heq
          exact ⟨0, by simp⟩
        · push Not at hbase
          let moved := Finset.univ.filter (fun i : Fin N ↦ i.val < (x.pos i).val)
          have hne_moved : moved.Nonempty := by
            obtain ⟨i, hi⟩ := hbase
            have hle := (shockConfig_val_bounds x i).1
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
          let i := moved.min' hne_moved
          have hi_mem : i ∈ moved := Finset.min'_mem moved hne_moved
          have hi_lt : i.val < (x.pos i).val := (Finset.mem_filter.mp hi_mem).2
          have hCL : CanHopLeft x i := by
            refine ⟨by omega, fun hi0 ↦ ?_⟩
            let prev : Fin N := ⟨i.val - 1, by omega⟩
            have hnot_mem : prev ∉ moved := fun hm ↦ by
              have hle := Finset.min'_le moved prev hm
              change i.val ≤ prev.val at hle
              dsimp [prev] at hle
              omega
            have hle_prev : (x.pos prev).val ≤ prev.val := by
              by_contra hgt
              push Not at hgt
              exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hgt⟩)
            dsimp [prev] at hle_prev ⊢
            omega
          let x₁ := hopLeft x i hCL
          have hstep1 : 0 < (A ^ 1) x x₁ := by simpa [pow_one] using hstepL x i hCL
          have hpot : pot x₁ < w := by
            rw [← hw]
            simp only [pot]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            have hrest : ∑ j ∈ Finset.univ.erase i, (x₁.pos j).val =
                ∑ j ∈ Finset.univ.erase i, (x.pos j).val :=
              Finset.sum_congr rfl fun j hj ↦ by
                dsimp [x₁]
                rw [hopLeft_pos_ne x hCL (Finset.ne_of_mem_erase hj)]
            rw [hrest]
            dsimp [x₁]
            rw [hopLeft_pos_self]
            dsimp
            omega
          obtain ⟨m, hm⟩ := ih (pot x₁) hpot x₁ rfl
          exact ⟨1 + m, pow_add_pos_shock hnn hstep1 hm⟩
    exact fun x ↦ hrec (pot x) x rfl
  have hfrom0 : ∀ y : ShockConfig L N, ∃ n : ℕ, 0 < (A ^ n) x₀ y := by
    have hpow_sym : ∀ n x y, 0 < (A ^ n) x y → 0 < (A ^ n) y x := by
      intro n
      induction n with
      | zero => intro x y h; by_cases he : x = y <;> simp_all
      | succ n ih =>
        intro x y h
        rw [pow_succ, Matrix.mul_apply] at h
        rw [pow_succ', Matrix.mul_apply]
        obtain ⟨z, -, hpos⟩ := (Finset.sum_pos_iff_of_nonneg fun u _ ↦
          mul_nonneg (pow_apply_nonneg hnn n x u) (hnn u y)).mp h
        have h1 : 0 < (A ^ n) x z := by
          by_contra hc; push Not at hc
          have h0 : (A ^ n) x z = 0 := le_antisymm hc (pow_apply_nonneg hnn n x z)
          simp [h0] at hpos
        have h2 : 0 < A z y := by
          by_contra hc; push Not at hc
          have h0 : A z y = 0 := le_antisymm hc (hnn z y)
          simp [h0] at hpos
        exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (hnn y u) (pow_apply_nonneg hnn n u x))
          ⟨z, Finset.mem_univ z, mul_pos (hsym z y h2) (ih x z h1)⟩
    exact fun y ↦ let ⟨n, hn⟩ := hto0 y; ⟨n, hpow_sym n y x₀ hn⟩
  have hloop : 0 < (A ^ 2) x₀ x₀ := by
    let last : Fin N := ⟨N - 1, by omega⟩
    have hCR : CanHopRight x₀ last := by
      refine ⟨?_, fun hlt ↦ by dsimp [last] at hlt; omega⟩
      dsimp [x₀, last]
      omega
    rw [pow_two, Matrix.mul_apply]
    exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (hnn x₀ u) (hnn u x₀))
      ⟨hopRight x₀ last hCR, Finset.mem_univ _,
        mul_pos (hstepR x₀ last hCR) (hsym x₀ _ (hstepR x₀ last hCR))⟩
  refine (isIrreducible_iff_exists_pow_pos hnn).mpr fun x y ↦ ?_
  obtain ⟨m, hm⟩ := hto0 x
  obtain ⟨n, hn⟩ := hfrom0 y
  exact ⟨m + 2 + n, by omega,
    pow_add_pos_shock hnn (pow_add_pos_shock hnn hm hloop) hn⟩

/-- Canonical equivalence between `Papers.arxiv_2211_02844.ShockConfig L N` and
`N`-element subsets of `Fin L`. -/
def shockConfigFinsetEquiv (L N : ℕ) : ShockConfig L N ≃ {s : Finset (Fin L) // s.card = N} where
  toFun x := ⟨Finset.univ.image x.pos, by
    rw [Finset.card_image_of_injective _ x.strictMono.injective, Finset.card_univ,
      Fintype.card_fin]⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv x := by
    refine ShockConfig.ext (funext fun i ↦ ?_)
    have hmem : ∀ j : Fin N, x.pos j ∈ Finset.univ.image x.pos := fun j ↦
      Finset.mem_image_of_mem x.pos (Finset.mem_univ j)
    have hcard : (Finset.univ.image x.pos).card = N := by
      rw [Finset.card_image_of_injective _ x.strictMono.injective, Finset.card_univ,
        Fintype.card_fin]
    have heq : x.pos = (Finset.univ.image x.pos).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard hmem x.strictMono
    exact (congrFun heq i).symm
  right_inv s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact s.1.orderEmbOfFin_mem s.2 i
    · intro ha
      have hr : a ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      exact hr

/-- Forward image evaluation of `Papers.arxiv_2211_02844.shockConfigFinsetEquiv`. -/
@[simp]
lemma shockConfigFinsetEquiv_apply (L N : ℕ) (x : ShockConfig L N) :
    (shockConfigFinsetEquiv L N x).1 = Finset.univ.image x.pos := rfl

/-- Inverse position-map evaluation of `Papers.arxiv_2211_02844.shockConfigFinsetEquiv`. -/
@[simp]
lemma shockConfigFinsetEquiv_symm_apply (L N : ℕ) (s : {s : Finset (Fin L) // s.card = N}) :
    ((shockConfigFinsetEquiv L N).symm s).pos = s.1.orderEmbOfFin s.2 := rfl

/-- Combinatorial cardinality `Fintype.card (ShockConfig L N) = Nat.choose L N`. -/
theorem card_shockConfig (L N : ℕ) : Fintype.card (ShockConfig L N) = Nat.choose L N := by
  let e : {s : Finset (Fin L) // s.card = N} ≃
      (Finset.powersetCard N (Finset.univ : Finset (Fin L))) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((shockConfigFinsetEquiv L N).trans e), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
end IrreducibilityAndCardinality

/-! ### 4. Joint non-vacuity and sharpness witnesses -/

section Witnesses
/-- Joint non-vacuity witness (`L = 3, N = 2, r = 4, ℓ = 1`): with `ρ = ![1/5, 1/2, 4/5]`, all
hypotheses hold simultaneously—microscopic shock stability, Markov generator property,
off-diagonal irreducibility, positive reversible stationary distribution, detailed balance, and
binomial state-space cardinality `Nat.choose 3 2 = 3`. -/
theorem shockProcess_nonvacuity_witness :
    let r : ℝ := 4
    let ℓ : ℝ := 1
    let ρ : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]
    let dL := shockLeftRates r ℓ ρ
    let dR := shockRightRates r ℓ ρ
    let d := shockAsyms r ℓ ρ
    let Q := shockMatrix dL dR 3
    let π := shockRevDist d 3
    IsShockStable r ℓ ρ ∧
      Q.IsMarkovGenerator ∧
      Q.offDiagPart.IsIrreducible ∧
      IsProbDist π ∧
      IsReversibleMeasure Q π ∧
      π ᵥ* Q = 0 ∧
      Fintype.card (ShockConfig 3 2) = 3 ∧
      dL 0 = 8 / 5 ∧
      dR 0 = 5 / 2 ∧
      d 0 = 5 / 4 ∧
      dL 1 = 5 / 2 ∧
      dR 1 = 8 / 5 ∧
      d 1 = 4 / 5 := by
  intro r ℓ ρ dL dR d Q π
  have hr : 0 < r := by norm_num
  have hℓ : 0 < ℓ := by norm_num
  have hne : r ≠ ℓ := by norm_num
  have hq : asepQ r ℓ ^ 2 = 4 := by
    rw [asepQ_sq hr.le hℓ.le]; norm_num
  have hs : IsShockStable r ℓ ρ := by
    intro i
    fin_cases i
    · rw [isShockStableStep_def]
      refine ⟨by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], ?_⟩
      rw [hq, fugacity_def, fugacity_def]; norm_num [ρ]
    · rw [isShockStableStep_def]
      refine ⟨by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], ?_⟩
      rw [hq, fugacity_def, fugacity_def]; norm_num [ρ]
  have hdL_pos : ∀ i : Fin 2, 0 < dL i := shockLeftRates_pos hr hℓ hne hs
  have hdR_pos : ∀ i : Fin 2, 0 < dR i := shockRightRates_pos hr hℓ hne hs
  have hd_pos : ∀ i : Fin 2, 0 < d i := shockAsyms_pos hr hℓ hne hs
  have hbal : ∀ i : Fin 2, d i ^ 2 * dL i = dR i :=
    shockAsyms_sq_mul_shockLeftRates hr hℓ hne hs
  have hdL0 : dL 0 = 8 / 5 := by
    dsimp only [dL]
    rw [shockLeftRates_apply, shockJumpLeft_def, asepCurrent_def]; norm_num [ρ, r, ℓ]
  have hdR0 : dR 0 = 5 / 2 := by
    dsimp only [dR]
    rw [shockRightRates_apply, shockJumpRight_def, asepCurrent_def]; norm_num [ρ, r, ℓ]
  have hd0 : d 0 = 5 / 4 := by
    dsimp only [d]
    rw [shockAsyms_apply, shockAsym_def]
    have hdL0' : shockJumpLeft r ℓ (ρ (0 : Fin 2).castSucc) (ρ (0 : Fin 2).succ) = 8 / 5 := hdL0
    have hdR0' : shockJumpRight r ℓ (ρ (0 : Fin 2).castSucc) (ρ (0 : Fin 2).succ) = 5 / 2 := hdR0
    rw [hdL0', hdR0', show (5 / 2 : ℝ) / (8 / 5) = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdL1 : dL 1 = 5 / 2 := by
    dsimp only [dL]
    rw [shockLeftRates_apply, shockJumpLeft_def, asepCurrent_def]; norm_num [ρ, r, ℓ]
  have hdR1 : dR 1 = 8 / 5 := by
    dsimp only [dR]
    rw [shockRightRates_apply, shockJumpRight_def, asepCurrent_def]; norm_num [ρ, r, ℓ]
  have hd1 : d 1 = 4 / 5 := by
    dsimp only [d]
    rw [shockAsyms_apply, shockAsym_def]
    have hdL1' : shockJumpLeft r ℓ (ρ (1 : Fin 2).castSucc) (ρ (1 : Fin 2).succ) = 5 / 2 := hdL1
    have hdR1' : shockJumpRight r ℓ (ρ (1 : Fin 2).castSucc) (ρ (1 : Fin 2).succ) = 8 / 5 := hdR1
    rw [hdL1', hdR1', show (8 / 5 : ℝ) / (5 / 2) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hs,
    isMarkovGenerator_shockMatrix (fun i ↦ (hdL_pos i).le) (fun i ↦ (hdR_pos i).le),
    isIrreducible_offDiagPart_shockMatrix (by omega) (by omega) hdL_pos hdR_pos,
    isProbDist_shockRevDist (by omega) hd_pos,
    isReversibleMeasure_shockMatrix_shockRevDist hbal,
    vecMul_shockMatrix_shockRevDist (fun i ↦ (hdL_pos i).le) (fun i ↦ (hdR_pos i).le) hbal,
    by rw [card_shockConfig]; decide,
    hdL0, hdR0, hd0, hdL1, hdR1, hd1⟩

/-- Sharpness witness for `N < L` in
`Papers.arxiv_2211_02844.isIrreducible_offDiagPart_shockMatrix`: when `N = L = 2`,
`ShockConfig 2 2` is `Unique` so `(shockMatrix dL dR 2).offDiagPart = 0` and fails
`Matrix.IsIrreducible` for any rates `dL, dR : Fin 2 → ℝ`. -/
theorem shockMatrix_two_two_not_isIrreducible (dL dR : Fin 2 → ℝ) :
    ¬ (shockMatrix dL dR 2).offDiagPart.IsIrreducible := by
  intro hIrr
  have hoff0 : (shockMatrix dL dR 2).offDiagPart = 0 := by
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  obtain ⟨k, hk, hpos⟩ :=
    (isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr default default
  rw [hoff0, zero_pow hk.ne'] at hpos
  simp at hpos
end Witnesses
end Papers.arxiv_2211_02844
