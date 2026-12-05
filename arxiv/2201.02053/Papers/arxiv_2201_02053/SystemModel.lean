module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v1), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring

/-!
# System Model for Cyclic-Prefixed Single-Carrier RIS Transmission

Formalizes Section II of Li et al. (`arXiv:2201.02053v1`): RIS reflection coefficients and linear
convolution for cascaded channels, Nakagami-$m$ fading density correspondence, normalized $M$-PSK
constellations, discrete RIS phase shifts, cyclic prefix insertion, cyclic delay diversity via RIS
phase modulation, equivalent channel impulse response (CIR) construction under non-overlapping
multipath delay constraints, packed active-tap CIR vector and embedding, circulant duality of the
baseband input-output model, energy per bit, and spectral efficiency.

## Main declarations

- `Papers.arxiv_2201_02053.risReflectionCoeff`, `Papers.arxiv_2201_02053.linearConv`,
  `Papers.arxiv_2201_02053.zeroPadChannel_linearConv_eq_cyclicConv`: RIS reflection coefficient,
  cascaded linear convolution, and cyclic-convolution identity.
- `Papers.arxiv_2201_02053.nakagamiPDFReal_eq_paper_form`: equivalence of eq. `(1)` with
  `TauCeti.Probability.nakagamiPDFReal`.
- `Papers.arxiv_2201_02053.pskSymbol`, `Papers.arxiv_2201_02053.IsPSKVector`: normalized
  $M$-PSK constellation symbols and symbol blocks.
- `Papers.arxiv_2201_02053.risPhaseSet`, `Papers.arxiv_2201_02053.risPhaseShift`: discrete RIS
  phase alphabet $\{2\pi m / M \mid m \in \mathrm{Fin}\, M\}$ and group phase-shift vector.
- `Papers.arxiv_2201_02053.ris_phase_shift_realizes_cyclic_delay`: multiplicative RIS phase
  modulation transforms a cyclic-prefixed $M$-PSK block into its cyclically delayed counterpart.
- `Papers.arxiv_2201_02053.equivCIR`, `Papers.arxiv_2201_02053.delay_mul_le_iff_le_div`,
  `Papers.arxiv_2201_02053.equivCIR_eq_blockConcat`, `Papers.arxiv_2201_02053.packedCIR`,
  `Papers.arxiv_2201_02053.activeTapEmbed`: superposition of cyclically shifted channel impulse
  responses, cyclic delay guard equivalence `Δ ≤ ⌊N / (R + 1)⌋`, disjoint block structure, and
  packed $L_s$-tap representation.
- `Papers.arxiv_2201_02053.receivedSignal_eq_mulVec_equivCIR`,
  `Papers.arxiv_2201_02053.receivedSignal_eq_circulant_equivCIR`: equivalence of the three
  baseband received-signal representations.
- `Papers.arxiv_2201_02053.spectralEfficiency`, `Papers.arxiv_2201_02053.energyPerBit`:
  CPSC-RIS spectral efficiency in bps/Hz and transmitted energy per bit.

## Source correspondence

- `CPSC-RIS.tex`, Section II (`L74-L139`), ,
  , –.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2201_02053

/-- The `m`-th normalized `M`-ary PSK constellation symbol `exp (2 * π * I * m / M)`. -/
noncomputable def pskSymbol (M : ℕ) (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))

theorem pskSymbol_def (M m : ℕ) :
    pskSymbol M m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) := by rfl

@[simp]
theorem pskSymbol_zero (M : ℕ) : pskSymbol M 0 = 1 := by
  simp [pskSymbol_def]

theorem pskSymbol_add (M a b : ℕ) :
    pskSymbol M (a + b) = pskSymbol M a * pskSymbol M b := by
  simp only [pskSymbol_def, Nat.cast_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem pskSymbol_sub_eq_mul_inv (M : ℕ) [NeZero M] (a b : ℕ) :
    pskSymbol M ((a + (M - b % M)) % M) = pskSymbol M a * (pskSymbol M b)⁻¹ := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : ∀ k : ℕ, pskSymbol M (k % M) = pskSymbol M k := by
    intro k
    have hk : k = M * (k / M) + k % M := (Nat.div_add_mod k M).symm
    conv_rhs => rw [hk, pskSymbol_add]
    have hmul : pskSymbol M (M * (k / M)) = 1 := by
      simp only [pskSymbol_def, Nat.cast_mul]
      have : 2 * Real.pi * Complex.I * ((M : ℂ) * ((k / M : ℕ) : ℂ)) / (M : ℂ) =
          ((k / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM]
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hmul, one_mul]
  rw [hmod, pskSymbol_add, ← hmod b]
  have hb_lt : b % M < M := Nat.mod_lt b (Nat.pos_of_ne_zero (NeZero.ne M))
  have hsum : (M - b % M) + b % M = M := Nat.sub_add_cancel (Nat.le_of_lt hb_lt)
  have hprod : pskSymbol M (M - b % M) * pskSymbol M (b % M) = 1 := by
    rw [← pskSymbol_add, hsum]
    simp only [pskSymbol_def]
    have : 2 * Real.pi * Complex.I * (M : ℂ) / (M : ℂ) = 2 * Real.pi * Complex.I := by
      field_simp [hM]
    rw [this, Complex.exp_two_pi_mul_I]
  have hinv : pskSymbol M (M - b % M) = (pskSymbol M (b % M))⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  rw [hinv]

/-- Every normalized `M`-PSK symbol has unit modulus. -/
theorem norm_pskSymbol (M m : ℕ) : ‖pskSymbol M m‖ = 1 := by
  rw [pskSymbol_def, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)).re = 0 := by
    have : 2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ) =
        ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- Predicate asserting that each entry of `x : ZMod N → ℂ` belongs to the normalized
`M`-ary PSK constellation `{exp(2π i m / M) | m < M}`. -/
def IsPSKVector {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) : Prop :=
  ∀ n : ZMod N, ∃ m : Fin M, x n = pskSymbol M m

theorem isPSKVector_def {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) :
    IsPSKVector M x = ∀ n : ZMod N, ∃ m : Fin M, x n = pskSymbol M m := by rfl

theorem IsPSKVector.norm_eq_one {N : ℕ} {M : ℕ} {x : ZMod N → ℂ}
    (hx : IsPSKVector M x) (n : ZMod N) : ‖x n‖ = 1 := by
  rcases hx n with ⟨m, hm⟩
  rw [hm, norm_pskSymbol]

/-- Discrete RIS phase shift `2 * π * m / M` in `[0, 2π)` for `m : Fin M`. -/
noncomputable def risPhaseShift (M : ℕ) (m : Fin M) : ℝ :=
  2 * Real.pi * (m : ℝ) / (M : ℝ)

theorem risPhaseShift_def (M : ℕ) (m : Fin M) :
    risPhaseShift M m = 2 * Real.pi * (m : ℝ) / (M : ℝ) := by rfl

/-- The discrete set of achievable RIS phase shifts `{0, 2π/M, ..., 2π(M-1)/M}`. -/
noncomputable def risPhaseSet (M : ℕ) : Set ℝ :=
  Set.range (risPhaseShift M)

theorem mem_risPhaseSet_iff (M : ℕ) (θ : ℝ) :
    θ ∈ risPhaseSet M ↔ ∃ m : Fin M, risPhaseShift M m = θ := by rfl

theorem risPhaseShift_nonneg (M : ℕ) (m : Fin M) : 0 ≤ risPhaseShift M m := by
  rw [risPhaseShift_def]
  positivity

theorem risPhaseShift_lt_two_pi {M : ℕ} (m : Fin M) : risPhaseShift M m < 2 * Real.pi := by
  rw [risPhaseShift_def]
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos m).ne')
  rw [div_lt_iff₀ hM]
  have hm : (m : ℝ) < (M : ℝ) := Nat.cast_lt.mpr m.isLt
  nlinarith [Real.pi_pos]

/-- Prepending a cyclic prefix of length `L` to an `N`-block `x : ZMod N → ℂ` yields a vector
of length `N + L` whose `i`-th entry is `x ((i : ℤ) - (L : ℤ))`. -/
def addCyclicPrefix (N L : ℕ) (x : ZMod N → ℂ) (i : Fin (N + L)) : ℂ :=
  x (((i : ℤ) - (L : ℤ)) : ZMod N)

theorem addCyclicPrefix_def (N L : ℕ) (x : ZMod N → ℂ) :
    addCyclicPrefix N L x = fun i : Fin (N + L) ↦ x (((i : ℤ) - (L : ℤ)) : ZMod N) := by rfl

@[simp]
theorem addCyclicPrefix_apply (N L : ℕ) (x : ZMod N → ℂ) (i : Fin (N + L)) :
    addCyclicPrefix N L x i = x (((i : ℤ) - (L : ℤ)) : ZMod N) := by rfl

/-- Cyclically delayed cyclic-prefixed signal `x_CP(d)` obtained by prepending a cyclic prefix of
length `L` to `ZMod.cyclicTranslate d x`. -/
def cyclicDelayCP (N L : ℕ) (d : ZMod N) (x : ZMod N → ℂ) : Fin (N + L) → ℂ :=
  addCyclicPrefix N L (ZMod.cyclicTranslate d x)

theorem cyclicDelayCP_def (N L : ℕ) (d : ZMod N) (x : ZMod N → ℂ) :
    cyclicDelayCP N L d x = addCyclicPrefix N L (ZMod.cyclicTranslate d x) := by rfl

@[simp]
theorem cyclicDelayCP_apply (N L : ℕ) [NeZero N] (d : ZMod N) (x : ZMod N → ℂ) (i : Fin (N + L)) :
    cyclicDelayCP N L d x i = x (((i : ℤ) - (L : ℤ) - (d.val : ℤ)) : ZMod N) := by
  simp only [cyclicDelayCP_def, addCyclicPrefix_apply, ZMod.cyclicTranslate_apply]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- **RIS Cyclic Delay Realization via Discrete Phase Shifts** (`CPSC-RIS.tex`, eqs. `(3)`–`(5)`).
For any `M`-PSK symbol vector `x` and cyclic delay `d`, there exists a phase-shift vector
`θ : Fin (N + L) → ℝ` with entries in `risPhaseSet M` such that elementwise multiplication
`x_CP ⊙ exp(j θ)` equals `x_CP(d)`. -/
theorem ris_phase_shift_realizes_cyclic_delay {N L M : ℕ} [NeZero N] [NeZero M]
    {x : ZMod N → ℂ} (hx : IsPSKVector M x) (d : ZMod N) :
    ∃ θ : Fin (N + L) → ℝ,
      (∀ i : Fin (N + L), θ i ∈ risPhaseSet M) ∧
      ∀ i : Fin (N + L),
        addCyclicPrefix N L x i * Complex.exp (Complex.I * (θ i : ℂ)) =
          cyclicDelayCP N L d x i := by
  choose m hm using hx
  let idx1 (i : Fin (N + L)) : ZMod N := ((i : ℤ) - (L : ℤ) - (d.val : ℤ) : ZMod N)
  let idx2 (i : Fin (N + L)) : ZMod N := ((i : ℤ) - (L : ℤ) : ZMod N)
  let diff (i : Fin (N + L)) : Fin M :=
    ⟨((m (idx1 i) : ℕ) + (M - (m (idx2 i) : ℕ) % M)) % M,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne M))⟩
  refine ⟨fun i ↦ risPhaseShift M (diff i), fun i ↦ ⟨diff i, rfl⟩, fun i ↦ ?_⟩
  have h1 : cyclicDelayCP N L d x i = pskSymbol M (m (idx1 i)) := by
    rw [cyclicDelayCP_apply, hm (idx1 i)]
  have h2 : addCyclicPrefix N L x i = pskSymbol M (m (idx2 i)) := by
    rw [addCyclicPrefix_apply, hm (idx2 i)]
  have hexp : Complex.exp (Complex.I * (risPhaseShift M (diff i) : ℂ)) =
      pskSymbol M (diff i) := by
    rw [risPhaseShift_def, pskSymbol_def]
    congr 1
    push_cast
    ring
  rw [h1, h2, hexp]
  have hsub := pskSymbol_sub_eq_mul_inv M (m (idx1 i)) (m (idx2 i))
  change pskSymbol M (diff i) = pskSymbol M (m (idx1 i)) * (pskSymbol M (m (idx2 i)))⁻¹ at hsub
  rw [hsub]
  have hne : pskSymbol M (m (idx2 i)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_pskSymbol]
    exact one_ne_zero
  field_simp [hne]

/-- Zero-padded channel impulse response `g^0 ∈ ℂ^N` extending an `L_r`-tap channel vector `g`
with zeros on indices `≥ L_r`. -/
def zeroPadChannel (N L_r : ℕ) (g : Fin L_r → ℂ) (n : ZMod N) : ℂ :=
  if h : n.val < L_r then g ⟨n.val, h⟩ else 0

theorem zeroPadChannel_def (N L_r : ℕ) (g : Fin L_r → ℂ) :
    zeroPadChannel N L_r g =
      fun n : ZMod N ↦ if h : n.val < L_r then g ⟨n.val, h⟩ else 0 := by rfl

@[simp]
theorem zeroPadChannel_apply (N L_r : ℕ) (g : Fin L_r → ℂ) (n : ZMod N) :
    zeroPadChannel N L_r g n = if h : n.val < L_r then g ⟨n.val, h⟩ else 0 := by rfl

/-- Equivalent composite channel impulse response `g_eq = ∑_{r=0}^R g_r^0(r Δ)` (`CPSC-RIS.tex`,
eq. `(8)`). -/
def equivCIR (N R Δ : ℕ) {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) : ZMod N → ℂ :=
  ∑ r : Fin (R + 1),
    ZMod.cyclicTranslate (((r : ℕ) * Δ : ℕ) : ZMod N) (zeroPadChannel N (L_tap r) (g r))

theorem equivCIR_def (N R Δ : ℕ) {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) :
    equivCIR N R Δ g = ∑ r : Fin (R + 1),
      ZMod.cyclicTranslate (((r : ℕ) * Δ : ℕ) : ZMod N) (zeroPadChannel N (L_tap r) (g r)) := by rfl

/-- **Disjoint Block Structure of `g_eq`** (`CPSC-RIS.tex`, eq. `(8)`).
When `L_tap r ≤ Δ` for all `r` and `(R + 1) * Δ ≤ N`, the shifted channel supports
`[r Δ, r Δ + L_tap r - 1]` are pairwise disjoint inside `{0, ..., N - 1}`, so `g_eq(n)` equals
`g r (n - r Δ)` on each active block and `0` elsewhere. -/
theorem equivCIR_eq_blockConcat {N R Δ : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ) (hN : (R + 1) * Δ ≤ N)
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (n : ZMod N) :
    equivCIR N R Δ g n =
      if hr : n.val / Δ < R + 1 then
        if hl : n.val % Δ < L_tap ⟨n.val / Δ, hr⟩ then
          g ⟨n.val / Δ, hr⟩ ⟨n.val % Δ, hl⟩
        else 0
      else 0 := by
  by_cases hΔpos : 0 < Δ
  · have hterm : ∀ r : Fin (R + 1),
        ZMod.cyclicTranslate (((r : ℕ) * Δ : ℕ) : ZMod N) (zeroPadChannel N (L_tap r) (g r)) n =
          if hr_eq : (r : ℕ) = n.val / Δ then
            if hl : n.val % Δ < L_tap r then g r ⟨n.val % Δ, hl⟩ else 0
          else 0 := by
      intro r
      rw [ZMod.cyclicTranslate_apply, zeroPadChannel_apply]
      have hrN : (r : ℕ) * Δ < N :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right r.isLt hΔpos) hN
      by_cases hle : (r : ℕ) * Δ ≤ n.val
      · have hval : (n - (((r : ℕ) * Δ : ℕ) : ZMod N)).val = n.val - (r : ℕ) * Δ := by
          have hcast :
              (n - (((r : ℕ) * Δ : ℕ) : ZMod N)) = ((n.val - (r : ℕ) * Δ : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
          rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) n.val_lt)]
        by_cases hlt_block : n.val - (r : ℕ) * Δ < L_tap r
        · have hlt_Δ : n.val - (r : ℕ) * Δ < Δ := lt_of_lt_of_le hlt_block (hL r)
          have hdecomp : n.val = Δ * (r : ℕ) + (n.val - (r : ℕ) * Δ) := by
            have := Nat.mul_comm Δ (r : ℕ)
            omega
          have hdiv : n.val / Δ = (r : ℕ) := by
            calc n.val / Δ = (Δ * (r : ℕ) + (n.val - (r : ℕ) * Δ)) / Δ := by rw [← hdecomp]
              _ = (r : ℕ) + (n.val - (r : ℕ) * Δ) / Δ := Nat.mul_add_div hΔpos _ _
              _ = (r : ℕ) + 0 := by rw [Nat.div_eq_of_lt hlt_Δ]
              _ = (r : ℕ) := Nat.add_zero _
          have hmod : n.val % Δ = n.val - (r : ℕ) * Δ := by
            calc n.val % Δ = (Δ * (r : ℕ) + (n.val - (r : ℕ) * Δ)) % Δ := by rw [← hdecomp]
              _ = (n.val - (r : ℕ) * Δ) % Δ := Nat.mul_add_mod _ _ _
              _ = n.val - (r : ℕ) * Δ := Nat.mod_eq_of_lt hlt_Δ
          have h1 : (n - (((r : ℕ) * Δ : ℕ) : ZMod N)).val < L_tap r := hval.symm ▸ hlt_block
          have h2 : n.val % Δ < L_tap r := hmod.symm ▸ hlt_block
          split_ifs with h1
          · congr 1
            exact Fin.ext (hval.trans hmod.symm)
          · exact absurd hdiv.symm h1
        · have hval_ge : ¬ (n - (((r : ℕ) * Δ : ℕ) : ZMod N)).val < L_tap r := by
            rw [hval]; exact hlt_block
          split_ifs with hr_eq hl
          · have hmod_eq : n.val % Δ = n.val - (r : ℕ) * Δ := by
              have hdm := Nat.div_add_mod n.val Δ
              have hmul : Δ * (r : ℕ) = (r : ℕ) * Δ := Nat.mul_comm Δ (r : ℕ)
              rw [← hr_eq, hmul] at hdm
              omega
            exact absurd (hmod_eq ▸ hl) hlt_block
          · rfl
          · rfl
      · push Not at hle
        have hdiv_lt : n.val / Δ < (r : ℕ) := by
          rw [Nat.div_lt_iff_lt_mul hΔpos]
          have hmul : Δ * (r : ℕ) = (r : ℕ) * Δ := Nat.mul_comm Δ (r : ℕ)
          omega
        have hne_div : (r : ℕ) ≠ n.val / Δ := Nat.ne_of_gt hdiv_lt
        have hval_ge : ¬ (n - (((r : ℕ) * Δ : ℕ) : ZMod N)).val < L_tap r := by
          intro hlt_tap
          have hwrap : (n - (((r : ℕ) * Δ : ℕ) : ZMod N)).val = N + n.val - (r : ℕ) * Δ := by
            have hcast : n - (((r : ℕ) * Δ : ℕ) : ZMod N) =
                ((N + n.val - (r : ℕ) * Δ : ℕ) : ZMod N) := by
              have : N + n.val - (r : ℕ) * Δ + (r : ℕ) * Δ = N + n.val := by omega
              apply add_right_cancel (b := (((r : ℕ) * Δ : ℕ) : ZMod N))
              rw [sub_add_cancel, ← Nat.cast_add, this, Nat.cast_add, ZMod.natCast_self, zero_add,
                ZMod.natCast_zmod_val]
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hL_le_Δ : L_tap r ≤ Δ := hL r
          have hstep : (r : ℕ) * Δ + Δ ≤ (R + 1) * Δ := by
            have : (r : ℕ) + 1 ≤ R + 1 := r.isLt
            calc (r : ℕ) * Δ + Δ = ((r : ℕ) + 1) * Δ := by ring
              _ ≤ (R + 1) * Δ := Nat.mul_le_mul_right Δ this
          omega
        split_ifs
        rfl
    rw [equivCIR_def, Finset.sum_apply]
    simp_rw [hterm]
    by_cases hr : n.val / Δ < R + 1
    · rw [Finset.sum_eq_single ⟨n.val / Δ, hr⟩]
      · simp [hr]
      · intro b _ hb
        have : (b : ℕ) ≠ n.val / Δ := fun h ↦ hb (Fin.ext h)
        simp [this]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hr, dite_false]
      apply Finset.sum_eq_zero
      intro b _
      have : (b : ℕ) ≠ n.val / Δ := fun h ↦ hr (h ▸ b.isLt)
      simp [this]
  · have hΔ0 : Δ = 0 := Nat.eq_zero_of_not_pos hΔpos
    have hL0 : ∀ r, L_tap r = 0 := fun r ↦ Nat.eq_zero_of_le_zero (hΔ0 ▸ hL r)
    rw [equivCIR_def, Finset.sum_apply]
    have hzero : ∀ r : Fin (R + 1),
        ZMod.cyclicTranslate (((r : ℕ) * Δ : ℕ) : ZMod N)
          (zeroPadChannel N (L_tap r) (g r)) n = 0 := by
      intro r
      rw [ZMod.cyclicTranslate_apply, zeroPadChannel_apply]
      split_ifs with hlt
      · have : L_tap r = 0 := hL0 r
        omega
      · rfl
    simp_rw [hzero, Finset.sum_const_zero]
    split_ifs with hr hlt
    · have : L_tap ⟨n.val / Δ, hr⟩ = 0 := hL0 _
      omega
    · rfl
    · rfl

/-- **Circulant Shift-Commutativity** (`CPSC-RIS.tex`, eqs. `(6)`–`(7)`):
multiplying the right circulant matrix `Matrix.circulant g` by a cyclically shifted vector
`ZMod.cyclicTranslate d x` equals multiplying `Matrix.circulant x` by `ZMod.cyclicTranslate d g`. -/
theorem circulant_mulVec_cyclicTranslate {N : ℕ} [NeZero N] (g x : ZMod N → ℂ) (d : ZMod N) :
    Matrix.circulant g *ᵥ ZMod.cyclicTranslate d x =
      Matrix.circulant x *ᵥ ZMod.cyclicTranslate d g := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, ZMod.cyclicTranslate_apply]
  have h1 : (∑ j : ZMod N, g (i - j) * x (j - d)) = ZMod.cyclicConv g x (i - d) := by
    rw [ZMod.cyclicConv_apply]
    have hcomp := Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ g t * x ((i - d) - t))
    simp only [Equiv.subLeft_apply] at hcomp
    refine Eq.trans ?_ hcomp
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    abel
  have h2 : (∑ j : ZMod N, x (i - j) * g (j - d)) = ZMod.cyclicConv x g (i - d) := by
    rw [ZMod.cyclicConv_apply]
    have hcomp := Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ x t * g ((i - d) - t))
    simp only [Equiv.subLeft_apply] at hcomp
    refine Eq.trans ?_ hcomp
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    abel
  rw [h1, h2, ZMod.cyclicConv_comm]

/-- **Equivalent Received Signal Model I** (`CPSC-RIS.tex`, eqs. `(6)` and `(7)`):
`∑_{r=0}^R G_r x(Δ_r) + w = X g_eq + w` where `G_r = cir(g_r^0)` and `X = cir(x)`. -/
theorem receivedSignal_eq_mulVec_equivCIR {N R Δ : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (x w : ZMod N → ℂ) :
    (∑ r : Fin (R + 1),
      Matrix.circulant (zeroPadChannel N (L_tap r) (g r)) *ᵥ
        ZMod.cyclicTranslate (((r : ℕ) * Δ : ℕ) : ZMod N) x) + w =
      Matrix.circulant x *ᵥ equivCIR N R Δ g + w := by
  congr 1
  rw [equivCIR_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact circulant_mulVec_cyclicTranslate _ _ _

/-- **Equivalent Received Signal Model II** (`CPSC-RIS.tex`, eqs. `(7)` and `(9)`):
`X g_eq + w = G_eq x + w` where `G_eq = cir(g_eq)`. -/
theorem receivedSignal_eq_circulant_equivCIR {N R Δ : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (x w : ZMod N → ℂ) :
    Matrix.circulant x *ᵥ equivCIR N R Δ g + w =
      Matrix.circulant (equivCIR N R Δ g) *ᵥ x + w := by
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  have h1 : (∑ j : ZMod N, x (i - j) * equivCIR N R Δ g j) =
      ZMod.cyclicConv x (equivCIR N R Δ g) i := by
    rw [ZMod.cyclicConv_apply]
    have hcomp := Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ x t * equivCIR N R Δ g (i - t))
    simp only [Equiv.subLeft_apply, sub_sub_cancel] at hcomp
    exact hcomp
  have h2 : (∑ j : ZMod N, equivCIR N R Δ g (i - j) * x j) =
      ZMod.cyclicConv (equivCIR N R Δ g) x i := by
    rw [ZMod.cyclicConv_apply]
    have hcomp := Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ equivCIR N R Δ g t * x (i - t))
    simp only [Equiv.subLeft_apply, sub_sub_cancel] at hcomp
    exact hcomp
  rw [h1, h2, ZMod.cyclicConv_comm]

/-- Spectral efficiency of CPSC-RIS in bits/s/Hz (`CPSC-RIS.tex`, ):
`F_{CPSC-RIS} = N * log₂(M) / (N + L)`. -/
noncomputable def spectralEfficiency (N M L : ℕ) : ℝ :=
  (N : ℝ) * Real.logb 2 (M : ℝ) / ((N : ℝ) + (L : ℝ))

theorem spectralEfficiency_def (N M L : ℕ) :
    spectralEfficiency N M L = (N : ℝ) * Real.logb 2 (M : ℝ) / ((N : ℝ) + (L : ℝ)) := by rfl

/-- Average transmitted energy per bit `E_b = (N + L) / b` with `b = N * log₂(M)`
(`CPSC-RIS.tex`, Section II-A, `L122`). -/
noncomputable def energyPerBit (N M L : ℕ) : ℝ :=
  ((N : ℝ) + (L : ℝ)) / ((N : ℝ) * Real.logb 2 (M : ℝ))

theorem energyPerBit_def (N M L : ℕ) :
    energyPerBit N M L = ((N : ℝ) + (L : ℝ)) / ((N : ℝ) * Real.logb 2 (M : ℝ)) := by rfl

theorem energyPerBit_mul_spectralEfficiency {N M L : ℕ}
    (hse : spectralEfficiency N M L ≠ 0) :
    energyPerBit N M L * spectralEfficiency N M L = 1 := by
  rw [energyPerBit_def, spectralEfficiency_def]
  have h1 : (N : ℝ) + (L : ℝ) ≠ 0 := by
    intro h0
    apply hse
    rw [spectralEfficiency_def, h0, div_zero]
  have h2 : (N : ℝ) * Real.logb 2 (M : ℝ) ≠ 0 := by
    intro h0
    apply hse
    rw [spectralEfficiency_def, h0, zero_div]
  field_simp [h1, h2]
  rw [div_self h2]

/-- RIS reflection coefficient `φ_r = a_r exp(j θ_r)` (`CPSC-RIS.tex`, Section II, `L81`). -/
noncomputable def risReflectionCoeff (a θ : ℝ) : ℂ :=
  (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

theorem risReflectionCoeff_def (a θ : ℝ) :
    risReflectionCoeff a θ = (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

theorem norm_risReflectionCoeff_one (θ : ℝ) : ‖risReflectionCoeff 1 θ‖ = 1 := by
  rw [risReflectionCoeff_def, Complex.ofReal_one, one_mul, mul_comm,
    Complex.norm_exp_ofReal_mul_I]

/-- Discrete linear convolution `h ⋆ f` of an `L₀`-tap channel `h` and an `L₁`-tap channel `f`,
producing an `(L₀ + L₁ - 1)`-tap cascaded channel (`CPSC-RIS.tex`, Section II, `L84`). -/
def linearConv {L₀ L₁ : ℕ} (h : Fin L₀ → ℂ) (f : Fin L₁ → ℂ)
    (k : Fin (L₀ + L₁ - 1)) : ℂ :=
  ∑ i : Fin L₀, ∑ j : Fin L₁, if (i : ℕ) + (j : ℕ) = (k : ℕ) then h i * f j else 0

theorem linearConv_def {L₀ L₁ : ℕ} (h : Fin L₀ → ℂ) (f : Fin L₁ → ℂ) :
    linearConv h f = fun k : Fin (L₀ + L₁ - 1) ↦
      ∑ i : Fin L₀, ∑ j : Fin L₁, if (i : ℕ) + (j : ℕ) = (k : ℕ) then h i * f j else 0 := by
  rfl

/-- Zero-padding the linear convolution `h ⋆ f` to block length `N ≥ L₀ + L₁ - 1` agrees with
cyclic convolution of the zero-padded vectors on `ZMod N` (`CPSC-RIS.tex`, `L84`). -/
theorem zeroPadChannel_linearConv_eq_cyclicConv {N L₀ L₁ : ℕ} [NeZero N]
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hN : L₀ + L₁ - 1 ≤ N)
    (h : Fin L₀ → ℂ) (f : Fin L₁ → ℂ) :
    zeroPadChannel N (L₀ + L₁ - 1) (linearConv h f) =
      ZMod.cyclicConv (zeroPadChannel N L₀ h) (zeroPadChannel N L₁ f) := by
  ext n
  rw [zeroPadChannel_apply, ZMod.cyclicConv_apply]
  let lhs : ℂ :=
    ∑ i : Fin L₀, ∑ j : Fin L₁, if (i : ℕ) + (j : ℕ) = n.val then h i * f j else 0
  have hlhs_eq :
      (if hn : n.val < L₀ + L₁ - 1 then linearConv h f ⟨n.val, hn⟩ else 0) = lhs := by
    split_ifs with hn
    · rfl
    · symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : (i : ℕ) + (j : ℕ) < L₀ + L₁ - 1 := by omega
      have hne : (i : ℕ) + (j : ℕ) ≠ n.val := by omega
      simp [hne]
  rw [hlhs_eq]
  have hrhs_term : ∀ t : ZMod N,
      zeroPadChannel N L₀ h t * zeroPadChannel N L₁ f (n - t) =
        if ht : t.val < L₀ then
          ∑ j : Fin L₁, if (t.val : ℕ) + (j : ℕ) = n.val then h ⟨t.val, ht⟩ * f j else 0
        else 0 := by
    intro t
    rw [zeroPadChannel_apply, zeroPadChannel_apply]
    split_ifs with ht hs
    · have hsum_lt : t.val + (n - t).val < N := by omega
      have hsum_mod : (t.val + (n - t).val : ℕ) % N = n.val := by
        have hcast : ((t.val + (n - t).val : ℕ) : ZMod N) = n := by
          push_cast
          simp only [ZMod.natCast_zmod_val, add_sub_cancel]
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast] at hval
        exact hval
      have hsum_eq : t.val + (n - t).val = n.val := by
        rwa [Nat.mod_eq_of_lt hsum_lt] at hsum_mod
      symm
      rw [Finset.sum_eq_single ⟨(n - t).val, hs⟩]
      · simp [hsum_eq]
      · intro j _ hj
        have hne : (j : ℕ) ≠ (n - t).val := fun heq ↦ hj (Fin.ext heq)
        simp [show t.val + (j : ℕ) ≠ n.val by omega]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : t.val + (j : ℕ) ≠ n.val := by
        intro heq
        have hcast : ((j.val : ℕ) : ZMod N) = n - t := by
          refine Eq.symm (sub_eq_of_eq_add' ?_)
          have h1 : ((t.val + j.val : ℕ) : ZMod N) = t + ((j.val : ℕ) : ZMod N) := by
            push_cast
            simp only [ZMod.natCast_zmod_val]
          rw [← h1, heq, ZMod.natCast_zmod_val]
        have hjN : j.val < N := by omega
        have hval : (n - t).val = j.val := by
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hjN]
        exact hs (hval ▸ j.isLt)
      simp [hne]
    · simp
    · simp
  simp_rw [hrhs_term]
  have hsum_L0 :
      (∑ t : ZMod N,
        if ht : t.val < L₀ then
          ∑ j : Fin L₁, if t.val + (j : ℕ) = n.val then h ⟨t.val, ht⟩ * f j else 0
        else 0) =
      ∑ i : Fin L₀, ∑ j : Fin L₁, if (i : ℕ) + (j : ℕ) = n.val then h i * f j else 0 := by
    let g_term : ZMod N → ℂ := fun t ↦
      if ht : t.val < L₀ then
        ∑ j : Fin L₁, if t.val + (j : ℕ) = n.val then h ⟨t.val, ht⟩ * f j else 0
      else 0
    have hL0_le : L₀ ≤ N := by omega
    have hsub : (∑ t : ZMod N, g_term t) =
        ∑ t ∈ Finset.univ.image (fun i : Fin L₀ ↦ (i.val : ZMod N)), g_term t := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht_mem ↦ ?_).symm
      have hnot : ¬ t.val < L₀ := by
        intro hlt
        apply ht_mem
        refine Finset.mem_image.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, ?_⟩
        exact ZMod.natCast_zmod_val t
      simp [g_term, hnot]
    rw [hsub, Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiN : i.val < N := lt_of_lt_of_le i.isLt hL0_le
      have hval : (i.val : ZMod N).val = i.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hiN]
      have hlt : (i.val : ZMod N).val < L₀ := lt_of_eq_of_lt hval i.isLt
      simp only [g_term, hlt, dite_true]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hcond : (i : ℕ) + (j : ℕ) = n.val
      · simp [hval, hcond]
      · simp [hval, hcond]
    · intro a _ b _ hab
      have haN : a.val < N := lt_of_lt_of_le a.isLt hL0_le
      have hbN : b.val < N := lt_of_lt_of_le b.isLt hL0_le
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hbN] at hval
      exact Fin.ext hval
  exact hsum_L0.symm

/-- Equivalence between `TauCeti.Probability.nakagamiPDFReal m Ω x` and the Nakagami-$m$ fading
amplitude density formula (`CPSC-RIS.tex`, Section II, eq. `(1)`). -/
theorem nakagamiPDFReal_eq_paper_form {m Ω x : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hx : 0 < x) :
    TauCeti.Probability.nakagamiPDFReal m Ω x =
      2 * m ^ m * x ^ (2 * m - 1) / (Ω ^ m * Real.Gamma m) *
        Real.exp (-(m * x ^ 2 / Ω)) := by
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hx, Real.div_rpow hm.le hΩ.le]
  have h1 : m / Ω * x ^ 2 = m * x ^ 2 / Ω := by ring
  rw [h1]
  ring

/-- Cyclic delay guard equivalence: `(R + 1) * Δ ≤ N ↔ Δ ≤ ⌊N / (R + 1)⌋`
(`CPSC-RIS.tex`, Section II-A, `L100`). -/
theorem delay_mul_le_iff_le_div (N R Δ : ℕ) :
    (R + 1) * Δ ≤ N ↔ Δ ≤ N / (R + 1) := by
  rw [mul_comm, Nat.le_div_iff_mul_le (Nat.succ_pos R)]

/-- Total active channel tap count `L_s = ∑_{r=0}^R L_r` (`CPSC-RIS.tex`, Section II-A,
`L131`). -/
abbrev totalChannelTaps {R : ℕ} (L_tap : Fin (R + 1) → ℕ) : ℕ :=
  ∑ r : Fin (R + 1), L_tap r

theorem totalChannelTaps_def {R : ℕ} (L_tap : Fin (R + 1) → ℕ) :
    totalChannelTaps L_tap = ∑ r : Fin (R + 1), L_tap r := by rfl

/-- Packed active-tap CIR vector `g_eq' = [g_0^T, g_1^T, ..., g_R^T]^T` of length `L_s`
(`CPSC-RIS.tex`, Section II-A, `L131`). -/
def packedCIR {R : ℕ} {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) :
    Fin (totalChannelTaps L_tap) → ℂ :=
  fun k ↦
    let p := finSigmaFinEquiv.symm k
    g p.1 p.2

theorem packedCIR_def {R : ℕ} {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) :
    packedCIR g = fun k ↦
      let p := finSigmaFinEquiv.symm k
      g p.1 p.2 := by rfl

@[simp]
theorem packedCIR_finSigmaFinEquiv {R : ℕ} {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (r : Fin (R + 1)) (l : Fin (L_tap r)) :
    packedCIR g (finSigmaFinEquiv ⟨r, l⟩) = g r l := by
  dsimp only [packedCIR]
  rw [Equiv.symm_apply_apply]

/-- Active-tap position embedding `Fin L_s ↪ ZMod N` sending tap `(r, l)` to `r * Δ + l`
when `L_tap r ≤ Δ` and `(R + 1) * Δ ≤ N` (`CPSC-RIS.tex`, `L129`–`L131`). -/
def activeTapEmbed (N R Δ : ℕ) {L_tap : Fin (R + 1) → ℕ}
    (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ) (hN : (R + 1) * Δ ≤ N) :
    Fin (totalChannelTaps L_tap) ↪ ZMod N where
  toFun k :=
    let p := finSigmaFinEquiv.symm k
    (((p.1 : ℕ) * Δ + (p.2 : ℕ) : ℕ) : ZMod N)
  inj' k₁ k₂ heq := by
    apply finSigmaFinEquiv.symm.injective
    set p₁ := finSigmaFinEquiv.symm k₁
    set p₂ := finSigmaFinEquiv.symm k₂
    have hΔpos : 0 < Δ := by
      have hp1 : 0 < L_tap p₁.1 := Fin.pos p₁.2
      exact lt_of_lt_of_le hp1 (hL p₁.1)
    have hp1_lt : (p₁.1 : ℕ) * Δ + (p₁.2 : ℕ) < N := by
      have hl : (p₁.2 : ℕ) < Δ := lt_of_lt_of_le p₁.2.isLt (hL p₁.1)
      have hr : ((p₁.1 : ℕ) + 1) * Δ ≤ (R + 1) * Δ :=
        Nat.mul_le_mul_right Δ p₁.1.isLt
      have hmul : ((p₁.1 : ℕ) + 1) * Δ = (p₁.1 : ℕ) * Δ + Δ := by ring
      omega
    have hp2_lt : (p₂.1 : ℕ) * Δ + (p₂.2 : ℕ) < N := by
      have hl : (p₂.2 : ℕ) < Δ := lt_of_lt_of_le p₂.2.isLt (hL p₂.1)
      have hr : ((p₂.1 : ℕ) + 1) * Δ ≤ (R + 1) * Δ :=
        Nat.mul_le_mul_right Δ p₂.1.isLt
      have hmul : ((p₂.1 : ℕ) + 1) * Δ = (p₂.1 : ℕ) * Δ + Δ := by ring
      omega
    have hval := congrArg ZMod.val heq
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hp1_lt
    let _ : NeZero N := ⟨hNpos.ne'⟩
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp1_lt,
      Nat.mod_eq_of_lt hp2_lt] at hval
    have hl1 : (p₁.2 : ℕ) < Δ := lt_of_lt_of_le p₁.2.isLt (hL p₁.1)
    have hl2 : (p₂.2 : ℕ) < Δ := lt_of_lt_of_le p₂.2.isLt (hL p₂.1)
    have hr_eq : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by
      have hdiv := congrArg (· / Δ) hval
      simpa only [Nat.mul_comm _ Δ, Nat.mul_add_div hΔpos, Nat.div_eq_of_lt hl1,
        Nat.div_eq_of_lt hl2, Nat.add_zero] using hdiv
    have hl_eq : (p₁.2 : ℕ) = (p₂.2 : ℕ) := by
      have hmod := congrArg (· % Δ) hval
      simpa only [Nat.mul_comm _ Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt hl1,
        Nat.mod_eq_of_lt hl2] using hmod
    have hr : p₁.1 = p₂.1 := Fin.ext hr_eq
    rcases p₁ with ⟨r₁, l₁⟩
    rcases p₂ with ⟨r₂, l₂⟩
    dsimp only at hr hr_eq hl_eq
    subst hr
    congr 1
    exact Fin.ext hl_eq

/-- Exact representation of `equivCIR` via `packedCIR` and `activeTapEmbed`
(`CPSC-RIS.tex`,  and `L131`): `g_eq` equals `g_eq'` on active positions and
vanishes outside `Set.range (activeTapEmbed ...)`. -/
theorem equivCIR_eq_packedCIR {N R Δ : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ) (hN : (R + 1) * Δ ≤ N)
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (n : ZMod N) :
    equivCIR N R Δ g n =
      if h : ∃ k : Fin (totalChannelTaps L_tap),
          activeTapEmbed N R Δ hL hN k = n then
        packedCIR g (Classical.choose h)
      else 0 := by
  let ι := activeTapEmbed N R Δ hL hN
  rw [equivCIR_eq_blockConcat hL hN]
  by_cases hmem : ∃ k : Fin (totalChannelTaps L_tap), ι k = n
  · rcases hmem with ⟨k, hk⟩
    have hrhs :
        (if h : ∃ k : Fin (totalChannelTaps L_tap), ι k = n then
          packedCIR g (Classical.choose h)
        else 0) = packedCIR g k := by
      rw [dite_eq_left_of_eq_true (eq_true ⟨k, hk⟩)]
      congr 1
      exact ι.injective ((Classical.choose_spec (⟨k, hk⟩ : ∃ k, ι k = n)).trans hk.symm)
    rw [hrhs]
    set p := finSigmaFinEquiv.symm k
    have hΔpos : 0 < Δ := lt_of_lt_of_le (Fin.pos p.2) (hL p.1)
    have hp_lt : (p.1 : ℕ) * Δ + (p.2 : ℕ) < N := by
      have hl : (p.2 : ℕ) < Δ := lt_of_lt_of_le p.2.isLt (hL p.1)
      have hr : ((p.1 : ℕ) + 1) * Δ ≤ (R + 1) * Δ := Nat.mul_le_mul_right Δ p.1.isLt
      have hmul : ((p.1 : ℕ) + 1) * Δ = (p.1 : ℕ) * Δ + Δ := by ring
      omega
    have hι_k : ι k = (((p.1 : ℕ) * Δ + (p.2 : ℕ) : ℕ) : ZMod N) := rfl
    have hn_val : n.val = (p.1 : ℕ) * Δ + (p.2 : ℕ) := by
      rw [← hk, hι_k, ZMod.val_natCast, Nat.mod_eq_of_lt hp_lt]
    have hl : (p.2 : ℕ) < Δ := lt_of_lt_of_le p.2.isLt (hL p.1)
    have hn_div : n.val / Δ = (p.1 : ℕ) := by
      rw [hn_val, Nat.mul_comm _ Δ, Nat.mul_add_div hΔpos, Nat.div_eq_of_lt hl, Nat.add_zero]
    have hn_mod : n.val % Δ = (p.2 : ℕ) := by
      rw [hn_val, Nat.mul_comm _ Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    have hr : n.val / Δ < R + 1 := hn_div ▸ p.1.isLt
    have hr_fin : (⟨n.val / Δ, hr⟩ : Fin (R + 1)) = p.1 := Fin.ext hn_div
    have hlt_tap : n.val % Δ < L_tap ⟨n.val / Δ, hr⟩ := by
      rw [hn_mod, hr_fin]
      exact p.2.isLt
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hlt_tap)]
    have hpack : packedCIR g k = g p.1 p.2 := by
      have hk_eq : k = finSigmaFinEquiv p := (finSigmaFinEquiv.apply_symm_apply k).symm
      rw [hk_eq, packedCIR_finSigmaFinEquiv]
    rw [hpack]
    let q : (r : Fin (R + 1)) × Fin (L_tap r) := ⟨⟨n.val / Δ, hr⟩, ⟨n.val % Δ, hlt_tap⟩⟩
    have hsigma : q = p :=
      Sigma.ext hr_fin ((Fin.heq_ext_iff (congrArg L_tap hr_fin)).mpr hn_mod)
    exact congrArg (fun x : (r : Fin (R + 1)) × Fin (L_tap r) ↦ g x.1 x.2) hsigma
  · rw [dite_eq_right_of_eq_false (eq_false hmem)]
    by_cases hr : n.val / Δ < R + 1
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      by_cases hl : n.val % Δ < L_tap ⟨n.val / Δ, hr⟩
      · exfalso
        apply hmem
        let q : (r : Fin (R + 1)) × Fin (L_tap r) := ⟨⟨n.val / Δ, hr⟩, ⟨n.val % Δ, hl⟩⟩
        refine ⟨finSigmaFinEquiv q, ?_⟩
        have hι_q : ι (finSigmaFinEquiv q) = (((q.1 : ℕ) * Δ + (q.2 : ℕ) : ℕ) : ZMod N) := by
          change ((((finSigmaFinEquiv.symm (finSigmaFinEquiv q)).1 : ℕ) * Δ +
            ((finSigmaFinEquiv.symm (finSigmaFinEquiv q)).2 : ℕ) : ℕ) : ZMod N) = _
          rw [Equiv.symm_apply_apply]
        rw [hι_q]
        have hdm : (n.val / Δ) * Δ + n.val % Δ = n.val := by
          rw [Nat.mul_comm _ Δ, Nat.div_add_mod]
        change ((((n.val / Δ : ℕ) * Δ + n.val % Δ : ℕ)) : ZMod N) = n
        rw [hdm, ZMod.natCast_zmod_val]
      · rw [dite_eq_right_of_eq_false (eq_false hl)]
    · rw [dite_eq_right_of_eq_false (eq_false hr)]

end Papers.arxiv_2201_02053

end
