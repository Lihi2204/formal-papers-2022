module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Ambiguity Functions, Low/Zero Ambiguity Zones, and Frequency-Domain Duals

This module formalizes the foundational definitions and basic algebraic and Fourier identities
for Doppler-resilient sequences (DRSs) and spectrally-constrained sequences (SCSs) from
`arXiv:2202.04793v1` (Sections II, III, IV-A, IV-B, and Appendix A), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2202_04793.aperiodicCrossAmbiguity` and
  `Papers.arxiv_2202_04793.aperiodicAutoAmbiguity`: discrete aperiodic cross- and
  auto-ambiguity functions $\widetilde{AF}_{a,b}(\tau, \nu)$ and $\widetilde{AF}_a(\tau, \nu)$,
  together with real-sequence symmetry under shift negation.
* `Papers.arxiv_2202_04793.periodicCrossAmbiguity` and
  `Papers.arxiv_2202_04793.periodicAutoAmbiguity`: discrete periodic cross- and
  auto-ambiguity functions $AF_{a,b}(\tau, \nu)$ and $AF_a(\tau, \nu)$ on $\mathrm{ZMod}\, N$.
* `Papers.arxiv_2202_04793.periodicCrossCorrSeq` and
  `Papers.arxiv_2202_04793.periodicAutoCorrSeq`: conventional periodic cross- and
  auto-correlation functions $R_{a,b}(\tau)$ and $R_a(\tau)$.
* `Papers.arxiv_2202_04793.IsUnimodularSeq` and
  `Papers.arxiv_2202_04793.IsUnimodularFamily`: unimodular (polyphase) sequences and families.
* `Papers.arxiv_2202_04793.rectZone`, `Papers.arxiv_2202_04793.rectZoneArea`,
  `Papers.arxiv_2202_04793.IsLowAmbiguityZone`, `Papers.arxiv_2202_04793.IsZeroAmbiguityZone`,
  `Papers.arxiv_2202_04793.IsZeroAutoAmbiguityZone`,
  `Papers.arxiv_2202_04793.IsAperiodicLowAmbiguityZone`,
  `Papers.arxiv_2202_04793.lowAmbiguityZoneSet`,
  `Papers.arxiv_2202_04793.maxLowAmbiguityZoneSet`,
  `Papers.arxiv_2202_04793.aperiodicLowAmbiguityZoneSet`, and
  `Papers.arxiv_2202_04793.maxAperiodicLowAmbiguityZoneSet`: delay-Doppler ambiguity zones,
  maximal LAZ collections, and regional/global ambiguity predicates.
* `Papers.arxiv_2202_04793.sum_norm_periodicCrossAmbiguity_sq` and
  `Papers.arxiv_2202_04793.IsUnimodularSeq.periodicAutoAmbiguity_zero_left_of_ne_zero`:
  Doppler-slice Parseval identity and vanishing of the zero-delay periodic auto-ambiguity
  sidelobes of a unimodular sequence.
* `Papers.arxiv_2202_04793.unitaryDft`, `Papers.arxiv_2202_04793.unitaryIdft`,
  `Papers.arxiv_2202_04793.unitaryDft_eq_unitaryDFT`,
  `Papers.arxiv_2202_04793.periodicCrossAmbiguity_eq_sum_unitaryDft`, and
  `Papers.arxiv_2202_04793.IsSpectrallyConstrainedDual`: symmetric unitary discrete Fourier
  transform via `ZMod.unitaryDFT`, frequency-domain ambiguity representation, and
  spectrally-constrained sequences.

## Source correspondence

* Section II, Eq. (2): `aperiodicCrossAmbiguity`, `aperiodicAutoAmbiguity`,
  `aperiodicCrossAmbiguity_of_nonneg`, `aperiodicCrossAmbiguity_of_neg`,
  `aperiodicCrossAmbiguity_of_natAbs_ge`,
  `norm_aperiodicAutoAmbiguity_neg_right`, `norm_aperiodicAutoAmbiguity_neg_left`.
* Section II, Eq. (3): `periodicCrossAmbiguity`, `periodicAutoAmbiguity`,
  `periodicCrossAmbiguity_eq_sum_range`.
* Section II, Eqs. (4)–(8) and Definition 1:
  `autoAmbiguityMax`, `crossAmbiguityMax`, `globalAmbiguityMax`, `regionAmbiguityMax`,
  `IsLowAmbiguityZone`, `IsZeroAmbiguityZone`, `lowAmbiguityZoneSet`, `maxLowAmbiguityZoneSet`,
  `aperiodicLowAmbiguityZoneSet`, `maxAperiodicLowAmbiguityZoneSet`.
* Section III, Eqs. (9)–(12), (15): `periodicCrossCorrSeq`, `periodicAutoCorrSeq`,
  `IsLowCorrelationZone`, `IsZeroCorrelationZone`.
* Section IV-A, Lemma 1 and Appendix A, Eqs. (80)–(81):
  `sum_norm_periodicCrossAmbiguity_sq`,
  `IsUnimodularSeq.periodicAutoAmbiguity_zero_left_of_ne_zero`,
  `IsUnimodularSeq.norm_periodicAutoAmbiguity_zero_left_of_ne_zero`.
* Section IV-B, Eqs. (31)–(33), (44): `unitaryDft`, `unitaryIdft`,
  `unitaryDft_eq_unitaryDFT`, `unitaryIdft_eq_unitaryDFT_symm`,
  `periodicCrossAmbiguity_eq_sum_unitaryDft`, `periodicCrossAmbiguity_unitaryIdft`,
  `IsSpectrallyConstrainedDual`, `IsSpectrallyConstrainedSeq`,
  `IsSpectrallyConstrainedFamily`,
  `IsSpectrallyConstrainedDual.sum_norm_periodicCrossAmbiguity_zero_right_sq`,
  `IsLowAmbiguityZone.injective_of_isUnimodularFamily`,
  `IsZeroAmbiguityZone.injective_of_isUnimodularFamily`,
  `IsLowAmbiguityZone.injective_of_isSpectrallyConstrainedFamily`,
  `IsZeroAmbiguityZone.injective_of_isSpectrallyConstrainedFamily`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### Private Additive Character Helpers -/

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (N := N) x : ℂ) = ZMod.stdAddChar (N := N) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar (N := N) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma stdAddChar_mul_star {N : ℕ} [NeZero N] (x y : ZMod N) :
    (ZMod.stdAddChar (N := N) x : ℂ) * star (ZMod.stdAddChar (N := N) y : ℂ) =
      ZMod.stdAddChar (N := N) (x - y) := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (N := N) (x * b) : ℂ) =
      if b = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
  simpa [ZMod.card] using h

private lemma sum_stdAddChar_mul_left {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (N := N) (b * x) : ℂ) =
      if b = 0 then (N : ℂ) else 0 := by
  simp_rw [mul_comm b]
  exact sum_stdAddChar_mul b

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (f : ZMod N → α) :
    ∑ t : ZMod N, f t = ∑ t ∈ Finset.range N, f (t : ZMod N) := by
  refine Finset.sum_nbij (fun t : ZMod N ↦ t.val) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_range.mpr (ZMod.val_lt t)
  · intro t₁ _ t₂ _ h
    exact ZMod.val_injective N h
  · intro n hn
    refine ⟨(n : ZMod N), Finset.mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)
  · intro t _
    rw [ZMod.natCast_zmod_val]

/-! ### 1. Discrete Aperiodic Cross- and Auto-Ambiguity Functions -/

/-- The discrete aperiodic cross-ambiguity function $\widetilde{AF}_{a,b}(\tau, \nu)$ of two
length-$N$ sequences $a, b : \mathrm{ZMod}\, N \to \mathbb{C}$ at integer time shift $\tau$ and
Doppler shift $\nu$. -/
noncomputable def aperiodicCrossAmbiguity {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) (τ ν : ℤ) : ℂ :=
  ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ 0 ≤ (t : ℤ) + τ ∧ (t : ℤ) + τ < (N : ℤ)),
    a (t : ZMod N) * star (b (((t : ℤ) + τ : ℤ) : ZMod N)) *
      (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t : ZMod N)) : ℂ)

/-- Unfolding lemma for `aperiodicCrossAmbiguity`. -/
theorem aperiodicCrossAmbiguity_def {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (τ ν : ℤ) :
    aperiodicCrossAmbiguity a b τ ν =
      ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ 0 ≤ (t : ℤ) + τ ∧ (t : ℤ) + τ < (N : ℤ)),
        a (t : ZMod N) * star (b (((t : ℤ) + τ : ℤ) : ZMod N)) *
          (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t : ZMod N)) : ℂ) := rfl

/-- The discrete aperiodic auto-ambiguity function $\widetilde{AF}_a(\tau, \nu)$ of a length-$N$
sequence $a : \mathrm{ZMod}\, N \to \mathbb{C}$. -/
noncomputable def aperiodicAutoAmbiguity {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ ν : ℤ) : ℂ :=
  aperiodicCrossAmbiguity a a τ ν

/-- Unfolding lemma for `aperiodicAutoAmbiguity`. -/
theorem aperiodicAutoAmbiguity_def {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ ν : ℤ) :
    aperiodicAutoAmbiguity a τ ν = aperiodicCrossAmbiguity a a τ ν := rfl

/-- For nonnegative time shift $0 \le \tau < N$, the aperiodic cross-ambiguity function sums over
$0 \le t < N - \tau$. -/
theorem aperiodicCrossAmbiguity_of_nonneg {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) {τ : ℤ} (h₀ : 0 ≤ τ) (hN : τ < (N : ℤ)) (ν : ℤ) :
    aperiodicCrossAmbiguity a b τ ν =
      ∑ t ∈ Finset.range (N - τ.toNat),
        a (t : ZMod N) * star (b (((t : ℤ) + τ : ℤ) : ZMod N)) *
          (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t : ZMod N)) : ℂ) := by
  rw [aperiodicCrossAmbiguity_def]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- For negative time shift $-N < \tau < 0$, the aperiodic cross-ambiguity function sums over
$-\tau \le t < N$. -/
theorem aperiodicCrossAmbiguity_of_neg {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) {τ : ℤ} (hN : -(N : ℤ) < τ) (h₀ : τ < 0) (ν : ℤ) :
    aperiodicCrossAmbiguity a b τ ν =
      ∑ t ∈ Finset.Ico (-τ).toNat N,
        a (t : ZMod N) * star (b (((t : ℤ) + τ : ℤ) : ZMod N)) *
          (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t : ZMod N)) : ℂ) := by
  have hlt : (-τ).toNat < N := (Int.toNat_lt (by omega)).mpr (by omega)
  rw [aperiodicCrossAmbiguity_def]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

/-- For time shift $|\tau| \ge N$, the aperiodic cross-ambiguity function vanishes. -/
theorem aperiodicCrossAmbiguity_of_natAbs_ge {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) {τ : ℤ} (h : N ≤ τ.natAbs) (ν : ℤ) :
    aperiodicCrossAmbiguity a b τ ν = 0 := by
  rw [aperiodicCrossAmbiguity_def]
  have hempty :
      (Finset.range N).filter (fun t : ℕ ↦ 0 ≤ (t : ℤ) + τ ∧ (t : ℤ) + τ < (N : ℤ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro t ht; rw [Finset.mem_range] at ht; omega
  rw [hempty, Finset.sum_empty]

/-- For a real-valued sequence ($a(t) = \overline{a(t)}$ for all $t$), negating the Doppler
shift preserves the magnitude of the aperiodic auto-ambiguity function. -/
theorem norm_aperiodicAutoAmbiguity_neg_right {N : ℕ} [NeZero N]
    {a : ZMod N → ℂ} (ha : ∀ t : ZMod N, star (a t) = a t) (τ ν : ℤ) :
    ‖aperiodicAutoAmbiguity a τ (-ν)‖ = ‖aperiodicAutoAmbiguity a τ ν‖ := by
  have hconj :
      aperiodicAutoAmbiguity a τ (-ν) = star (aperiodicAutoAmbiguity a τ ν) := by
    simp_rw [aperiodicAutoAmbiguity_def, aperiodicCrossAmbiguity_def, star_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [star_mul', ha, star_stdAddChar, Int.cast_neg, neg_mul]
  rw [hconj, norm_star]

/-- For a real-valued sequence ($a(t) = \overline{a(t)}$ for all $t$) and nonnegative time
shift $0 \le \tau < N$, negating the time shift multiplies $\widetilde{AF}_a(\tau, \nu)$ by
the unit-modulus phase $e^{j 2\pi \nu \tau / N}$ and hence preserves its magnitude. -/
theorem norm_aperiodicAutoAmbiguity_neg_left {N : ℕ} [NeZero N]
    {a : ZMod N → ℂ} (ha : ∀ t : ZMod N, star (a t) = a t)
    {τ : ℤ} (hτ0 : 0 ≤ τ) (hτN : τ < (N : ℤ)) (ν : ℤ) :
    ‖aperiodicAutoAmbiguity a (-τ) ν‖ = ‖aperiodicAutoAmbiguity a τ ν‖ := by
  rcases eq_or_lt_of_le hτ0 with rfl | hτpos
  · simp
  · have hpos : aperiodicAutoAmbiguity a (-τ) ν =
        (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (τ : ZMod N)) : ℂ) *
          aperiodicAutoAmbiguity a τ ν := by
      rw [aperiodicAutoAmbiguity_def, aperiodicAutoAmbiguity_def,
        aperiodicCrossAmbiguity_of_neg a a (by omega) (by omega) ν,
        aperiodicCrossAmbiguity_of_nonneg a a hτ0 hτN ν, Finset.mul_sum]
      have hto : (-(-τ)).toNat = τ.toNat := by simp
      rw [hto]
      refine Finset.sum_bij (fun t _ ↦ t - τ.toNat) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_range]
        omega
      · intro t₁ ht₁ t₂ ht₂ h
        rw [Finset.mem_Ico] at ht₁ ht₂
        omega
      · intro s hs
        rw [Finset.mem_range] at hs
        refine ⟨s + τ.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel _ _⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        have hτ_eq : ((τ.toNat : ℕ) : ℤ) = τ := Int.toNat_of_nonneg hτ0
        have ht_eq : (((t - τ.toNat : ℕ) : ℤ) + τ) = (t : ℤ) := by omega
        have ht_eq' : ((t : ℤ) + (-τ)) = ((t - τ.toNat : ℕ) : ℤ) := by omega
        have hz1 : (((t : ℤ) + (-τ) : ℤ) : ZMod N) = ((t - τ.toNat : ℕ) : ZMod N) := by
          rw [ht_eq', Int.cast_natCast]
        have hz2 : ((((t - τ.toNat : ℕ) : ℤ) + τ : ℤ) : ZMod N) = (t : ZMod N) := by
          rw [ht_eq, Int.cast_natCast]
        have hz3 : (t : ZMod N) = ((t - τ.toNat : ℕ) : ZMod N) + (τ : ZMod N) := by
          calc
            (t : ZMod N) = (((((t - τ.toNat : ℕ) : ℤ) + τ : ℤ)) : ZMod N) := hz2.symm
            _ = ((t - τ.toNat : ℕ) : ZMod N) + (τ : ZMod N) := by push_cast; rfl
        rw [hz1, hz2, ha, ha]
        calc
          a (t : ZMod N) * a ((t - τ.toNat : ℕ) : ZMod N) *
              (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t : ZMod N)) : ℂ)
            = a ((t - τ.toNat : ℕ) : ZMod N) * a (t : ZMod N) *
                ((ZMod.stdAddChar (N := N) ((ν : ZMod N) * (τ : ZMod N)) : ℂ) *
                  (ZMod.stdAddChar (N := N)
                    ((ν : ZMod N) * ((t - τ.toNat : ℕ) : ZMod N)) : ℂ)) := by
              rw [mul_comm (a (t : ZMod N)), hz3, mul_add, AddChar.map_add_eq_mul, add_comm]
              ring_nf
          _ = (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (τ : ZMod N)) : ℂ) *
                (a ((t - τ.toNat : ℕ) : ZMod N) * a (t : ZMod N) *
                  (ZMod.stdAddChar (N := N)
                    ((ν : ZMod N) * ((t - τ.toNat : ℕ) : ZMod N)) : ℂ)) := by ring
    rw [hpos, norm_mul, norm_stdAddChar, one_mul]

/-! ### 2. Discrete Periodic Cross- and Auto-Ambiguity Functions -/

/-- The discrete periodic cross-ambiguity function $AF_{a,b}(\tau, \nu)$ of two $N$-periodic
sequences $a, b : \mathrm{ZMod}\, N \to \mathbb{C}$ at time shift $\tau$ and Doppler shift
$\nu$. -/
noncomputable def periodicCrossAmbiguity {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) (τ ν : ZMod N) : ℂ :=
  ∑ t : ZMod N, a t * star (b (t + τ)) * (ZMod.stdAddChar (N := N) (ν * t) : ℂ)

/-- Unfolding lemma for `periodicCrossAmbiguity`. -/
theorem periodicCrossAmbiguity_def {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (τ ν : ZMod N) :
    periodicCrossAmbiguity a b τ ν =
      ∑ t : ZMod N, a t * star (b (t + τ)) * (ZMod.stdAddChar (N := N) (ν * t) : ℂ) := rfl

/-- The discrete periodic auto-ambiguity function $AF_a(\tau, \nu)$ of an $N$-periodic sequence
$a : \mathrm{ZMod}\, N \to \mathbb{C}$. -/
noncomputable def periodicAutoAmbiguity {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ ν : ZMod N) : ℂ :=
  periodicCrossAmbiguity a a τ ν

/-- Unfolding lemma for `periodicAutoAmbiguity`. -/
theorem periodicAutoAmbiguity_def {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ ν : ZMod N) :
    periodicAutoAmbiguity a τ ν = periodicCrossAmbiguity a a τ ν := rfl

/-- Expression of the periodic cross-ambiguity function as a sum over `Finset.range N`. -/
theorem periodicCrossAmbiguity_eq_sum_range {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) (τ ν : ZMod N) :
    periodicCrossAmbiguity a b τ ν =
      ∑ t ∈ Finset.range N,
        a (t : ZMod N) * star (b ((t : ZMod N) + τ)) *
          (ZMod.stdAddChar (N := N) (ν * (t : ZMod N)) : ℂ) :=
  sum_zmod_eq_sum_range _

/-- At zero time shift $\tau = 0$, the aperiodic cross-ambiguity function agrees with the
periodic cross-ambiguity function. -/
@[simp]
theorem aperiodicCrossAmbiguity_zero_left {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (ν : ℤ) :
    aperiodicCrossAmbiguity a b 0 ν = periodicCrossAmbiguity a b 0 (ν : ZMod N) := by
  have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [aperiodicCrossAmbiguity_of_nonneg a b le_rfl hN ν, periodicCrossAmbiguity_eq_sum_range]
  simp

/-- At zero time shift $\tau = 0$, the aperiodic auto-ambiguity function agrees with the
periodic auto-ambiguity function. -/
@[simp]
theorem aperiodicAutoAmbiguity_zero_left {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (ν : ℤ) :
    aperiodicAutoAmbiguity a 0 ν = periodicAutoAmbiguity a 0 (ν : ZMod N) :=
  aperiodicCrossAmbiguity_zero_left a a ν

/-! ### 3. Conventional Periodic Correlation -/

/-- The conventional periodic cross-correlation function $R_{a,b}(\tau)$ of two $N$-periodic
sequences $a, b : \mathrm{ZMod}\, N \to \mathbb{C}$. -/
noncomputable def periodicCrossCorrSeq {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (τ : ZMod N) : ℂ :=
  ∑ t : ZMod N, a t * star (b (t + τ))

/-- Unfolding lemma for `periodicCrossCorrSeq`. -/
theorem periodicCrossCorrSeq_def {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (τ : ZMod N) :
    periodicCrossCorrSeq a b τ = ∑ t : ZMod N, a t * star (b (t + τ)) := rfl

/-- The conventional periodic auto-correlation function $R_a(\tau)$ of an $N$-periodic
sequence $a : \mathrm{ZMod}\, N \to \mathbb{C}$. -/
noncomputable def periodicAutoCorrSeq {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ : ZMod N) : ℂ :=
  periodicCrossCorrSeq a a τ

/-- Unfolding lemma for `periodicAutoCorrSeq`. -/
theorem periodicAutoCorrSeq_def {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ : ZMod N) :
    periodicAutoCorrSeq a τ = periodicCrossCorrSeq a a τ := rfl

/-- At zero Doppler shift $\nu = 0$, the periodic cross-ambiguity function reduces to the
conventional periodic cross-correlation function. -/
@[simp]
theorem periodicCrossAmbiguity_zero_right {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (τ : ZMod N) :
    periodicCrossAmbiguity a b τ 0 = periodicCrossCorrSeq a b τ := by
  simp [periodicCrossAmbiguity_def, periodicCrossCorrSeq_def]

/-- At zero Doppler shift $\nu = 0$, the periodic auto-ambiguity function reduces to the
conventional periodic auto-correlation function. -/
@[simp]
theorem periodicAutoAmbiguity_zero_right {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (τ : ZMod N) :
    periodicAutoAmbiguity a τ 0 = periodicAutoCorrSeq a τ := by
  simp [periodicAutoAmbiguity_def, periodicAutoCorrSeq_def]

/-! ### 4. Unimodular Sequences, Regions, LAZ/ZAZ, and Ambiguity/Correlation Magnitudes -/

/-- A sequence $a : \mathrm{ZMod}\, N \to \mathbb{C}$ is unimodular (polyphase) if every entry has
unit complex norm $\|a(t)\| = 1$. -/
def IsUnimodularSeq {N : ℕ} (a : ZMod N → ℂ) : Prop := ∀ t : ZMod N, ‖a t‖ = 1

/-- Unfolding lemma for `IsUnimodularSeq`. -/
theorem isUnimodularSeq_def {N : ℕ} (a : ZMod N → ℂ) :
    IsUnimodularSeq a ↔ ∀ t : ZMod N, ‖a t‖ = 1 := Iff.rfl

/-- A family of $M$ sequences $u : \mathrm{Fin}\, M \to \mathrm{ZMod}\, N \to \mathbb{C}$ is
unimodular if each member sequence is unimodular. -/
def IsUnimodularFamily {N M : ℕ} (u : Fin M → ZMod N → ℂ) : Prop :=
  ∀ j : Fin M, IsUnimodularSeq (u j)

/-- Unfolding lemma for `IsUnimodularFamily`. -/
theorem isUnimodularFamily_def {N M : ℕ} (u : Fin M → ZMod N → ℂ) :
    IsUnimodularFamily u ↔ ∀ j : Fin M, IsUnimodularSeq (u j) := Iff.rfl

/-- For a unimodular sequence $a$, $a(t) \overline{a(t)} = 1$ at every index $t$. -/
theorem IsUnimodularSeq.mul_star_self {N : ℕ} {a : ZMod N → ℂ}
    (ha : IsUnimodularSeq a) (t : ZMod N) : a t * star (a t) = 1 := by
  rw [mul_star_self_eq_norm_sq, ha t, one_pow, Complex.ofReal_one]

/-- The symmetric rectangular delay-Doppler zone $(-Z_x, Z_x) \times (-Z_y, Z_y)$ of integer
shifts $(\tau, \nu)$ with $|\tau| < Z_x$ and $|\nu| < Z_y$. -/
def rectZone (Zx Zy : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ) ×ˢ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ)

/-- Unfolding lemma for `rectZone`. -/
theorem rectZone_def (Zx Zy : ℕ) :
    rectZone Zx Zy = Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ) ×ˢ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ) := rfl

/-- The geometric box area $4 Z_x Z_y$ of the continuous delay-Doppler rectangle
$(-Z_x, Z_x) \times (-Z_y, Z_y)$. -/
def rectZoneArea (Zx Zy : ℕ) : ℕ := 4 * Zx * Zy

/-- Unfolding lemma for `rectZoneArea`. -/
theorem rectZoneArea_def (Zx Zy : ℕ) : rectZoneArea Zx Zy = 4 * Zx * Zy := rfl

/-- Membership in `rectZone Zx Zy`. -/
@[simp]
theorem mem_rectZone {Zx Zy : ℕ} {p : ℤ × ℤ} :
    p ∈ rectZone Zx Zy ↔
      -(Zx : ℤ) < p.1 ∧ p.1 < (Zx : ℤ) ∧ -(Zy : ℤ) < p.2 ∧ p.2 < (Zy : ℤ) := by
  simp [rectZone, and_assoc]

/-- The open integer rectangle $(-Z_x, Z_x) \times (-Z_y, Z_y)$ coincides with the closed integer
rectangle $[1 - Z_x, Z_x - 1] \times [1 - Z_y, Z_y - 1]$. -/
theorem rectZone_eq_Icc_product (Zx Zy : ℕ) :
    rectZone Zx Zy =
      Finset.Icc (1 - (Zx : ℤ)) ((Zx : ℤ) - 1) ×ˢ Finset.Icc (1 - (Zy : ℤ)) ((Zy : ℤ) - 1) := by
  ext ⟨τ, ν⟩; simp only [mem_rectZone, Finset.mem_product, Finset.mem_Icc]; omega

/-- The origin $(0, 0)$ belongs to `rectZone Zx Zy` whenever $Z_x > 0$ and $Z_y > 0$. -/
theorem zero_mem_rectZone {Zx Zy : ℕ} (hZx : 0 < Zx) (hZy : 0 < Zy) :
    ((0 : ℤ), (0 : ℤ)) ∈ rectZone Zx Zy := by
  simp only [mem_rectZone]; omega

/-- A region $S \subseteq \mathbb{Z} \times \mathbb{Z}$ is a periodic low ambiguity zone (LAZ)
with threshold $\theta \ge 0$ for sequence family $u$ if all non-origin auto-ambiguity values and
all cross-ambiguity values on $S$ have magnitude at most $\theta$. -/
def IsLowAmbiguityZone {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) (θ : ℝ) : Prop :=
  0 ≤ θ ∧
  (∀ (j : Fin M) (p : ℤ × ℤ), p ∈ S → p ≠ (0, 0) →
    ‖periodicAutoAmbiguity (u j) (p.1 : ZMod N) (p.2 : ZMod N)‖ ≤ θ) ∧
  (∀ (j k : Fin M), j ≠ k → ∀ p ∈ S,
    ‖periodicCrossAmbiguity (u j) (u k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ≤ θ)

/-- Unfolding lemma for `IsLowAmbiguityZone`. -/
theorem isLowAmbiguityZone_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) (θ : ℝ) :
    IsLowAmbiguityZone u S θ ↔
      0 ≤ θ ∧
      (∀ (j : Fin M) (p : ℤ × ℤ), p ∈ S → p ≠ (0, 0) →
        ‖periodicAutoAmbiguity (u j) (p.1 : ZMod N) (p.2 : ZMod N)‖ ≤ θ) ∧
      (∀ (j k : Fin M), j ≠ k → ∀ p ∈ S,
        ‖periodicCrossAmbiguity (u j) (u k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ≤ θ) := Iff.rfl

/-- A region $S \subseteq \mathbb{Z} \times \mathbb{Z}$ is a periodic zero ambiguity zone (ZAZ)
for sequence family $u$ if it is a low ambiguity zone with threshold $\theta = 0$. -/
def IsZeroAmbiguityZone {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) : Prop := IsLowAmbiguityZone u S 0

/-- Unfolding lemma for `IsZeroAmbiguityZone`. -/
theorem isZeroAmbiguityZone_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) : IsZeroAmbiguityZone u S ↔ IsLowAmbiguityZone u S 0 := Iff.rfl

/-- Characterization of a periodic zero ambiguity zone by exact vanishing of all non-origin
periodic auto-ambiguity values and all periodic cross-ambiguity values in $S$. -/
theorem isZeroAmbiguityZone_iff {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) :
    IsZeroAmbiguityZone u S ↔
      (∀ (j : Fin M) (p : ℤ × ℤ), p ∈ S → p ≠ (0, 0) →
        periodicAutoAmbiguity (u j) (p.1 : ZMod N) (p.2 : ZMod N) = 0) ∧
      (∀ (j k : Fin M), j ≠ k → ∀ p ∈ S,
        periodicCrossAmbiguity (u j) (u k) (p.1 : ZMod N) (p.2 : ZMod N) = 0) := by
  simp only [IsZeroAmbiguityZone, IsLowAmbiguityZone, le_refl, true_and, norm_le_zero_iff]

/-- A region $S \subseteq \mathbb{Z} \times \mathbb{Z}$ is a periodic zero auto-ambiguity zone
(ZAAZ) for a single sequence $a$ if $AF_a(\tau, \nu) = 0$ for all $(\tau, \nu) \in S \setminus
\{(0, 0)\}$. -/
def IsZeroAutoAmbiguityZone {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, p ≠ (0, 0) → periodicAutoAmbiguity a (p.1 : ZMod N) (p.2 : ZMod N) = 0

/-- Unfolding lemma for `IsZeroAutoAmbiguityZone`. -/
theorem isZeroAutoAmbiguityZone_def {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (S : Finset (ℤ × ℤ)) :
    IsZeroAutoAmbiguityZone a S ↔
      ∀ p ∈ S, p ≠ (0, 0) → periodicAutoAmbiguity a (p.1 : ZMod N) (p.2 : ZMod N) = 0 := Iff.rfl

/-- A region $S \subseteq \mathbb{Z} \times \mathbb{Z}$ is an aperiodic low ambiguity zone
with threshold $\theta \ge 0$ for sequence family $u$ if all non-origin aperiodic auto-ambiguity
values and all aperiodic cross-ambiguity values on $S$ have magnitude at most $\theta$. -/
def IsAperiodicLowAmbiguityZone {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) (θ : ℝ) : Prop :=
  0 ≤ θ ∧
  (∀ (j : Fin M) (p : ℤ × ℤ), p ∈ S → p ≠ (0, 0) → ‖aperiodicAutoAmbiguity (u j) p.1 p.2‖ ≤ θ) ∧
  (∀ (j k : Fin M), j ≠ k → ∀ p ∈ S, ‖aperiodicCrossAmbiguity (u j) (u k) p.1 p.2‖ ≤ θ)

/-- Unfolding lemma for `IsAperiodicLowAmbiguityZone`. -/
theorem isAperiodicLowAmbiguityZone_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (S : Finset (ℤ × ℤ)) (θ : ℝ) :
    IsAperiodicLowAmbiguityZone u S θ ↔
      0 ≤ θ ∧
      (∀ (j : Fin M) (p : ℤ × ℤ), p ∈ S → p ≠ (0, 0) →
        ‖aperiodicAutoAmbiguity (u j) p.1 p.2‖ ≤ θ) ∧
      (∀ (j k : Fin M), j ≠ k → ∀ p ∈ S,
        ‖aperiodicCrossAmbiguity (u j) (u k) p.1 p.2‖ ≤ θ) := Iff.rfl

/-- The collection $\Pi_\theta(\mathcal{S})$ of candidate delay-Doppler zones
$S \subseteq (-N, N) \times (-N, N)$ on which the sequence family $u$ has periodic ambiguity
magnitude at most $\theta$. -/
def lowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    Set (Finset (ℤ × ℤ)) :=
  {S | S ⊆ rectZone N N ∧ IsLowAmbiguityZone u S θ}

/-- Definitional unfolding of `lowAmbiguityZoneSet`. -/
theorem lowAmbiguityZoneSet_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    lowAmbiguityZoneSet u θ = {S | S ⊆ rectZone N N ∧ IsLowAmbiguityZone u S θ} := rfl

/-- Unfolding lemma for `lowAmbiguityZoneSet`. -/
theorem mem_lowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (θ : ℝ) (S : Finset (ℤ × ℤ)) :
    S ∈ lowAmbiguityZoneSet u θ ↔ S ⊆ rectZone N N ∧ IsLowAmbiguityZone u S θ := Iff.rfl

/-- The collection $\Pi_{\max}$ of periodic low ambiguity zones in `lowAmbiguityZoneSet u θ` of
maximum cardinality among all zones in `lowAmbiguityZoneSet u θ`. -/
def maxLowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    Set (Finset (ℤ × ℤ)) :=
  {S | S ∈ lowAmbiguityZoneSet u θ ∧ ∀ A ∈ lowAmbiguityZoneSet u θ, A.card ≤ S.card}

/-- Unfolding lemma for `maxLowAmbiguityZoneSet`. -/
theorem maxLowAmbiguityZoneSet_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    maxLowAmbiguityZoneSet u θ =
      {S | S ∈ lowAmbiguityZoneSet u θ ∧ ∀ A ∈ lowAmbiguityZoneSet u θ, A.card ≤ S.card} := rfl

/-- Membership characterization for `maxLowAmbiguityZoneSet`. -/
theorem mem_maxLowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (θ : ℝ) (S : Finset (ℤ × ℤ)) :
    S ∈ maxLowAmbiguityZoneSet u θ ↔
      S ∈ lowAmbiguityZoneSet u θ ∧ ∀ A ∈ lowAmbiguityZoneSet u θ, A.card ≤ S.card := Iff.rfl

/-- The collection $\widetilde{\Pi}_\theta(\mathcal{S})$ of candidate delay-Doppler zones
$S \subseteq (-N, N) \times (-N, N)$ on which the sequence family $u$ has aperiodic ambiguity
magnitude at most $\theta$. -/
def aperiodicLowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    Set (Finset (ℤ × ℤ)) :=
  {S | S ⊆ rectZone N N ∧ IsAperiodicLowAmbiguityZone u S θ}

/-- Unfolding lemma for `aperiodicLowAmbiguityZoneSet`. -/
theorem aperiodicLowAmbiguityZoneSet_def {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    aperiodicLowAmbiguityZoneSet u θ =
      {S | S ⊆ rectZone N N ∧ IsAperiodicLowAmbiguityZone u S θ} := rfl

/-- Membership characterization for `aperiodicLowAmbiguityZoneSet`. -/
theorem mem_aperiodicLowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (θ : ℝ) (S : Finset (ℤ × ℤ)) :
    S ∈ aperiodicLowAmbiguityZoneSet u θ ↔
      S ⊆ rectZone N N ∧ IsAperiodicLowAmbiguityZone u S θ := Iff.rfl

/-- The collection $\widetilde{\Pi}_{\max}$ of aperiodic low ambiguity zones in
`aperiodicLowAmbiguityZoneSet u θ` of maximum cardinality. -/
def maxAperiodicLowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    Set (Finset (ℤ × ℤ)) :=
  {S | S ∈ aperiodicLowAmbiguityZoneSet u θ ∧
    ∀ A ∈ aperiodicLowAmbiguityZoneSet u θ, A.card ≤ S.card}

/-- Unfolding lemma for `maxAperiodicLowAmbiguityZoneSet`. -/
theorem maxAperiodicLowAmbiguityZoneSet_def {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    maxAperiodicLowAmbiguityZoneSet u θ =
      {S | S ∈ aperiodicLowAmbiguityZoneSet u θ ∧
        ∀ A ∈ aperiodicLowAmbiguityZoneSet u θ, A.card ≤ S.card} := rfl

/-- Membership characterization for `maxAperiodicLowAmbiguityZoneSet`. -/
theorem mem_maxAperiodicLowAmbiguityZoneSet {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ)
    (θ : ℝ) (S : Finset (ℤ × ℤ)) :
    S ∈ maxAperiodicLowAmbiguityZoneSet u θ ↔
      S ∈ aperiodicLowAmbiguityZoneSet u θ ∧
        ∀ A ∈ aperiodicLowAmbiguityZoneSet u θ, A.card ≤ S.card := Iff.rfl

/-- Predicate stating that the global periodic auto-ambiguity sidelobes of family $u$ are bounded
by $\theta_A \ge 0$ at all non-origin shifts $(\tau, \nu) \ne (0, 0)$ in
$\mathrm{ZMod}\, N \times \mathrm{ZMod}\, N$. -/
def IsGlobalAutoAmbiguityBounded {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θA : ℝ) : Prop :=
  0 ≤ θA ∧
  ∀ (j : Fin M) (τ ν : ZMod N), (τ, ν) ≠ (0, 0) → ‖periodicAutoAmbiguity (u j) τ ν‖ ≤ θA

/-- Unfolding lemma for `IsGlobalAutoAmbiguityBounded`. -/
theorem isGlobalAutoAmbiguityBounded_def {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θA : ℝ) :
    IsGlobalAutoAmbiguityBounded u θA ↔
      0 ≤ θA ∧
      ∀ (j : Fin M) (τ ν : ZMod N), (τ, ν) ≠ (0, 0) →
        ‖periodicAutoAmbiguity (u j) τ ν‖ ≤ θA := Iff.rfl

/-- Predicate stating that the global periodic cross-ambiguity values of family $u$ are bounded by
$\theta_C \ge 0$ for all distinct indices $j \ne k$ and all shifts $(\tau, \nu)$ in
$\mathrm{ZMod}\, N \times \mathrm{ZMod}\, N$. -/
def IsGlobalCrossAmbiguityBounded {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θC : ℝ) : Prop :=
  0 ≤ θC ∧
  ∀ (j k : Fin M), j ≠ k → ∀ (τ ν : ZMod N), ‖periodicCrossAmbiguity (u j) (u k) τ ν‖ ≤ θC

/-- Unfolding lemma for `IsGlobalCrossAmbiguityBounded`. -/
theorem isGlobalCrossAmbiguityBounded_def {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θC : ℝ) :
    IsGlobalCrossAmbiguityBounded u θC ↔
      0 ≤ θC ∧
      ∀ (j k : Fin M), j ≠ k → ∀ (τ ν : ZMod N),
        ‖periodicCrossAmbiguity (u j) (u k) τ ν‖ ≤ θC := Iff.rfl

/-- The maximum periodic auto-ambiguity sidelobe magnitude $\theta_A$ of a sequence family $u$
over all non-origin shifts $(\tau, \nu) \ne (0, 0)$ in
$\mathrm{ZMod}\, N \times \mathrm{ZMod}\, N$. -/
noncomputable def autoAmbiguityMax {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) : ℝ :=
  ↑((Finset.univ ×ˢ ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : ZMod N × ZMod N ↦ p ≠ (0, 0)))).sup
    (fun x : Fin M × (ZMod N × ZMod N) ↦ ‖periodicAutoAmbiguity (u x.1) x.2.1 x.2.2‖₊))

/-- Unfolding lemma for `autoAmbiguityMax`. -/
theorem autoAmbiguityMax_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) :
    autoAmbiguityMax u =
      ↑((Finset.univ ×ˢ ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : ZMod N × ZMod N ↦ p ≠ (0, 0)))).sup
        (fun x : Fin M × (ZMod N × ZMod N) ↦ ‖periodicAutoAmbiguity (u x.1) x.2.1 x.2.2‖₊)) :=
  rfl

/-- The maximum periodic cross-ambiguity magnitude $\theta_C$ of a sequence family $u$ over all
distinct pairs $j \ne k$ and all shifts $(\tau, \nu)$ in
$\mathrm{ZMod}\, N \times \mathrm{ZMod}\, N$. -/
noncomputable def crossAmbiguityMax {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) : ℝ :=
  ↑((((Finset.univ ×ˢ Finset.univ).filter (fun jk : Fin M × Fin M ↦ jk.1 ≠ jk.2)) ×ˢ
    (Finset.univ ×ˢ Finset.univ)).sup
    (fun x : (Fin M × Fin M) × (ZMod N × ZMod N) ↦
      ‖periodicCrossAmbiguity (u x.1.1) (u x.1.2) x.2.1 x.2.2‖₊))

/-- Unfolding lemma for `crossAmbiguityMax`. -/
theorem crossAmbiguityMax_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) :
    crossAmbiguityMax u =
      ↑((((Finset.univ ×ˢ Finset.univ).filter (fun jk : Fin M × Fin M ↦ jk.1 ≠ jk.2)) ×ˢ
        (Finset.univ ×ˢ Finset.univ)).sup
        (fun x : (Fin M × Fin M) × (ZMod N × ZMod N) ↦
          ‖periodicCrossAmbiguity (u x.1.1) (u x.1.2) x.2.1 x.2.2‖₊)) :=
  rfl

/-- The global maximum periodic ambiguity magnitude $\theta_{\max} = \max(\theta_A, \theta_C)$ of
a sequence family $u$. -/
noncomputable def globalAmbiguityMax {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) : ℝ :=
  max (autoAmbiguityMax u) (crossAmbiguityMax u)

/-- Unfolding lemma for `globalAmbiguityMax`. -/
theorem globalAmbiguityMax_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) :
    globalAmbiguityMax u = max (autoAmbiguityMax u) (crossAmbiguityMax u) := rfl

/-- The regional maximum periodic ambiguity magnitude $F_S(\mathcal{S})$ of a sequence family $u$
over a delay-Doppler region $S \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def regionAmbiguityMax {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (S : Finset (ℤ × ℤ)) : ℝ :=
  ↑(((Finset.univ ×ˢ Finset.univ ×ˢ S).filter
      (fun x : Fin M × Fin M × (ℤ × ℤ) ↦ x.1 = x.2.1 → x.2.2 ≠ (0, 0))).sup
    (fun x : Fin M × Fin M × (ℤ × ℤ) ↦
      ‖periodicCrossAmbiguity (u x.1) (u x.2.1) (x.2.2.1 : ZMod N) (x.2.2.2 : ZMod N)‖₊))

/-- Unfolding lemma for `regionAmbiguityMax`. -/
theorem regionAmbiguityMax_def {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (S : Finset (ℤ × ℤ)) :
    regionAmbiguityMax u S =
      ↑(((Finset.univ ×ˢ Finset.univ ×ˢ S).filter
          (fun x : Fin M × Fin M × (ℤ × ℤ) ↦ x.1 = x.2.1 → x.2.2 ≠ (0, 0))).sup
        (fun x : Fin M × Fin M × (ℤ × ℤ) ↦
          ‖periodicCrossAmbiguity (u x.1) (u x.2.1)
            (x.2.2.1 : ZMod N) (x.2.2.2 : ZMod N)‖₊)) :=
  rfl

/-- Every non-origin periodic auto-ambiguity sidelobe is bounded by `autoAmbiguityMax u`. -/
theorem norm_periodicAutoAmbiguity_le_autoAmbiguityMax {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (j : Fin M) {τ ν : ZMod N} (h : (τ, ν) ≠ (0, 0)) :
    ‖periodicAutoAmbiguity (u j) τ ν‖ ≤ autoAmbiguityMax u := by
  change (‖periodicAutoAmbiguity (u j) τ ν‖₊ : ℝ) ≤ autoAmbiguityMax u
  rw [autoAmbiguityMax_def, NNReal.coe_le_coe]
  refine Finset.le_sup (f := fun x : Fin M × (ZMod N × ZMod N) ↦
    ‖periodicAutoAmbiguity (u x.1) x.2.1 x.2.2‖₊) (b := (j, (τ, ν))) ?_
  simp [h]

/-- Every periodic cross-ambiguity value for distinct sequences is bounded by
`crossAmbiguityMax u`. -/
theorem norm_periodicCrossAmbiguity_le_crossAmbiguityMax {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) {j k : Fin M} (hjk : j ≠ k) (τ ν : ZMod N) :
    ‖periodicCrossAmbiguity (u j) (u k) τ ν‖ ≤ crossAmbiguityMax u := by
  change (‖periodicCrossAmbiguity (u j) (u k) τ ν‖₊ : ℝ) ≤ crossAmbiguityMax u
  rw [crossAmbiguityMax_def, NNReal.coe_le_coe]
  refine Finset.le_sup (f := fun x : (Fin M × Fin M) × (ZMod N × ZMod N) ↦
    ‖periodicCrossAmbiguity (u x.1.1) (u x.1.2) x.2.1 x.2.2‖₊) (b := ((j, k), (τ, ν))) ?_
  simp [hjk]

/-- The family $u$ is globally auto-ambiguity bounded by `autoAmbiguityMax u`. -/
theorem isGlobalAutoAmbiguityBounded_autoAmbiguityMax {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) : IsGlobalAutoAmbiguityBounded u (autoAmbiguityMax u) :=
  ⟨NNReal.coe_nonneg _, fun j _ _ h ↦ norm_periodicAutoAmbiguity_le_autoAmbiguityMax u j h⟩

/-- The family $u$ is globally cross-ambiguity bounded by `crossAmbiguityMax u`. -/
theorem isGlobalCrossAmbiguityBounded_crossAmbiguityMax {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) : IsGlobalCrossAmbiguityBounded u (crossAmbiguityMax u) :=
  ⟨NNReal.coe_nonneg _, fun _ _ hjk τ ν ↦
    norm_periodicCrossAmbiguity_le_crossAmbiguityMax u hjk τ ν⟩

/-- Characterization of `IsGlobalAutoAmbiguityBounded` in terms of `autoAmbiguityMax`. -/
theorem isGlobalAutoAmbiguityBounded_iff_autoAmbiguityMax_le {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θA : ℝ) :
    IsGlobalAutoAmbiguityBounded u θA ↔ autoAmbiguityMax u ≤ θA := by
  constructor
  · rintro ⟨hθ, hbound⟩
    let θnn : NNReal := ⟨θA, hθ⟩
    change autoAmbiguityMax u ≤ (θnn : ℝ)
    rw [autoAmbiguityMax_def, NNReal.coe_le_coe]
    refine Finset.sup_le fun x hx ↦ ?_
    rw [Finset.mem_product, Finset.mem_filter] at hx
    exact hbound x.1 x.2.1 x.2.2 hx.2.2
  · intro hle
    exact ⟨le_trans (NNReal.coe_nonneg _) hle,
      fun j τ ν h ↦ le_trans (norm_periodicAutoAmbiguity_le_autoAmbiguityMax u j h) hle⟩

/-- Characterization of `IsGlobalCrossAmbiguityBounded` in terms of `crossAmbiguityMax`. -/
theorem isGlobalCrossAmbiguityBounded_iff_crossAmbiguityMax_le {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θC : ℝ) :
    IsGlobalCrossAmbiguityBounded u θC ↔ crossAmbiguityMax u ≤ θC := by
  constructor
  · rintro ⟨hθ, hbound⟩
    let θnn : NNReal := ⟨θC, hθ⟩
    change crossAmbiguityMax u ≤ (θnn : ℝ)
    rw [crossAmbiguityMax_def, NNReal.coe_le_coe]
    refine Finset.sup_le fun x hx ↦ ?_
    rw [Finset.mem_product, Finset.mem_filter] at hx
    exact hbound x.1.1 x.1.2 hx.1.2 x.2.1 x.2.2
  · intro hle
    exact ⟨le_trans (NNReal.coe_nonneg _) hle,
      fun j k hjk τ ν ↦ le_trans (norm_periodicCrossAmbiguity_le_crossAmbiguityMax u hjk τ ν) hle⟩

/-- `globalAmbiguityMax u ≤ θ` if and only if both `IsGlobalAutoAmbiguityBounded u θ` and
`IsGlobalCrossAmbiguityBounded u θ`. -/
theorem globalAmbiguityMax_le_iff {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (θ : ℝ) :
    globalAmbiguityMax u ≤ θ ↔
      IsGlobalAutoAmbiguityBounded u θ ∧ IsGlobalCrossAmbiguityBounded u θ := by
  rw [globalAmbiguityMax_def, max_le_iff,
    ← isGlobalAutoAmbiguityBounded_iff_autoAmbiguityMax_le,
    ← isGlobalCrossAmbiguityBounded_iff_crossAmbiguityMax_le]

/-- Equivalence between `IsLowAmbiguityZone u S θ` and `0 ≤ θ ∧ regionAmbiguityMax u S ≤ θ`. -/
theorem isLowAmbiguityZone_iff_regionAmbiguityMax_le {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (S : Finset (ℤ × ℤ)) (θ : ℝ) :
    IsLowAmbiguityZone u S θ ↔ 0 ≤ θ ∧ regionAmbiguityMax u S ≤ θ := by
  constructor
  · rintro ⟨hθ, hauto, hcross⟩
    refine ⟨hθ, ?_⟩
    let θnn : NNReal := ⟨θ, hθ⟩
    change regionAmbiguityMax u S ≤ (θnn : ℝ)
    rw [regionAmbiguityMax_def, NNReal.coe_le_coe]
    refine Finset.sup_le fun x hx ↦ ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hx
    by_cases hjk : x.1 = x.2.1
    · rw [hjk]
      exact hauto x.2.1 x.2.2 hx.1.2.2 (hx.2 hjk)
    · exact hcross x.1 x.2.1 hjk x.2.2 hx.1.2.2
  · rintro ⟨hθ, hle⟩
    refine ⟨hθ, ?_, ?_⟩
    · intro j p hp hp0
      refine le_trans ?_ hle
      change (‖periodicCrossAmbiguity (u j) (u j) (p.1 : ZMod N) (p.2 : ZMod N)‖₊ : ℝ) ≤
        regionAmbiguityMax u S
      rw [regionAmbiguityMax_def, NNReal.coe_le_coe]
      refine Finset.le_sup (f := fun x : Fin M × Fin M × (ℤ × ℤ) ↦
        ‖periodicCrossAmbiguity (u x.1) (u x.2.1) (x.2.2.1 : ZMod N) (x.2.2.2 : ZMod N)‖₊)
        (b := (j, j, p)) (by simp [hp, hp0])
    · intro j k hjk p hp
      refine le_trans ?_ hle
      change (‖periodicCrossAmbiguity (u j) (u k) (p.1 : ZMod N) (p.2 : ZMod N)‖₊ : ℝ) ≤
        regionAmbiguityMax u S
      rw [regionAmbiguityMax_def, NNReal.coe_le_coe]
      refine Finset.le_sup (f := fun x : Fin M × Fin M × (ℤ × ℤ) ↦
        ‖periodicCrossAmbiguity (u x.1) (u x.2.1) (x.2.2.1 : ZMod N) (x.2.2.2 : ZMod N)‖₊)
        (b := (j, k, p)) (by simp [hp, hjk])

/-- A sequence family $u$ has a low correlation zone (LCZ) of length $Z_x$ with auto-correlation
bound $\lambda_A \ge 0$ and cross-correlation bound $\lambda_C \ge 0$. -/
def IsLowCorrelationZone {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (Zx : ℕ) (lamA lamC : ℝ) : Prop :=
  0 ≤ lamA ∧ 0 ≤ lamC ∧
  (∀ (j : Fin M) (τ : ℤ), τ ∈ Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ) → τ ≠ 0 →
    ‖periodicAutoCorrSeq (u j) (τ : ZMod N)‖ ≤ lamA) ∧
  (∀ (j k : Fin M), j ≠ k → ∀ τ ∈ Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ),
    ‖periodicCrossCorrSeq (u j) (u k) (τ : ZMod N)‖ ≤ lamC)

/-- Unfolding lemma for `IsLowCorrelationZone`. -/
theorem isLowCorrelationZone_def {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (Zx : ℕ) (lamA lamC : ℝ) :
    IsLowCorrelationZone u Zx lamA lamC ↔
      0 ≤ lamA ∧ 0 ≤ lamC ∧
      (∀ (j : Fin M) (τ : ℤ), τ ∈ Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ) → τ ≠ 0 →
        ‖periodicAutoCorrSeq (u j) (τ : ZMod N)‖ ≤ lamA) ∧
      (∀ (j k : Fin M), j ≠ k → ∀ τ ∈ Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ),
        ‖periodicCrossCorrSeq (u j) (u k) (τ : ZMod N)‖ ≤ lamC) := Iff.rfl

/-- A sequence family $u$ has a zero correlation zone (ZCZ) of length $Z_{cz}$ if all non-trivial
periodic auto- and cross-correlations vanish for $|\tau| < Z_{cz}$. -/
def IsZeroCorrelationZone {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (Zcz : ℕ) : Prop :=
  IsLowCorrelationZone u Zcz 0 0

/-- Unfolding lemma for `IsZeroCorrelationZone`. -/
theorem isZeroCorrelationZone_def {N M : ℕ} [NeZero N] (u : Fin M → ZMod N → ℂ) (Zcz : ℕ) :
    IsZeroCorrelationZone u Zcz ↔ IsLowCorrelationZone u Zcz 0 0 := Iff.rfl

/-- For $Z_y = 1$, a periodic low ambiguity zone on `rectZone Zx 1` with threshold $\theta$ is
equivalent to a low correlation zone of length $Z_x$ with auto- and cross-correlation bounds
$\theta$. -/
theorem isLowAmbiguityZone_rectZone_one_iff {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (Zx : ℕ) (θ : ℝ) :
    IsLowAmbiguityZone u (rectZone Zx 1) θ ↔ IsLowCorrelationZone u Zx θ θ := by
  have hIoo : ∀ ν : ℤ, (-1 < ν ∧ ν < 1) ↔ ν = 0 := by omega
  simp only [IsLowAmbiguityZone, IsLowCorrelationZone, mem_rectZone, Finset.mem_Ioo,
    and_self_left]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h j τ hτ hτ0
      have hp : (τ, (0 : ℤ)) ≠ (0, 0) := fun h0 ↦ hτ0 (Prod.ext_iff.mp h0).1
      simpa using h j (τ, 0) ⟨hτ.1, hτ.2, by omega, by omega⟩ hp
    · rintro h j ⟨τ, ν⟩ ⟨hτ1, hτ2, hν1, hν2⟩ hp
      have hν0 : ν = 0 := (hIoo ν).mp ⟨hν1, hν2⟩
      subst hν0
      have hτ0 : τ ≠ 0 := fun h0 ↦ hp (Prod.ext h0 rfl)
      simpa using h j τ ⟨hτ1, hτ2⟩ hτ0
  · constructor
    · intro h j k hjk τ hτ
      simpa using h j k hjk (τ, 0) ⟨hτ.1, hτ.2, by omega, by omega⟩
    · rintro h j k hjk ⟨τ, ν⟩ ⟨hτ1, hτ2, hν1, hν2⟩
      have hν0 : ν = 0 := (hIoo ν).mp ⟨hν1, hν2⟩
      subst hν0
      simpa using h j k hjk τ ⟨hτ1, hτ2⟩

/-! ### 5. Lemma 1 and Appendix A: Parseval Identity and Unimodular Zero-Delay Sidelobes -/

/-- General 1D Parseval identity over `ZMod N` for exponential sums against `ZMod.stdAddChar`. -/
private lemma sum_norm_sum_stdAddChar_sq {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ ν : ZMod N, ‖∑ t : ZMod N, g t * (ZMod.stdAddChar (N := N) (ν * t) : ℂ)‖ ^ 2 =
      (N : ℝ) * ∑ t : ZMod N, ‖g t‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [← mul_star_self_eq_norm_sq]
  calc
    ∑ ν : ZMod N,
        (∑ t : ZMod N, g t * (ZMod.stdAddChar (N := N) (ν * t) : ℂ)) *
          star (∑ s : ZMod N, g s * (ZMod.stdAddChar (N := N) (ν * s) : ℂ))
      = ∑ ν : ZMod N, ∑ t : ZMod N, ∑ s : ZMod N,
          g t * star (g s) *
            ((ZMod.stdAddChar (N := N) (ν * t) : ℂ) *
              star (ZMod.stdAddChar (N := N) (ν * s) : ℂ)) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [star_mul']; ring
    _ = ∑ t : ZMod N, ∑ s : ZMod N,
          g t * star (g s) *
            ∑ ν : ZMod N, (ZMod.stdAddChar (N := N) (ν * (t - s)) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by rw [stdAddChar_mul_star, ← mul_sub]
    _ = (N : ℂ) * ∑ t : ZMod N, g t * star (g t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp_rw [sum_stdAddChar_mul, sub_eq_zero]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

/-- The peak periodic auto-ambiguity value at the origin $(0, 0)$ of a unimodular sequence $u$ of
length $N$ equals $N$. -/
theorem IsUnimodularSeq.periodicAutoAmbiguity_zero_zero {N : ℕ} [NeZero N]
    {u : ZMod N → ℂ} (hu : IsUnimodularSeq u) : periodicAutoAmbiguity u 0 0 = (N : ℂ) := by
  simp only [periodicAutoAmbiguity_def, periodicCrossAmbiguity_def, add_zero, zero_mul,
    AddChar.map_zero_eq_one, mul_one]
  simp_rw [hu.mul_star_self]; simp [ZMod.card]

/-- The magnitude of the periodic auto-ambiguity peak at $(0, 0)$ of a unimodular sequence $u$ of
length $N$ equals $N$. -/
theorem IsUnimodularSeq.norm_periodicAutoAmbiguity_zero_zero {N : ℕ} [NeZero N]
    {u : ZMod N → ℂ} (hu : IsUnimodularSeq u) : ‖periodicAutoAmbiguity u 0 0‖ = (N : ℝ) := by
  rw [hu.periodicAutoAmbiguity_zero_zero, Complex.norm_natCast]

/-- For any two unimodular sequences $a, b : \mathrm{ZMod}\, N \to \mathbb{C}$ and any fixed time
shift $\tau$, the sum of squared periodic cross-ambiguity magnitudes over all Doppler shifts $\nu$
equals $N^2$. -/
theorem sum_norm_periodicCrossAmbiguity_sq {N : ℕ} [NeZero N]
    {a b : ZMod N → ℂ} (ha : IsUnimodularSeq a) (hb : IsUnimodularSeq b) (τ : ZMod N) :
    ∑ ν : ZMod N, ‖periodicCrossAmbiguity a b τ ν‖ ^ 2 = ((N : ℝ) ^ 2) := by
  simp_rw [periodicCrossAmbiguity_def]; rw [sum_norm_sum_stdAddChar_sq]
  have hunit : ∀ t : ZMod N, ‖a t * star (b (t + τ))‖ ^ 2 = 1 := fun t ↦ by
    rw [norm_mul, norm_star, ha t, hb (t + τ), mul_one, one_pow]
  simp_rw [hunit]; simp [ZMod.card, sq]

/-- For any unimodular sequence $u : \mathrm{ZMod}\, N \to \mathbb{C}$ and any fixed time shift
$\tau$, the sum of squared periodic auto-ambiguity magnitudes over all Doppler shifts $\nu$
equals $N^2$. -/
theorem sum_norm_periodicAutoAmbiguity_sq {N : ℕ} [NeZero N]
    {u : ZMod N → ℂ} (hu : IsUnimodularSeq u) (τ : ZMod N) :
    ∑ ν : ZMod N, ‖periodicAutoAmbiguity u τ ν‖ ^ 2 = ((N : ℝ) ^ 2) :=
  sum_norm_periodicCrossAmbiguity_sq hu hu τ

/-- For any unimodular sequence $u : \mathrm{ZMod}\, N \to \mathbb{C}$ and any nonzero Doppler
shift $\nu \ne 0$, the zero-delay periodic auto-ambiguity sidelobe $AF_u(0, \nu)$ vanishes. -/
theorem IsUnimodularSeq.periodicAutoAmbiguity_zero_left_of_ne_zero {N : ℕ} [NeZero N]
    {u : ZMod N → ℂ} (hu : IsUnimodularSeq u) {ν : ZMod N} (hν : ν ≠ 0) :
    periodicAutoAmbiguity u 0 ν = 0 := by
  simp only [periodicAutoAmbiguity_def, periodicCrossAmbiguity_def, add_zero]
  simp_rw [hu.mul_star_self, one_mul]; rw [sum_stdAddChar_mul_left]; simp [hν]

/-- For any unimodular sequence $u : \mathrm{ZMod}\, N \to \mathbb{C}$ and any nonzero Doppler
shift $\nu \ne 0$, the magnitude $\|AF_u(0, \nu)\|$ vanishes. -/
theorem IsUnimodularSeq.norm_periodicAutoAmbiguity_zero_left_of_ne_zero {N : ℕ} [NeZero N]
    {u : ZMod N → ℂ} (hu : IsUnimodularSeq u) {ν : ZMod N} (hν : ν ≠ 0) :
    ‖periodicAutoAmbiguity u 0 ν‖ = 0 := by
  rw [hu.periodicAutoAmbiguity_zero_left_of_ne_zero hν, norm_zero]

/-- For any unimodular sequence $u : \mathrm{ZMod}\, N \to \mathbb{C}$ and any integer Doppler
shift $\nu$ with $(\nu : \mathrm{ZMod}\, N) \ne 0$, the zero-delay aperiodic auto-ambiguity
sidelobe $\widetilde{AF}_u(0, \nu)$ vanishes. -/
theorem IsUnimodularSeq.aperiodicAutoAmbiguity_zero_left_of_ne_zero {N : ℕ} [NeZero N]
    {u : ZMod N → ℂ} (hu : IsUnimodularSeq u) {ν : ℤ} (hν : (ν : ZMod N) ≠ 0) :
    aperiodicAutoAmbiguity u 0 ν = 0 := by
  rw [aperiodicAutoAmbiguity_zero_left, hu.periodicAutoAmbiguity_zero_left_of_ne_zero hν]

/-! ### 6. Unitary DFT, Frequency-Domain Ambiguity Function, and Spectrally-Constrained Sequences -/

/-- The symmetric unitary discrete Fourier transform (DFT)
$A(f) = \frac{1}{\sqrt{N}} \sum_{t=0}^{N-1} a(t) e^{-j 2\pi f t / N}$ on $\mathrm{ZMod}\, N$,
defined via `ZMod.unitaryDFT N`. -/
noncomputable def unitaryDft {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (f : ZMod N) : ℂ :=
  ZMod.unitaryDFT N (WithLp.toLp 2 a) f

/-- Canonical identification of `unitaryDft a f` with `ZMod.unitaryDFT N (WithLp.toLp 2 a) f`. -/
theorem unitaryDft_eq_unitaryDFT {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (f : ZMod N) :
    unitaryDft a f = ZMod.unitaryDFT N (WithLp.toLp 2 a) f := rfl

/-- Unfolding lemma expressing `unitaryDft` as the explicit exponential sum. -/
theorem unitaryDft_def {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (f : ZMod N) :
    unitaryDft a f =
      (1 / (Real.sqrt N : ℂ)) * ∑ t : ZMod N, a t * (ZMod.stdAddChar (N := N) (-(f * t)) : ℂ) := by
  rw [unitaryDft_eq_unitaryDFT, ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, ZMod.dft_apply, one_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_eq_mul, mul_comm t f, mul_comm (a t)]

/-- The symmetric unitary inverse discrete Fourier transform (IDFT)
$a(t) = \frac{1}{\sqrt{N}} \sum_{f=0}^{N-1} A(f) e^{j 2\pi f t / N}$ on $\mathrm{ZMod}\, N$,
defined via `(ZMod.unitaryDFT N).symm`. -/
noncomputable def unitaryIdft {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  (ZMod.unitaryDFT N).symm (WithLp.toLp 2 A) t

/-- Canonical identification of `unitaryIdft A t` with
`(ZMod.unitaryDFT N).symm (WithLp.toLp 2 A) t`. -/
theorem unitaryIdft_eq_unitaryDFT_symm {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (t : ZMod N) :
    unitaryIdft A t = (ZMod.unitaryDFT N).symm (WithLp.toLp 2 A) t := rfl

private lemma inv_sqrt_mul_inv_sqrt_mul_natCast (N : ℕ) [NeZero N] :
    (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) * (N : ℂ) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  calc
    (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) * (N : ℂ)
      = (N : ℂ) / ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) := by ring
    _ = (N : ℂ) / (N : ℂ) := by rw [hsqrt]
    _ = 1 := div_self (by exact_mod_cast hN0)

/-- Unfolding lemma expressing `unitaryIdft` as the explicit inverse exponential sum. -/
theorem unitaryIdft_def {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (t : ZMod N) :
    unitaryIdft A t =
      (1 / (Real.sqrt N : ℂ)) * ∑ f : ZMod N, A f * (ZMod.stdAddChar (N := N) (f * t) : ℂ) := by
  rw [unitaryIdft_eq_unitaryDFT_symm, ZMod.unitaryDFT_symm_apply, WithLp.ofLp_toLp,
    ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc]
  have hcoeff : (Real.sqrt N : ℂ) * (N : ℂ)⁻¹ = 1 / (Real.sqrt N : ℂ) := by
    have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
    have hN : (N : ℂ) = (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
    rw [hN, one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  rw [hcoeff]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [smul_eq_mul, mul_comm (A f)]

/-- Fourier inversion on $\mathrm{ZMod}\, N$: `unitaryIdft (unitaryDft a) = a`. -/
@[simp]
theorem unitaryIdft_unitaryDft {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (t : ZMod N) :
    unitaryIdft (unitaryDft a) t = a t := by
  have hfun : WithLp.toLp 2 (unitaryDft a) = ZMod.unitaryDFT N (WithLp.toLp 2 a) := rfl
  rw [unitaryIdft_eq_unitaryDFT_symm, hfun, (ZMod.unitaryDFT N).symm_apply_apply, PiLp.toLp_apply]

/-- Fourier inversion on $\mathrm{ZMod}\, N$: `unitaryDft (unitaryIdft A) = A`. -/
@[simp]
theorem unitaryDft_unitaryIdft {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (f : ZMod N) :
    unitaryDft (unitaryIdft A) f = A f := by
  have hfun : WithLp.toLp 2 (unitaryIdft A) = (ZMod.unitaryDFT N).symm (WithLp.toLp 2 A) := rfl
  rw [unitaryDft_eq_unitaryDFT, hfun, (ZMod.unitaryDFT N).apply_symm_apply, PiLp.toLp_apply]

private lemma unitaryIdft_eq_sum {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (t : ZMod N) :
    unitaryIdft A t =
      ∑ f : ZMod N, (1 / (Real.sqrt N : ℂ)) * A f * (ZMod.stdAddChar (N := N) (f * t) : ℂ) := by
  rw [unitaryIdft_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by ring

/-- Frequency-domain representation of the periodic cross-ambiguity function in terms of two
frequency-domain sequences $A, B : \mathrm{ZMod}\, N \to \mathbb{C}$ via `unitaryIdft`:
$AF_{a,b}(\tau, \nu) = \sum_{f=0}^{N-1} A(f - \nu) \overline{B(f)} e^{-j 2\pi f \tau / N}$. -/
theorem periodicCrossAmbiguity_unitaryIdft {N : ℕ} [NeZero N]
    (A B : ZMod N → ℂ) (τ ν : ZMod N) :
    periodicCrossAmbiguity (unitaryIdft A) (unitaryIdft B) τ ν =
      ∑ f : ZMod N, A (f - ν) * star (B f) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) := by
  rw [periodicCrossAmbiguity_def]
  have hstar_sqrt : star (1 / (Real.sqrt N : ℂ)) = 1 / (Real.sqrt N : ℂ) := by simp
  calc
    ∑ t : ZMod N, unitaryIdft A t * star (unitaryIdft B (t + τ)) *
          (ZMod.stdAddChar (N := N) (ν * t) : ℂ)
      = ∑ t : ZMod N, ∑ g : ZMod N, ∑ f : ZMod N,
          (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) *
            (A g * star (B f) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)) *
            (ZMod.stdAddChar (N := N) (t * (g - (f - ν))) : ℂ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [unitaryIdft_eq_sum A t, unitaryIdft_eq_sum B (t + τ), star_sum,
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        simp only [star_mul', hstar_sqrt, star_stdAddChar]
        have hchar :
            (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) *
              (ZMod.stdAddChar (N := N) (t * (g - (f - ν))) : ℂ) =
              (ZMod.stdAddChar (N := N) (g * t) : ℂ) *
                (ZMod.stdAddChar (N := N) (-(f * (t + τ))) : ℂ) *
                (ZMod.stdAddChar (N := N) (ν * t) : ℂ) := by
          simp_rw [← AddChar.map_add_eq_mul]; congr 1; ring
        calc
          1 / ↑(Real.sqrt ↑N) * A g * ↑((ZMod.stdAddChar (N := N)) (g * t)) *
              (1 / ↑(Real.sqrt ↑N) * star (B f) *
                ↑((ZMod.stdAddChar (N := N)) (-(f * (t + τ))))) *
              ↑((ZMod.stdAddChar (N := N)) (ν * t))
            = (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) * (A g * star (B f)) *
                ((ZMod.stdAddChar (N := N) (g * t) : ℂ) *
                  (ZMod.stdAddChar (N := N) (-(f * (t + τ))) : ℂ) *
                  (ZMod.stdAddChar (N := N) (ν * t) : ℂ)) := by ring
          _ = 1 / ↑(Real.sqrt ↑N) * (1 / ↑(Real.sqrt ↑N)) *
                (A g * star (B f) * ↑((ZMod.stdAddChar (N := N)) (-(f * τ)))) *
                ↑((ZMod.stdAddChar (N := N)) (t * (g - (f - ν)))) := by rw [← hchar]; ring
    _ = ∑ f : ZMod N, ∑ g : ZMod N,
          (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) *
            (A g * star (B f) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)) *
            ∑ t : ZMod N, (ZMod.stdAddChar (N := N) (t * (g - (f - ν))) : ℂ) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ f : ZMod N, A (f - ν) * star (B f) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        simp_rw [sum_stdAddChar_mul, sub_eq_zero]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hN := inv_sqrt_mul_inv_sqrt_mul_natCast N
        calc
          1 / ↑(Real.sqrt ↑N) * (1 / ↑(Real.sqrt ↑N)) *
              (A (f - ν) * star (B f) * ↑((ZMod.stdAddChar (N := N)) (-(f * τ)))) * ↑N
            = ((1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) * (N : ℂ)) *
                (A (f - ν) * star (B f) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)) := by ring
          _ = A (f - ν) * star (B f) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) := by
                rw [hN, one_mul]

/-- Frequency-domain representation of the periodic cross-ambiguity function in terms of the
symmetric unitary DFTs of $a$ and $b$. -/
theorem periodicCrossAmbiguity_eq_sum_unitaryDft {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) (τ ν : ZMod N) :
    periodicCrossAmbiguity a b τ ν =
      ∑ f : ZMod N, unitaryDft a (f - ν) * star (unitaryDft b f) *
        (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) := by
  rw [← periodicCrossAmbiguity_unitaryIdft]
  simp only [periodicCrossAmbiguity_def, unitaryIdft_unitaryDft]

private lemma periodicCrossAmbiguity_unitaryIdft_unitaryDft {N : ℕ} [NeZero N]
    (c₁ c₂ : ZMod N → ℂ) (τ ν : ZMod N) :
    periodicCrossAmbiguity (unitaryIdft (unitaryDft c₁)) (unitaryIdft (unitaryDft c₂)) τ ν =
      periodicCrossAmbiguity c₁ c₂ τ ν := by
  rw [periodicCrossAmbiguity_unitaryIdft, periodicCrossAmbiguity_eq_sum_unitaryDft]

/-- A frequency-domain sequence $C : \mathrm{ZMod}\, N \to \mathbb{C}$ is a spectrally-constrained
dual sequence with forbidden carrier set $\Omega \subseteq \mathrm{ZMod}\, N$ (and
$L = N - |\Omega|$ admissible carriers) if $\|C(f)\|^2 = N / (N - |\Omega|)$ for $f \notin \Omega$
and $\|C(f)\|^2 = 0$ for $f \in \Omega$. -/
def IsSpectrallyConstrainedDual {N : ℕ} (Ω : Finset (ZMod N)) (C : ZMod N → ℂ) : Prop :=
  ∀ f : ZMod N, ‖C f‖ ^ 2 = if f ∉ Ω then (N : ℝ) / ((N - Ω.card : ℕ) : ℝ) else 0

/-- Unfolding lemma for `IsSpectrallyConstrainedDual`. -/
theorem isSpectrallyConstrainedDual_def {N : ℕ} (Ω : Finset (ZMod N)) (C : ZMod N → ℂ) :
    IsSpectrallyConstrainedDual Ω C ↔
      ∀ f : ZMod N, ‖C f‖ ^ 2 = if f ∉ Ω then (N : ℝ) / ((N - Ω.card : ℕ) : ℝ) else 0 :=
  Iff.rfl

/-- A time-domain sequence $c : \mathrm{ZMod}\, N \to \mathbb{C}$ is a spectrally-constrained
sequence (SCS) with forbidden carrier set $\Omega$ if its unitary DFT satisfies
`IsSpectrallyConstrainedDual Ω (unitaryDft c)`. -/
def IsSpectrallyConstrainedSeq {N : ℕ} [NeZero N] (Ω : Finset (ZMod N))
    (c : ZMod N → ℂ) : Prop :=
  IsSpectrallyConstrainedDual Ω (unitaryDft c)

/-- Unfolding lemma for `IsSpectrallyConstrainedSeq`. -/
theorem isSpectrallyConstrainedSeq_def {N : ℕ} [NeZero N] (Ω : Finset (ZMod N))
    (c : ZMod N → ℂ) :
    IsSpectrallyConstrainedSeq Ω c ↔ IsSpectrallyConstrainedDual Ω (unitaryDft c) :=
  Iff.rfl

/-- A family of $M$ time-domain sequences $c : \mathrm{Fin}\, M \to \mathrm{ZMod}\, N \to
\mathbb{C}$ is a spectrally-constrained sequence family with common forbidden carrier set $\Omega$
if every member sequence satisfies `IsSpectrallyConstrainedSeq Ω (c j)`. -/
def IsSpectrallyConstrainedFamily {N M : ℕ} [NeZero N] (Ω : Finset (ZMod N))
    (c : Fin M → ZMod N → ℂ) : Prop :=
  ∀ j : Fin M, IsSpectrallyConstrainedSeq Ω (c j)

/-- Unfolding lemma for `IsSpectrallyConstrainedFamily`. -/
theorem isSpectrallyConstrainedFamily_def {N M : ℕ} [NeZero N] (Ω : Finset (ZMod N))
    (c : Fin M → ZMod N → ℂ) :
    IsSpectrallyConstrainedFamily Ω c ↔ ∀ j : Fin M, IsSpectrallyConstrainedSeq Ω (c j) :=
  Iff.rfl

/-- If $C$ is a spectrally-constrained frequency-domain dual sequence with $|\Omega| < N$, then
its total spectral energy $\sum_{f} \|C(f)\|^2$ equals $N$. -/
theorem IsSpectrallyConstrainedDual.sum_norm_sq {N : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {C : ZMod N → ℂ}
    (hC : IsSpectrallyConstrainedDual Ω C) (hΩ : Ω.card < N) :
    ∑ f : ZMod N, ‖C f‖ ^ 2 = (N : ℝ) := by
  have hrew : (∑ f : ZMod N, ‖C f‖ ^ 2) =
      ∑ f : ZMod N, if f ∉ Ω then (N : ℝ) / ((N - Ω.card : ℕ) : ℝ) else 0 :=
    Finset.sum_congr rfl fun f _ ↦ hC f
  have hcompl :
      (∑ f : ZMod N, if f ∉ Ω then (N : ℝ) / ((N - Ω.card : ℕ) : ℝ) else 0) =
        (Ωᶜ.card : ℝ) * ((N : ℝ) / ((N - Ω.card : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter]
    have hfilter : Finset.filter (fun f : ZMod N ↦ f ∉ Ω) Finset.univ = Ωᶜ := by ext f; simp
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  rw [hrew, hcompl, Finset.card_compl, ZMod.card]
  have hL : ((N - Ω.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt hΩ
  exact mul_div_cancel₀ (N : ℝ) hL

/-- The periodic auto-ambiguity peak at $(0, 0)$ of `unitaryIdft C` for a spectrally-constrained
dual sequence $C$ with $|\Omega| < N$ equals $N$. -/
theorem IsSpectrallyConstrainedDual.periodicAutoAmbiguity_unitaryIdft_zero_zero
    {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {C : ZMod N → ℂ}
    (hC : IsSpectrallyConstrainedDual Ω C) (hΩ : Ω.card < N) :
    periodicAutoAmbiguity (unitaryIdft C) 0 0 = (N : ℂ) := by
  rw [periodicAutoAmbiguity_def, periodicCrossAmbiguity_unitaryIdft]
  simp only [sub_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  simp_rw [mul_star_self_eq_norm_sq]
  rw [← Complex.ofReal_sum, hC.sum_norm_sq hΩ, Complex.ofReal_natCast]

/-- The periodic auto-ambiguity peak at $(0, 0)$ of a spectrally-constrained sequence $c$ with
$|\Omega| < N$ equals $N$. -/
theorem IsSpectrallyConstrainedSeq.periodicAutoAmbiguity_zero_zero
    {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {c : ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedSeq Ω c) (hΩ : Ω.card < N) :
    periodicAutoAmbiguity c 0 0 = (N : ℂ) := by
  simpa only [periodicAutoAmbiguity_def, periodicCrossAmbiguity_unitaryIdft_unitaryDft] using
    IsSpectrallyConstrainedDual.periodicAutoAmbiguity_unitaryIdft_zero_zero hc hΩ

/-- For any two spectrally-constrained dual sequences $C_1, C_2$ sharing the forbidden carrier set
$\Omega$ with $|\Omega| < N$, the sum of squared zero-Doppler periodic cross-ambiguity magnitudes
over all time shifts $\tau$ equals $N^3 / (N - |\Omega|)$. -/
theorem IsSpectrallyConstrainedDual.sum_norm_periodicCrossAmbiguity_zero_right_sq
    {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {C₁ C₂ : ZMod N → ℂ}
    (hC₁ : IsSpectrallyConstrainedDual Ω C₁)
    (hC₂ : IsSpectrallyConstrainedDual Ω C₂) (hΩ : Ω.card < N) :
    ∑ τ : ZMod N, ‖periodicCrossAmbiguity (unitaryIdft C₁) (unitaryIdft C₂) τ 0‖ ^ 2 =
      (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) := by
  have hrew :
      (∑ τ : ZMod N, ‖periodicCrossAmbiguity (unitaryIdft C₁) (unitaryIdft C₂) τ 0‖ ^ 2) =
        ∑ τ : ZMod N,
          ‖∑ f : ZMod N, (C₁ f * star (C₂ f)) * (ZMod.stdAddChar (N := N) (τ * f) : ℂ)‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun τ ↦ ?_
    rw [periodicCrossAmbiguity_unitaryIdft]
    congr 2
    refine Finset.sum_congr rfl fun f _ ↦ by simp [Equiv.neg_apply, mul_comm]
  rw [hrew, sum_norm_sum_stdAddChar_sq]
  have hprod : ∀ f : ZMod N, ‖C₁ f * star (C₂ f)‖ ^ 2 =
      if f ∉ Ω then ((N : ℝ) / ((N - Ω.card : ℕ) : ℝ)) ^ 2 else 0 := fun f ↦ by
    rw [norm_mul, norm_star, mul_pow, hC₁ f, hC₂ f]; split_ifs <;> ring
  simp_rw [hprod]
  have hcompl :
      (∑ f : ZMod N, if f ∉ Ω then ((N : ℝ) / ((N - Ω.card : ℕ) : ℝ)) ^ 2 else 0) =
        ((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) / ((N - Ω.card : ℕ) : ℝ)) ^ 2 := by
    rw [← Finset.sum_filter]
    have hfilter : Finset.filter (fun f : ZMod N ↦ f ∉ Ω) Finset.univ = Ωᶜ := by ext f; simp
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, ZMod.card]
  rw [hcompl]
  have hL : ((N - Ω.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt hΩ
  field_simp [hL]

/-- For any two spectrally-constrained sequences $c_1, c_2$ sharing the forbidden carrier set
$\Omega$ with $|\Omega| < N$, the sum of squared zero-Doppler periodic cross-ambiguity magnitudes
over all time shifts $\tau$ equals $N^3 / (N - |\Omega|)$. -/
theorem IsSpectrallyConstrainedSeq.sum_norm_periodicCrossAmbiguity_zero_right_sq
    {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {c₁ c₂ : ZMod N → ℂ}
    (hc₁ : IsSpectrallyConstrainedSeq Ω c₁)
    (hc₂ : IsSpectrallyConstrainedSeq Ω c₂) (hΩ : Ω.card < N) :
    ∑ τ : ZMod N, ‖periodicCrossAmbiguity c₁ c₂ τ 0‖ ^ 2 =
      (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) := by
  simpa only [periodicCrossAmbiguity_unitaryIdft_unitaryDft] using
    IsSpectrallyConstrainedDual.sum_norm_periodicCrossAmbiguity_zero_right_sq hc₁ hc₂ hΩ

/-- Two-dimensional Parseval identity for spectrally-constrained dual sequences: for
$C_1, C_2$ satisfying `IsSpectrallyConstrainedDual Ω` with $|\Omega| < N$, the sum of
$\|AF(\tau, \nu)\|^2$ over all $(\tau, \nu) \in \mathrm{ZMod}\, N \times \mathrm{ZMod}\, N$
equals $N^3$. -/
theorem IsSpectrallyConstrainedDual.sum_norm_periodicCrossAmbiguity_sq
    {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {C₁ C₂ : ZMod N → ℂ}
    (hC₁ : IsSpectrallyConstrainedDual Ω C₁)
    (hC₂ : IsSpectrallyConstrainedDual Ω C₂) (hΩ : Ω.card < N) :
    ∑ τ : ZMod N, ∑ ν : ZMod N,
      ‖periodicCrossAmbiguity (unitaryIdft C₁) (unitaryIdft C₂) τ ν‖ ^ 2 = (N : ℝ) ^ 3 := by
  rw [Finset.sum_comm]
  have hslice : ∀ ν : ZMod N,
      (∑ τ : ZMod N, ‖periodicCrossAmbiguity (unitaryIdft C₁) (unitaryIdft C₂) τ ν‖ ^ 2) =
        (N : ℝ) * ∑ f : ZMod N, ‖C₁ (f - ν)‖ ^ 2 * ‖C₂ f‖ ^ 2 := fun ν ↦ by
    have hrew :
        (∑ τ : ZMod N, ‖periodicCrossAmbiguity (unitaryIdft C₁) (unitaryIdft C₂) τ ν‖ ^ 2) =
          ∑ τ : ZMod N,
            ‖∑ f : ZMod N,
              (C₁ (f - ν) * star (C₂ f)) * (ZMod.stdAddChar (N := N) (τ * f) : ℂ)‖ ^ 2 := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun τ ↦ ?_
      rw [periodicCrossAmbiguity_unitaryIdft]
      congr 2
      exact Finset.sum_congr rfl fun f _ ↦ by simp [Equiv.neg_apply, mul_comm]
    rw [hrew, sum_norm_sum_stdAddChar_sq]
    congr 1
    exact Finset.sum_congr rfl fun f _ ↦ by rw [norm_mul, norm_star, mul_pow]
  simp_rw [hslice, ← Finset.mul_sum]
  have hsum2 : (∑ ν : ZMod N, ∑ f : ZMod N, ‖C₁ (f - ν)‖ ^ 2 * ‖C₂ f‖ ^ 2) = (N : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    have hshift : ∀ f : ZMod N,
        (∑ ν : ZMod N, ‖C₁ (f - ν)‖ ^ 2 * ‖C₂ f‖ ^ 2) = (N : ℝ) * ‖C₂ f‖ ^ 2 := fun f ↦ by
      rw [← Finset.sum_mul]
      have hbij : (∑ ν : ZMod N, ‖C₁ (f - ν)‖ ^ 2) = ∑ g : ZMod N, ‖C₁ g‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.subLeft f) _ _ fun _ ↦ rfl
      rw [hbij, hC₁.sum_norm_sq hΩ]
    simp_rw [hshift]
    rw [← Finset.mul_sum, hC₂.sum_norm_sq hΩ, sq]
  rw [hsum2]
  ring

/-- Two-dimensional Parseval identity for spectrally-constrained sequences: for $c_1, c_2$
satisfying `IsSpectrallyConstrainedSeq Ω` with $|\Omega| < N$, the sum of
$\|AF_{c_1, c_2}(\tau, \nu)\|^2$ over all $(\tau, \nu) \in \mathrm{ZMod}\, N \times
\mathrm{ZMod}\, N$ equals $N^3$. -/
theorem IsSpectrallyConstrainedSeq.sum_norm_periodicCrossAmbiguity_sq
    {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {c₁ c₂ : ZMod N → ℂ}
    (hc₁ : IsSpectrallyConstrainedSeq Ω c₁)
    (hc₂ : IsSpectrallyConstrainedSeq Ω c₂) (hΩ : Ω.card < N) :
    ∑ τ : ZMod N, ∑ ν : ZMod N,
      ‖periodicCrossAmbiguity c₁ c₂ τ ν‖ ^ 2 = (N : ℝ) ^ 3 := by
  simpa only [periodicCrossAmbiguity_unitaryIdft_unitaryDft] using
    IsSpectrallyConstrainedDual.sum_norm_periodicCrossAmbiguity_sq hc₁ hc₂ hΩ

/-! ### 7. Distinctness of Sequences in Low and Zero Ambiguity Zones -/

/-- If a unimodular sequence family $u$ has a periodic low ambiguity zone $S$ containing $(0, 0)$
with threshold $\theta < N$, then its member sequences are pairwise distinct
(`Function.Injective u`). -/
theorem IsLowAmbiguityZone.injective_of_isUnimodularFamily {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} {S : Finset (ℤ × ℤ)} {θ : ℝ}
    (hLAZ : IsLowAmbiguityZone u S θ) (hu : IsUnimodularFamily u)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S) (hθ : θ < (N : ℝ)) :
    Function.Injective u := by
  intro j k hjk
  by_contra hne
  have hle := hLAZ.2.2 j k hne (0, 0) h0
  rw [Int.cast_zero, hjk, ← periodicAutoAmbiguity_def,
    (hu k).norm_periodicAutoAmbiguity_zero_zero] at hle
  linarith

/-- If a unimodular sequence family $u$ has a periodic zero ambiguity zone $S$ containing
$(0, 0)$, then its member sequences are pairwise distinct (`Function.Injective u`). -/
theorem IsZeroAmbiguityZone.injective_of_isUnimodularFamily {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} {S : Finset (ℤ × ℤ)}
    (hZAZ : IsZeroAmbiguityZone u S) (hu : IsUnimodularFamily u)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S) :
    Function.Injective u :=
  IsLowAmbiguityZone.injective_of_isUnimodularFamily hZAZ hu h0
    (Nat.cast_pos.mpr (NeZero.pos N))

/-- If a spectrally-constrained sequence family $c$ with $|\Omega| < N$ has a periodic low
ambiguity zone $S$ containing $(0, 0)$ with threshold $\theta < N$, then its member sequences are
pairwise distinct (`Function.Injective c`). -/
theorem IsLowAmbiguityZone.injective_of_isSpectrallyConstrainedFamily {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ} {S : Finset (ℤ × ℤ)} {θ : ℝ}
    (hLAZ : IsLowAmbiguityZone c S θ) (hc : IsSpectrallyConstrainedFamily Ω c)
    (hΩ : Ω.card < N) (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S) (hθ : θ < (N : ℝ)) :
    Function.Injective c := by
  intro j k hjk
  by_contra hne
  have hle := hLAZ.2.2 j k hne (0, 0) h0
  rw [Int.cast_zero, hjk, ← periodicAutoAmbiguity_def,
    (hc k).periodicAutoAmbiguity_zero_zero hΩ, Complex.norm_natCast] at hle
  linarith

/-- If a spectrally-constrained sequence family $c$ with $|\Omega| < N$ has a periodic zero
ambiguity zone $S$ containing $(0, 0)$, then its member sequences are pairwise distinct
(`Function.Injective c`). -/
theorem IsZeroAmbiguityZone.injective_of_isSpectrallyConstrainedFamily {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ} {S : Finset (ℤ × ℤ)}
    (hZAZ : IsZeroAmbiguityZone c S) (hc : IsSpectrallyConstrainedFamily Ω c)
    (hΩ : Ω.card < N) (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S) :
    Function.Injective c :=
  IsLowAmbiguityZone.injective_of_isSpectrallyConstrainedFamily hZAZ hc hΩ h0
    (Nat.cast_pos.mpr (NeZero.pos N))

end Papers.arxiv_2202_04793
