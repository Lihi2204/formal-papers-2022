module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdeněk Průša, Nicki Holighaus, Peter
   Balazs, "Fast Matching Pursuit with Multi-Gabor Dictionaries", arXiv:2202.12380 (v1),
   https://arxiv.org/abs/2202.12380, DOI: https://doi.org/10.1145/3447958. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12380.Defs
public import Papers.arxiv_2202_12380.GaborDictionary

/-!
# Real-Signal Gabor Synthesis, Conjugate-Pair Projection, and Tournament Trees

Formalizes Section 5 of `arXiv:2202.12380v1`: conjugate-symmetric reduced real-signal Gabor
synthesis (`eq:idgtreal`), orthogonal projection onto conjugate atom pairs (repaired
`eq:dualatprod` and exact `eq:projenfaster`), kernel extraction of conjugate-pair inner products,
split coefficient-domain residual updates, and partial tournament-tree maximum tracking
(Section 5.1, `fig:ttree`).

## Main declarations

- `conjVec`, `IsRealVec`: coordinatewise conjugation on `EuclideanSpace ℂ (Fin L)` and reality.
- `gaborAtom_conj`, `gaborAtom_isReal_zero`, `gaborAtom_isReal_half`,
  `inner_gaborAtom_neg_freq_of_isReal`: conjugate frequency symmetry of discrete Gabor atoms.
- `reducedFreqBins`, `isSelfConjFreq`, `fullConjSymmCoeffs`, `reducedGaborSynthesis`,
  `reducedGaborSynthesis_isReal`, `reducedGaborSynthesis_eq_full_synthesis`: reduced synthesis
  over `⌊M / 2⌋ + 1` frequency bins (`eq:idgtreal`).
- `conjPairCoeff`, `conjPairCoeffPrinted`, `conjPairEnergyDecrease`: repaired and as-printed
  projection coefficients (`eq:dualatprod`) and exact energy decrease (`eq:projenfaster`), with
  orthogonality, energy-reduction, optimality, kernel extraction, and split residual updates.
- `tournamentTopLen`, `tournamentBlock`, `tournamentBlockMax`, `tournament_top_max_eq`,
  `seqMaxWithCount`, `tournament_top_search_correct_and_cost`, `tournamentUpdateCost`,
  `tournamentUpdateCost_eq_depth_of_one`, `tournamentUpdateCost_fig_example`,
  `tournamentUpdateCost_le`, `tournamentUpdateCost_two_tight`: partial tournament tree tracking.

## Source notes

In `arXiv:2202.12380v1`, `eq:dualatprod` prints `⟨d, d̄⟩` where `⟨d̄, d⟩` is needed for
orthogonality when `Im ⟨d, d̄⟩ ≠ 0`; `conjPairCoeff` implements the repaired formula and
`conjPairCoeffPrinted` records the printed formula. In Section 5.1, the worst-case bottom-up
update count for `Q ≥ 2` consecutive leaves in a depth-`d` tree satisfies the sharp bound
`Q - 2 + 2 * d` (tight at `Q = 2`, exceeding `Q + d` for `d ≥ 3`).
-/

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_12380

public section

section ConjugationAndRealSignals

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin L)`. -/
def conjVec {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun l ↦ star (v l)

theorem conjVec_def {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    conjVec v = WithLp.toLp 2 (fun l ↦ star (v l)) := by rfl

@[simp]
theorem conjVec_apply {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) (l : Fin L) :
    conjVec v l = star (v l) := by rfl

@[simp]
theorem conjVec_conjVec {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    conjVec (conjVec v) = v := by ext l; simp

@[simp]
theorem conjVec_zero {L : ℕ} : conjVec (0 : EuclideanSpace ℂ (Fin L)) = 0 := by ext l; simp

theorem conjVec_add {L : ℕ} (u v : EuclideanSpace ℂ (Fin L)) :
    conjVec (u + v) = conjVec u + conjVec v := by ext l; simp

theorem conjVec_sub {L : ℕ} (u v : EuclideanSpace ℂ (Fin L)) :
    conjVec (u - v) = conjVec u - conjVec v := by ext l; simp

theorem conjVec_smul {L : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin L)) :
    conjVec (c • v) = star c • conjVec v := by ext l; simp

theorem conjVec_sum {L : ℕ} {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ (Fin L)) :
    conjVec (∑ x ∈ s, f x) = ∑ x ∈ s, conjVec (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [conjVec_add, ih]

@[simp]
theorem conjVec_norm {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) : ‖conjVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp

theorem inner_conjVec_conjVec {L : ℕ} (u v : EuclideanSpace ℂ (Fin L)) :
    ⟪conjVec u, conjVec v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, star_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [RCLike.inner_apply, mul_comm]

@[simp]
theorem conjVec_ofRealVec {L : ℕ} (g : EuclideanSpace ℝ (Fin L)) :
    conjVec (ofRealVec g) = ofRealVec g := by ext l; simp [ofRealVec_apply]

/-- Predicate asserting that `v ∈ ℂ^L` is a real signal (`conjVec v = v`). -/
def IsRealVec {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) : Prop :=
  conjVec v = v

theorem isRealVec_def {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    IsRealVec v = (conjVec v = v) := by rfl

@[simp]
theorem isRealVec_iff {L : ℕ} {v : EuclideanSpace ℂ (Fin L)} :
    IsRealVec v ↔ conjVec v = v := by exact Iff.rfl

theorem isRealVec_ofRealVec {L : ℕ} (g : EuclideanSpace ℝ (Fin L)) :
    IsRealVec (ofRealVec g) := conjVec_ofRealVec g

theorem IsRealVec.sub {L : ℕ} {u v : EuclideanSpace ℂ (Fin L)}
    (hu : IsRealVec u) (hv : IsRealVec v) : IsRealVec (u - v) := by
  rw [isRealVec_iff, conjVec_sub, hu, hv]

theorem isRealVec_sum {L : ℕ} {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ (Fin L))
    (hf : ∀ x ∈ s, IsRealVec (f x)) : IsRealVec (∑ x ∈ s, f x) := by
  rw [isRealVec_iff, conjVec_sum]; exact Finset.sum_congr rfl fun x hx ↦ hf x hx

theorem IsRealVec.smul_of_im_eq_zero {L : ℕ} {c : ℂ} {v : EuclideanSpace ℂ (Fin L)}
    (hc : c.im = 0) (hv : IsRealVec v) : IsRealVec (c • v) := by
  rw [isRealVec_iff, conjVec_smul, hv, Complex.star_def, Complex.conj_eq_iff_im.mpr hc]

theorem isRealVec_add_conj_smul {L : ℕ} (c : ℂ) (d : EuclideanSpace ℂ (Fin L)) :
    IsRealVec (c • d + star c • conjVec d) := by
  rw [isRealVec_iff, conjVec_add, conjVec_smul, conjVec_smul, star_star, conjVec_conjVec,
    add_comm]

theorem IsRealVec.inner_conjVec_left {L : ℕ} {r : EuclideanSpace ℂ (Fin L)}
    (hr : IsRealVec r) (d : EuclideanSpace ℂ (Fin L)) :
    ⟪conjVec d, r⟫_ℂ = star ⟪d, r⟫_ℂ := by
  calc ⟪conjVec d, r⟫_ℂ = ⟪conjVec d, conjVec r⟫_ℂ := by rw [hr]
    _ = star ⟪d, r⟫_ℂ := inner_conjVec_conjVec d r

end ConjugationAndRealSignals

section ReducedRealSynthesis

/-- Conjugate frequency symmetry of discrete Gabor atoms for any real window `g`:
`conj(d_{m, n}) = d_{-m mod M, n}` (`main.tex`, Section 5). -/
theorem gaborAtom_conj {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (m : Fin M) (n : Fin (L / a)) :
    conjVec (gaborAtom hL a M g m n) =
      gaborAtom hL a M g (circIdx hM (-(m.val : ℤ))) n := by
  obtain ⟨q, hq⟩ := exists_circIdx_val_eq_add_mul hM (-(m.val : ℤ))
  ext l
  rw [conjVec_apply, gaborAtom_apply, gaborAtom_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, ← gaborPhase_neg]
  congr 1
  rw [show ((circIdx hM (-(m.val : ℤ))).val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)) =
        -((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) +
          (q * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) * (M : ℤ) by rw [hq]; ring,
    gaborPhase_add_mul (Nat.ne_of_gt hM)]

/-- The DC frequency bin `m = 0` yields a real Gabor atom (`main.tex`, Section 5). -/
theorem gaborAtom_isReal_zero {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (n : Fin (L / a)) :
    IsRealVec (gaborAtom hL a M g ⟨0, hM⟩ n) := by
  rw [isRealVec_iff, gaborAtom_conj hL hM]; simp [circIdx_zero]

/-- For even `M`, the Nyquist frequency bin `m = M / 2` yields a real Gabor atom. -/
theorem gaborAtom_isReal_half {L a M : ℕ} (hL : 0 < L) (hM : 0 < M) (hEven : 2 ∣ M)
    (g : EuclideanSpace ℝ (Fin L)) (m : Fin M) (hm : m.val = M / 2) (n : Fin (L / a)) :
    IsRealVec (gaborAtom hL a M g m n) := by
  rw [isRealVec_iff, gaborAtom_conj hL hM]
  have hneg : circIdx hM (-(m.val : ℤ)) = m := by
    rw [← circIdx_add_mul hM (-(m.val : ℤ)) 1,
      show -(m.val : ℤ) + 1 * (M : ℤ) = (m.val : ℤ) by omega, circIdx_of_fin]
  rw [hneg]

/-- For any real signal `x`, negative-frequency Gabor coefficients conjugate positive ones. -/
theorem inner_gaborAtom_neg_freq_of_isReal {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) {x : EuclideanSpace ℂ (Fin L)} (hx : IsRealVec x)
    (m : Fin M) (n : Fin (L / a)) :
    ⟪gaborAtom hL a M g (circIdx hM (-(m.val : ℤ))) n, x⟫_ℂ =
      star ⟪gaborAtom hL a M g m n, x⟫_ℂ := by
  rw [← gaborAtom_conj hL hM, hx.inner_conjVec_left]

/-- Number of reduced frequency bins `M_{w, R} = ⌊M / 2⌋ + 1` (`main.tex`, Section 5). -/
def reducedFreqBins (M : ℕ) : ℕ :=
  M / 2 + 1

theorem reducedFreqBins_def (M : ℕ) : reducedFreqBins M = M / 2 + 1 := by rfl

theorem reducedFreqBins_pos (M : ℕ) : 0 < reducedFreqBins M := by
  rw [reducedFreqBins_def]; omega

theorem half_lt_reducedFreqBins (M : ℕ) : M / 2 < reducedFreqBins M := by
  rw [reducedFreqBins_def]; omega

theorem lt_of_lt_reducedFreqBins {M m : ℕ} (hM : 0 < M) (hm : m < reducedFreqBins M) :
    m < M := by rw [reducedFreqBins_def] at hm; omega

/-- Indicator for self-conjugate bins (`m = 0`, or `m = M / 2` for even `M`). -/
def isSelfConjFreq (M m : ℕ) : Bool :=
  m == 0 || 2 * m == M

theorem isSelfConjFreq_def (M m : ℕ) :
    isSelfConjFreq M m = (m == 0 || 2 * m == M) := by rfl

theorem isSelfConjFreq_eq_true_iff (M m : ℕ) :
    isSelfConjFreq M m = true ↔ m = 0 ∨ 2 * m = M := by simp [isSelfConjFreq]

private theorem isSelfConjFreq_eq_false_iff (M m : ℕ) :
    isSelfConjFreq M m = false ↔ m ≠ 0 ∧ 2 * m ≠ M := by
  rw [Bool.eq_false_iff, ne_eq, isSelfConjFreq_eq_true_iff, not_or]

private theorem circIdx_neg_val {M : ℕ} (hM : 0 < M) {m : ℕ} (hm0 : 0 < m) (hmM : m < M) :
    (circIdx hM (-(m : ℤ))).val = M - m := by
  have h1 : (-(m : ℤ)) % (M : ℤ) = ((M - m : ℕ) : ℤ) := by
    rw [show -(m : ℤ) = ((M - m : ℕ) : ℤ) + (-1) * (M : ℤ) by omega,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [circIdx_val, h1, Int.toNat_natCast]

/-- Expand reduced frequency-bin coefficients into a conjugate-symmetric full coefficient vector
in `EuclideanSpace ℂ (Fin M × Fin N)`. -/
def fullConjSymmCoeffs {M N : ℕ} (c : Fin (reducedFreqBins M) → Fin N → ℂ) :
    EuclideanSpace ℂ (Fin M × Fin N) :=
  WithLp.toLp 2 fun mn ↦
    if h : mn.1.val < reducedFreqBins M then c ⟨mn.1.val, h⟩ mn.2
    else star (c ⟨M - mn.1.val, by rw [reducedFreqBins_def] at h ⊢; omega⟩ mn.2)

theorem fullConjSymmCoeffs_apply_lt {M N : ℕ} (c : Fin (reducedFreqBins M) → Fin N → ℂ)
    (m : Fin M) (n : Fin N) (hm : m.val < reducedFreqBins M) :
    fullConjSymmCoeffs c (m, n) = c ⟨m.val, hm⟩ n := by simp [fullConjSymmCoeffs, hm]

theorem fullConjSymmCoeffs_apply_ge {M N : ℕ} (c : Fin (reducedFreqBins M) → Fin N → ℂ)
    (m : Fin M) (n : Fin N) (hm : ¬ m.val < reducedFreqBins M) :
    fullConjSymmCoeffs c (m, n) =
      star (c ⟨M - m.val, by rw [reducedFreqBins_def] at hm ⊢; omega⟩ n) := by
  simp [fullConjSymmCoeffs, hm]

/-- Reduced real-signal Gabor synthesis (`eq:idgtreal`, Section 5): sums over the first
`⌊M / 2⌋ + 1` frequency bins, pairing each non-self-conjugate atom with its conjugate. -/
noncomputable def reducedGaborSynthesis {L : ℕ} (hL : 0 < L) (a : ℕ) {M : ℕ} (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (c : Fin (reducedFreqBins M) → Fin (L / a) → ℂ) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ m : Fin (reducedFreqBins M), ∑ n : Fin (L / a),
    (c m n • gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n +
      if isSelfConjFreq M m.val then 0
      else star (c m n) • conjVec
        (gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n))

theorem reducedGaborSynthesis_def {L : ℕ} (hL : 0 < L) (a : ℕ) {M : ℕ} (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (c : Fin (reducedFreqBins M) → Fin (L / a) → ℂ) :
    reducedGaborSynthesis hL a hM g c =
      ∑ m : Fin (reducedFreqBins M), ∑ n : Fin (L / a),
        (c m n • gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n +
          if isSelfConjFreq M m.val then 0
          else star (c m n) • conjVec
            (gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n)) := by rfl

/-- Reduced real-signal Gabor synthesis produces a real signal whenever the self-conjugate bins
(`m = 0`, and `m = M / 2` for even `M`) have real coefficients (`eq:idgtreal`). -/
theorem reducedGaborSynthesis_isReal {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (c : Fin (reducedFreqBins M) → Fin (L / a) → ℂ)
    (h0 : ∀ n, (c ⟨0, reducedFreqBins_pos M⟩ n).im = 0)
    (hHalf : 2 ∣ M → ∀ n, (c ⟨M / 2, half_lt_reducedFreqBins M⟩ n).im = 0) :
    IsRealVec (reducedGaborSynthesis hL a hM g c) := by
  rw [reducedGaborSynthesis_def]
  refine isRealVec_sum Finset.univ _ fun m _ ↦ isRealVec_sum Finset.univ _ fun n _ ↦ ?_
  cases hsc : isSelfConjFreq M m.val
  · simpa using isRealVec_add_conj_smul (c m n)
      (gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n)
  · simp only [↓reduceIte, add_zero]
    rcases (isSelfConjFreq_eq_true_iff M m.val).mp hsc with hm0 | hmhalf
    · have hm : m = ⟨0, reducedFreqBins_pos M⟩ := Fin.ext hm0
      have hatom : IsRealVec (gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n) :=
        by convert gaborAtom_isReal_zero hL hM g n using 2; exact Fin.ext hm0
      exact hatom.smul_of_im_eq_zero (hm ▸ h0 n)
    · have hEven : 2 ∣ M := ⟨m.val, by omega⟩
      have hmval : m.val = M / 2 := by omega
      have hm : m = ⟨M / 2, half_lt_reducedFreqBins M⟩ := Fin.ext hmval
      exact (gaborAtom_isReal_half hL hM hEven g _ hmval n).smul_of_im_eq_zero (hm ▸ hHalf hEven n)

/-- Reduced real-signal Gabor synthesis (`eq:idgtreal`) equals full complex Gabor synthesis on
the conjugate-symmetric coefficient expansion `fullConjSymmCoeffs c`. -/
theorem reducedGaborSynthesis_eq_full_synthesis {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (c : Fin (reducedFreqBins M) → Fin (L / a) → ℂ) :
    reducedGaborSynthesis hL a hM g c =
      TauCeti.synthesisMap ℂ (gaborDict hL a M g) (fullConjSymmCoeffs c) := by
  rw [reducedGaborSynthesis_def, TauCeti.synthesisMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin M))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin M ↦ k.val < reducedFreqBins M)]
  congr 1
  · refine Finset.sum_nbij (fun m : Fin (reducedFreqBins M) ↦
        (⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ : Fin M))
      (fun m _ ↦ by simp [m.isLt])
      (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun m _ ↦ by
        rw [gaborDict_apply,
          fullConjSymmCoeffs_apply_lt c ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n m.isLt])
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (reducedFreqBins M) ↦ !isSelfConjFreq M m.val)]
    have hvan : ∑ m ∈ Finset.univ.filter (fun m : Fin (reducedFreqBins M) ↦
        ¬ !isSelfConjFreq M m.val),
        (if isSelfConjFreq M m.val then (0 : EuclideanSpace ℂ (Fin L))
        else star (c m n) • conjVec
          (gaborAtom hL a M g ⟨m.val, lt_of_lt_reducedFreqBins hM m.isLt⟩ n)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
          Bool.not_eq_false] at hm; simp [hm]
    rw [hvan, add_zero]
    refine Finset.sum_nbij (fun m : Fin (reducedFreqBins M) ↦ circIdx hM (-(m.val : ℤ)))
      ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hm ⊢
      have ⟨h0, h2⟩ := (isSelfConjFreq_eq_false_iff M m.val).mp hm
      have hmLt : m.val < M / 2 + 1 := by simpa [reducedFreqBins_def] using m.isLt
      have hrb := reducedFreqBins_def M
      rw [circIdx_neg_val hM (Nat.pos_of_ne_zero h0) (lt_of_lt_reducedFreqBins hM m.isLt)]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true'] at hm₁ hm₂
      have ⟨h1, _⟩ := (isSelfConjFreq_eq_false_iff M m₁.val).mp hm₁
      have ⟨h2, _⟩ := (isSelfConjFreq_eq_false_iff M m₂.val).mp hm₂
      have hval := congrArg Fin.val heq
      rw [circIdx_neg_val hM (Nat.pos_of_ne_zero h1) (lt_of_lt_reducedFreqBins hM m₁.isLt),
        circIdx_neg_val hM (Nat.pos_of_ne_zero h2) (lt_of_lt_reducedFreqBins hM m₂.isLt)] at hval
      exact Fin.ext (by
        have := lt_of_lt_reducedFreqBins hM m₁.isLt
        have := lt_of_lt_reducedFreqBins hM m₂.isLt; omega)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hkGe : ¬ k.val < M / 2 + 1 := by simpa [reducedFreqBins_def] using hk
      have hklt : M - k.val < reducedFreqBins M := by
        have := k.isLt; rw [reducedFreqBins_def]; omega
      refine ⟨⟨M - k.val, hklt⟩, ?_, Fin.ext ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_true', isSelfConjFreq_eq_false_iff]
        have := k.isLt; omega
      · dsimp only
        have := k.isLt
        rw [circIdx_neg_val hM (by omega) (by omega)]
        omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hm
      have ⟨h0, h2⟩ := (isSelfConjFreq_eq_false_iff M m.val).mp hm
      have hmLt : m.val < M / 2 + 1 := by simpa [reducedFreqBins_def] using m.isLt
      have hval := circIdx_neg_val hM (Nat.pos_of_ne_zero h0) (lt_of_lt_reducedFreqBins hM m.isLt)
      have hge : ¬ (circIdx hM (-(m.val : ℤ))).val < reducedFreqBins M := by
        have hrb := reducedFreqBins_def M; rw [hval]; omega
      simp only [hm, Bool.false_eq_true, ↓reduceIte, gaborDict_apply]
      rw [gaborAtom_conj hL hM, fullConjSymmCoeffs_apply_ge c _ n hge]
      congr 1
      exact congrArg (fun x ↦ star (c x n)) (Fin.ext (by dsimp only; rw [hval]; omega))

end ReducedRealSynthesis

section ConjugatePairProjection

/-- Repaired conjugate-pair orthogonal projection coefficient (`eq:dualatprod`, Section 5):
`c = (⟪d, r⟫_ℂ - ⟪d, d̄⟫_ℂ * conj(⟪d, r⟫_ℂ)) / (1 - ‖⟪d, d̄⟫_ℂ‖ ^ 2)`. -/
noncomputable def conjPairCoeff {L : ℕ} (r d : EuclideanSpace ℂ (Fin L)) : ℂ :=
  (⟪d, r⟫_ℂ - ⟪d, conjVec d⟫_ℂ * star ⟪d, r⟫_ℂ) /
    ((1 - ‖⟪d, conjVec d⟫_ℂ‖ ^ 2 : ℝ) : ℂ)

theorem conjPairCoeff_def {L : ℕ} (r d : EuclideanSpace ℂ (Fin L)) :
    conjPairCoeff r d =
      (⟪d, r⟫_ℂ - ⟪d, conjVec d⟫_ℂ * star ⟪d, r⟫_ℂ) /
        ((1 - ‖⟪d, conjVec d⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- As-printed conjugate-pair coefficient from `eq:dualatprod` in `arXiv:2202.12380v1`, using
`⟨d, d̄⟩_paper = ⟪conjVec d, d⟫_ℂ` instead of `⟨d̄, d⟩_paper = ⟪d, conjVec d⟫_ℂ`. -/
noncomputable def conjPairCoeffPrinted {L : ℕ} (r d : EuclideanSpace ℂ (Fin L)) : ℂ :=
  (⟪d, r⟫_ℂ - ⟪conjVec d, d⟫_ℂ * star ⟪d, r⟫_ℂ) /
    ((1 - ‖⟪conjVec d, d⟫_ℂ‖ ^ 2 : ℝ) : ℂ)

theorem conjPairCoeffPrinted_def {L : ℕ} (r d : EuclideanSpace ℂ (Fin L)) :
    conjPairCoeffPrinted r d =
      (⟪d, r⟫_ℂ - ⟪conjVec d, d⟫_ℂ * star ⟪d, r⟫_ℂ) /
        ((1 - ‖⟪conjVec d, d⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Exact energy decrease when projecting onto a unit-norm conjugate pair (`eq:projenfaster`). -/
noncomputable def conjPairEnergyDecrease {L : ℕ} (d : EuclideanSpace ℂ (Fin L)) (c : ℂ) : ℝ :=
  2 * (c.re ^ 2 + c.im ^ 2 +
    (⟪conjVec d, d⟫_ℂ).re * (c.re ^ 2 - c.im ^ 2) -
    2 * (⟪conjVec d, d⟫_ℂ).im * c.re * c.im)

theorem conjPairEnergyDecrease_def {L : ℕ} (d : EuclideanSpace ℂ (Fin L)) (c : ℂ) :
    conjPairEnergyDecrease d c =
      2 * (c.re ^ 2 + c.im ^ 2 +
        (⟪conjVec d, d⟫_ℂ).re * (c.re ^ 2 - c.im ^ 2) -
        2 * (⟪conjVec d, d⟫_ℂ).im * c.re * c.im) := by rfl

/-- Any conjugate-symmetric combination `c • d + star c • conjVec d` is a real signal. -/
theorem conjPairProj_isReal {L : ℕ} (c : ℂ) (d : EuclideanSpace ℂ (Fin L)) :
    IsRealVec (c • d + star c • conjVec d) := isRealVec_add_conj_smul c d

/-- Subtracting a conjugate-symmetric pair from a real residual preserves reality. -/
theorem conjPairResidual_isReal {L : ℕ} {r : EuclideanSpace ℂ (Fin L)} (hr : IsRealVec r)
    (c : ℂ) (d : EuclideanSpace ℂ (Fin L)) :
    IsRealVec (r - (c • d + star c • conjVec d)) := hr.sub (conjPairProj_isReal c d)

/-- Exact squared norm of a conjugate-symmetric combination of a unit-norm atom
(`eq:projenfaster`, Section 5). -/
theorem conjPairProj_norm_sq_eq {L : ℕ} {d : EuclideanSpace ℂ (Fin L)} (hd : ‖d‖ = 1) (c : ℂ) :
    ‖c • d + star c • conjVec d‖ ^ 2 = conjPairEnergyDecrease d c := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hd, conjVec_norm, hd, norm_star, mul_one,
    inner_smul_left, inner_smul_right, conjPairEnergyDecrease_def]
  have hnorm_c : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsymm : ⟪d, conjVec d⟫_ℂ = star ⟪conjVec d, d⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm]
  rw [hnorm_c, hsymm, RCLike.re_to_complex]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Orthogonality of the conjugate-pair residual against `d` using the repaired coefficient
`conjPairCoeff r d` (`eq:dualatprod`). -/
theorem conjPairProj_inner_atom_eq_zero {L : ℕ} {r d : EuclideanSpace ℂ (Fin L)}
    (hd : ‖d‖ = 1) (hnd : ‖⟪d, conjVec d⟫_ℂ‖ < 1) :
    ⟪d, r - (conjPairCoeff r d • d + star (conjPairCoeff r d) • conjVec d)⟫_ℂ = 0 := by
  set α : ℂ := ⟪d, r⟫_ℂ
  set β : ℂ := ⟪d, conjVec d⟫_ℂ
  set den : ℝ := 1 - ‖β‖ ^ 2
  have hden_pos : 0 < den := by nlinarith [norm_nonneg β]
  have hden_ne : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  have hd_self : ⟪d, d⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hd]; simp
  have hβ_mul : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hc : conjPairCoeff r d = (α - β * star α) / (den : ℂ) := rfl
  have hsc : star (conjPairCoeff r d) = (star α - star β * α) / (den : ℂ) := by
    rw [hc, star_div₀, star_sub, star_mul', star_star, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]
  rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hd_self, mul_one,
    hsc, hc]
  have hcomb :
      (α - β * star α) / (den : ℂ) + (star α - star β * α) / (den : ℂ) * β = α := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hden_ne]
    calc (α - β * star α) + (star α - star β * α) * β
        = α - (β * star β) * α := by ring
      _ = α - ((‖β‖ ^ 2 : ℝ) : ℂ) * α := by rw [hβ_mul]
      _ = α * (den : ℂ) := by simp [den]; ring
  exact sub_eq_zero.mpr hcomb.symm

/-- Orthogonality of the conjugate-pair residual against `conjVec d` for a real signal `r`. -/
theorem conjPairProj_inner_conj_eq_zero {L : ℕ} {r d : EuclideanSpace ℂ (Fin L)}
    (hr : IsRealVec r) (hd : ‖d‖ = 1) (hnd : ‖⟪d, conjVec d⟫_ℂ‖ < 1) :
    ⟪conjVec d, r - (conjPairCoeff r d • d + star (conjPairCoeff r d) • conjVec d)⟫_ℂ = 0 := by
  rw [(conjPairResidual_isReal hr _ d).inner_conjVec_left d,
    conjPairProj_inner_atom_eq_zero hd hnd, star_zero]

/-- Exact energy reduction for conjugate-pair orthogonal projection (`eq:projenfaster`). -/
theorem conjPairProj_energy_decrease {L : ℕ} {r d : EuclideanSpace ℂ (Fin L)}
    (hr : IsRealVec r) (hd : ‖d‖ = 1) (hnd : ‖⟪d, conjVec d⟫_ℂ‖ < 1) :
    ‖r‖ ^ 2 - ‖r - (conjPairCoeff r d • d + star (conjPairCoeff r d) • conjVec d)‖ ^ 2 =
      conjPairEnergyDecrease d (conjPairCoeff r d) := by
  set c := conjPairCoeff r d
  set p := c • d + star c • conjVec d
  set q := r - p
  have horth : ⟪p, q⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      conjPairProj_inner_atom_eq_zero hd hnd, conjPairProj_inner_conj_eq_zero hr hd hnd]; simp
  have hpyth : ‖r‖ ^ 2 = ‖q‖ ^ 2 + ‖p‖ ^ 2 := by
    rw [show r = p + q by simp [q], norm_add_sq (𝕜 := ℂ), horth]
    simp only [map_zero, mul_zero, add_zero]; ring
  rw [← conjPairProj_norm_sq_eq hd c]; linarith

/-- Best-approximation optimality of the conjugate-pair projection over `span_ℂ {d, conjVec d}`. -/
theorem conjPairProj_optimal {L : ℕ} {r d : EuclideanSpace ℂ (Fin L)}
    (hr : IsRealVec r) (hd : ‖d‖ = 1) (hnd : ‖⟪d, conjVec d⟫_ℂ‖ < 1) (a b : ℂ) :
    ‖r - (conjPairCoeff r d • d + star (conjPairCoeff r d) • conjVec d)‖ ^ 2 ≤
      ‖r - (a • d + b • conjVec d)‖ ^ 2 := by
  set c := conjPairCoeff r d
  set q := r - (c • d + star c • conjVec d)
  set w := (c - a) • d + (star c - b) • conjVec d
  have hdecomp : r - (a • d + b • conjVec d) = w + q := by simp only [q, w, sub_smul]; abel
  have horth : ⟪w, q⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      conjPairProj_inner_atom_eq_zero hd hnd, conjPairProj_inner_conj_eq_zero hr hd hnd]; simp
  rw [hdecomp, norm_add_sq (𝕜 := ℂ), horth]
  simp only [map_zero, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖w‖]

/-- When `d` and `conjVec d` are orthogonal, `conjPairCoeff r d = ⟪d, r⟫_ℂ` (`main.tex`, Sec. 5). -/
theorem conjPairCoeff_of_orthogonal {L : ℕ} {r d : EuclideanSpace ℂ (Fin L)}
    (h : ⟪d, conjVec d⟫_ℂ = 0) : conjPairCoeff r d = ⟪d, r⟫_ℂ := by simp [conjPairCoeff, h]

/-- When `d` and `conjVec d` are orthogonal, `conjPairEnergyDecrease d c = 2 * ‖c‖ ^ 2`. -/
theorem conjPairEnergyDecrease_of_orthogonal {L : ℕ} {d : EuclideanSpace ℂ (Fin L)}
    (h : ⟪d, conjVec d⟫_ℂ = 0) (c : ℂ) :
    conjPairEnergyDecrease d c = 2 * ‖c‖ ^ 2 := by
  have hconj : ⟪conjVec d, d⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  rw [conjPairEnergyDecrease_def, hconj, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.zero_re, Complex.zero_im, zero_mul, add_zero]; ring

/-- Extraction of `⟨d_{k,j}, d̄_{k,j}⟩_paper = ⟪conjVec d_{k,j}, d_{k,j}⟫_ℂ` from the Gabor Gram
kernel (`main.tex`, Section 5.2), independent of the time index `j`. -/
theorem gaborAtom_inner_conj_eq_kernel {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (hN : 0 < L / a) (g : EuclideanSpace ℝ (Fin L))
    (k : Fin M) (j : Fin (L / a)) :
    ⟪conjVec (gaborAtom hL a M g k j), gaborAtom hL a M g k j⟫_ℂ =
      gaborKernel hL a M g (circIdx hM (-(2 * (k.val : ℤ)))) ⟨0, hN⟩ := by
  rw [gaborAtom_conj hL hM,
    ← gaborDict_apply hL a M g (circIdx hM (-(k.val : ℤ)), j),
    ← gaborDict_apply hL a M g (k, j), ← Matrix.gram_apply,
    gabor_gram_eq_twisted_kernel hL ha hM haL hML g (circIdx hM (-(k.val : ℤ))) k j j,
    circIdx_sub_circIdx, sub_self, circIdx_zero, gaborModFactor_def, mul_zero, gaborPhase_zero,
    mul_one]
  congr 1; rw [show -(k.val : ℤ) - (k.val : ℤ) = -(2 * (k.val : ℤ)) by ring]

/-- Extraction of `⟪d_{k,j}, conjVec d_{k,j}⟫_ℂ = ⟨d̄_{k,j}, d_{k,j}⟩_paper` from the Gabor Gram
kernel (`main.tex`, Section 5.2), independent of the time index `j`. -/
theorem gaborAtom_conj_inner_eq_kernel {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (hN : 0 < L / a) (g : EuclideanSpace ℝ (Fin L))
    (k : Fin M) (j : Fin (L / a)) :
    ⟪gaborAtom hL a M g k j, conjVec (gaborAtom hL a M g k j)⟫_ℂ =
      gaborKernel hL a M g (circIdx hM (2 * (k.val : ℤ))) ⟨0, hN⟩ := by
  rw [← inner_conj_symm, ← Complex.star_def,
    gaborAtom_inner_conj_eq_kernel hL ha hM haL hML hN g k j,
    ← gaborKernel_neg_freq hL hM, circIdx_neg_circIdx, neg_neg]

/-- Coefficient-domain conjugate-pair residual update (`main.tex`, Section 5): subtracting the
conjugate pair splits into two separate single-atom kernel subtractions. -/
theorem analysisMap_conjPair_residual_update {ι : Type*} {L : ℕ}
    (dict : ι → EuclideanSpace ℂ (Fin L)) (r d : EuclideanSpace ℂ (Fin L)) (c : ℂ) (p : ι) :
    TauCeti.analysisMap ℂ dict (r - (c • d + star c • conjVec d)) p =
      TauCeti.analysisMap ℂ dict r p - c * ⟪dict p, d⟫_ℂ - star c * ⟪dict p, conjVec d⟫_ℂ := by
  simp [TauCeti.analysisMap_apply, sub_add_eq_sub_sub]

/-- Single-Gabor specialization of the conjugate-pair coefficient-domain residual update
(`alg:resupdate`, Section 5.2). -/
theorem gabor_conjPair_residual_update_apply {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (r : EuclideanSpace ℂ (Fin L)) (c : ℂ)
    (m k : Fin M) (n j : Fin (L / a)) :
    TauCeti.analysisMap ℂ (gaborDict hL a M g)
        (r - (c • gaborAtom hL a M g k j + star c • conjVec (gaborAtom hL a M g k j))) (m, n) =
      TauCeti.analysisMap ℂ (gaborDict hL a M g) r (m, n) -
        c * Matrix.gram ℂ (gaborDict hL a M g) (m, n) (k, j) -
        star c * Matrix.gram ℂ (gaborDict hL a M g) (m, n) (circIdx hM (-(k.val : ℤ)), j) := by
  rw [analysisMap_conjPair_residual_update, gaborAtom_conj hL hM, Matrix.gram_apply,
    Matrix.gram_apply, gaborDict_apply, gaborDict_apply, gaborDict_apply]

end ConjugatePairProjection

section TournamentTree

/-- Top-level entry count `⌈L / 2 ^ d⌉ = (L + 2 ^ d - 1) / 2 ^ d` of a partial binary tournament
tree of depth `d` over an array of length `L` (`main.tex`, Section 5.1). -/
def tournamentTopLen (d L : ℕ) : ℕ :=
  (L + 2 ^ d - 1) / 2 ^ d

theorem tournamentTopLen_def (d L : ℕ) :
    tournamentTopLen d L = (L + 2 ^ d - 1) / 2 ^ d := by rfl

@[simp]
theorem tournamentTopLen_zero_depth (L : ℕ) : tournamentTopLen 0 L = L := by
  simp [tournamentTopLen]

theorem lt_tournamentTopLen_iff (d L i : ℕ) :
    i < tournamentTopLen d L ↔ i * 2 ^ d < L := by
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [tournamentTopLen, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp]
  have hmul : (i + 1) * 2 ^ d = i * 2 ^ d + 2 ^ d := by ring
  omega

theorem tournamentTopLen_pos {d L : ℕ} (hL : 0 < L) : 0 < tournamentTopLen d L := by
  rw [lt_tournamentTopLen_iff]; simpa using hL

/-- Leaf indices in `Fin L` covered by the `i`-th node at depth `d`: `{ l | l / 2 ^ d = i }`. -/
def tournamentBlock (d L i : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun l : Fin L ↦ l.val / 2 ^ d = i

theorem tournamentBlock_def (d L i : ℕ) :
    tournamentBlock d L i = Finset.univ.filter (fun l : Fin L ↦ l.val / 2 ^ d = i) := by rfl

theorem mem_tournamentBlock_iff (d L i : ℕ) (l : Fin L) :
    l ∈ tournamentBlock d L i ↔ i * 2 ^ d ≤ l.val ∧ l.val < (i + 1) * 2 ^ d := by
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  simp only [tournamentBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; rw [← h, add_mul, one_mul]
    exact ⟨Nat.div_mul_le_self l.val (2 ^ d), Nat.lt_div_mul_add (a := l.val) hp⟩
  · intro ⟨hlo, hhi⟩
    have h1 := (Nat.le_div_iff_mul_le hp).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul hp).mpr hhi
    omega

theorem tournamentBlock_nonempty {d L i : ℕ} (hi : i < tournamentTopLen d L) :
    (tournamentBlock d L i).Nonempty := by
  refine ⟨⟨i * 2 ^ d, (lt_tournamentTopLen_iff d L i).mp hi⟩, ?_⟩
  simp [tournamentBlock, Nat.mul_div_cancel _ (Nat.two_pow_pos d)]

/-- Hierarchical binary decomposition of tournament-tree blocks across levels (`main.tex`,
Section 5.1). -/
theorem tournamentBlock_succ (d L i : ℕ) :
    tournamentBlock (d + 1) L i =
      tournamentBlock d L (2 * i) ∪ tournamentBlock d L (2 * i + 1) := by
  ext l
  simp only [tournamentBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

/-- Value stored at the `i`-th node at depth `d` of the partial tournament tree over
`f : Fin L → ℝ`: the maximum of `f` on `tournamentBlock d L i`, or `0` if out of range. -/
noncomputable def tournamentBlockMax (d L : ℕ) (f : Fin L → ℝ) (i : ℕ) : ℝ :=
  if h : (tournamentBlock d L i).Nonempty then (tournamentBlock d L i).sup' h f else 0

theorem tournamentBlockMax_def (d L : ℕ) (f : Fin L → ℝ) (i : ℕ) :
    tournamentBlockMax d L f i =
      if h : (tournamentBlock d L i).Nonempty then (tournamentBlock d L i).sup' h f else 0 := by
  rfl

theorem tournamentBlockMax_of_lt {d L i : ℕ} (hi : i < tournamentTopLen d L) (f : Fin L → ℝ) :
    tournamentBlockMax d L f i =
      (tournamentBlock d L i).sup' (tournamentBlock_nonempty hi) f := by
  simp [tournamentBlockMax, tournamentBlock_nonempty hi]

/-- At leaf level `d = 0`, each tournament node stores the array entry `f l`. -/
theorem tournamentBlockMax_zero {L : ℕ} (f : Fin L → ℝ) (l : Fin L) :
    tournamentBlockMax 0 L f l.val = f l := by
  have hsing : tournamentBlock 0 L l.val = {l} := by ext x; simp [tournamentBlock, Fin.ext_iff]
  rw [tournamentBlockMax_of_lt (by simp : l.val < tournamentTopLen 0 L)]; simp [hsing]

/-- Every internal node with both children in range stores the pairwise maximum of its children. -/
theorem tournamentBlockMax_succ_both {d L i : ℕ} (f : Fin L → ℝ)
    (hR : 2 * i + 1 < tournamentTopLen d L) :
    tournamentBlockMax (d + 1) L f i =
      max (tournamentBlockMax d L f (2 * i)) (tournamentBlockMax d L f (2 * i + 1)) := by
  have hL : 2 * i < tournamentTopLen d L := by omega
  have hP : i < tournamentTopLen (d + 1) L := by
    rw [lt_tournamentTopLen_iff] at hL ⊢
    rw [pow_succ', show i * (2 * 2 ^ d) = 2 * i * 2 ^ d by ring]; exact hL
  rw [tournamentBlockMax_of_lt hP, tournamentBlockMax_of_lt hL, tournamentBlockMax_of_lt hR]
  have hLne := tournamentBlock_nonempty hL
  have hRne := tournamentBlock_nonempty hR
  calc (tournamentBlock (d + 1) L i).sup' (tournamentBlock_nonempty hP) f
      = (tournamentBlock d L (2 * i) ∪ tournamentBlock d L (2 * i + 1)).sup'
          (hLne.mono Finset.subset_union_left) f := by congr 1; exact tournamentBlock_succ d L i
    _ = max ((tournamentBlock d L (2 * i)).sup' hLne f)
            ((tournamentBlock d L (2 * i + 1)).sup' hRne f) := Finset.sup'_union hLne hRne f

/-- At a partial right boundary where only the left child is in range, the parent inherits its
left child's value (`fig:ttree`, Section 5.1). -/
theorem tournamentBlockMax_succ_left {d L i : ℕ} (f : Fin L → ℝ)
    (hL : 2 * i < tournamentTopLen d L) (hR : ¬ 2 * i + 1 < tournamentTopLen d L) :
    tournamentBlockMax (d + 1) L f i = tournamentBlockMax d L f (2 * i) := by
  have hP : i < tournamentTopLen (d + 1) L := by
    rw [lt_tournamentTopLen_iff] at hL ⊢
    rw [pow_succ', show i * (2 * 2 ^ d) = 2 * i * 2 ^ d by ring]; exact hL
  have hRempty : tournamentBlock d L (2 * i + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rw [mem_tournamentBlock_iff] at hl
    have := (lt_tournamentTopLen_iff d L (2 * i + 1)).not.mp hR
    have := l.isLt
    omega
  rw [tournamentBlockMax_of_lt hP, tournamentBlockMax_of_lt hL]
  congr 1
  rw [tournamentBlock_succ, hRempty, Finset.union_empty]

/-- Top-level correctness of the partial tournament tree (`main.tex`, Section 5.1): the maximum
of the `⌈L / 2 ^ d⌉` top-level entries equals the global maximum of `f : Fin L → ℝ`. -/
theorem tournament_top_max_eq {d L : ℕ} (hL : 0 < L) (f : Fin L → ℝ) :
    Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (tournamentTopLen_pos hL)))
        (fun i : Fin (tournamentTopLen d L) ↦ tournamentBlockMax d L f i.val) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hL)) f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [tournamentBlockMax_of_lt i.isLt]
    exact Finset.sup'_le _ _ fun l _ ↦ Finset.le_sup' f (Finset.mem_univ l)
  · refine Finset.sup'_le _ _ fun l _ ↦ ?_
    have hi : l.val / 2 ^ d < tournamentTopLen d L :=
      (lt_tournamentTopLen_iff d L _).mpr (lt_of_le_of_lt (Nat.div_mul_le_self _ _) l.isLt)
    let idx : Fin (tournamentTopLen d L) := ⟨l.val / 2 ^ d, hi⟩
    calc f l ≤ (tournamentBlock d L idx.val).sup' (tournamentBlock_nonempty hi) f :=
          Finset.le_sup' f (by simp [tournamentBlock, idx])
      _ = tournamentBlockMax d L f idx.val := (tournamentBlockMax_of_lt hi f).symm
      _ ≤ _ := Finset.le_sup' (f := fun i : Fin (tournamentTopLen d L) ↦
          tournamentBlockMax d L f i.val) (Finset.mem_univ idx)

/-- Sequential maximum scan over `g 0, …, g k`, returning `(maximum, comparisonCount)`. -/
noncomputable def seqMaxWithCount (g : ℕ → ℝ) : ℕ → ℝ × ℕ
  | 0 => (g 0, 0)
  | k + 1 => let prev := seqMaxWithCount g k; (max prev.1 (g (k + 1)), prev.2 + 1)

theorem seqMaxWithCount_snd (g : ℕ → ℝ) (k : ℕ) : (seqMaxWithCount g k).2 = k := by
  induction k with | zero => rfl | succ k ih => simp [seqMaxWithCount, ih]

theorem seqMaxWithCount_fst (g : ℕ → ℝ) (k : ℕ) :
    (seqMaxWithCount g k).1 =
      (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ g := by
  induction k with
  | zero => simp [seqMaxWithCount]
  | succ k ih =>
    simp only [seqMaxWithCount, ih]
    apply le_antisymm
    · refine max_le ?_ (Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      exact Finset.sup'_le _ _ fun i hi ↦
        Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      by_cases h : i < k + 1
      · exact le_trans (Finset.le_sup' g (Finset.mem_range.mpr h)) (le_max_left _ _)
      · have heq : i = k + 1 := by omega
        subst heq; exact le_max_right _ _

/-- Top-level scan of a depth-`d` partial tournament tree finds the exact global maximum of
`f : Fin L → ℝ` in `⌈L / 2 ^ d⌉ - 1` comparisons (`main.tex`, Section 5.1). -/
theorem tournament_top_search_correct_and_cost {d L : ℕ} (hL : 0 < L) (f : Fin L → ℝ) :
    let res := seqMaxWithCount (tournamentBlockMax d L f) (tournamentTopLen d L - 1)
    res.1 = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hL)) f ∧
      res.2 = tournamentTopLen d L - 1 := by
  dsimp only
  refine ⟨?_, seqMaxWithCount_snd _ _⟩
  have hpos : 0 < tournamentTopLen d L := tournamentTopLen_pos hL
  rw [seqMaxWithCount_fst, ← tournament_top_max_eq (d := d) hL f]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact Finset.le_sup' (f := fun j : Fin (tournamentTopLen d L) ↦
      tournamentBlockMax d L f j.val) (Finset.mem_univ ⟨i, by omega⟩)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact Finset.le_sup' (f := tournamentBlockMax d L f)
      (Finset.mem_range.mpr (by have := i.isLt; omega))

/-- Bottom-up update node count when modifying `Q` consecutive leaves `[a, a + Q - 1]` in a
partial binary tournament tree of depth `d` (`main.tex`, Section 5.1, `fig:ttree`). -/
def tournamentUpdateCost (d a Q : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 d, ((a + Q - 1) / 2 ^ j - a / 2 ^ j + 1)

theorem tournamentUpdateCost_def (d a Q : ℕ) :
    tournamentUpdateCost d a Q =
      ∑ j ∈ Finset.Icc 1 d, ((a + Q - 1) / 2 ^ j - a / 2 ^ j + 1) := by rfl

/-- At each level `j`, the ancestor nodes touched by modifying `[a, a + Q - 1]` (`1 ≤ Q`) have
exact cardinality `(a + Q - 1) / 2 ^ j - a / 2 ^ j + 1`. -/
theorem card_tournament_ancestors_Icc {a Q : ℕ} (hQ : 1 ≤ Q) (j : ℕ) :
    ((Finset.Icc a (a + Q - 1)).image (· / 2 ^ j)).card =
      (a + Q - 1) / 2 ^ j - a / 2 ^ j + 1 := by
  have hk : 0 < 2 ^ j := Nat.two_pow_pos j
  have hab : a ≤ a + Q - 1 := by omega
  have himg : (Finset.Icc a (a + Q - 1)).image (· / 2 ^ j) =
      Finset.Icc (a / 2 ^ j) ((a + Q - 1) / 2 ^ j) := by
    ext q; simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨l, ⟨hal, hlb⟩, rfl⟩
      exact ⟨Nat.div_le_div_right hal, Nat.div_le_div_right hlb⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨max a (q * 2 ^ j), ⟨le_max_left _ _, max_le hab
        (le_trans (Nat.mul_le_mul_right (2 ^ j) hhi) (Nat.div_mul_le_self _ _))⟩, ?_⟩
      by_cases hcmp : a ≤ q * 2 ^ j
      · rw [max_eq_right hcmp, Nat.mul_div_cancel _ hk]
      · rw [max_eq_left (le_of_not_ge hcmp)]
        have hge : q ≤ a / 2 ^ j := (Nat.le_div_iff_mul_le hk).mpr (le_of_not_ge hcmp); omega
  rw [himg, Nat.card_Icc]
  have hle : a / 2 ^ j ≤ (a + Q - 1) / 2 ^ j := Nat.div_le_div_right hab; omega

/-- Updating a single leaf (`Q = 1`) updates exactly `d` internal nodes. -/
theorem tournamentUpdateCost_eq_depth_of_one (d a : ℕ) :
    tournamentUpdateCost d a 1 = d := by simp [tournamentUpdateCost]

/-- Exact match to the 3-level, 10-leaf worst-case update in `fig:ttree` (`6 + 4 + 3 = 13`). -/
theorem tournamentUpdateCost_fig_example : tournamentUpdateCost 3 7 10 = 13 := by decide

private theorem sum_div_two_pow_sub_le (d : ℕ) :
    ∀ a b : ℕ, a < b →
      (∑ j ∈ Finset.Icc 1 d, (b / 2 ^ j - a / 2 ^ j)) + max 1 (b / 2 ^ d - a / 2 ^ d) ≤
        (b - a) + d := by
  induction d with
  | zero =>
    intro a b hab
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, pow_zero,
      Nat.div_one, zero_add, add_zero]; omega
  | succ d ih =>
    intro a b hab
    have hset : Finset.Icc 1 (d + 1) = insert 1 ((Finset.Icc 1 d).image (· + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx; by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr ⟨x - 1, by omega, by omega⟩
      · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
    have hsplit :
        ∑ j ∈ Finset.Icc 1 (d + 1), (b / 2 ^ j - a / 2 ^ j) =
          (b / 2 - a / 2) + ∑ j ∈ Finset.Icc 1 d, ((b / 2) / 2 ^ j - (a / 2) / 2 ^ j) := by
      rw [hset, Finset.sum_insert (by simp), pow_one,
        Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega)]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
    have hlast_b : b / 2 ^ (d + 1) = (b / 2) / 2 ^ d := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hlast_a : a / 2 ^ (d + 1) = (a / 2) / 2 ^ d := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hsplit, hlast_b, hlast_a]
    by_cases hdiv : a / 2 < b / 2
    · have hrec := ih (a / 2) (b / 2) hdiv; omega
    · have heq : a / 2 = b / 2 := by omega
      rw [heq]; simp only [Nat.sub_self, Finset.sum_const_zero, add_zero]; omega

/-- Sharp worst-case upper bound on bottom-up update cost for `Q ≥ 2` consecutive leaves in a
partial binary tournament tree of depth `d`: at most `Q - 2 + 2 * d` internal nodes. -/
theorem tournamentUpdateCost_le {d a Q : ℕ} (hQ : 2 ≤ Q) :
    tournamentUpdateCost d a Q ≤ Q - 2 + 2 * d := by
  rw [tournamentUpdateCost, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    smul_eq_mul, mul_one]
  have hbound := sum_div_two_pow_sub_le d a (a + Q - 1) (by omega)
  have hmax : 1 ≤ max 1 ((a + Q - 1) / 2 ^ d - a / 2 ^ d) := le_max_left 1 _
  omega

/-- Sharpness of `tournamentUpdateCost_le` at `Q = 2`: modifying `[2 ^ d - 1, 2 ^ d]` updates
`2` nodes at every level `1, …, d`, achieving `2 * d`. -/
theorem tournamentUpdateCost_two_tight (d : ℕ) :
    tournamentUpdateCost d (2 ^ d - 1) 2 = 2 * d := by
  rw [tournamentUpdateCost]
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hterm : ∀ j ∈ Finset.Icc 1 d,
      (2 ^ d - 1 + 2 - 1) / 2 ^ j - (2 ^ d - 1) / 2 ^ j + 1 = 2 := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hpow : 2 ^ d = 2 ^ (d - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.2]
    have hjpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hqpos : 1 ≤ 2 ^ (d - j) := Nat.one_le_two_pow
    have hhi : (2 ^ d - 1 + 2 - 1) / 2 ^ j = 2 ^ (d - j) := by
      rw [show 2 ^ d - 1 + 2 - 1 = 2 ^ d by omega, hpow, Nat.mul_div_cancel _ hjpos]
    have hlo : (2 ^ d - 1) / 2 ^ j = 2 ^ (d - j) - 1 := by
      have hdecomp : 2 ^ d - 1 = (2 ^ j - 1) + (2 ^ (d - j) - 1) * 2 ^ j := by
        have hstep : (2 ^ (d - j) - 1) * 2 ^ j + 2 ^ j = 2 ^ (d - j) * 2 ^ j := by
          calc (2 ^ (d - j) - 1) * 2 ^ j + 2 ^ j = (2 ^ (d - j) - 1 + 1) * 2 ^ j := by ring
            _ = 2 ^ (d - j) * 2 ^ j := by rw [Nat.sub_add_cancel hqpos]
        omega
      rw [hdecomp, Nat.add_mul_div_right _ _ hjpos, Nat.div_eq_of_lt (by omega), zero_add]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega

end TournamentTree

end

end Papers.arxiv_2202_12380
