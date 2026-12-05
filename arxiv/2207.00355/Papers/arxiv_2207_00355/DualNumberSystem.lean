module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_00355.DualAlgebra
public import Papers.arxiv_2207_00355.NumberSystem

/-!
# Canonical Number Systems in Dual Gaussian Integers

This module characterizes all canonical number systems `(q, 𝔑₀^𝔸)` in the ring of dual Gaussian
integers `𝓖_𝔸 = ℤ[ε]` (`DualNumber ℤ`, together with its embedded subring
`Papers.arxiv_2207_00355.Dual.dualGaussianSubring ≤ DualNumber ℝ`), following Section 4 of Sayed
Kossentini, *Radix form in Hyperbolic and Dual numbers* (`arXiv:2207.00355v1`).

1. **Canonical digit set (`Papers.arxiv_2207_00355.Dual.canonicalDigitSet`,
   `Papers.arxiv_2207_00355.Dual.gaussianSubringCanonicalDigitSet`)**:
   the natural-number digit set `{0, 1, ..., N_𝔸(q) - 1} = {0, 1, ..., q.fst ^ 2 - 1}` (empty
   when `q.fst = 0`), with membership, finiteness, cardinality `q.fst.natAbs ^ 2`, conjugation
   invariance, and transport to `Papers.arxiv_2207_00355.Dual.dualGaussianSubring`.
2. **Complete residue system**: for any nonzero integer `a` and `q = a ± ε`, `canonicalDigitSet q`
   forms a complete residue system modulo `q` in `DualNumber ℤ`.
3. **Powers and divisibility**: explicit binomial power formula
   `(a + b • ε) ^ n = a ^ n + (n * a ^ (n - 1) * b) • ε` and divisibility of the infinitesimal
   part `(Papers.arxiv_2207_00355.evalDigits q (d.map Nat.cast)).snd` by `q.snd`.
4. **Canonical number system characterization**: `(q, canonicalDigitSet q)` is a number system in
   `DualNumber ℤ` if and only if `q = a + ε` or `q = a - ε` for some integer `a ≤ -2`, with unique
   trailing-zero-free positional representations, transport to
   `Papers.arxiv_2207_00355.Dual.dualGaussianSubring`, and concrete boundary benchmarks at
   `a = -2` and `a = -1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2207_00355.Dual`:

- `Papers.arxiv_2207_00355.Dual.canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet_def`,
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet_eq_natDigitSet_sq`,
  `Papers.arxiv_2207_00355.Dual.mem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.intCast_mem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.natCast_mem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.finite_canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.ncard_canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.zero_mem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet_of_fst_eq_zero`,
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet_of_fst_eq_neg_one`,
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet_conj`,
  `Papers.arxiv_2207_00355.Dual.image_conjAlgEquiv_canonicalDigitSet`.
- `Papers.arxiv_2207_00355.Dual.gaussianSubringCanonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.gaussianSubringCanonicalDigitSet_def`,
  `Papers.arxiv_2207_00355.Dual.gaussianSubringCanonicalDigitSet_eq_natDigitSet`,
  `Papers.arxiv_2207_00355.Dual.mem_gaussianSubringCanonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.finite_gaussianSubringCanonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.ncard_gaussianSubringCanonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.zero_mem_gaussianSubringCanonicalDigitSet_iff`.
- `Papers.arxiv_2207_00355.Dual.isCompleteResidueSystem_canonicalDigitSet_add_eps`,
  `Papers.arxiv_2207_00355.Dual.isCompleteResidueSystem_canonicalDigitSet_sub_eps`.
- `Papers.arxiv_2207_00355.Dual.add_smul_eps_pow`,
  `Papers.arxiv_2207_00355.Dual.snd_dvd_snd_pow`,
  `Papers.arxiv_2207_00355.Dual.snd_dvd_snd_evalDigits_of_snd_eq_zero`,
  `Papers.arxiv_2207_00355.Dual.snd_dvd_snd_evalDigits_natCast`.
- `Papers.arxiv_2207_00355.Dual.isNumberSystem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.existsUnique_evalDigits_canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.isNumberSystem_gaussianSubringCanonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.existsUnique_evalDigits_gaussianSubringCanonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.isNumberSystem_canonicalDigitSet_neg_two_add_eps`,
  `Papers.arxiv_2207_00355.Dual.not_isNumberSystem_canonicalDigitSet_neg_one_add_eps`.

## Source correspondence

Source: `main.tex` (`arXiv:2207.00355v1`), Section 4 (lines
342–369):
- Canonical digit set `𝔑₀^𝔸 = {0, 1, ..., (Re q)² - 1}` (lines 343–346):
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.canonicalDigitSet_eq_natDigitSet_sq`,
  `Papers.arxiv_2207_00355.Dual.mem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.ncard_canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.gaussianSubringCanonicalDigitSet`.
- Binomial power formula and divisibility of infinitesimal coordinate (line 355):
  `Papers.arxiv_2207_00355.Dual.add_smul_eps_pow`,
  `Papers.arxiv_2207_00355.Dual.snd_dvd_snd_pow`,
  `Papers.arxiv_2207_00355.Dual.snd_dvd_snd_evalDigits_natCast`.
- Complete residue system modulo `q = a ± ε` (line 368):
  `Papers.arxiv_2207_00355.Dual.isCompleteResidueSystem_canonicalDigitSet_add_eps`,
  `Papers.arxiv_2207_00355.Dual.isCompleteResidueSystem_canonicalDigitSet_sub_eps`.
- Characterization  (lines 347–369):
  `Papers.arxiv_2207_00355.Dual.isNumberSystem_canonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.existsUnique_evalDigits_canonicalDigitSet`,
  `Papers.arxiv_2207_00355.Dual.isNumberSystem_gaussianSubringCanonicalDigitSet_iff`,
  `Papers.arxiv_2207_00355.Dual.existsUnique_evalDigits_gaussianSubringCanonicalDigitSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00355.Dual

open TrivSqZeroExt DualNumber
open scoped Papers.arxiv_2207_00355.Dual

/-! ### 1. Canonical digit set in dual Gaussian integers -/

/-- Canonical digit set `{0, 1, ..., N_𝔸(q) - 1}` in `DualNumber ℤ` associated with `q`
(empty when `q.fst = 0`). -/
def canonicalDigitSet (q : DualNumber ℤ) : Set (DualNumber ℤ) :=
  natDigitSet (DualNumber ℤ) (DualNumber.normMonoidHom ℤ q).toNat

/-- Definitional unfolding of `canonicalDigitSet`. -/
theorem canonicalDigitSet_def (q : DualNumber ℤ) :
    canonicalDigitSet q = natDigitSet (DualNumber ℤ) (DualNumber.normMonoidHom ℤ q).toNat :=
  rfl

/-- `canonicalDigitSet q` equals `natDigitSet (DualNumber ℤ) (q.fst.natAbs ^ 2)`. -/
theorem canonicalDigitSet_eq_natDigitSet_sq (q : DualNumber ℤ) :
    canonicalDigitSet q = natDigitSet (DualNumber ℤ) (q.fst.natAbs ^ 2) := by
  rw [canonicalDigitSet_def, normMonoidHom_apply]
  congr 1
  rw [← Int.natAbs_sq q.fst, ← Nat.cast_pow, Int.toNat_natCast]

/-- Membership characterization for `canonicalDigitSet`: `r ∈ canonicalDigitSet q` if
and only if `0 ≤ r.fst < q.fst ^ 2` and `r.snd = 0`. -/
@[simp, grind =]
theorem mem_canonicalDigitSet_iff {q r : DualNumber ℤ} :
    r ∈ canonicalDigitSet q ↔ 0 ≤ r.fst ∧ r.fst < q.fst ^ 2 ∧ r.snd = 0 := by
  rw [canonicalDigitSet_eq_natDigitSet_sq, mem_natDigitSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by simp, ?_, by simp⟩
    rw [fst_natCast, ← Int.natAbs_sq q.fst, ← Nat.cast_pow]
    exact Int.ofNat_lt.mpr hk
  · rintro ⟨hr0, hrq, hrsnd⟩
    refine ⟨r.fst.toNat, ?_, ?_⟩
    · have hlt : ((r.fst.toNat : ℕ) : ℤ) < ((q.fst.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hr0, Nat.cast_pow, Int.natAbs_sq]
        exact hrq
      exact Int.ofNat_lt.mp hlt
    · ext
      · simp [Int.toNat_of_nonneg hr0]
      · simp [hrsnd]

/-- Membership in `canonicalDigitSet q` for an embedded integer `(r : DualNumber ℤ)`. -/
theorem intCast_mem_canonicalDigitSet_iff {q : DualNumber ℤ} {r : ℤ} :
    (r : DualNumber ℤ) ∈ canonicalDigitSet q ↔ 0 ≤ r ∧ r < q.fst ^ 2 := by
  simp

/-- Membership in `canonicalDigitSet q` for an embedded natural number
`(k : DualNumber ℤ)`. -/
theorem natCast_mem_canonicalDigitSet_iff {q : DualNumber ℤ} {k : ℕ} :
    (k : DualNumber ℤ) ∈ canonicalDigitSet q ↔ k < q.fst.natAbs ^ 2 := by
  rw [mem_canonicalDigitSet_iff, fst_natCast, snd_natCast]
  refine ⟨fun ⟨_, hk, _⟩ ↦ ?_, fun hk ↦ ⟨Int.natCast_nonneg k, ?_, rfl⟩⟩
  · rw [← Int.natAbs_sq q.fst] at hk
    exact Int.ofNat_lt.mp hk
  · rw [← Int.natAbs_sq q.fst]
    exact Int.ofNat_lt.mpr hk

/-- Every `canonicalDigitSet q` is finite. -/
theorem finite_canonicalDigitSet (q : DualNumber ℤ) : (canonicalDigitSet q).Finite := by
  rw [canonicalDigitSet_def]
  exact finite_natDigitSet (DualNumber ℤ) _

private lemma natCast_dualNumber_injective : Function.Injective ((↑) : ℕ → DualNumber ℤ) := by
  intro m n h
  have hfst := congrArg fst h
  simp only [fst_natCast] at hfst
  exact Nat.cast_injective hfst

/-- The cardinality of `canonicalDigitSet q` is `q.fst.natAbs ^ 2`. -/
theorem ncard_canonicalDigitSet (q : DualNumber ℤ) :
    (canonicalDigitSet q).ncard = q.fst.natAbs ^ 2 := by
  have hcz : CharZero (DualNumber ℤ) := ⟨natCast_dualNumber_injective⟩
  rw [canonicalDigitSet_eq_natDigitSet_sq, ncard_natDigitSet]

/-- Zero belongs to `canonicalDigitSet q` if and only if `q.fst ≠ 0`. -/
theorem zero_mem_canonicalDigitSet_iff {q : DualNumber ℤ} :
    (0 : DualNumber ℤ) ∈ canonicalDigitSet q ↔ q.fst ≠ 0 := by
  rw [canonicalDigitSet_eq_natDigitSet_sq, zero_mem_natDigitSet_iff]
  simp [pos_iff_ne_zero]

/-- When `q.fst = 0`, `canonicalDigitSet q` is empty. -/
theorem canonicalDigitSet_of_fst_eq_zero {q : DualNumber ℤ} (hq : q.fst = 0) :
    canonicalDigitSet q = ∅ := by
  rw [canonicalDigitSet_eq_natDigitSet_sq, hq]
  simp [natDigitSet_zero]

/-- When `q.fst = -1`, `canonicalDigitSet q` is the singleton `{0}`. -/
theorem canonicalDigitSet_of_fst_eq_neg_one {q : DualNumber ℤ} (hq : q.fst = -1) :
    canonicalDigitSet q = {0} := by
  rw [canonicalDigitSet_eq_natDigitSet_sq, hq]
  simpa using natDigitSet_one (DualNumber ℤ)

/-- `canonicalDigitSet` is invariant under dual conjugation. -/
@[simp, grind =]
theorem canonicalDigitSet_conj (q : DualNumber ℤ) :
    canonicalDigitSet (DualNumber.conj q) = canonicalDigitSet q := by
  rw [canonicalDigitSet_def, canonicalDigitSet_def, normMonoidHom_conj]

/-- Dual conjugation `DualNumber.conjAlgEquiv ℤ ℤ` maps `canonicalDigitSet q` onto
`canonicalDigitSet (DualNumber.conj q)`. -/
theorem image_conjAlgEquiv_canonicalDigitSet (q : DualNumber ℤ) :
    (DualNumber.conjAlgEquiv ℤ ℤ).toRingEquiv '' canonicalDigitSet q =
      canonicalDigitSet (DualNumber.conj q) := by
  rw [canonicalDigitSet_def, canonicalDigitSet_def, normMonoidHom_conj,
    image_ringHom_natDigitSet]

/-- Canonical digit set in `dualGaussianSubring` transported from `canonicalDigitSet` along
`dualNumberIntEquivGaussian`. -/
noncomputable def gaussianSubringCanonicalDigitSet (q : dualGaussianSubring) :
    Set dualGaussianSubring :=
  dualNumberIntEquivGaussian '' canonicalDigitSet (dualNumberIntEquivGaussian.symm q)

/-- Definitional unfolding of `gaussianSubringCanonicalDigitSet`. -/
theorem gaussianSubringCanonicalDigitSet_def (q : dualGaussianSubring) :
    gaussianSubringCanonicalDigitSet q =
      dualNumberIntEquivGaussian '' canonicalDigitSet (dualNumberIntEquivGaussian.symm q) :=
  rfl

/-- `gaussianSubringCanonicalDigitSet q` equals
`natDigitSet dualGaussianSubring ((dualNumberIntEquivGaussian.symm q).fst.natAbs ^ 2)`. -/
theorem gaussianSubringCanonicalDigitSet_eq_natDigitSet (q : dualGaussianSubring) :
    gaussianSubringCanonicalDigitSet q =
      natDigitSet dualGaussianSubring
        ((dualNumberIntEquivGaussian.symm q).fst.natAbs ^ 2) := by
  rw [gaussianSubringCanonicalDigitSet_def, canonicalDigitSet_eq_natDigitSet_sq,
    image_ringHom_natDigitSet]

/-- Membership in `gaussianSubringCanonicalDigitSet q` in terms of `canonicalDigitSet`. -/
theorem mem_gaussianSubringCanonicalDigitSet_iff {q r : dualGaussianSubring} :
    r ∈ gaussianSubringCanonicalDigitSet q ↔
      dualNumberIntEquivGaussian.symm r ∈
        canonicalDigitSet (dualNumberIntEquivGaussian.symm q) := by
  rw [gaussianSubringCanonicalDigitSet_def]
  exact ⟨fun ⟨s, hs, hsr⟩ ↦ by simpa [← hsr] using hs,
    fun hr ↦ ⟨dualNumberIntEquivGaussian.symm r, hr,
      dualNumberIntEquivGaussian.apply_symm_apply r⟩⟩

/-- Every `gaussianSubringCanonicalDigitSet q` is finite. -/
theorem finite_gaussianSubringCanonicalDigitSet (q : dualGaussianSubring) :
    (gaussianSubringCanonicalDigitSet q).Finite := by
  rw [gaussianSubringCanonicalDigitSet_def]
  exact (finite_canonicalDigitSet _).image _

/-- Cardinality of `gaussianSubringCanonicalDigitSet q`. -/
theorem ncard_gaussianSubringCanonicalDigitSet (q : dualGaussianSubring) :
    (gaussianSubringCanonicalDigitSet q).ncard =
      (dualNumberIntEquivGaussian.symm q).fst.natAbs ^ 2 := by
  rw [gaussianSubringCanonicalDigitSet_def,
    Set.ncard_image_of_injective _ dualNumberIntEquivGaussian.injective,
    ncard_canonicalDigitSet]

private lemma fst_dualNumberIntEquivGaussian_symm (q : dualGaussianSubring) :
    ((dualNumberIntEquivGaussian.symm q).fst : ℝ) = (q : DualNumber ℝ).fst := by
  have h := congrArg (fun x : dualGaussianSubring ↦ (x : DualNumber ℝ).fst)
    (dualNumberIntEquivGaussian.apply_symm_apply q)
  simpa only [coe_dualNumberIntEquivGaussian_apply, fst_castDualNumberIntRingHom] using h

/-- Zero belongs to `gaussianSubringCanonicalDigitSet q` if and only if
`(q : DualNumber ℝ).fst ≠ 0`. -/
theorem zero_mem_gaussianSubringCanonicalDigitSet_iff {q : dualGaussianSubring} :
    (0 : dualGaussianSubring) ∈ gaussianSubringCanonicalDigitSet q ↔
      (q : DualNumber ℝ).fst ≠ 0 := by
  rw [mem_gaussianSubringCanonicalDigitSet_iff, map_zero, zero_mem_canonicalDigitSet_iff]
  have h := fst_dualNumberIntEquivGaussian_symm q
  constructor
  · intro hne hq0
    rw [hq0, Int.cast_eq_zero] at h
    exact hne h
  · intro hne hq0
    rw [hq0, Int.cast_zero, eq_comm] at h
    exact hne h

/-! ### 2. Complete residue system lemma -/

private lemma isCompleteResidueSystem_canonicalDigitSet_add_smul_eps {a μ : ℤ}
    (ha : a ≠ 0) (hμ : μ = 1 ∨ μ = -1) :
    IsCompleteResidueSystem ((a : DualNumber ℤ) + μ • DualNumber.eps)
      (canonicalDigitSet ((a : DualNumber ℤ) + μ • DualNumber.eps)) := by
  set q : DualNumber ℤ := (a : DualNumber ℤ) + μ • DualNumber.eps
  have hq_fst : q.fst = a := by simp [q]
  have hq_snd : q.snd = μ := by simp [q]
  have hμ_sq : μ ^ 2 = 1 := by rcases hμ with rfl | rfl <;> decide
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha2_ne : a ^ 2 ≠ 0 := ha2_pos.ne'
  rw [isCompleteResidueSystem_iff]
  intro υ
  let r : ℤ := (υ.fst - μ * a * υ.snd) % (a ^ 2)
  let t : ℤ := (υ.fst - μ * a * υ.snd) / (a ^ 2)
  have hdiv : r + t * a ^ 2 = υ.fst - μ * a * υ.snd := by
    dsimp [r, t]
    linarith [Int.mul_ediv_add_emod (υ.fst - μ * a * υ.snd) (a ^ 2)]
  have hr0 : 0 ≤ r := Int.emod_nonneg _ ha2_ne
  have hrlt : r < a ^ 2 := by
    have h := Int.emod_lt_abs (υ.fst - μ * a * υ.snd) ha2_ne
    rwa [abs_of_pos ha2_pos] at h
  refine ⟨(r : DualNumber ℤ), ⟨?_, ?_⟩, ?_⟩
  · rw [intCast_mem_canonicalDigitSet_iff, hq_fst]
    exact ⟨hr0, hrlt⟩
  · refine ⟨inl (μ * υ.snd + t * a) + inr (-μ * t), ?_⟩
    ext
    · simp only [fst_sub, fst_intCast, Int.cast_id, fst_mul, fst_add, fst_inl, fst_inr, add_zero,
        hq_fst]
      linarith
    · simp only [snd_sub, snd_intCast, sub_zero, DualNumber.snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, snd_add, snd_inl, snd_inr, zero_add, hq_fst, hq_snd]
      calc
        υ.snd = μ ^ 2 * υ.snd := by rw [hμ_sq, one_mul]
        _ = (μ * υ.snd + t * a) * μ + (-μ * t) * a := by ring
        _ = a * (-μ * t) + μ * (μ * υ.snd + t * a) := by ring
  · rintro s ⟨hs, κ, hκ⟩
    rw [mem_canonicalDigitSet_iff, hq_fst] at hs
    have hfst : υ.fst - s.fst = a * κ.fst := by
      have h := congrArg fst hκ
      simpa only [fst_sub, fst_mul, hq_fst] using h
    have hsnd : υ.snd = a * κ.snd + μ * κ.fst := by
      have h := congrArg snd hκ
      simpa only [snd_sub, hs.2, sub_zero, DualNumber.snd_mul, hq_fst, hq_snd] using h
    let m : ℤ := μ * κ.snd + t
    have hdiff : s.fst - r = m * a ^ 2 := by
      dsimp [m]
      calc
        s.fst - r = (υ.fst - r) - (υ.fst - s.fst) := by ring
        _ = (μ * a * υ.snd + t * a ^ 2) - a * κ.fst := by
              rw [show υ.fst - r = μ * a * υ.snd + t * a ^ 2 by linarith [hdiv], hfst]
        _ = (μ * a * (a * κ.snd + μ * κ.fst) + t * a ^ 2) - a * κ.fst := by rw [hsnd]
        _ = (μ ^ 2 - 1) * a * κ.fst + (μ * κ.snd + t) * a ^ 2 := by ring
        _ = (μ * κ.snd + t) * a ^ 2 := by rw [hμ_sq, sub_self, zero_mul, zero_mul, zero_add]
    have hm0 : m = 0 := by
      by_contra hne
      have hge1 : 1 ≤ |m| := Int.one_le_abs hne
      have habs_diff : |s.fst - r| < a ^ 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have habs_eq : |s.fst - r| = |m| * a ^ 2 := by
        rw [hdiff, abs_mul, abs_of_pos ha2_pos]
      nlinarith
    rw [hm0, zero_mul] at hdiff
    have hs_fst : s.fst = r := by linarith
    ext
    · simp [hs_fst]
    · simp [hs.2]

/-- For every nonzero integer `a`, `canonicalDigitSet ((a : DualNumber ℤ) + DualNumber.eps)` is a
complete residue system modulo `(a : DualNumber ℤ) + DualNumber.eps`. -/
theorem isCompleteResidueSystem_canonicalDigitSet_add_eps {a : ℤ} (ha : a ≠ 0) :
    IsCompleteResidueSystem ((a : DualNumber ℤ) + DualNumber.eps)
      (canonicalDigitSet ((a : DualNumber ℤ) + DualNumber.eps)) := by
  simpa using isCompleteResidueSystem_canonicalDigitSet_add_smul_eps ha (Or.inl rfl)

/-- For every nonzero integer `a`, `canonicalDigitSet ((a : DualNumber ℤ) - DualNumber.eps)` is a
complete residue system modulo `(a : DualNumber ℤ) - DualNumber.eps`. -/
theorem isCompleteResidueSystem_canonicalDigitSet_sub_eps {a : ℤ} (ha : a ≠ 0) :
    IsCompleteResidueSystem ((a : DualNumber ℤ) - DualNumber.eps)
      (canonicalDigitSet ((a : DualNumber ℤ) - DualNumber.eps)) := by
  simpa [sub_eq_add_neg] using
    isCompleteResidueSystem_canonicalDigitSet_add_smul_eps ha (Or.inr rfl)

/-! ### 3. Binomial power formula and divisibility of infinitesimal coordinate -/

/-- Binomial power identity in `DualNumber ℤ`: for any `a b : ℤ` and `n : ℕ`,
`((a : DualNumber ℤ) + b • ε) ^ n = (a ^ n : DualNumber ℤ) + (n * a ^ (n - 1) * b) • ε`. -/
theorem add_smul_eps_pow (a b : ℤ) (n : ℕ) :
    ((a : DualNumber ℤ) + b • DualNumber.eps) ^ n =
      ((a ^ n : ℤ) : DualNumber ℤ) + ((n : ℤ) * a ^ (n - 1) * b) • DualNumber.eps := by
  ext
  · simp [fst_pow]
  · simp [snd_pow, mul_assoc]

/-- For every `q : DualNumber ℤ` and `n : ℕ`, `q.snd` divides `(q ^ n).snd`. -/
theorem snd_dvd_snd_pow (q : DualNumber ℤ) (n : ℕ) : q.snd ∣ (q ^ n).snd := by
  rw [snd_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact dvd_mul_left _ _

/-- If every digit `r ∈ d` has zero infinitesimal part (`r.snd = 0`), then `q.snd` divides
`(evalDigits q d).snd`. -/
theorem snd_dvd_snd_evalDigits_of_snd_eq_zero (q : DualNumber ℤ) {d : List (DualNumber ℤ)}
    (hd : ∀ r ∈ d, r.snd = 0) : q.snd ∣ (evalDigits q d).snd := by
  induction d with
  | nil => simp [evalDigits_nil]
  | cons r tl ih =>
    rw [evalDigits_cons, snd_add, hd r List.mem_cons_self, zero_add, DualNumber.snd_mul]
    have htl := ih fun x hx ↦ hd x (List.mem_cons_of_mem r hx)
    exact dvd_add (dvd_mul_of_dvd_right htl q.fst) (dvd_mul_right q.snd _)

/-- For any natural-number digit list `d : List ℕ`, `q.snd` divides
`(evalDigits q (d.map Nat.cast)).snd`. -/
theorem snd_dvd_snd_evalDigits_natCast (q : DualNumber ℤ) (d : List ℕ) :
    q.snd ∣ (evalDigits q (d.map Nat.cast)).snd := by
  refine snd_dvd_snd_evalDigits_of_snd_eq_zero q fun r hr ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  simp

/-! ### 4. Main characterization of canonical number systems in dual integers -/

private lemma evalDigits_fst_nonneg_of_nonneg {a : ℤ} (ha : 0 ≤ a) :
    ∀ {d : List ℤ}, (∀ x ∈ d, 0 ≤ x) → 0 ≤ evalDigits a d
  | [], _ => by simp [evalDigits_nil]
  | x :: tl, hd => by
    rw [evalDigits_cons]
    exact add_nonneg (hd x List.mem_cons_self)
      (mul_nonneg ha
        (evalDigits_fst_nonneg_of_nonneg ha fun y hy ↦ hd y (List.mem_cons_of_mem x hy)))

private lemma intCast_eq_evalDigits_three {a : ℤ} (ha : a ≤ -2) (c : ℤ) :
    ∃ k₀ k₁ k₂ : ℕ,
      (c : DualNumber ℤ) =
        evalDigits ((a : DualNumber ℤ) + DualNumber.eps)
          (([k₀, k₁, k₂] : List ℕ).map Nat.cast) := by
  set q : DualNumber ℤ := (a : DualNumber ℤ) + DualNumber.eps
  let s : ℤ := if 0 ≤ c then 1 else -1
  have hs_abs : (c.natAbs : ℤ) * s = c := by
    dsimp [s]
    split_ifs with hc
    · rw [Int.natAbs_of_nonneg hc, mul_one]
    · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hc), mul_neg_one, neg_neg]
  have ha2_s_nonneg : 0 ≤ a ^ 2 + s := by
    have ha2 : 4 ≤ a ^ 2 := by nlinarith
    dsimp [s]
    split_ifs <;> linarith
  have h2a_nonneg : 0 ≤ -2 * a := by linarith
  refine ⟨c.natAbs * (a ^ 2 + s).toNat, c.natAbs * (-2 * a).toNat, c.natAbs, ?_⟩
  have hq_id : q ^ 2 - (2 * a : DualNumber ℤ) * q + ((a ^ 2 : ℤ) : DualNumber ℤ) = 0 := by
    have h := sq_sub_two_fst_mul_add_norm_int q
    have hfst : q.fst = a := by simp [q]
    have hnorm : DualNumber.normMonoidHom ℤ q = a ^ 2 := by simp [q]
    rwa [hfst, hnorm] at h
  simp only [List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil, mul_zero,
    add_zero, Nat.cast_mul]
  have hk0 : (((a ^ 2 + s).toNat : ℕ) : DualNumber ℤ) = ((a ^ 2 + s : ℤ) : DualNumber ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha2_s_nonneg]
  have hk1 : (((-2 * a).toNat : ℕ) : DualNumber ℤ) = ((-2 * a : ℤ) : DualNumber ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h2a_nonneg]
  rw [hk0, hk1]
  have hinner : ((a ^ 2 + s : ℤ) : DualNumber ℤ) +
      q * (((-2 * a : ℤ) : DualNumber ℤ) + q * 1) = (s : DualNumber ℤ) := by
    calc
      ((a ^ 2 + s : ℤ) : DualNumber ℤ) + q * (((-2 * a : ℤ) : DualNumber ℤ) + q * 1)
        = (q ^ 2 - (2 * a : DualNumber ℤ) * q + ((a ^ 2 : ℤ) : DualNumber ℤ)) +
            (s : DualNumber ℤ) := by push_cast; ring
      _ = (s : DualNumber ℤ) := by rw [hq_id, zero_add]
  calc
    (c : DualNumber ℤ) = (((c.natAbs : ℤ) * s : ℤ) : DualNumber ℤ) := by rw [hs_abs]
    _ = (c.natAbs : DualNumber ℤ) * (s : DualNumber ℤ) := by rw [Int.cast_mul, Int.cast_natCast]
    _ = (c.natAbs : DualNumber ℤ) *
          (((a ^ 2 + s : ℤ) : DualNumber ℤ) + q * (((-2 * a : ℤ) : DualNumber ℤ) + q * 1)) := by
          rw [hinner]
    _ = (c.natAbs : DualNumber ℤ) * ((a ^ 2 + s : ℤ) : DualNumber ℤ) +
          q * ((c.natAbs : DualNumber ℤ) * ((-2 * a : ℤ) : DualNumber ℤ) +
            q * (c.natAbs : DualNumber ℤ)) := by ring

private lemma exists_nat_list_evalDigits {a : ℤ} (ha : a ≤ -2) (υ : DualNumber ℤ) :
    ∃ d : List ℕ,
      evalDigits ((a : DualNumber ℤ) + DualNumber.eps) (d.map Nat.cast) = υ := by
  set q : DualNumber ℤ := (a : DualNumber ℤ) + DualNumber.eps
  obtain ⟨m₀, m₁, m₂, hm⟩ := intCast_eq_evalDigits_three ha (υ.fst - a * υ.snd)
  obtain ⟨n₀, n₁, n₂, hn⟩ := intCast_eq_evalDigits_three ha υ.snd
  refine ⟨[m₀, m₁ + n₀, m₂ + n₁, n₂], ?_⟩
  have hυ : υ = ((υ.fst - a * υ.snd : ℤ) : DualNumber ℤ) + (υ.snd : DualNumber ℤ) * q := by
    ext
    · simp only [fst_add, fst_intCast, Int.cast_id, fst_mul, q, fst_eps, add_zero]; ring
    · simp only [snd_add, snd_intCast, zero_add, DualNumber.snd_mul, fst_intCast, Int.cast_id, q,
        snd_eps, mul_one]
      ring
  rw [hυ, hm, hn]
  simp only [List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil, mul_zero,
    add_zero, Nat.cast_add]
  ring

private lemma pad_zeros_evalDigits (q : DualNumber ℤ) (d : List ℕ) (k : ℕ) :
    evalDigits q ((d ++ List.replicate k 0).map Nat.cast) =
      evalDigits q (d.map Nat.cast) ∧
      (d ++ List.replicate k 0).sum = d.sum := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.map_replicate, Nat.cast_zero, evalDigits_append,
      evalDigits_replicate_zero, mul_zero, add_zero]
  · simp [List.sum_append]

private lemma norm_eq_cubic_of_le_neg_two {a : ℤ} (ha : a ≤ -2) :
    let q : DualNumber ℤ := (a : DualNumber ℤ) + DualNumber.eps
    ((a.natAbs ^ 2 : ℕ) : DualNumber ℤ) =
      q ^ 3 + ((-2 * a - 1).toNat : DualNumber ℤ) * q ^ 2 +
        ((a ^ 2 + 2 * a).toNat : DualNumber ℤ) * q := by
  intro q
  have hq_id : q ^ 2 - (2 * a : DualNumber ℤ) * q + ((a ^ 2 : ℤ) : DualNumber ℤ) = 0 := by
    have h := sq_sub_two_fst_mul_add_norm_int q
    have hfst : q.fst = a := by simp [q]
    have hnorm : DualNumber.normMonoidHom ℤ q = a ^ 2 := by simp [q]
    rwa [hfst, hnorm] at h
  have h2a1 : 0 ≤ -2 * a - 1 := by linarith
  have ha22a : 0 ≤ a ^ 2 + 2 * a := by
    have : a ^ 2 + 2 * a = a * (a + 2) := by ring
    nlinarith
  have hc2 : (((-2 * a - 1).toNat : ℕ) : DualNumber ℤ) = ((-2 * a - 1 : ℤ) : DualNumber ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h2a1]
  have hc1 : (((a ^ 2 + 2 * a).toNat : ℕ) : DualNumber ℤ) =
      ((a ^ 2 + 2 * a : ℤ) : DualNumber ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha22a]
  have hN : ((a.natAbs ^ 2 : ℕ) : DualNumber ℤ) = ((a ^ 2 : ℤ) : DualNumber ℤ) := by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
  rw [hN, hc2, hc1]
  have hdiff :
      q ^ 3 + ((-2 * a - 1 : ℤ) : DualNumber ℤ) * q ^ 2 +
          ((a ^ 2 + 2 * a : ℤ) : DualNumber ℤ) * q - ((a ^ 2 : ℤ) : DualNumber ℤ) =
        (q - 1) * (q ^ 2 - (2 * a : DualNumber ℤ) * q + ((a ^ 2 : ℤ) : DualNumber ℤ)) := by
    push_cast
    ring
  have hzero : q ^ 3 + ((-2 * a - 1 : ℤ) : DualNumber ℤ) * q ^ 2 +
      ((a ^ 2 + 2 * a : ℤ) : DualNumber ℤ) * q - ((a ^ 2 : ℤ) : DualNumber ℤ) = 0 := by
    rw [hdiff, hq_id, mul_zero]
  exact (sub_eq_zero.mp hzero).symm

private lemma exists_canonical_digits_of_measure {a : ℤ} (ha : a ≤ -2) :
    ∀ (m : ℕ × ℕ × ℕ) (υ : DualNumber ℤ) (d : List ℕ),
      (d.sum, υ.fst.natAbs, υ.snd.natAbs) = m →
      evalDigits ((a : DualNumber ℤ) + DualNumber.eps) (d.map Nat.cast) = υ →
      ∃ l : List (DualNumber ℤ),
        (∀ r ∈ l, r ∈ canonicalDigitSet ((a : DualNumber ℤ) + DualNumber.eps)) ∧
        evalDigits ((a : DualNumber ℤ) + DualNumber.eps) l = υ := by
  set q : DualNumber ℤ := (a : DualNumber ℤ) + DualNumber.eps
  let R : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
  have hwf : WellFounded R :=
    WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  intro m
  induction m using hwf.induction with
  | h m ih =>
    intro υ d hm heval
    by_cases hυ0 : υ = 0
    · subst hυ0
      exact ⟨[], by simp, by simp [evalDigits_nil]⟩
    · obtain ⟨hpad_eval, hpad_sum⟩ := pad_zeros_evalDigits q d (4 - d.length)
      set dPad := d ++ List.replicate (4 - d.length) 0
      have hlen : 4 ≤ dPad.length := by
        simp only [dPad, List.length_append, List.length_replicate]
        omega
      rcases dPad with _ | ⟨d₀, _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, tl⟩⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · set N : ℕ := a.natAbs ^ 2
        have hN_ge : 4 ≤ N := by
          have ha_abs : 2 ≤ a.natAbs := by omega
          dsimp [N]
          nlinarith
        have hN_pos : 0 < N := by omega
        set r₀ : ℕ := d₀ % N
        set t₀ : ℕ := d₀ / N
        have hr₀_lt : r₀ < N := Nat.mod_lt d₀ hN_pos
        have hd₀_eq : r₀ + t₀ * N = d₀ := by
          dsimp [r₀, t₀]
          rw [mul_comm, Nat.mod_add_div]
        set c₁ : ℕ := (a ^ 2 + 2 * a).toNat
        set c₂ : ℕ := (-2 * a - 1).toNat
        have hc_sum : c₁ + c₂ + 1 = N := by
          have h2a1 : 0 ≤ -2 * a - 1 := by linarith
          have ha22a : 0 ≤ a ^ 2 + 2 * a := by nlinarith
          have hz : ((c₁ + c₂ + 1 : ℕ) : ℤ) = (N : ℤ) := by
            simp only [c₁, c₂, N, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
            rw [Int.toNat_of_nonneg ha22a, Int.toNat_of_nonneg h2a1, Int.natAbs_sq]
            ring
          exact Nat.cast_injective hz
        let d' : List ℕ := (d₁ + c₁ * t₀) :: (d₂ + c₂ * t₀) :: (d₃ + t₀) :: tl
        set υ₁ : DualNumber ℤ := evalDigits q (d'.map Nat.cast)
        have hsum_eq : d'.sum + r₀ = d.sum := by
          rw [← hpad_sum]
          simp only [d', List.sum_cons]
          have hmul : (c₁ + c₂ + 1) * t₀ = t₀ * N := by rw [hc_sum, mul_comm]
          linarith [hd₀_eq]
        have hcubic : (N : DualNumber ℤ) =
            q ^ 3 + (c₂ : DualNumber ℤ) * q ^ 2 + (c₁ : DualNumber ℤ) * q :=
          norm_eq_cubic_of_le_neg_two ha
        have hυ_eq : υ = (r₀ : DualNumber ℤ) + q * υ₁ := by
          rw [← heval, ← hpad_eval]
          simp only [υ₁, d', List.map_cons, evalDigits_cons, Nat.cast_add, Nat.cast_mul]
          have hd₀_cast : (d₀ : DualNumber ℤ) =
              (r₀ : DualNumber ℤ) + (t₀ : DualNumber ℤ) * (N : DualNumber ℤ) := by
            rw [← Nat.cast_mul, ← Nat.cast_add, hd₀_eq]
          rw [hd₀_cast, hcubic]
          ring
        have hq_fst : q.fst = a := by simp [q]
        have hq_snd : q.snd = 1 := by simp [q]
        have hmeas_lt : R (d'.sum, υ₁.fst.natAbs, υ₁.snd.natAbs) m := by
          rw [← hm]
          by_cases hr₀_pos : 0 < r₀
          · exact Prod.Lex.left _ _ (by omega)
          · have hr₀_zero : r₀ = 0 := Nat.eq_zero_of_not_pos hr₀_pos
            have hsum_d' : d'.sum = d.sum := by omega
            rw [hsum_d']
            refine Prod.Lex.right d.sum ?_
            have hυ_step : υ = q * υ₁ := by rw [hυ_eq, hr₀_zero, Nat.cast_zero, zero_add]
            have hfst_eq : υ.fst = a * υ₁.fst := by
              rw [hυ_step, fst_mul, hq_fst]
            by_cases hυ₁_fst : υ₁.fst = 0
            · have hfst_abs : υ₁.fst.natAbs = υ.fst.natAbs := by
                rw [hfst_eq, hυ₁_fst, mul_zero]
              rw [hfst_abs]
              refine Prod.Lex.right υ.fst.natAbs ?_
              have hsnd_eq : υ.snd = a * υ₁.snd := by
                rw [hυ_step, DualNumber.snd_mul, hq_fst, hq_snd, hυ₁_fst, mul_zero, add_zero]
              have hυ₁_snd : υ₁.snd ≠ 0 := by
                intro hs0
                apply hυ0
                rw [hυ_step]
                have hzero : υ₁ = 0 := by ext <;> simp [hυ₁_fst, hs0]
                rw [hzero, mul_zero]
              have hυ₁_snd_pos : 0 < υ₁.snd.natAbs := Int.natAbs_pos.mpr hυ₁_snd
              have ha_abs_ge : 2 ≤ a.natAbs := by omega
              calc
                υ₁.snd.natAbs < 2 * υ₁.snd.natAbs := by omega
                _ ≤ a.natAbs * υ₁.snd.natAbs := Nat.mul_le_mul_right _ ha_abs_ge
                _ = υ.snd.natAbs := by rw [hsnd_eq, Int.natAbs_mul]
            · refine Prod.Lex.left _ _ ?_
              have hυ₁_fst_pos : 0 < υ₁.fst.natAbs := Int.natAbs_pos.mpr hυ₁_fst
              have ha_abs_ge : 2 ≤ a.natAbs := by omega
              calc
                υ₁.fst.natAbs < 2 * υ₁.fst.natAbs := by omega
                _ ≤ a.natAbs * υ₁.fst.natAbs := Nat.mul_le_mul_right _ ha_abs_ge
                _ = υ.fst.natAbs := by rw [hfst_eq, Int.natAbs_mul]
        obtain ⟨tl', htl'D, htl'eval⟩ := ih _ hmeas_lt υ₁ d' rfl rfl
        refine ⟨(r₀ : DualNumber ℤ) :: tl', ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [natCast_mem_canonicalDigitSet_iff, hq_fst]
            exact hr₀_lt
          · exact htl'D x hmem
        · rw [evalDigits_cons, htl'eval, ← hυ_eq]

private lemma isNumberSystem_canonicalDigitSet_add_eps {a : ℤ} (ha : a ≤ -2) :
    IsNumberSystem ((a : DualNumber ℤ) + DualNumber.eps)
      (canonicalDigitSet ((a : DualNumber ℤ) + DualNumber.eps)) := by
  rw [isNumberSystem_iff]
  refine ⟨isCompleteResidueSystem_canonicalDigitSet_add_eps (by omega), fun υ ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_list_evalDigits ha υ
  exact exists_canonical_digits_of_measure ha (d.sum, υ.fst.natAbs, υ.snd.natAbs) υ d rfl hd

/-- Characterization of canonical number systems in the dual Gaussian integers `DualNumber ℤ`:
`(q, canonicalDigitSet q)` is a number system if and only if `q = a + ε` or `q = a - ε` for some
integer `a ≤ -2`. -/
theorem isNumberSystem_canonicalDigitSet_iff (q : DualNumber ℤ) :
    IsNumberSystem q (canonicalDigitSet q) ↔
      ∃ a : ℤ, a ≤ -2 ∧
        (q = (a : DualNumber ℤ) + DualNumber.eps ∨ q = (a : DualNumber ℤ) - DualNumber.eps) := by
  constructor
  · intro h
    have hq_snd_dvd : q.snd ∣ 1 := by
      obtain ⟨d, hdD, heval⟩ := h.exists_evalDigits DualNumber.eps
      have hd_snd : ∀ r ∈ d, r.snd = 0 := fun r hr ↦ (mem_canonicalDigitSet_iff.mp (hdD r hr)).2.2
      have hdvd := snd_dvd_snd_evalDigits_of_snd_eq_zero q hd_snd
      rwa [heval, snd_eps] at hdvd
    have hq_snd : q.snd = 1 ∨ q.snd = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hq_snd_dvd)
    have hq_neg : q.fst < 0 := by
      by_contra hge
      have hnonneg : 0 ≤ q.fst := le_of_not_gt hge
      obtain ⟨d, hdD, heval⟩ := h.exists_evalDigits (-1)
      have hfst_eval : (evalDigits q d).fst =
          evalDigits q.fst (d.map TrivSqZeroExt.fst) :=
        map_evalDigits (TrivSqZeroExt.fstHom ℤ ℤ ℤ) q d
      have hd_nonneg : ∀ x ∈ d.map TrivSqZeroExt.fst, 0 ≤ x := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact (mem_canonicalDigitSet_iff.mp (hdD r hr)).1
      have hres_nonneg : 0 ≤ (evalDigits q d).fst := by
        rw [hfst_eval]
        exact evalDigits_fst_nonneg_of_nonneg hnonneg hd_nonneg
      rw [heval] at hres_nonneg
      simp at hres_nonneg
    have hq_ne_neg_one : q.fst ≠ -1 := by
      intro h1
      have hsing : canonicalDigitSet q = {0} := canonicalDigitSet_of_fst_eq_neg_one h1
      rw [hsing] at h
      exact not_isNumberSystem_singleton_zero q h
    have hq_le : q.fst ≤ -2 := by omega
    refine ⟨q.fst, hq_le, ?_⟩
    rcases hq_snd with hs1 | hsm1
    · left
      ext <;> simp [hs1]
    · right
      ext <;> simp [hsm1]
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact isNumberSystem_canonicalDigitSet_add_eps ha
    · let e : DualNumber ℤ ≃+* DualNumber ℤ := (DualNumber.conjAlgEquiv ℤ ℤ).toRingEquiv
      have he_q :
          e ((a : DualNumber ℤ) + DualNumber.eps) = (a : DualNumber ℤ) - DualNumber.eps := by
        ext <;> simp [e, sub_eq_add_neg]
      have he_D : e '' canonicalDigitSet ((a : DualNumber ℤ) + DualNumber.eps) =
          canonicalDigitSet ((a : DualNumber ℤ) - DualNumber.eps) := by
        have hconj : DualNumber.conj ((a : DualNumber ℤ) + DualNumber.eps) =
            (a : DualNumber ℤ) - DualNumber.eps := by
          ext <;> simp [sub_eq_add_neg]
        rw [show e = (DualNumber.conjAlgEquiv ℤ ℤ).toRingEquiv from rfl,
          image_conjAlgEquiv_canonicalDigitSet, hconj]
      rw [← he_D, ← he_q, IsNumberSystem.map_ringEquiv e]
      exact isNumberSystem_canonicalDigitSet_add_eps ha

/-- Every dual Gaussian integer `α : DualNumber ℤ` admits a unique trailing-zero-free
digit representation in `canonicalDigitSet q` whenever `(q, canonicalDigitSet q)` is a
number system. -/
theorem existsUnique_evalDigits_canonicalDigitSet {q : DualNumber ℤ}
    (hq : IsNumberSystem q (canonicalDigitSet q)) (α : DualNumber ℤ) :
    ∃! d : List (DualNumber ℤ),
      (∀ r ∈ d, r ∈ canonicalDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = α := by
  have hq_fst : q.fst ≠ 0 := fun h0 ↦
    not_isNumberSystem_empty q (canonicalDigitSet_of_fst_eq_zero h0 ▸ hq)
  have hreg : IsRegular q :=
    isRegular_iff_mem_nonZeroDivisors.mpr (DualNumber.mem_nonZeroDivisors_iff.mpr hq_fst)
  exact hq.existsUnique_evalDigits hreg (zero_mem_canonicalDigitSet_iff.mpr hq_fst) α

/-- Characterization of canonical number systems in the embedded dual Gaussian integers
`dualGaussianSubring ≤ DualNumber ℝ`. -/
theorem isNumberSystem_gaussianSubringCanonicalDigitSet_iff (q : dualGaussianSubring) :
    IsNumberSystem q (gaussianSubringCanonicalDigitSet q) ↔
      ∃ a : ℤ, a ≤ -2 ∧
        ((q : DualNumber ℝ) = (a : DualNumber ℝ) + DualNumber.eps ∨
          (q : DualNumber ℝ) = (a : DualNumber ℝ) - DualNumber.eps) := by
  have hq : dualNumberIntEquivGaussian (dualNumberIntEquivGaussian.symm q) = q :=
    dualNumberIntEquivGaussian.apply_symm_apply q
  have hiff : IsNumberSystem q (gaussianSubringCanonicalDigitSet q) ↔
      IsNumberSystem (dualNumberIntEquivGaussian.symm q)
        (canonicalDigitSet (dualNumberIntEquivGaussian.symm q)) := by
    rw [← IsNumberSystem.map_ringEquiv dualNumberIntEquivGaussian, hq,
      gaussianSubringCanonicalDigitSet_def]
  rw [hiff, isNumberSystem_canonicalDigitSet_iff]
  constructor
  · rintro ⟨a, ha, hsymm | hsymm⟩
    · refine ⟨a, ha, Or.inl ?_⟩
      have h1 := congrArg (fun x : DualNumber ℤ ↦ (dualNumberIntEquivGaussian x : DualNumber ℝ))
        hsymm
      have h2 : (dualNumberIntEquivGaussian (dualNumberIntEquivGaussian.symm q) : DualNumber ℝ) =
          (q : DualNumber ℝ) := by rw [hq]
      simpa only [h2, map_add, Subring.coe_add, coe_dualNumberIntEquivGaussian_apply,
        castDualNumberIntRingHom_intCast, castDualNumberIntRingHom_eps] using h1
    · refine ⟨a, ha, Or.inr ?_⟩
      have h1 := congrArg (fun x : DualNumber ℤ ↦ (dualNumberIntEquivGaussian x : DualNumber ℝ))
        hsymm
      have h2 : (dualNumberIntEquivGaussian (dualNumberIntEquivGaussian.symm q) : DualNumber ℝ) =
          (q : DualNumber ℝ) := by rw [hq]
      simpa only [h2, map_sub, AddSubgroupClass.coe_sub, coe_dualNumberIntEquivGaussian_apply,
        castDualNumberIntRingHom_intCast, castDualNumberIntRingHom_eps] using h1
  · rintro ⟨a, ha, hreal | hreal⟩
    · refine ⟨a, ha, Or.inl (dualNumberIntEquivGaussian.injective (Subtype.ext ?_))⟩
      simpa only [hq, map_add, Subring.coe_add, coe_dualNumberIntEquivGaussian_apply,
        castDualNumberIntRingHom_intCast, castDualNumberIntRingHom_eps] using hreal
    · refine ⟨a, ha, Or.inr (dualNumberIntEquivGaussian.injective (Subtype.ext ?_))⟩
      simpa only [hq, map_sub, AddSubgroupClass.coe_sub, coe_dualNumberIntEquivGaussian_apply,
        castDualNumberIntRingHom_intCast, castDualNumberIntRingHom_eps] using hreal

/-- Every element `α : dualGaussianSubring` admits a unique trailing-zero-free digit
representation in `gaussianSubringCanonicalDigitSet q` whenever
`(q, gaussianSubringCanonicalDigitSet q)` is a number system. -/
theorem existsUnique_evalDigits_gaussianSubringCanonicalDigitSet {q : dualGaussianSubring}
    (hq : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) (α : dualGaussianSubring) :
    ∃! d : List dualGaussianSubring,
      (∀ r ∈ d, r ∈ gaussianSubringCanonicalDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = α := by
  let q' : DualNumber ℤ := dualNumberIntEquivGaussian.symm q
  have hqq' : dualNumberIntEquivGaussian q' = q := dualNumberIntEquivGaussian.apply_symm_apply q
  have hq' : IsNumberSystem q' (canonicalDigitSet q') := by
    rw [← IsNumberSystem.map_ringEquiv dualNumberIntEquivGaussian, hqq',
      ← gaussianSubringCanonicalDigitSet_def]
    exact hq
  have hq'_fst : q'.fst ≠ 0 := fun h0 ↦
    not_isNumberSystem_empty q' (canonicalDigitSet_of_fst_eq_zero h0 ▸ hq')
  have hreg' : IsRegular q' :=
    isRegular_iff_mem_nonZeroDivisors.mpr (DualNumber.mem_nonZeroDivisors_iff.mpr hq'_fst)
  have hreg : IsRegular q := by
    have hleft : IsLeftRegular q := fun x y hxy ↦ dualNumberIntEquivGaussian.symm.injective <|
      hreg'.left (by simpa only [map_mul] using congrArg dualNumberIntEquivGaussian.symm hxy)
    exact ⟨hleft, fun x y hxy ↦ hleft (by simpa only [mul_comm] using hxy)⟩
  have h0 : (0 : dualGaussianSubring) ∈ gaussianSubringCanonicalDigitSet q := by
    rw [mem_gaussianSubringCanonicalDigitSet_iff, map_zero]
    exact zero_mem_canonicalDigitSet_iff.mpr hq'_fst
  exact hq.existsUnique_evalDigits hreg h0 α

/-- Non-vacuity benchmark: `-2 + ε` with digit set `{0, 1, 2, 3}` is a canonical number system
in `DualNumber ℤ`. -/
theorem isNumberSystem_canonicalDigitSet_neg_two_add_eps :
    IsNumberSystem ((-2 : DualNumber ℤ) + DualNumber.eps)
      (canonicalDigitSet ((-2 : DualNumber ℤ) + DualNumber.eps)) := by
  rw [isNumberSystem_canonicalDigitSet_iff]
  exact ⟨-2, le_rfl, Or.inl (by norm_cast)⟩

/-- Boundary non-example: `-1 + ε` with digit set `{0}` is not a number system in
`DualNumber ℤ`. -/
theorem not_isNumberSystem_canonicalDigitSet_neg_one_add_eps :
    ¬ IsNumberSystem ((-1 : DualNumber ℤ) + DualNumber.eps)
      (canonicalDigitSet ((-1 : DualNumber ℤ) + DualNumber.eps)) := by
  rw [isNumberSystem_canonicalDigitSet_iff]
  rintro ⟨a, ha, h | h⟩
  · have hfst := congrArg fst h
    simp only [fst_add, fst_neg, fst_one, fst_eps, add_zero, fst_intCast, Int.cast_id] at hfst
    omega
  · have hsnd := congrArg snd h
    simp only [snd_add, snd_neg, snd_one, snd_eps, neg_zero, zero_add, snd_sub, snd_intCast]
      at hsnd
    omega

end Papers.arxiv_2207_00355.Dual
