module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.ArmLegStatistics

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Slope Statistics $\mathrm{crit}^\pm$, $\mathrm{mid}$ and Buryak–Feigin–Nakajima Specialization

Formalizes Proposition 3.5 (§3.2) and §3.3 of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): the boundary-slope statistics
$\mathrm{crit}^+_{r/s, c}$, $\mathrm{crit}^-_{r/s, c}$, and $\mathrm{mid}_{r/s, c}$, sufficient
conditions for core-preserving bijections $I_{r, s, c}$ to imply equidistribution of $h^+_{r/s, c}$
and $h^-_{r/s, c}$, the Buryak–Feigin–Nakajima specialization when $r + s \mid c$
($\mathrm{mid}_{r/s, c} = 0$), and the sum-over-$c$-cores infinite product reduction via Glaisher's
theorem.

## Main declarations

- `critPlus`, `critMinus`, `midStat`, `critPlusRat`, `critMinusRat`, `critPlusRat_div`,
  `critMinusRat_div`, `hPlus_div_eq_midStat_add_critPlus`, `hMinus_div_eq_midStat_add_critMinus`:
  boundary-slope statistics and decompositions of $h^\pm_{r/s, c}$.
- `critPlus_eq_critMinus_of_bijection`, `hMinus_div_eq_hPlus_div_of_bijection`,
  `hPlus_div_eq_hMinus_div_of_bijection`,
  `sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div_of_bijection`,
  `sum_parCoreFinset_hPlus_eq_hMinus_of_bijections`: Proposition 3.5 bijection criteria.
- `midStat_eq_zero_of_add_dvd`, `hPlus_div_eq_critPlus_of_add_dvd`,
  `hMinus_div_eq_critMinus_of_add_dvd`: vanishing of `midStat` when $r + s \mid c$.
- `summable_isCore_card`, `multipliable_ite_dvd_inverse_one_sub_X_pow`,
  `tsum_isCore_card_mul_tprod_inverse_pow`, `tsum_youngDiagram_card_critPlus_of_parCore`,
  `hPlus_and_midStat_witness`: sum-over-$c$-cores generating function and full-partition
  Buryak–Feigin–Nakajima product reduction.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§3.2–3.3)

- Unlabelled Def (1111–1116) & Prop `bijection properties` (1120–1155, eqs. `leftrearrange`,
  `midequiv`): `critPlus`, `critMinus`, `midStat`, `critPlusRat`, `critMinusRat`,
  `critPlusRat_div`, `critMinusRat_div`, `hPlus_div_eq_midStat_add_critPlus`,
  `hMinus_div_eq_midStat_add_critMinus`, `critPlus_eq_critMinus_of_bijection`,
  `hMinus_div_eq_hPlus_div_of_bijection`, `hPlus_div_eq_hMinus_div_of_bijection`,
  `sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div_of_bijection`,
  `sum_parCoreFinset_hPlus_eq_hMinus_of_bijections`.
- §3.3 Buryak–Feigin–Nakajima specialization & core-sum reduction (1157–1182):
  `midStat_eq_zero_of_add_dvd`, `hPlus_div_eq_critPlus_of_add_dvd`,
  `hMinus_div_eq_critMinus_of_add_dvd`, `summable_isCore_card`,
  `multipliable_ite_dvd_inverse_one_sub_X_pow`, `tsum_isCore_card_mul_tprod_inverse_pow`,
  `tsum_youngDiagram_card_critPlus_of_parCore`, `hPlus_and_midStat_witness`.

## Formalization notes
None.
-/

public section
open PowerSeries
open scoped BigOperators ENNReal Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### Boundary-slope statistics $\mathrm{crit}^+$, $\mathrm{crit}^-$, $\mathrm{mid}$ and the
bijection criterion -/

/-- Number of boxes $\mathrm{crit}^+_{r/s, c}(\lambda)$ in `lam` with hook length divisible by `c`
satisfying $s \cdot a(\square) = r \cdot (l(\square) + 1)$. -/
def critPlus (r s c : ℕ) (lam : YoungDiagram) : ℕ :=
  #{b ∈ lam.cells | c ∣ lam.hookLength b ∧ s * lam.armLength b = r * (lam.legLength b + 1)}

theorem critPlus_def (r s c : ℕ) (lam : YoungDiagram) :
    critPlus r s c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧ s * lam.armLength b = r * (lam.legLength b + 1)} :=
  by rfl
@[simp, grind =] theorem critPlus_bot (r s c : ℕ) : critPlus r s c (⊥ : YoungDiagram) = 0 := by
  simp [critPlus_def]

/-- Number of boxes $\mathrm{crit}^-_{r/s, c}(\lambda)$ in `lam` with hook length divisible by `c`
satisfying $s \cdot (a(\square) + 1) = r \cdot l(\square)$. -/
def critMinus (r s c : ℕ) (lam : YoungDiagram) : ℕ :=
  #{b ∈ lam.cells | c ∣ lam.hookLength b ∧ s * (lam.armLength b + 1) = r * lam.legLength b}

theorem critMinus_def (r s c : ℕ) (lam : YoungDiagram) :
    critMinus r s c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧ s * (lam.armLength b + 1) = r * lam.legLength b} :=
  by rfl
@[simp, grind =] theorem critMinus_bot (r s c : ℕ) : critMinus r s c (⊥ : YoungDiagram) = 0 := by
  simp [critMinus_def]

/-- Number of boxes $\mathrm{mid}_{r/s, c}(\lambda)$ in `lam` with hook length divisible by `c`
satisfying $-s < s \cdot a(\square) - r \cdot l(\square) < r$. -/
def midStat (r s c : ℕ) (lam : YoungDiagram) : ℕ :=
  #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
    -(s : ℤ) < (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b ∧
    (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b < (r : ℤ)}

theorem midStat_def (r s c : ℕ) (lam : YoungDiagram) :
    midStat r s c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        -(s : ℤ) < (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b ∧
        (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b < (r : ℤ)} := by rfl
@[simp, grind =] theorem midStat_bot (r s c : ℕ) : midStat r s c (⊥ : YoungDiagram) = 0 := by
  simp [midStat_def]

/-- Transposition swaps `(r, s)` and exchanges `critPlus` with `critMinus`. -/
@[simp, grind =] theorem critPlus_transpose (r s c : ℕ) (lam : YoungDiagram) :
    critPlus r s c lam.transpose = critMinus s r c lam := by
  rw [critPlus_def, critMinus_def, ← Finset.card_map (Equiv.prodComm ℕ ℕ).toEmbedding]
  congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
    mem_cells, mem_transpose, hookLength_transpose, armLength_transpose, legLength_transpose,
    Prod.swap_swap, eq_comm]

/-- Transposition swaps `(r, s)` and exchanges `critMinus` with `critPlus`. -/
@[simp, grind =] theorem critMinus_transpose (r s c : ℕ) (lam : YoungDiagram) :
    critMinus r s c lam.transpose = critPlus s r c lam := by
  rw [← critPlus_transpose, transpose_transpose]

/-- Transposition swaps `(r, s)` in `midStat`. -/
@[simp, grind =] theorem midStat_transpose (r s c : ℕ) (lam : YoungDiagram) :
    midStat r s c lam.transpose = midStat s r c lam := by
  rw [midStat_def, midStat_def, ← Finset.card_map (Equiv.prodComm ℕ ℕ).toEmbedding]
  congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
    mem_cells, mem_transpose, hookLength_transpose, armLength_transpose, legLength_transpose,
    Prod.swap_swap]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Rational-indexed statistic $\mathrm{crit}^+_{x, c}(\lambda)$ counting boxes `b ∈ lam.cells`
with `c ∣ lam.hookLength b` and `(lam.armLength b : ℚ) / (lam.legLength b + 1 : ℚ) = x`. -/
def critPlusRat (x : ℚ) (c : ℕ) (lam : YoungDiagram) : ℕ :=
  #{b ∈ lam.cells | c ∣ lam.hookLength b ∧ (lam.armLength b : ℚ) / (lam.legLength b + 1 : ℚ) = x}

theorem critPlusRat_def (x : ℚ) (c : ℕ) (lam : YoungDiagram) :
    critPlusRat x c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        (lam.armLength b : ℚ) / (lam.legLength b + 1 : ℚ) = x} := by rfl
@[simp, grind =] theorem critPlusRat_bot (x : ℚ) (c : ℕ) :
    critPlusRat x c (⊥ : YoungDiagram) = 0 := by simp [critPlusRat_def]

/-- Rational-indexed statistic $\mathrm{crit}^-_{x, c}(\lambda)$ counting boxes `b ∈ lam.cells`
with `c ∣ lam.hookLength b`, `0 < lam.legLength b` (guarding zero denominator, which represents
`+∞`), and `(lam.armLength b + 1 : ℚ) / (lam.legLength b : ℚ) = x`. -/
def critMinusRat (x : ℚ) (c : ℕ) (lam : YoungDiagram) : ℕ :=
  #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
    0 < lam.legLength b ∧ (lam.armLength b + 1 : ℚ) / (lam.legLength b : ℚ) = x}

theorem critMinusRat_def (x : ℚ) (c : ℕ) (lam : YoungDiagram) :
    critMinusRat x c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        0 < lam.legLength b ∧ (lam.armLength b + 1 : ℚ) / (lam.legLength b : ℚ) = x} := by rfl
@[simp, grind =] theorem critMinusRat_bot (x : ℚ) (c : ℕ) :
    critMinusRat x c (⊥ : YoungDiagram) = 0 := by simp [critMinusRat_def]

/-- For `0 < s` (and any `r : ℕ`, in particular `0 < r`), `critPlusRat ((r : ℚ) / s) c` agrees with
`critPlus r s c`. -/
theorem critPlusRat_div {r s : ℕ} (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) :
    critPlusRat ((r : ℚ) / s) c lam = critPlus r s c lam := by
  rw [critPlusRat_def, critPlus_def]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ and_congr_right fun _ ↦ ?_)
  rw [div_eq_div_iff (by positivity) (Nat.cast_ne_zero.mpr hs.ne'), mul_comm (lam.armLength b : ℚ)]
  exact_mod_cast Iff.rfl

/-- For `0 < s` (and any `r : ℕ`, in particular `0 < r`), `critMinusRat ((r : ℚ) / s) c` agrees
with `critMinus r s c`. -/
theorem critMinusRat_div {r s : ℕ} (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) :
    critMinusRat ((r : ℚ) / s) c lam = critMinus r s c lam := by
  rw [critMinusRat_def, critMinus_def]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ and_congr_right fun _ ↦ ?_)
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  refine ⟨fun ⟨hl, heq⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hl.ne') hs0,
      mul_comm ((lam.armLength b : ℚ) + 1)] at heq
    exact_mod_cast heq
  · have hl : 0 < lam.legLength b := Nat.pos_of_ne_zero fun h0 ↦
      (Nat.mul_pos hs (Nat.succ_pos _)).ne' (by rwa [h0, mul_zero] at heq)
    refine ⟨hl, ?_⟩
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hl.ne') hs0, mul_comm ((lam.armLength b : ℚ) + 1)]
    exact_mod_cast heq

/-- For `0 ≤ q`, `critPlusRat q c` equals `critPlus q.num.natAbs q.den c`. -/
theorem critPlusRat_eq_critPlus {q : ℚ} (hq : 0 ≤ q) (c : ℕ) (lam : YoungDiagram) :
    critPlusRat q c lam = critPlus q.num.natAbs q.den c lam := by
  have hnum : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, hnum, Int.cast_natCast]
  conv_lhs => rw [hq_eq, critPlusRat_div q.den_pos]

/-- For `0 ≤ q`, `critMinusRat q c` equals `critMinus q.num.natAbs q.den c`. -/
theorem critMinusRat_eq_critMinus {q : ℚ} (hq : 0 ≤ q) (c : ℕ) (lam : YoungDiagram) :
    critMinusRat q c lam = critMinus q.num.natAbs q.den c lam := by
  have hnum : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, hnum, Int.cast_natCast]
  conv_lhs => rw [hq_eq, critMinusRat_div q.den_pos]

/-- Exact decomposition $h^+_{r/s, c}(\lambda) = \mathrm{mid}_{r/s, c}(\lambda) +
\mathrm{crit}^+_{r/s, c}(\lambda)$ for `0 < s` (and any `r : ℕ`). -/
theorem hPlus_div_eq_midStat_add_critPlus {r s : ℕ} (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) :
    hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam = midStat r s c lam + critPlus r s c lam := by
  rw [hPlus_div_eq_card_filter hs, midStat_def, critPlus_def,
    ← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro b h1 h2
      obtain ⟨_, _, _, hlt⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp h2
      have heqZ : (s : ℤ) * lam.armLength b = (r : ℤ) * (lam.legLength b + 1) := by
        exact_mod_cast heq
      linarith)]
  congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hb, hdvd, hle, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hltZ : (r : ℤ) * lam.legLength b < (s : ℤ) * (lam.armLength b + 1) := by exact_mod_cast hlt
    rcases eq_or_lt_of_le hle with heq | hstrict
    · exact Or.inr ⟨hb, hdvd, heq⟩
    · have hstrictZ : (s : ℤ) * lam.armLength b < (r : ℤ) * (lam.legLength b + 1) := by
        exact_mod_cast hstrict
      exact Or.inl ⟨hb, hdvd, by linarith, by linarith⟩
  · rcases h with ⟨hb, hdvd, h1, h2⟩ | ⟨hb, hdvd, heq⟩
    · have hleZ : (s : ℤ) * lam.armLength b ≤ (r : ℤ) * (lam.legLength b + 1) := by linarith
      have hltZ : (r : ℤ) * lam.legLength b < (s : ℤ) * (lam.armLength b + 1) := by linarith
      exact ⟨hb, hdvd, by exact_mod_cast hleZ, by exact_mod_cast hltZ⟩
    · refine ⟨hb, hdvd, heq.le, ?_⟩
      have heq' : s * lam.armLength b = r * lam.legLength b + r := by rw [heq, mul_add, mul_one]
      have hs' : s * (lam.armLength b + 1) = s * lam.armLength b + s := by rw [mul_add, mul_one]
      omega

/-- Exact decomposition $h^-_{r/s, c}(\lambda) = \mathrm{mid}_{r/s, c}(\lambda) +
\mathrm{crit}^-_{r/s, c}(\lambda)$ for `0 < s` (and any `r : ℕ`). -/
theorem hMinus_div_eq_midStat_add_critMinus {r s : ℕ} (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) :
    hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam = midStat r s c lam + critMinus r s c lam := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hm : midStat 0 s c lam = 0 := by
      rw [midStat_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b _ ⟨_, _, hlt⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hlt
      exact (not_lt_of_ge (by positivity)) hlt
    have hc0 : critMinus 0 s c lam = 0 := by
      rw [critMinus_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b _ ⟨_, heq⟩; rw [zero_mul] at heq; exact (Nat.mul_pos hs (Nat.succ_pos _)).ne' heq
    simp [hm, hc0]
  · rw [hMinus_eq_hPlus_transpose_inv,
      ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top s)) (Or.inl (Nat.cast_ne_zero.mpr hs.ne')),
      hPlus_div_eq_midStat_add_critPlus hr, midStat_transpose, critPlus_transpose]

/-- If `I` preserves `critPlus + critMinus` and sends `critPlus` to `critMinus`, then `I` also
sends `critMinus` to `critPlus`. -/
theorem critPlus_eq_critMinus_of_bijection {r s c : ℕ} {μ : YoungDiagram}
    {I : {lam : YoungDiagram // IsCCoreOf c lam μ} ≃ {lam : YoungDiagram // IsCCoreOf c lam μ}}
    (hcritAdd : ∀ lam, critPlus r s c (I lam).1 + critMinus r s c (I lam).1 =
      critPlus r s c lam.1 + critMinus r s c lam.1)
    (hcritSwap : ∀ lam, critMinus r s c (I lam).1 = critPlus r s c lam.1)
    (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    critPlus r s c (I lam).1 = critMinus r s c lam.1 := by
  have h1 := hcritAdd lam; have h2 := hcritSwap lam; omega

/-- If `0 < s` and `I` preserves `midStat r s c` and satisfies
`(I lam).1.critMinus r s c = lam.1.critPlus r s c`, then
`(I lam).1.hMinus ((r : ℝ≥0∞) / s) c = lam.1.hPlus ((r : ℝ≥0∞) / s) c`. -/
theorem hMinus_div_eq_hPlus_div_of_bijection {r s : ℕ} (hs : 0 < s) {c : ℕ} {μ : YoungDiagram}
    {I : {lam : YoungDiagram // IsCCoreOf c lam μ} ≃ {lam : YoungDiagram // IsCCoreOf c lam μ}}
    (hmid : ∀ lam, midStat r s c (I lam).1 = midStat r s c lam.1)
    (hcritSwap : ∀ lam, critMinus r s c (I lam).1 = critPlus r s c lam.1)
    (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (I lam).1 =
      hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam.1 := by
  rw [hMinus_div_eq_midStat_add_critMinus hs, hPlus_div_eq_midStat_add_critPlus hs, hmid lam,
    hcritSwap lam]

/-- If `0 < s` and `I` preserves `midStat r s c` and `critPlus + critMinus` and satisfies
`(I lam).1.critMinus r s c = lam.1.critPlus r s c`, then
`(I lam).1.hPlus ((r : ℝ≥0∞) / s) c = lam.1.hMinus ((r : ℝ≥0∞) / s) c`. -/
theorem hPlus_div_eq_hMinus_div_of_bijection {r s : ℕ} (hs : 0 < s) {c : ℕ} {μ : YoungDiagram}
    {I : {lam : YoungDiagram // IsCCoreOf c lam μ} ≃ {lam : YoungDiagram // IsCCoreOf c lam μ}}
    (hmid : ∀ lam, midStat r s c (I lam).1 = midStat r s c lam.1)
    (hcritAdd : ∀ lam, critPlus r s c (I lam).1 + critMinus r s c (I lam).1 =
      critPlus r s c lam.1 + critMinus r s c lam.1)
    (hcritSwap : ∀ lam, critMinus r s c (I lam).1 = critPlus r s c lam.1)
    (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (I lam).1 =
      hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam.1 := by
  rw [hPlus_div_eq_midStat_add_critPlus hs, hMinus_div_eq_midStat_add_critMinus hs, hmid lam,
    critPlus_eq_critMinus_of_bijection hcritAdd hcritSwap lam]

/-- Fixed-`(r, s)` bijection criterion on $\mathrm{Par}^c_\mu$: if `0 < s` and a bijection
`I : {lam // lam.IsCCoreOf c μ} ≃ {lam // lam.IsCCoreOf c μ}` preserves size, `midStat r s c`, and
`critPlus + critMinus`, and maps `critPlus` to `critMinus`, then `I` exchanges both `critPlus` /
`critMinus` and `hPlus` / `hMinus` at `(r : ℝ≥0∞) / s`, and equidistributes `hPlus` and `hMinus`
over `parCoreFinset c μ n` for every `n : ℕ`. -/
theorem sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div_of_bijection {r s : ℕ} (hs : 0 < s) {c : ℕ}
    {μ : YoungDiagram}
    (I : {lam : YoungDiagram // IsCCoreOf c lam μ} ≃ {lam : YoungDiagram // IsCCoreOf c lam μ})
    (hcard : ∀ lam, (I lam).1.card = lam.1.card)
    (hmid : ∀ lam, midStat r s c (I lam).1 = midStat r s c lam.1)
    (hcritAdd : ∀ lam, critPlus r s c (I lam).1 + critMinus r s c (I lam).1 =
      critPlus r s c lam.1 + critMinus r s c lam.1)
    (hcritSwap : ∀ lam, critMinus r s c (I lam).1 = critPlus r s c lam.1) :
    (∀ lam, critPlus r s c (I lam).1 = critMinus r s c lam.1 ∧
        hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (I lam).1 =
          hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam.1 ∧
        hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (I lam).1 =
          hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam.1) ∧
      ∀ (n : ℕ) {S : Type*} [CommSemiring S] (t : S),
        ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) =
          ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) := by
  refine ⟨fun lam ↦ ⟨critPlus_eq_critMinus_of_bijection hcritAdd hcritSwap lam,
    hMinus_div_eq_hPlus_div_of_bijection hs hmid hcritSwap lam,
    hPlus_div_eq_hMinus_div_of_bijection hs hmid hcritAdd hcritSwap lam⟩, fun n S _ t ↦ ?_⟩
  refine Finset.sum_bij (fun lam hlam ↦ (I ⟨lam, (mem_parCoreFinset_iff.mp hlam).2⟩).1) ?_ ?_ ?_ ?_
  · intro lam hlam
    obtain ⟨hc_lam, hcore_lam⟩ := mem_parCoreFinset_iff.mp hlam
    exact mem_parCoreFinset_iff.mpr ⟨(hcard ⟨lam, hcore_lam⟩).trans hc_lam, (I ⟨lam, hcore_lam⟩).2⟩
  · exact fun _ _ _ _ heq ↦ congrArg Subtype.val (I.injective (Subtype.ext heq))
  · intro ν hν
    obtain ⟨hc_ν, hcore_ν⟩ := mem_parCoreFinset_iff.mp hν
    let lam₀ := I.symm ⟨ν, hcore_ν⟩
    have hc_lam₀ : lam₀.1.card = n := by
      have h := hcard lam₀; rw [I.apply_symm_apply] at h; exact h.symm.trans hc_ν
    exact ⟨lam₀.1, mem_parCoreFinset_iff.mpr ⟨hc_lam₀, lam₀.2⟩,
      congrArg Subtype.val (I.apply_symm_apply ⟨ν, hcore_ν⟩)⟩
  · intro lam hlam
    rw [hMinus_div_eq_hPlus_div_of_bijection hs hmid hcritSwap
      ⟨lam, (mem_parCoreFinset_iff.mp hlam).2⟩]

/-- **Bijection criterion for positive-rational equidistribution**: if for every pair of coprime
positive integers `(r, s)` there exists a size-preserving bijection `I` on $\mathrm{Par}^c_\mu$
preserving `midStat r s c` and `critPlus + critMinus` while sending `critPlus` to `critMinus`, then
$h^+_{q, c}$ and $h^-_{q, c}$ have identical distributions on `parCoreFinset c μ n` for all
positive rationals `q : ℚ` and all `n : ℕ`. -/
theorem sum_parCoreFinset_hPlus_eq_hMinus_of_bijections {c : ℕ} {μ : YoungDiagram}
    (hI : ∀ ⦃r s : ℕ⦄, 0 < r → 0 < s → Nat.Coprime r s →
      ∃ I : {lam : YoungDiagram // IsCCoreOf c lam μ} ≃
          {lam : YoungDiagram // IsCCoreOf c lam μ},
        (∀ lam, (I lam).1.card = lam.1.card) ∧
        (∀ lam, midStat r s c (I lam).1 = midStat r s c lam.1) ∧
        (∀ lam, critPlus r s c (I lam).1 + critMinus r s c (I lam).1 =
          critPlus r s c lam.1 + critMinus r s c lam.1) ∧
        (∀ lam, critMinus r s c (I lam).1 = critPlus r s c lam.1))
    {S : Type*} [CommSemiring S] (t : S) {q : ℚ} (hq : 0 < q) (n : ℕ) :
    ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam) := by
  obtain ⟨I, hcard, hmid, hcritAdd, hcritSwap⟩ :=
    hI (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne') q.den_pos q.reduced
  rw [ennreal_ofReal_ratCast_eq_div hq.le]
  exact (sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div_of_bijection q.den_pos I hcard hmid
    hcritAdd hcritSwap).2 n t

/-! ### Buryak–Feigin–Nakajima specialization ($r + s \mid c$) and sum over all $c$-cores -/

/-- When `r + s ∣ c`, no box of hook length divisible by `c` can satisfy
$-s < s a(\square) - r l(\square) < r$, so `lam.midStat r s c = 0` for every Young diagram `lam`. -/
theorem midStat_eq_zero_of_add_dvd {r s c : ℕ} (hdvd : r + s ∣ c) (lam : YoungDiagram) :
    midStat r s c lam = 0 := by
  rw [midStat_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro b _ ⟨hch, hlow, hhigh⟩
  have hhook : lam.armLength b + lam.legLength b + 1 = lam.hookLength b :=
    (lam.hookLength_def b).symm
  have hlowN : (r + s) * lam.legLength b < s * lam.hookLength b := by
    have hZ : ((r : ℤ) + (s : ℤ)) * lam.legLength b <
        (s : ℤ) * (lam.armLength b + lam.legLength b + 1) := by linarith
    rw [← hhook]; exact_mod_cast hZ
  have hhighN : s * lam.hookLength b < (r + s) * (lam.legLength b + 1) := by
    have hZ : (s : ℤ) * (lam.armLength b + lam.legLength b + 1) <
        ((r : ℤ) + (s : ℤ)) * (lam.legLength b + 1) := by linarith
    rw [← hhook]; exact_mod_cast hZ
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_right (dvd_trans hdvd hch) s
  rw [hk] at hlowN hhighN
  rcases Nat.eq_zero_or_pos (r + s) with h0 | _
  · simp [h0] at hlowN
  · have := Nat.lt_of_mul_lt_mul_left hlowN; have := Nat.lt_of_mul_lt_mul_left hhighN; omega

/-- When `0 < s` and `r + s ∣ c`, $h^+_{r/s, c}(\lambda) = \mathrm{crit}^+_{r/s, c}(\lambda)$. -/
theorem hPlus_div_eq_critPlus_of_add_dvd {r s c : ℕ} (hs : 0 < s) (hdvd : r + s ∣ c)
    (lam : YoungDiagram) :
    hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam = critPlus r s c lam := by
  rw [hPlus_div_eq_midStat_add_critPlus hs, midStat_eq_zero_of_add_dvd hdvd, zero_add]

/-- When `0 < s` and `r + s ∣ c`, $h^-_{r/s, c}(\lambda) = \mathrm{crit}^-_{r/s, c}(\lambda)$. -/
theorem hMinus_div_eq_critMinus_of_add_dvd {r s c : ℕ} (hs : 0 < s) (hdvd : r + s ∣ c)
    (lam : YoungDiagram) :
    hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam = critMinus r s c lam := by
  rw [hMinus_div_eq_midStat_add_critMinus hs, midStat_eq_zero_of_add_dvd hdvd, zero_add]

private noncomputable def isCoreFinset (c n : ℕ) : Finset YoungDiagram :=
  ((Finset.univ : Finset n.Partition).filter fun p ↦ (ofPartition p).IsCore c).map
    ⟨ofPartition, ofPartition_injective⟩

private theorem mem_isCoreFinset_iff {c n : ℕ} {μ : YoungDiagram} :
    μ ∈ isCoreFinset c n ↔ μ.card = n ∧ μ.IsCore c := by
  simp only [isCoreFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨p, hcore, hp⟩ ↦ ⟨hp ▸ card_ofPartition p, hp ▸ hcore⟩,
    fun ⟨hcard, hcore⟩ ↦ ⟨μ.toPartition hcard, ?_, ofPartition_toPartition hcard⟩⟩
  rwa [ofPartition_toPartition hcard]

private theorem sum_partitions_eq_sum_range_isCoreFinset {R : Type*} [AddCommMonoid R]
    {c : ℕ} (hc : 0 < c) (n : ℕ) (w : YoungDiagram → R) :
    (∑ p : n.Partition, w (ofPartition p)) =
      ∑ k ∈ Finset.range (n + 1), ∑ μ ∈ isCoreFinset c k, ∑ lam ∈ parCoreFinset c μ n, w lam := by
  classical
  let coresLe : Finset YoungDiagram := (Finset.range (n + 1)).biUnion (isCoreFinset c)
  have hmem_coresLe : ∀ {μ : YoungDiagram}, μ ∈ coresLe ↔ μ.card ≤ n ∧ μ.IsCore c := fun {μ} ↦ by
    simp only [coresLe, Finset.mem_biUnion, Finset.mem_range, mem_isCoreFinset_iff]
    exact ⟨fun ⟨_, _, hcard, hcore⟩ ↦ ⟨by omega, hcore⟩,
      fun ⟨hle, hcore⟩ ↦ ⟨μ.card, by omega, rfl, hcore⟩⟩
  let allDiag : Finset YoungDiagram :=
    (Finset.univ : Finset n.Partition).map ⟨ofPartition, ofPartition_injective⟩
  have hlhs : (∑ p : n.Partition, w (ofPartition p)) = ∑ lam ∈ allDiag, w lam :=
    (Finset.sum_map (Finset.univ : Finset n.Partition) ⟨ofPartition, ofPartition_injective⟩ w).symm
  have hbi : allDiag = coresLe.biUnion (fun μ ↦ parCoreFinset c μ n) := by
    ext lam
    simp only [allDiag, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_biUnion, hmem_coresLe, mem_parCoreFinset_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨_, _, hcard, _⟩ ↦
      ⟨lam.toPartition hcard, ofPartition_toPartition hcard⟩⟩
    have hcard : lam.card = n := hp ▸ card_ofPartition p
    have hcore_rel : IsCCoreOf c lam (cCore c lam) := isCCoreOf_cCore c lam
    have hle : (cCore c lam).card ≤ n := by
      have := card_eq_card_core_add_mul_sum_cQuotient hc hcore_rel; omega
    exact ⟨cCore c lam, ⟨hle, isCore_cCore c lam⟩, hcard, hcore_rel⟩
  rw [hlhs, hbi, Finset.sum_biUnion (by
    intro μ₁ _ μ₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro lam h1 h2
    exact hne (((isCCoreOf_iff_eq_cCore c lam μ₁).mp (mem_parCoreFinset_iff.mp h1).2).trans
      ((isCCoreOf_iff_eq_cCore c lam μ₂).mp (mem_parCoreFinset_iff.mp h2).2).symm))]
  exact Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((mem_isCoreFinset_iff.mp h1).1.symm.trans (mem_isCoreFinset_iff.mp h2).1)

private theorem inverse_one_sub_X_pow_eq_expand {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    Ring.inverse (1 - (X : R⟦X⟧) ^ m) = expand m hm.ne' (PowerSeries.mk (1 : ℕ → R)) := by
  have h0 := congrArg (expand m hm.ne')
    (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : R))
  simp only [one_pow, map_mul, map_sub, map_one, expand_X, one_mul] at h0
  have hu := isUnit_one_sub_X_pow (R := R) hm
  exact hu.mul_right_cancel ((Ring.inverse_mul_cancel _ hu).trans h0.symm)

private theorem coeff_mk_isCoreFinset_mul {R : Type*} [CommRing R] (c : ℕ) (S : R⟦X⟧) (n : ℕ) :
    coeff n ((PowerSeries.mk fun k ↦ ∑ _ ∈ isCoreFinset c k, (1 : R)) * S) =
      ∑ k ∈ Finset.range (n + 1), ∑ μ ∈ isCoreFinset c k, coeff n ((X : R⟦X⟧) ^ μ.card * S) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (PowerSeries.mk fun k ↦ ∑ _ ∈ isCoreFinset c k, (1 : R)) * coeff j S) n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coeff_mk, Finset.sum_mul, one_mul]
  have hkn : n = (n - k) + k :=
    (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [(mem_isCoreFinset_iff.mp hμ).1]; conv_rhs => rw [hkn, coeff_X_pow_mul]

section CoreSeriesGuards
variable {R : Type*} [CommRing R] [TopologicalSpace R]

private theorem hasSum_isCore_card (c : ℕ) :
    HasSum (fun μ : {μ : YoungDiagram // μ.IsCore c} ↦ (X : R⟦X⟧) ^ μ.1.card)
      (PowerSeries.mk fun n ↦ ∑ _ ∈ isCoreFinset c n, (1 : R)) := by
  classical
  let fib (n : ℕ) : Finset {μ : YoungDiagram // μ.IsCore c} :=
    (isCoreFinset c n).subtype fun μ ↦ μ.IsCore c
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk]
  have hcoeff : ∀ μ : {μ : YoungDiagram // μ.IsCore c},
      coeff n ((X : R⟦X⟧) ^ μ.1.card) = if μ.1.card = n then (1 : R) else 0 := fun μ ↦ by
    rw [coeff_X_pow]; by_cases h : μ.1.card = n <;> simp [h, Ne.symm]
  simp_rw [hcoeff]
  have hsum : (∑ _ ∈ isCoreFinset c n, (1 : R)) =
      ∑ μ ∈ fib n, if μ.1.card = n then (1 : R) else 0 := by
    rw [← Finset.sum_subtype_of_mem (fun _ ↦ (1 : R))
      (fun _ hmem ↦ (mem_isCoreFinset_iff.mp hmem).2)]
    exact Finset.sum_congr rfl fun μ hμ ↦
      (ite_eq_left (mem_isCoreFinset_iff.mp (Finset.mem_subtype.mp hμ)).1).symm
  rw [hsum]
  exact hasSum_sum_of_ne_finset_zero fun μ hnot ↦ ite_eq_right fun hc ↦
    hnot (Finset.mem_subtype.mpr (mem_isCoreFinset_iff.mpr ⟨hc, μ.2⟩))

/-- Summability of `μ ↦ (X : R⟦X⟧) ^ μ.1.card` over all $c$-cores `{μ // μ.IsCore c}`. -/
theorem summable_isCore_card (c : ℕ) :
    Summable (fun μ : {μ : YoungDiagram // μ.IsCore c} ↦ (X : R⟦X⟧) ^ μ.1.card) :=
  (hasSum_isCore_card c).summable

/-- Multipliability of `i ↦ if c ∣ (i + 1) then 1 else Ring.inverse (1 - X ^ (i + 1))` in `R⟦X⟧`. -/
theorem multipliable_ite_dvd_inverse_one_sub_X_pow (c : ℕ) :
    Multipliable (fun i : ℕ ↦
      if c ∣ (i + 1) then (1 : R⟦X⟧) else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) := by
  have heq : (fun i : ℕ ↦
        if c ∣ (i + 1) then (1 : R⟦X⟧) else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) =
      fun i : ℕ ↦ expand (i + 1) i.succ_pos.ne'
        (if c ∣ (i + 1) then (1 : R⟦X⟧) else PowerSeries.mk (1 : ℕ → R)) := by
    funext i; split_ifs
    · exact (map_one _).symm
    · exact inverse_one_sub_X_pow_eq_expand i.succ_pos
  rw [heq]
  refine PowerSeries.multipliable_expand (m := fun i : ℕ ↦ ⟨i + 1, i.succ_pos⟩)
    (fun n ↦ (Finset.range n).finite_toSet.subset fun i hi ↦ ?_) (fun i ↦ by split_ifs <;> simp)
  simp only [Set.mem_ofPred_eq, PNat.mk_coe, Finset.mem_coe, Finset.mem_range] at hi ⊢; omega

end CoreSeriesGuards

section CoreProductReduction
variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] [IsTopologicalRing R]

private theorem tprod_ite_dvd_inverse_eq_mk_countRestricted {c : ℕ} (hc : 0 < c) :
    (∏' i : ℕ, if c ∣ (i + 1) then (1 : R⟦X⟧) else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.countRestricted n c) : R) := by
  have hgeom : ∀ i : ℕ, (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) =
      Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1)) := fun i ↦ by
    have hpow : (fun j : ℕ ↦ (X : R⟦X⟧) ^ ((i + 1) * j)) =
        fun j : ℕ ↦ ((X : R⟦X⟧) ^ (i + 1)) ^ j := funext fun j ↦ pow_mul X (i + 1) j
    rw [hpow]
    have hmul := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
      (f := (X : R⟦X⟧) ^ (i + 1)) (by simp)
    have hu := isUnit_one_sub_X_pow (R := R) i.succ_pos
    exact hu.mul_right_cancel (hmul.trans (Ring.inverse_mul_cancel _ hu).symm)
  have hfac : (fun i : ℕ ↦
        if c ∣ (i + 1) then (1 : R⟦X⟧) else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) =
      fun i : ℕ ↦ if ¬ c ∣ (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1 :=
    funext fun i ↦ by rw [ite_not, hgeom i]
  rw [hfac, ← Nat.Partition.powerSeriesMk_card_restricted_eq_tprod R (¬ c ∣ ·)]
  ext n; rw [coeff_mk, coeff_mk, Nat.Partition.card_restricted_eq_card_countRestricted n hc]

/-- Summing $q^{|\mu|} \prod_{i \ge 1} (1 - q^{i c})^{-(c - 1)}$ over all $c$-cores $\mu$ yields
$\prod_{i \ge 1, c \nmid i} (1 - q^i)^{-1}$ in `R⟦X⟧` (`q = X`, `0 < c`). -/
theorem tsum_isCore_card_mul_tprod_inverse_pow {c : ℕ} (hc : 0 < c) :
    (∑' μ : {μ : YoungDiagram // μ.IsCore c}, (X : R⟦X⟧) ^ μ.1.card) *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) =
      ∏' i : ℕ, if c ∣ (i + 1) then (1 : R⟦X⟧) else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1)) := by
  rw [tprod_ite_dvd_inverse_eq_mk_countRestricted hc, (hasSum_isCore_card c).tsum_eq]
  ext n
  have hall : (#(Nat.Partition.countRestricted n c) : R) =
      ∑ p : n.Partition, if IsCRestricted c (ofPartition p) then (1 : R) else 0 := by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine congrArg Nat.cast (congrArg Finset.card ?_); ext p
    simp [isCRestricted_ofPartition_iff hc p]
  rw [coeff_mk_isCoreFinset_mul, coeff_mk, hall,
    sum_partitions_eq_sum_range_isCoreFinset hc n
      (fun y ↦ if IsCRestricted c y then (1 : R) else 0)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hid := tsum_isCRestricted_parCore_card (R := R) hc (mem_isCoreFinset_iff.mp hμ).2
  rw [(hasSum_isCRestricted_parCore_card c μ).tsum_eq] at hid
  have hn := congrArg (coeff n) hid; rw [coeff_mk, Finset.sum_filter] at hn; exact hn.symm

/-- **Sum-over-all-$c$-cores generating function reduction**: over any Hausdorff topological
commutative ring `R`, for `0 < c`, `t : R`, and `r s : ℕ`, if for every $c$-core `μ` the
generating series of `critPlus r s c` over $\mathrm{Par}^c_\mu$ equals
$q^{|\mu|} \prod_{i \ge 1} (1 - q^{i c})^{-(c - 1)} \prod_{j \ge 1} (1 - q^{j c} t)^{-1}$, then
summing over all `lam : YoungDiagram` gives
$$\sum_{\lambda \in \mathrm{Par}} q^{|\lambda|} t^{\mathrm{crit}^+_{r/s, c}(\lambda)} =
  \left(\prod_{\substack{i \ge 1 \\ c \nmid i}} \frac{1}{1 - q^i}\right)
  \left(\prod_{i \ge 1} \frac{1}{1 - q^{i c} t}\right)$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_youngDiagram_card_critPlus_of_parCore {c : ℕ} (hc : 0 < c) (r s : ℕ) (t : R)
    (hcore : ∀ μ : YoungDiagram, μ.IsCore c →
      (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
          (X : R⟦X⟧) ^ lam.1.card * C (t ^ (critPlus r s c lam.1))) =
        (X : R⟦X⟧) ^ μ.card *
          (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
          (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t))) :
    (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (critPlus r s c lam))) =
      (∏' i : ℕ, if c ∣ (i + 1) then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏' i : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((i + 1) * c) * C t)) := by
  have hsum_eq : (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (critPlus r s c lam))) =
      (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (divCParts c lam))) := by
    rw [(hasSum_youngDiagram_card_mul_C (fun lam ↦ t ^ (critPlus r s c lam))).tsum_eq,
      (hasSum_youngDiagram_card_mul_C (fun lam ↦ t ^ (divCParts c lam))).tsum_eq]
    ext n
    rw [coeff_mk, coeff_mk,
      sum_partitions_eq_sum_range_isCoreFinset hc n (fun y ↦ t ^ (critPlus r s c y)),
      sum_partitions_eq_sum_range_isCoreFinset hc n (fun y ↦ t ^ (divCParts c y))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμ_core := (mem_isCoreFinset_iff.mp hμ).2
    have heq_series := (hcore μ hμ_core).trans (tsum_parCore_card_divCParts hc hμ_core t).symm
    rw [tsum_parCore_card_mul_C c μ (fun y ↦ t ^ (critPlus r s c y)),
      tsum_parCore_card_mul_C c μ (fun y ↦ t ^ (divCParts c y))] at heq_series
    simpa only [coeff_mk] using congrArg (coeff n) heq_series
  rw [hsum_eq, ← tsum_isCore_card_mul_tprod_inverse_pow hc, mul_assoc,
    (hasSum_youngDiagram_card_mul_C (fun lam ↦ t ^ (divCParts c lam))).tsum_eq,
    (hasSum_isCore_card c).tsum_eq]
  ext n
  rw [coeff_mk, sum_partitions_eq_sum_range_isCoreFinset hc n (fun y ↦ t ^ (divCParts c y)),
    coeff_mk_isCoreFinset_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hdiv := tsum_parCore_card_divCParts (R := R) hc (mem_isCoreFinset_iff.mp hμ).2 t
  rw [tsum_parCore_card_mul_C c μ (fun y ↦ t ^ (divCParts c y)), mul_assoc] at hdiv
  simpa only [coeff_mk] using congrArg (coeff n) hdiv

end CoreProductReduction

/-- Joint non-vacuity and hypothesis-sharpness witness on $\lambda = (6, 1)$ ($c = 2$):
`lam` has size `7`, nontrivial boundary-slope statistics `lam.critPlus 3 1 2 = 1`,
`lam.midStat 1 1 2 = 0` ($1 + 1 \mid 2$), `lam.midStat 2 1 2 = 1` (witnessing sharpness of
`r + s ∣ c` in `midStat_eq_zero_of_add_dvd` when $2 + 1 = 3 \nmid 2$), and `lam.hPlus 3 2 = 2`. -/
theorem hPlus_and_midStat_witness :
    let lam := ofRowLens [6, 1] (by decide)
    lam.card = 7 ∧ critPlus 3 1 2 lam = 1 ∧ midStat 1 1 2 lam = 0 ∧
      midStat 2 1 2 lam = 1 ∧ hPlus 3 2 lam = 2 := by
  dsimp only
  set lam := ofRowLens [6, 1] (by decide)
  have hrow0 : lam.rowLen 0 = 6 := by
    rw [← getD_rowLens, rowLens_ofRowLens_eq_self (by decide)]; rfl
  have hrow1 : lam.rowLen 1 = 1 := by
    rw [← getD_rowLens, rowLens_ofRowLens_eq_self (by decide)]; rfl
  have hrow_ge : ∀ i ≥ 2, lam.rowLen i = 0 := fun i hi ↦ by
    rw [← getD_rowLens, rowLens_ofRowLens_eq_self (by decide), List.getD_eq_default _ _ hi]
  have hrow : ∀ i, lam.rowLen i = if i = 0 then 6 else if i = 1 then 1 else 0 := fun i ↦ by
    rcases i with _ | _ | i
    · exact hrow0
    · exact hrow1
    · exact hrow_ge (i + 2) (by omega)
  have hcol : ∀ j, lam.colLen j = if j = 0 then 2 else if j < 6 then 1 else 0 := fun j ↦ by
    suffices ∀ i, i < lam.colLen j ↔ i < (if j = 0 then 2 else if j < 6 then 1 else 0) from
      le_antisymm (not_lt.mp fun h ↦ ((this _).mp h).false)
        (not_lt.mp fun h ↦ ((this _).mpr h).false)
    intro i; rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    rcases i with _ | _ | i
    · rw [hrow0]; split_ifs <;> omega
    · rw [hrow1]; split_ifs <;> omega
    · rw [hrow_ge (i + 2) (by omega)]; split_ifs <;> omega
  have hcells : lam.cells = {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0)} := by
    ext ⟨i, j⟩; rw [mem_cells, mem_iff_lt_rowLen]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases i with _ | _ | i
    · rw [hrow0]; omega
    · rw [hrow1]; omega
    · rw [hrow_ge (i + 2) (by omega)]; omega
  have hcard : lam.card = 7 := by change lam.cells.card = 7; rw [hcells]; decide
  have h3 : (3 : ℝ≥0∞) = (3 : ℕ) / (1 : ℕ) := by simp
  have hmid0 : midStat 1 1 2 lam = 0 := midStat_eq_zero_of_add_dvd ⟨1, rfl⟩ lam
  have hcrit : critPlus 3 1 2 lam = 1 := by
    rw [critPlus_def, hcells]; simp only [hookLength_def, armLength_def, legLength_def, hrow, hcol]
    decide
  have hmid2 : midStat 2 1 2 lam = 1 := by
    rw [midStat_def, hcells]; simp only [hookLength_def, armLength_def, legLength_def, hrow, hcol]
    decide
  have hhplus : hPlus 3 2 lam = 2 := by
    rw [h3, hPlus_div_eq_card_filter Nat.zero_lt_one, hcells]
    simp only [hookLength_def, armLength_def, legLength_def, hrow, hcol]; decide
  exact ⟨hcard, hcrit, hmid0, hmid2, hhplus⟩

end Papers.arxiv_2208_09310
end
