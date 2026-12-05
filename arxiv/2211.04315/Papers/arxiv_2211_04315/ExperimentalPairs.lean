module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04315.HigherOrderSearch

import Mathlib.Tactic.NormNum.Prime

/-!
# Verified Experimental Twin-Smooth Pairs

This module formalizes exact prime-power factorizations, bitlengths, `IsTwinSmooth` certificates,
order/Pell-solution verifications, and discrepancy counterexamples for the five large experimental
twin-smooth pairs reported in Subsections 3.1–3.3 of Jan Buzek, Junaid Hasan, Jason Liu, Michael
Naehrig, and Anthony Vigil, *"Finding twin smooth integers by solving Pell equations"*,
`arXiv:2211.04315v1`.

## Main declarations

* `Papers.arxiv_2211_04315.prodPrimePows`: product `∏ (p, e) ∈ facs, p ^ e`.
* `Papers.arxiv_2211_04315.twinSmoothExample245` and
  `Papers.arxiv_2211_04315.twinSmoothExample245_sixth_order`: `16759`-smooth, `245`-bit pair
  from the `n = 6` Algorithm 1 search (Section 3.1).
* `Papers.arxiv_2211_04315.twinSmoothExample260` and
  `Papers.arxiv_2211_04315.twinSmoothExample260_sixth_order`: `24551`-smooth, `260`-bit pair
  from the `n = 6` Algorithm 1 search and fundamental Pell solution `(2 * w + 1, 6)` (Section 3.1).
* `Papers.arxiv_2211_04315.twinSmoothExample215` and
  `Papers.arxiv_2211_04315.twinSmoothExample215_not_fundamental`: `19949`-smooth, `215`-bit pair
  and counterexample showing it is the `n = 2` square of a smaller positive solution rather than a
  fundamental Pell solution (Section 3.2).
* `Papers.arxiv_2211_04315.twinSmoothExample273` and
  `Papers.arxiv_2211_04315.twinSmoothExample273_sixth_solution`: `23603`-smooth, `273`-bit
  sixth-solution pair from the fundamental Pell solution `(2 * w + 1, 2)` (Section 3.2).
* `Papers.arxiv_2211_04315.twinSmoothExample201`: `29881`-smooth, `201`-bit pair (Section 3.3).
* `Papers.arxiv_2211_04315.twinSmoothExample201_pell_solution` and
  `Papers.arxiv_2211_04315.twinSmoothExample201_paper_delta_not_pell`: repaired Pell
  triple with `Δ = 2 * 3 * 5 * 13 * 113 * 227 * 14149 * 29881` and counterexample showing no
  integer `y` solves `(2m + 1)^2 - 2 * (13 * 113 * 14149 * 29881) * y^2 = 1`.

## Source correspondence

* `pell-twins.tex`:
  * Subsection 3.1 experimental pairs (lines 443–457): `twinSmoothExample245`,
    `twinSmoothExample245_sixth_order`, `twinSmoothExample260`, `twinSmoothExample260_sixth_order`.
  * Subsection 3.2 experimental pairs (lines 474–491): `twinSmoothExample215`,
    `twinSmoothExample215_not_fundamental`, `twinSmoothExample273`,
    `twinSmoothExample273_sixth_solution`.
  * Subsection 3.3 experimental pair (lines 507–511): `twinSmoothExample201`,
    `twinSmoothExample201_pell_solution`, `twinSmoothExample201_paper_delta_not_pell`.

## Formalization Notes

* In `arXiv:2211.04315v1` Subsection 3.2 (lines 474–480), the `215`-bit, `19949`-smooth pair
  `(m, m + 1)` is described as corresponding directly to a fundamental solution. In fact,
  `m + 1 = s^2` for `s = 227954815111823328041317970953481`, `w = (s - 1) / 2` is twin
  `19949`-smooth, and `a₁ = (s, 102577528527777807492960774)` solves `x^2 - 2Δy^2 = 1` with
  `a₁^2 = (2m + 1, y₂)` and `1 < a₁.x < (a₁^2).x`, so `(2m + 1, y₂)` is the second (`n = 2`)
  solution rather than fundamental (`twinSmoothExample215_not_fundamental`).
* In `arXiv:2211.04315v1` Subsection 3.3 (line 511), the `201`-bit, `29881`-smooth pair `m` is
  stated to correspond to `Δ = 13 * 113 * 14149 * 29881`, omitting the odd-exponent prime factors
  `2 * 3 * 5 * 227` of `2 * (m + 1)`. For the printed value, no integer `y` satisfies
  `(2m + 1)^2 - 2Δy^2 = 1` (`twinSmoothExample201_paper_delta_not_pell`), while the squarefree
  core `2 * 3 * 5 * 13 * 113 * 227 * 14149 * 29881` lies in `pellDeltaFinset 29881` and produces
  an explicit `29881`-smooth solution `y` (`twinSmoothExample201_pell_solution`).
-/

public section

namespace Papers.arxiv_2211_04315

/-- Product of prime powers `∏ (p, e) ∈ facs, p ^ e`. -/
def prodPrimePows (facs : List (ℕ × ℕ)) : ℕ :=
  (facs.map fun pe ↦ pe.1 ^ pe.2).prod

/-- Definitional equation for `prodPrimePows`. -/
theorem prodPrimePows_def (facs : List (ℕ × ℕ)) :
    prodPrimePows facs = (facs.map fun pe ↦ pe.1 ^ pe.2).prod := by
  rfl

/-- Any list of prime-power pairs `(p, e)` with all primes `p ≤ B` multiplies to a `B`-smooth
integer. -/
theorem isSmoothNat_prodPrimePows {B : ℕ} (facs : List (ℕ × ℕ))
    (hfacs : ∀ pe ∈ facs, pe.1.Prime ∧ pe.1 ≤ B) :
    IsSmoothNat B (prodPrimePows facs) := by
  induction facs with
  | nil => simpa [prodPrimePows_def] using isSmoothNat_one B
  | cons pe rest ih =>
    rcases hfacs pe List.mem_cons_self with ⟨hp, hpB⟩
    have hrest : IsSmoothNat B (prodPrimePows rest) :=
      ih fun q hq ↦ hfacs q (List.mem_cons_of_mem pe hq)
    simpa [prodPrimePows_def] using ((isSmoothNat_of_le hp.pos hpB).pow pe.2).mul hrest

/-- Combined verification helper for an experimental twin `B`-smooth pair `(m, m + 1)` with
`b`-bit `m` given explicit prime-power factorizations of `m` and `m + 1`. -/
theorem isTwinSmooth_and_bitLength_of_factors {B m b : ℕ}
    (f₁ f₂ : List (ℕ × ℕ)) (hm₁ : m = prodPrimePows f₁) (hm₂ : m + 1 = prodPrimePows f₂)
    (hf₁ : ∀ pe ∈ f₁, pe.1.Prime ∧ pe.1 ≤ B) (hf₂ : ∀ pe ∈ f₂, pe.1.Prime ∧ pe.1 ≤ B)
    (hlo : 2 ^ (b - 1) ≤ m) (hhi : m < 2 ^ b) :
    IsTwinSmooth B m ∧ bitLength m = b := by
  have hm_sm : IsSmoothNat B m := hm₁ ▸ isSmoothNat_prodPrimePows f₁ hf₁
  have hm1_sm : IsSmoothNat B (m + 1) := hm₂ ▸ isSmoothNat_prodPrimePows f₂ hf₂
  have hm_pos : 0 < m := isSmoothNat_pos hm_sm
  exact ⟨isTwinSmooth_iff_and.mpr ⟨hm_sm, hm1_sm⟩, (bitLength_eq_iff hm_pos).mpr ⟨hlo, hhi⟩⟩

/-- The `245`-bit, `16759`-smooth twin integer `m`. -/
def twinSmoothExample245M : ℕ :=
  44746808406030847930450201970587971020922341276429366152081686798603000000

/-- Verification of the `16759`-smooth, `245`-bit twin-smooth pair `(m, m + 1)`. -/
theorem twinSmoothExample245 :
    IsTwinSmooth 16759 twinSmoothExample245M ∧ bitLength twinSmoothExample245M = 245 :=
  isTwinSmooth_and_bitLength_of_factors
    [(2, 6), (3, 4), (5, 6), (7, 5), (11, 2), (13, 2), (41, 1), (43, 2), (53, 1), (97, 1),
      (241, 2), (337, 1), (509, 1), (673, 1), (4703, 2), (5981, 1), (9413, 2), (13669, 2),
      (16759, 2)]
    [(31, 2), (157, 4), (181, 2), (251, 2), (349, 2), (359, 2), (457, 2), (1427, 2), (2617, 2),
      (9109, 2), (9649, 2), (10253, 2)]
    (by norm_num [twinSmoothExample245M, prodPrimePows_def])
    (by norm_num [twinSmoothExample245M, prodPrimePows_def])
    (by simp only [List.forall_mem_cons]; norm_num)
    (by simp only [List.forall_mem_cons]; norm_num)
    (by norm_num [twinSmoothExample245M]) (by norm_num [twinSmoothExample245M])

/-- The `260`-bit, `24551`-smooth twin integer `m`. -/
def twinSmoothExample260M : ℕ :=
  1248045507865502270977250845951694434798578493856490782548653674169732908101560

/-- Verification of the `24551`-smooth, `260`-bit twin-smooth pair `(m, m + 1)`. -/
theorem twinSmoothExample260 :
    IsTwinSmooth 24551 twinSmoothExample260M ∧ bitLength twinSmoothExample260M = 260 :=
  isTwinSmooth_and_bitLength_of_factors
    [(2, 3), (3, 5), (5, 1), (7, 2), (17, 1), (19, 1), (29, 1), (31, 1), (43, 2), (53, 2),
      (149, 2), (211, 2), (227, 2), (233, 1), (827, 1), (919, 2), (2659, 1), (4723, 2),
      (6907, 2), (10831, 1), (16691, 2), (24551, 1)]
    [(11, 2), (13, 2), (23, 2), (71, 2), (107, 2), (263, 2), (587, 2), (1021, 2), (4297, 2),
      (6491, 2), (7309, 2), (8089, 2), (9049, 2), (19009, 2)]
    (by norm_num [twinSmoothExample260M, prodPrimePows_def])
    (by norm_num [twinSmoothExample260M, prodPrimePows_def])
    (by simp only [List.forall_mem_cons]; norm_num)
    (by simp only [List.forall_mem_cons]; norm_num)
    (by rw [show (260 - 1 : ℕ) = 256 + 3 by decide, pow_add]; norm_num [twinSmoothExample260M])
    (by rw [show (260 : ℕ) = 256 + 4 by decide, pow_add]; norm_num [twinSmoothExample260M])

/-- The `215`-bit, `19949`-smooth twin integer `m`. -/
def twinSmoothExample215M : ℕ :=
  51963397732665557125190357543988479960188331933248699616266017360

/-- Verification of the `19949`-smooth, `215`-bit twin-smooth pair `(m, m + 1)`. -/
theorem twinSmoothExample215 :
    IsTwinSmooth 19949 twinSmoothExample215M ∧ bitLength twinSmoothExample215M = 215 :=
  isTwinSmooth_and_bitLength_of_factors
    [(2, 4), (3, 5), (5, 1), (7, 1), (11, 2), (647, 1), (911, 1), (919, 2), (1103, 2),
      (2099, 2), (2203, 2), (2423, 2), (5279, 2), (8641, 2), (19949, 1)]
    [(19, 2), (23, 2), (47, 2), (277, 2), (359, 2), (419, 2), (541, 2), (887, 2), (1993, 2),
      (4549, 2), (4813, 2), (12721, 2)]
    (by norm_num [twinSmoothExample215M, prodPrimePows_def])
    (by norm_num [twinSmoothExample215M, prodPrimePows_def])
    (by simp only [List.forall_mem_cons]; norm_num)
    (by simp only [List.forall_mem_cons]; norm_num)
    (by norm_num [twinSmoothExample215M]) (by norm_num [twinSmoothExample215M])

/-- The `273`-bit, `23603`-smooth sixth-solution twin integer `m`. -/
def twinSmoothExample273M : ℕ :=
  13751398930221343029252446890555634360426232035770955214339102967231667741706727080

/-- Verification of the `23603`-smooth, `273`-bit sixth-solution twin-smooth pair `(m, m + 1)`. -/
theorem twinSmoothExample273 :
    IsTwinSmooth 23603 twinSmoothExample273M ∧ bitLength twinSmoothExample273M = 273 :=
  isTwinSmooth_and_bitLength_of_factors
    [(2, 3), (3, 5), (5, 1), (59, 1), (103, 2), (113, 2), (1697, 1), (2381, 1), (2383, 2),
      (2399, 2), (3623, 2), (4733, 1), (9151, 2), (10607, 2), (16267, 1), (18059, 2),
      (18289, 1), (23603, 1)]
    [(11, 4), (17, 2), (53, 2), (83, 2), (109, 2), (227, 2), (263, 2), (347, 2), (373, 2),
      (599, 2), (2341, 2), (7883, 2), (10223, 2), (10883, 2), (12511, 2)]
    (by norm_num [twinSmoothExample273M, prodPrimePows_def])
    (by norm_num [twinSmoothExample273M, prodPrimePows_def])
    (by simp only [List.forall_mem_cons]; norm_num)
    (by simp only [List.forall_mem_cons]; norm_num)
    (by rw [show (273 - 1 : ℕ) = 256 + 16 by decide, pow_add]; norm_num [twinSmoothExample273M])
    (by rw [show (273 : ℕ) = 256 + 17 by decide, pow_add]; norm_num [twinSmoothExample273M])

/-- The `201`-bit, `29881`-smooth twin integer `m`. -/
def twinSmoothExample201M : ℕ :=
  2317395102010090979961970844394697249269453177012017537196644

/-- The true squarefree Pell coefficient `Δ = 2 * 3 * 5 * 13 * 113 * 227 * 14149 * 29881`
corresponding to `twinSmoothExample201M`. -/
def twinSmoothExample201Delta : ℕ :=
  2 * 3 * 5 * 13 * 113 * 227 * 14149 * 29881

/-- The `29881`-smooth Pell `y`-coordinate corresponding to `twinSmoothExample201M`. -/
def twinSmoothExample201Y : ℕ :=
  50392997454657553325578981424623532760601212133557594

/-- Verification of the `29881`-smooth, `201`-bit twin-smooth pair `(m, m + 1)`. -/
theorem twinSmoothExample201 :
    IsTwinSmooth 29881 twinSmoothExample201M ∧ bitLength twinSmoothExample201M = 201 :=
  isTwinSmooth_and_bitLength_of_factors
    [(2, 2), (13, 1), (53, 2), (113, 1), (139, 2), (269, 2), (347, 2), (509, 4), (569, 2),
      (743, 2), (12823, 2), (14149, 1), (29881, 1)]
    [(3, 9), (5, 1), (23, 2), (43, 2), (167, 2), (179, 2), (227, 1), (349, 2), (613, 2),
      (661, 2), (2927, 2), (4099, 2), (6421, 2)]
    (by norm_num [twinSmoothExample201M, prodPrimePows_def])
    (by norm_num [twinSmoothExample201M, prodPrimePows_def])
    (by simp only [List.forall_mem_cons]; norm_num)
    (by simp only [List.forall_mem_cons]; norm_num)
    (by norm_num [twinSmoothExample201M]) (by norm_num [twinSmoothExample201M])

private theorem squarefree_prod_distinct_primes {ps : List ℕ} (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    rw [List.nodup_cons] at hnodup
    have hp : p.Prime := hprime p List.mem_cons_self
    have hqs : ∀ q ∈ qs, q.Prime := fun q hq ↦ hprime q (List.mem_cons_of_mem p hq)
    have hcop : Nat.Coprime p qs.prod :=
      Nat.coprime_list_prod_right_iff.mpr fun q hq ↦
        (Nat.coprime_primes hp (hqs q hq)).mpr (fun heq ↦ hnodup.1 (heq ▸ hq))
    rw [List.prod_cons, Nat.squarefree_mul hcop]
    exact ⟨hp.squarefree, ih hnodup.2 hqs⟩

private theorem mem_pellDeltaFinset_of_distinct_primes {B : ℕ} (ps : List ℕ)
    (hnodup : ps.Nodup) (hprime : ∀ p ∈ ps, p.Prime ∧ p ≤ B) (hne2 : ps.prod ≠ 2) :
    ps.prod ∈ pellDeltaFinset B := by
  refine mem_pellDeltaFinset.mpr ⟨squarefree_prod_distinct_primes hnodup
    (fun p hp ↦ (hprime p hp).1), ?_, hne2⟩
  have hprod : prodPrimePows (ps.map fun p ↦ (p, 1)) = ps.prod := by
    simp [prodPrimePows_def, Function.comp_def]
  rw [← hprod]
  exact isSmoothNat_prodPrimePows (ps.map fun p ↦ (p, 1)) (by simpa using hprime)

/-- Repaired Pell correspondence for the `201`-bit, `29881`-smooth pair:
`twinSmoothExample201Delta ∈ pellDeltaFinset 29881`, `IsSmoothNat 29881 twinSmoothExample201Y`,
`(2 * m + 1) ^ 2 - 2 * Δ * y ^ 2 = 1`, and `(Δ, 2 * m + 1, y) ∈ pellTwinTripleSet 29881`. -/
theorem twinSmoothExample201_pell_solution :
    twinSmoothExample201Delta ∈ pellDeltaFinset 29881 ∧
      IsSmoothNat 29881 twinSmoothExample201Y ∧
      (2 * (twinSmoothExample201M : ℤ) + 1) ^ 2 -
        2 * (twinSmoothExample201Delta : ℤ) * (twinSmoothExample201Y : ℤ) ^ 2 = 1 ∧
      (twinSmoothExample201Delta, 2 * twinSmoothExample201M + 1, twinSmoothExample201Y) ∈
        pellTwinTripleSet 29881 := by
  have hdelta_mem : twinSmoothExample201Delta ∈ pellDeltaFinset 29881 :=
    mem_pellDeltaFinset_of_distinct_primes [2, 3, 5, 13, 113, 227, 14149, 29881]
      (by decide) (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  have hy_sm : IsSmoothNat 29881 twinSmoothExample201Y :=
    isSmoothNat_prodPrimePows
      [(2, 1), (3, 4), (23, 1), (43, 1), (53, 1), (139, 1), (167, 1), (179, 1), (269, 1),
        (347, 1), (349, 1), (509, 2), (569, 1), (613, 1), (661, 1), (743, 1), (2927, 1),
        (4099, 1), (6421, 1), (12823, 1)]
      (by simp only [List.forall_mem_cons]; norm_num)
  have hpell : (2 * (twinSmoothExample201M : ℤ) + 1) ^ 2 -
      2 * (twinSmoothExample201Delta : ℤ) * (twinSmoothExample201Y : ℤ) ^ 2 = 1 := by
    norm_num [twinSmoothExample201M, twinSmoothExample201Delta, twinSmoothExample201Y]
  have htriple : (twinSmoothExample201Delta, 2 * twinSmoothExample201M + 1,
      twinSmoothExample201Y) ∈ pellTwinTripleSet 29881 :=
    mem_pellTwinTripleSet.mpr ⟨hdelta_mem, Nat.succ_pos _, hy_sm, by exact_mod_cast hpell⟩
  exact ⟨hdelta_mem, hy_sm, hpell, htriple⟩

private def twinSmoothExample201K : ℕ :=
  3 * 5 * 227 * (3 ^ 4 * 23 * 43 * 53 * 139 * 167 * 179 * 269 * 347 * 349 * 509 ^ 2 *
    569 * 613 * 661 * 743 * 2927 * 4099 * 6421 * 12823) ^ 2

private theorem twinSmoothExample201_hid :
    (2 * (twinSmoothExample201M : ℤ) + 1) ^ 2 - 1 =
      2 * ((13 * 113 * 14149 * 29881 : ℕ) : ℤ) * (8 * (twinSmoothExample201K : ℤ)) := by
  norm_num [twinSmoothExample201M, twinSmoothExample201K]

private theorem twinSmoothExample201_k_mod_two : twinSmoothExample201K % 2 = 1 := by
  norm_num [twinSmoothExample201K]

/-- Discrepancy witness for the `201`-bit, `29881`-smooth pair: the value
`Δ_paper = 13 * 113 * 14149 * 29881` lies in `pellDeltaFinset 29881`, yet
`(2 * m + 1) ^ 2 - 2 * Δ_paper * y ^ 2 = 1` has no integer solution `y`. -/
theorem twinSmoothExample201_paper_delta_not_pell :
    let deltaPaper : ℕ := 13 * 113 * 14149 * 29881
    deltaPaper ∈ pellDeltaFinset 29881 ∧
      ¬ ∃ y : ℤ, (2 * (twinSmoothExample201M : ℤ) + 1) ^ 2 -
        2 * (deltaPaper : ℤ) * y ^ 2 = 1 := by
  intro deltaPaper
  have hmem : deltaPaper ∈ pellDeltaFinset 29881 :=
    mem_pellDeltaFinset_of_distinct_primes [13, 113, 14149, 29881]
      (by decide) (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  refine ⟨hmem, ?_⟩
  rintro ⟨y, hy⟩
  have hid := twinSmoothExample201_hid
  have hy2 : y.natAbs ^ 2 = 8 * twinSmoothExample201K := by
    have hmul : 2 * (deltaPaper : ℤ) * y ^ 2 =
        2 * (deltaPaper : ℤ) * (8 * (twinSmoothExample201K : ℤ)) := by
      linear_combination -hy + hid
    have hy_z : y ^ 2 = 8 * (twinSmoothExample201K : ℤ) :=
      mul_left_cancel₀ (by decide : (2 * (deltaPaper : ℤ)) ≠ 0) hmul
    exact Int.ofNat.inj (by simpa [Int.natAbs_sq] using hy_z)
  have hk_odd := twinSmoothExample201_k_mod_two
  have hk0 : twinSmoothExample201K ≠ 0 := by omega
  have h2dvd : ¬ 2 ∣ twinSmoothExample201K := by omega
  have hfac := congrArg (fun n : ℕ ↦ n.factorization 2) hy2
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    show 8 * twinSmoothExample201K = 2 ^ 3 * twinSmoothExample201K by ring,
    Nat.factorization_mul (by decide) hk0, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h2dvd] at hfac
  omega

private theorem pellPolyP_six_eval (x : ℤ) :
    (pellPolyP 6).eval x = (2 * x ^ 2 - 1) * (16 * x ^ 4 - 16 * x ^ 2 + 1) := by
  rw [pellPolyP_six_eq]
  simp

private theorem pellPolyU_six_eval (x : ℤ) :
    (pellPolyU 6).eval x = 2 * x * (2 * x - 1) * (2 * x + 1) * (4 * x ^ 2 - 3) := by
  rw [pellPolyU_six_eq]
  simp

private theorem int_sq_mod_four_ne_three (x : ℤ) : x ^ 2 % 4 ≠ 3 := by
  have h : x ^ 2 % 4 = (x % 4 * (x % 4)) % 4 := by rw [sq, Int.mul_emod]
  rw [h]
  have h0 : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
  have h1 : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
  generalize hr : x % 4 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem int_sq_mod_eight_ne_seven (x : ℤ) : x ^ 2 % 8 ≠ 7 := by
  have h : x ^ 2 % 8 = (x % 8 * (x % 8)) % 8 := by rw [sq, Int.mul_emod]
  rw [h]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by decide)
  have h1 : x % 8 < 8 := Int.emod_lt_of_pos x (by decide)
  generalize hr : x % 8 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem int_sq_mod_seven_ne_three (x : ℤ) : x ^ 2 % 7 ≠ 3 := by
  have h : x ^ 2 % 7 = (x % 7 * (x % 7)) % 7 := by rw [sq, Int.mul_emod]
  rw [h]
  have h0 : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have h1 : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  generalize hr : x % 7 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem int_sq_mod_seven_ne_five (x : ℤ) : x ^ 2 % 7 ≠ 5 := by
  have h : x ^ 2 % 7 = (x % 7 * (x % 7)) % 7 := by rw [sq, Int.mul_emod]
  rw [h]
  have h0 : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have h1 : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  generalize hr : x % 7 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem isFundamental_of_y_six {Δ x : ℕ} (a₁ : Pell.Solution₁ (2 * (Δ : ℤ)))
    (hax : a₁.x = (x : ℤ)) (hx1 : 1 < x) (hay : a₁.y = 6)
    (hmod8 : (1 + 2 * (Δ : ℤ)) % 8 = 7)
    (hmod7_2 : (1 + 2 * (Δ : ℤ) * 4) % 7 = 5)
    (hmod7_4 : (1 + 2 * (Δ : ℤ) * 16) % 7 = 3) :
    Pell.IsFundamental a₁ := by
  refine ⟨by omega, by omega, fun {b} hbx ↦ ?_⟩
  by_contra! hlt
  have hΔ_pos : (0 : ℤ) < 2 * (Δ : ℤ) := by
    have ha_prop := a₁.prop
    rw [hay] at ha_prop
    have h1 : 1 < a₁.x ^ 2 := by nlinarith only [hbx, hlt]
    have h2 : 0 < 2 * (Δ : ℤ) * 36 := by linarith
    linarith
  have hbx_sq : b.x ^ 2 < a₁.x ^ 2 := by
    have h1 : 0 < b.x := by omega
    nlinarith only [h1, hlt]
  have hy2_eq : 2 * (Δ : ℤ) * b.y ^ 2 = b.x ^ 2 - 1 := by linarith [b.prop]
  have ha_eq : 2 * (Δ : ℤ) * 36 = a₁.x ^ 2 - 1 := by
    have hp := a₁.prop
    rw [hay] at hp
    linarith
  have hy2_lt : b.y ^ 2 < 36 := by
    have h1 : 2 * (Δ : ℤ) * b.y ^ 2 < 2 * (Δ : ℤ) * 36 := by linarith
    exact lt_of_mul_lt_mul_left h1 hΔ_pos.le
  set y₀ : ℕ := b.y.natAbs
  have hy₀_sq : (y₀ : ℤ) ^ 2 = b.y ^ 2 := Int.natAbs_sq b.y
  have hy₀_lo : 1 ≤ y₀ := by
    by_contra! hy0
    have hy0' : y₀ = 0 := by omega
    rw [hy0', Nat.cast_zero, sq, mul_zero] at hy₀_sq
    have h1 : b.x ^ 2 = 1 := by
      have hp := b.prop
      rw [← hy₀_sq, mul_zero, sub_zero] at hp
      exact hp
    have h2 : 1 < b.x ^ 2 := by nlinarith only [hbx]
    omega
  have hy₀_hi : y₀ ≤ 5 := by
    by_contra! hy6
    have h36 : (36 : ℤ) ≤ (y₀ : ℤ) ^ 2 := by
      have h6 : (6 : ℤ) ≤ y₀ := by omega
      nlinarith only [h6]
    omega
  have hbx_eq : b.x ^ 2 = 1 + 2 * (Δ : ℤ) * (y₀ : ℤ) ^ 2 := by
    rw [hy₀_sq]
    linarith [b.prop]
  interval_cases y₀
  · have hmod := congrArg (fun z : ℤ ↦ z % 8) hbx_eq
    norm_num at hmod
    exact int_sq_mod_eight_ne_seven b.x (hmod.trans hmod8)
  · have hmod := congrArg (fun z : ℤ ↦ z % 7) hbx_eq
    norm_num at hmod
    exact int_sq_mod_seven_ne_five b.x (hmod.trans hmod7_2)
  · have hmod := congrArg (fun z : ℤ ↦ z % 8) hbx_eq
    have h9 : (1 + 2 * (Δ : ℤ) * (3 : ℤ) ^ 2) % 8 = (1 + 2 * (Δ : ℤ)) % 8 := by omega
    exact int_sq_mod_eight_ne_seven b.x ((hmod.trans h9).trans hmod8)
  · have hmod := congrArg (fun z : ℤ ↦ z % 7) hbx_eq
    norm_num at hmod
    exact int_sq_mod_seven_ne_three b.x (hmod.trans hmod7_4)
  · have hmod := congrArg (fun z : ℤ ↦ z % 8) hbx_eq
    have h25 : (1 + 2 * (Δ : ℤ) * (5 : ℤ) ^ 2) % 8 = (1 + 2 * (Δ : ℤ)) % 8 := by omega
    exact int_sq_mod_eight_ne_seven b.x ((hmod.trans h25).trans hmod8)

private theorem isFundamental_of_y_two {Δ x : ℕ} (a₁ : Pell.Solution₁ (2 * (Δ : ℤ)))
    (hax : a₁.x = (x : ℤ)) (hx1 : 1 < x) (hay : a₁.y = 2)
    (hmod4 : (1 + 2 * (Δ : ℤ)) % 4 = 3) :
    Pell.IsFundamental a₁ := by
  refine ⟨by omega, by omega, fun {b} hbx ↦ ?_⟩
  by_contra! hlt
  have hΔ_pos : (0 : ℤ) < 2 * (Δ : ℤ) := by
    have ha_prop := a₁.prop
    rw [hay] at ha_prop
    have h1 : 1 < a₁.x ^ 2 := by nlinarith only [hbx, hlt]
    have h2 : 0 < 2 * (Δ : ℤ) * 4 := by linarith
    linarith
  have hbx_sq : b.x ^ 2 < a₁.x ^ 2 := by
    have h1 : 0 < b.x := by omega
    nlinarith only [h1, hlt]
  have hy2_eq : 2 * (Δ : ℤ) * b.y ^ 2 = b.x ^ 2 - 1 := by linarith [b.prop]
  have ha_eq : 2 * (Δ : ℤ) * 4 = a₁.x ^ 2 - 1 := by
    have hp := a₁.prop
    rw [hay] at hp
    linarith
  have hy2_lt : b.y ^ 2 < 4 := by
    have h1 : 2 * (Δ : ℤ) * b.y ^ 2 < 2 * (Δ : ℤ) * 4 := by linarith
    exact lt_of_mul_lt_mul_left h1 hΔ_pos.le
  set y₀ : ℕ := b.y.natAbs
  have hy₀_sq : (y₀ : ℤ) ^ 2 = b.y ^ 2 := Int.natAbs_sq b.y
  have hy₀_eq : y₀ = 1 := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with h0 | h2
    · have hy0 : y₀ = 0 := by omega
      rw [hy0, Nat.cast_zero, sq, mul_zero] at hy₀_sq
      have h1 : b.x ^ 2 = 1 := by
        have hp := b.prop
        rw [← hy₀_sq, mul_zero, sub_zero] at hp
        exact hp
      have h2 : 1 < b.x ^ 2 := by nlinarith only [hbx]
      omega
    · have h4 : (4 : ℤ) ≤ (y₀ : ℤ) ^ 2 := by
        have h2' : (2 : ℤ) ≤ y₀ := by omega
        nlinarith only [h2']
      omega
  have hbx_eq : b.x ^ 2 = 1 + 2 * (Δ : ℤ) := by
    rw [hy₀_eq, Nat.cast_one, one_pow] at hy₀_sq
    have hp := b.prop
    rw [← hy₀_sq, mul_one] at hp
    linarith
  have hmod := congrArg (fun z : ℤ ↦ z % 4) hbx_eq
  exact int_sq_mod_four_ne_three b.x (hmod.trans hmod4)

private theorem isTwinSmooth_of_factors {B w : ℕ} (f₁ f₂ : List (ℕ × ℕ))
    (hw₁ : w = prodPrimePows f₁) (hw₂ : w + 1 = prodPrimePows f₂)
    (hf₁ : ∀ pe ∈ f₁, pe.1.Prime ∧ pe.1 ≤ B)
    (hf₂ : ∀ pe ∈ f₂, pe.1.Prime ∧ pe.1 ≤ B) :
    IsTwinSmooth B w :=
  isTwinSmooth_iff_and.mpr
    ⟨hw₁ ▸ isSmoothNat_prodPrimePows f₁ hf₁, hw₂ ▸ isSmoothNat_prodPrimePows f₂ hf₂⟩

private theorem sixth_order_pell_witness {B w Δ y₁ : ℕ} (m : ℕ)
    (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))) (hax : a₁.x = 2 * (w : ℤ) + 1) (hay : a₁.y = (y₁ : ℤ))
    (u6f : List (ℕ × ℕ)) (hu6f : ∀ pe ∈ u6f, pe.1.Prime ∧ pe.1 ≤ B)
    (hy1_sm : IsSmoothNat B y₁)
    (hu6_eval : (pellPolyU 6).eval (2 * (w : ℤ) + 1) = (prodPrimePows u6f : ℤ))
    (hp6_eval : (pellPolyP 6).eval (2 * (w : ℤ) + 1) = 2 * (m : ℤ) + 1) :
    IsSmoothNat B (nthLucasAt 6 w) ∧
      nthTwinCand 6 w = m ∧
      (a₁ ^ 6).x = 2 * (m : ℤ) + 1 ∧
      IsSmoothNat B (a₁ ^ 6).y.natAbs := by
  have hu6_nat : nthLucasAt 6 w = prodPrimePows u6f := by
    rw [nthLucasAt_eq_eval, hu6_eval, Int.natAbs_natCast]
  have hu6_sm : IsSmoothNat B (nthLucasAt 6 w) := by
    rw [hu6_nat]
    exact isSmoothNat_prodPrimePows u6f hu6f
  have hcand : nthTwinCand 6 w = m := by
    rw [nthTwinCand_eq_eval, hp6_eval]
    have habs : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
    omega
  have ha6_x : (a₁ ^ 6).x = 2 * (m : ℤ) + 1 := by
    rw [← pellNthSol_def, ← pellPolyP_eval_x, hax]
    exact hp6_eval
  have ha6_y_sm : IsSmoothNat B (a₁ ^ 6).y.natAbs := by
    have ha6_y : (a₁ ^ 6).y.natAbs = y₁ * prodPrimePows u6f := by
      rw [← pellNthSol_def, pellNthSol_y_eq_mul_pellLucasU, hay, hax, ← pellPolyU_eval, hu6_eval,
        ← Nat.cast_mul, Int.natAbs_natCast]
    rw [ha6_y]
    exact hy1_sm.mul (hu6_nat ▸ hu6_sm)
  exact ⟨hu6_sm, hcand, ha6_x, ha6_y_sm⟩

private theorem isFundamental_of_x_lt_four_mul_add_one {B Δ : ℕ} (hΔ : Δ ∈ pellDeltaFinset B)
    (a : Pell.Solution₁ (2 * (Δ : ℤ))) (hax : 1 < a.x) (hay : 0 < a.y)
    (hlt : a.x < 4 * (Δ : ℤ) + 1) :
    Pell.IsFundamental a := by
  have hnsq : ¬ IsSquare (2 * (Δ : ℤ)) := not_isSquare_two_mul_of_mem_pellDeltaFinset hΔ
  have hΔ_pos : 0 < (Δ : ℤ) :=
    Int.natCast_pos.mpr (isSmoothNat_pos (mem_pellDeltaFinset.mp hΔ).2.1)
  set f := pellFundSol (2 * (Δ : ℤ)) (by positivity) hnsq
  have hf : Pell.IsFundamental f := pellFundSol_isFundamental (2 * (Δ : ℤ)) (by positivity) hnsq
  obtain ⟨n, ⟨hn1, ha_eq⟩, _⟩ := eq_pellNthSol_of_pos (by positivity) hnsq (by omega) hay
  rw [pellNthSol_def] at ha_eq
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rw [pow_one] at ha_eq
    exact ha_eq ▸ hf
  · exfalso
    have hfy : 1 ≤ f.y := zero_lt_pellFundSol_y (2 * (Δ : ℤ)) (by positivity) hnsq
    have hfy_sq : 1 ≤ f.y ^ 2 := by nlinarith
    have hfx_sq : 1 + 2 * (Δ : ℤ) ≤ f.x ^ 2 := by
      have hp := f.prop
      nlinarith
    have hf2_x : (f ^ 2).x = 2 * f.x ^ 2 - 1 := by
      rw [sq, Pell.Solution₁.x_mul]
      linear_combination -f.prop
    have hy_le : (f ^ 2).y ≤ (f ^ n).y := by
      have hmono := hf.y_strictMono.monotone (show ((2 : ℕ) : ℤ) ≤ (n : ℤ) by omega)
      simpa using hmono
    have hx_le : (f ^ 2).x ≤ a.x := by
      have hf2_pos : 0 < (f ^ 2).x :=
        Pell.Solution₁.x_pow_pos (zero_lt_pellFundSol_x (2 * (Δ : ℤ)) (by positivity) hnsq) 2
      have ha_eq' : a = f ^ n := ha_eq
      have hsq_le : (f ^ 2).x ^ 2 ≤ a.x ^ 2 := by
        have hp2 := (f ^ 2).prop
        have hpa := a.prop
        rw [ha_eq'] at hpa ⊢
        have hy_nonneg : 0 ≤ (f ^ 2).y := by
          have := Pell.Solution₁.y_pow_succ_pos
            (zero_lt_pellFundSol_x (2 * (Δ : ℤ)) (by positivity) hnsq) hfy 1
          simpa using this.le
        have hy_sq : (f ^ 2).y ^ 2 ≤ (f ^ n).y ^ 2 := by nlinarith
        nlinarith
      nlinarith
    omega

/-- Verification that the `245`-bit, `16759`-smooth pair `twinSmoothExample245M` arises from
Algorithm 1 at order `n = 6` with `w = 593485825968`, and equals the sixth Pell solution
generated by the fundamental solution `(2 * w + 1, 588)` for
`Δ = 2 * 7 * 41 * 53 * 97 * 337 * 509 * 673 * 5981`. -/
theorem twinSmoothExample245_sixth_order :
    let w : ℕ := 593485825968
    let Δ : ℕ := 2 * 7 * 41 * 53 * 97 * 337 * 509 * 673 * 5981
    Δ ∈ pellDeltaFinset 16759 ∧
      IsTwinSmooth 16759 w ∧
      IsSmoothNat 16759 (nthLucasAt 6 w) ∧
      nthTwinCand 6 w = twinSmoothExample245M ∧
      (twinSmoothExample245M, twinSmoothExample245M + 1) ∈
        searchHigherOrderTwinSmooths 6 16759 275 ∧
      ∃ a₁ : Pell.Solution₁ (2 * (Δ : ℤ)),
        Pell.IsFundamental a₁ ∧ a₁.x = 2 * (w : ℤ) + 1 ∧ a₁.y = 588 ∧
        (a₁ ^ 6).x = 2 * (twinSmoothExample245M : ℤ) + 1 ∧
        IsSmoothNat 16759 (a₁ ^ 6).y.natAbs := by
  intro w Δ
  have hΔ : Δ ∈ pellDeltaFinset 16759 :=
    mem_pellDeltaFinset_of_distinct_primes [2, 7, 41, 53, 97, 337, 509, 673, 5981]
      (by decide) (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  have hw_twin : IsTwinSmooth 16759 w :=
    isTwinSmooth_of_factors [(2, 4), (3, 2), (7, 5), (41, 1), (5981, 1)]
      [(53, 1), (97, 1), (337, 1), (509, 1), (673, 1)]
      (by norm_num [w, prodPrimePows_def]) (by norm_num [w, prodPrimePows_def])
      (by simp only [List.forall_mem_cons]; norm_num)
      (by simp only [List.forall_mem_cons]; norm_num)
  let u6f : List (ℕ × ℕ) :=
    [(2, 1), (3, 1), (5, 3), (11, 1), (13, 1), (31, 1), (43, 1), (157, 2), (181, 1), (241, 1),
      (251, 1), (349, 1), (359, 1), (457, 1), (1427, 1), (2617, 1), (4703, 1), (9109, 1),
      (9413, 1), (9649, 1), (10253, 1), (13669, 1), (16759, 1)]
  have hpell1 : (2 * (w : ℤ) + 1) ^ 2 - 2 * (Δ : ℤ) * (588 : ℤ) ^ 2 = 1 := by
    norm_num [w, Δ]
  let a₁ : Pell.Solution₁ (2 * (Δ : ℤ)) := Pell.Solution₁.mk (2 * (w : ℤ) + 1) 588 hpell1
  have ha₁ : Pell.IsFundamental a₁ :=
    isFundamental_of_x_lt_four_mul_add_one hΔ a₁ (by norm_num [a₁, w]) (by norm_num [a₁])
      (by norm_num [a₁, w, Δ])
  have h588_sm : IsSmoothNat 16759 588 :=
    (show (588 : ℕ) = prodPrimePows [(2, 2), (3, 1), (7, 2)] by norm_num [prodPrimePows_def]) ▸
      isSmoothNat_prodPrimePows _ (by simp only [List.forall_mem_cons]; norm_num)
  obtain ⟨hu6_sm, hcand, ha6_x, ha6_y_sm⟩ :=
    sixth_order_pell_witness twinSmoothExample245M a₁ rfl rfl u6f
      (by simp only [u6f, List.forall_mem_cons]; norm_num) h588_sm
      (by rw [pellPolyU_six_eval]; norm_num [w, u6f, prodPrimePows_def])
      (by rw [pellPolyP_six_eval]; norm_num [w, twinSmoothExample245M])
  have hmem_search :
      (twinSmoothExample245M, twinSmoothExample245M + 1) ∈
        searchHigherOrderTwinSmooths 6 16759 275 := by
    refine mem_searchHigherOrderTwinSmooths.mpr
      ⟨6, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, w,
        Finset.mem_Ico.mpr ⟨by decide, by norm_num [w]⟩, hw_twin, hu6_sm, ?_⟩
    rw [hcand]
  exact ⟨hΔ, hw_twin, hu6_sm, hcand, hmem_search, a₁, ha₁, rfl, rfl, ha6_x, ha6_y_sm⟩

/-- Verification that the `260`-bit, `24551`-smooth pair `twinSmoothExample260M` arises from
Algorithm 1 at order `n = 6` with `w = 3268298722085`, and equals the sixth Pell solution
generated by the fundamental solution `(2 * w + 1, 6)` for
`Δ = 3 * 5 * 17 * 19 * 29 * 31 * 233 * 827 * 2659 * 10831 * 24551`. -/
theorem twinSmoothExample260_sixth_order :
    let w : ℕ := 3268298722085
    let Δ : ℕ := 3 * 5 * 17 * 19 * 29 * 31 * 233 * 827 * 2659 * 10831 * 24551
    Δ ∈ pellDeltaFinset 24551 ∧
      IsTwinSmooth 24551 w ∧
      IsSmoothNat 24551 (nthLucasAt 6 w) ∧
      nthTwinCand 6 w = twinSmoothExample260M ∧
      (twinSmoothExample260M, twinSmoothExample260M + 1) ∈
        searchHigherOrderTwinSmooths 6 24551 275 ∧
      ∃ a₁ : Pell.Solution₁ (2 * (Δ : ℤ)),
        Pell.IsFundamental a₁ ∧ a₁.x = 2 * (w : ℤ) + 1 ∧ a₁.y = 6 ∧
        (a₁ ^ 6).x = 2 * (twinSmoothExample260M : ℤ) + 1 ∧
        IsSmoothNat 24551 (a₁ ^ 6).y.natAbs := by
  intro w Δ
  have hΔ : Δ ∈ pellDeltaFinset 24551 :=
    mem_pellDeltaFinset_of_distinct_primes
      [3, 5, 17, 19, 29, 31, 233, 827, 2659, 10831, 24551]
      (by decide) (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  have hw_twin : IsTwinSmooth 24551 w :=
    isTwinSmooth_of_factors [(5, 1), (17, 1), (19, 1), (31, 1), (2659, 1), (24551, 1)]
      [(2, 1), (3, 3), (29, 1), (233, 1), (827, 1), (10831, 1)]
      (by norm_num [w, prodPrimePows_def]) (by norm_num [w, prodPrimePows_def])
      (by simp only [List.forall_mem_cons]; norm_num)
      (by simp only [List.forall_mem_cons]; norm_num)
  let u6f : List (ℕ × ℕ) :=
    [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (23, 1), (43, 1), (53, 1), (71, 1), (107, 1),
      (149, 1), (211, 1), (227, 1), (263, 1), (587, 1), (919, 1), (1021, 1), (4297, 1),
      (4723, 1), (6491, 1), (6907, 1), (7309, 1), (8089, 1), (9049, 1), (16691, 1), (19009, 1)]
  have hpell1 : (2 * (w : ℤ) + 1) ^ 2 - 2 * (Δ : ℤ) * (6 : ℤ) ^ 2 = 1 := by
    norm_num [w, Δ]
  let a₁ : Pell.Solution₁ (2 * (Δ : ℤ)) := Pell.Solution₁.mk (2 * (w : ℤ) + 1) 6 hpell1
  have ha₁ : Pell.IsFundamental a₁ :=
    isFundamental_of_y_six a₁ (x := 2 * w + 1)
      (by push_cast; rfl) (by norm_num [w]) rfl
      (by norm_num [Δ]) (by norm_num [Δ]) (by norm_num [Δ])
  have h6_sm : IsSmoothNat 24551 6 :=
    (show (6 : ℕ) = prodPrimePows [(2, 1), (3, 1)] by norm_num [prodPrimePows_def]) ▸
      isSmoothNat_prodPrimePows _ (by simp only [List.forall_mem_cons]; norm_num)
  obtain ⟨hu6_sm, hcand, ha6_x, ha6_y_sm⟩ :=
    sixth_order_pell_witness twinSmoothExample260M a₁ rfl rfl u6f
      (by simp only [u6f, List.forall_mem_cons]; norm_num) h6_sm
      (by rw [pellPolyU_six_eval]; norm_num [w, u6f, prodPrimePows_def])
      (by rw [pellPolyP_six_eval]; norm_num [w, twinSmoothExample260M])
  have hmem_search :
      (twinSmoothExample260M, twinSmoothExample260M + 1) ∈
        searchHigherOrderTwinSmooths 6 24551 275 := by
    refine mem_searchHigherOrderTwinSmooths.mpr
      ⟨6, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, w,
        Finset.mem_Ico.mpr ⟨by decide, by norm_num [w]⟩, hw_twin, hu6_sm, ?_⟩
    rw [hcand]
  exact ⟨hΔ, hw_twin, hu6_sm, hcand, hmem_search, a₁, ha₁, rfl, rfl, ha6_x, ha6_y_sm⟩

/-- Counterexample to the Subsection 3.2 claim (lines 474–480) that the `215`-bit, `19949`-smooth
pair `twinSmoothExample215M` corresponds directly to a fundamental Pell solution: in fact,
`m + 1 = (2 * w + 1) ^ 2` with `w = 113977407555911664020658985476740`, where `(w, w + 1)` is
twin `19949`-smooth, `a₁ = (2 * w + 1, y₁)` solves `x ^ 2 - 2 * Δ * y ^ 2 = 1`, and
`a₂ = a₁ ^ 2 = (2 * m + 1, y₂)` is the second (`n = 2`) solution rather than fundamental (and
likewise `(2 * m + 1, 2 * y₂) = (2 * w + 1, 2 * y₁) ^ 2` for Remark 1's reduced equation
`x ^ 2 - (Δ / 2) * Y ^ 2 = 1`). -/
theorem twinSmoothExample215_not_fundamental :
    let w : ℕ := 113977407555911664020658985476740
    let Δ : ℕ := 2 * 3 * 5 * 7 * 647 * 911 * 19949
    let y₁ : ℕ := 102577528527777807492960774
    let y₂ : ℕ := 46766083100354746180785674524047224833979824275009023508588
    Δ ∈ pellDeltaFinset 19949 ∧
      IsTwinSmooth 19949 w ∧
      IsSmoothNat 19949 y₁ ∧
      IsSmoothNat 19949 y₂ ∧
      (2 * w + 1) ^ 2 = twinSmoothExample215M + 1 ∧
      nthTwinCand 2 w = twinSmoothExample215M ∧
      ∃ (a₁ a₂ : Pell.Solution₁ (2 * (Δ : ℤ)))
          (b₁ b₂ : Pell.Solution₁ ((Δ / 2 : ℕ) : ℤ)),
        a₁.x = 2 * (w : ℤ) + 1 ∧ a₁.y = (y₁ : ℤ) ∧
        a₂ = a₁ ^ 2 ∧
        a₂.x = 2 * (twinSmoothExample215M : ℤ) + 1 ∧ a₂.y = (y₂ : ℤ) ∧
        1 < a₁.x ∧ a₁.x < a₂.x ∧ ¬ Pell.IsFundamental a₂ ∧
        b₁.x = 2 * (w : ℤ) + 1 ∧ b₁.y = 2 * (y₁ : ℤ) ∧
        b₂ = b₁ ^ 2 ∧
        b₂.x = 2 * (twinSmoothExample215M : ℤ) + 1 ∧ b₂.y = 2 * (y₂ : ℤ) ∧
        1 < b₁.x ∧ b₁.x < b₂.x ∧ ¬ Pell.IsFundamental b₂ := by
  intro w Δ y₁ y₂
  have hΔ : Δ ∈ pellDeltaFinset 19949 :=
    mem_pellDeltaFinset_of_distinct_primes [2, 3, 5, 7, 647, 911, 19949]
      (by decide) (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  have hw_twin : IsTwinSmooth 19949 w :=
    isTwinSmooth_of_factors
      [(2, 2), (5, 1), (7, 1), (11, 2), (911, 1), (919, 2), (2423, 2), (8641, 2), (19949, 1)]
      [(3, 5), (647, 1), (1103, 2), (2099, 2), (2203, 2), (5279, 2)]
      (by norm_num [w, prodPrimePows_def]) (by norm_num [w, prodPrimePows_def])
      (by simp only [List.forall_mem_cons]; norm_num)
      (by simp only [List.forall_mem_cons]; norm_num)
  have hy₁_sm : IsSmoothNat 19949 y₁ :=
    (show y₁ = prodPrimePows
        [(2, 1), (3, 2), (11, 1), (919, 1), (1103, 1), (2099, 1), (2203, 1), (2423, 1),
          (5279, 1), (8641, 1)] by
      norm_num [y₁, prodPrimePows_def]) ▸
      isSmoothNat_prodPrimePows _ (by simp only [List.forall_mem_cons]; norm_num)
  have hs_sm : IsSmoothNat 19949 (2 * w + 1) :=
    (show 2 * w + 1 = prodPrimePows
        [(19, 1), (23, 1), (47, 1), (277, 1), (359, 1), (419, 1), (541, 1), (887, 1),
          (1993, 1), (4549, 1), (4813, 1), (12721, 1)] by
      norm_num [w, prodPrimePows_def]) ▸
      isSmoothNat_prodPrimePows _ (by simp only [List.forall_mem_cons]; norm_num)
  have hy₂_sm : IsSmoothNat 19949 y₂ := by
    have hy₂_eq : y₂ = 2 * (2 * w + 1) * y₁ := by norm_num [w, y₁, y₂]
    rw [hy₂_eq]
    exact ((isSmoothNat_of_le (by decide) (by decide : 2 ≤ 19949)).mul hs_sm).mul hy₁_sm
  have hsq_eq : (2 * w + 1) ^ 2 = twinSmoothExample215M + 1 := by
    norm_num [w, twinSmoothExample215M]
  have hp2_eval : (pellPolyP 2).eval (2 * (w : ℤ) + 1) = 2 * (twinSmoothExample215M : ℤ) + 1 := by
    rw [pellPolyP_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
    norm_num [w, twinSmoothExample215M]
  have hcand : nthTwinCand 2 w = twinSmoothExample215M := by
    rw [nthTwinCand_eq_eval, hp2_eval]
    have habs : (2 * (twinSmoothExample215M : ℤ) + 1).natAbs = 2 * twinSmoothExample215M + 1 := by
      omega
    omega
  have hpell_a : (2 * (w : ℤ) + 1) ^ 2 - 2 * (Δ : ℤ) * (y₁ : ℤ) ^ 2 = 1 := by
    norm_num [w, Δ, y₁]
  have hpell_b : (2 * (w : ℤ) + 1) ^ 2 - ((Δ / 2 : ℕ) : ℤ) * (2 * (y₁ : ℤ)) ^ 2 = 1 := by
    norm_num [w, Δ, y₁]
  let a₁ : Pell.Solution₁ (2 * (Δ : ℤ)) := Pell.Solution₁.mk (2 * (w : ℤ) + 1) (y₁ : ℤ) hpell_a
  let a₂ : Pell.Solution₁ (2 * (Δ : ℤ)) := a₁ ^ 2
  let b₁ : Pell.Solution₁ ((Δ / 2 : ℕ) : ℤ) :=
    Pell.Solution₁.mk (2 * (w : ℤ) + 1) (2 * (y₁ : ℤ)) hpell_b
  let b₂ : Pell.Solution₁ ((Δ / 2 : ℕ) : ℤ) := b₁ ^ 2
  have ha₂_x : a₂.x = 2 * (twinSmoothExample215M : ℤ) + 1 := by
    dsimp only [a₂]
    rw [← pellNthSol_def, ← pellPolyP_eval_x]
    exact hp2_eval
  have ha₂_y : a₂.y = (y₂ : ℤ) := by
    dsimp only [a₂]
    rw [← pellNthSol_def, pellNthSol_y_eq_mul_pellLucasU, pellLucasU_two]
    norm_num [a₁, w, y₁, y₂]
  have ha₁_gt : 1 < a₁.x := by norm_num [a₁, w]
  have ha₁_lt_a₂ : a₁.x < a₂.x := by norm_num [a₁, ha₂_x, w, twinSmoothExample215M]
  have ha₂_nfund : ¬ Pell.IsFundamental a₂ := fun h ↦ by
    have := h.2.2 ha₁_gt
    omega
  have hb₂_x : b₂.x = 2 * (twinSmoothExample215M : ℤ) + 1 := by
    dsimp only [b₂]
    rw [← pellNthSol_def, ← pellPolyP_eval_x]
    exact hp2_eval
  have hb₂_y : b₂.y = 2 * (y₂ : ℤ) := by
    dsimp only [b₂]
    rw [← pellNthSol_def, pellNthSol_y_eq_mul_pellLucasU, pellLucasU_two]
    norm_num [b₁, w, y₁, y₂]
  have hb₁_gt : 1 < b₁.x := by norm_num [b₁, w]
  have hb₁_lt_b₂ : b₁.x < b₂.x := by norm_num [b₁, hb₂_x, w, twinSmoothExample215M]
  have hb₂_nfund : ¬ Pell.IsFundamental b₂ := fun h ↦ by
    have := h.2.2 hb₁_gt
    omega
  exact ⟨hΔ, hw_twin, hy₁_sm, hy₂_sm, hsq_eq, hcand,
    a₁, a₂, b₁, b₂, rfl, rfl, rfl, ha₂_x, ha₂_y, ha₁_gt, ha₁_lt_a₂, ha₂_nfund,
    rfl, rfl, rfl, hb₂_x, hb₂_y, hb₁_gt, hb₁_lt_b₂, hb₂_nfund⟩

/-- Verification that the `273`-bit, `23603`-smooth pair `twinSmoothExample273M` corresponds to the
sixth Pell solution generated by the fundamental solution `(2 * w + 1, 2)` (`w = 15417282160905`)
for `Δ = 3 * 5 * 59 * 1697 * 2381 * 4733 * 16267 * 18289 * 23603`. -/
theorem twinSmoothExample273_sixth_solution :
    let w : ℕ := 15417282160905
    let Δ : ℕ := 3 * 5 * 59 * 1697 * 2381 * 4733 * 16267 * 18289 * 23603
    Δ ∈ pellDeltaFinset 23603 ∧
      IsTwinSmooth 23603 w ∧
      IsSmoothNat 23603 (nthLucasAt 6 w) ∧
      nthTwinCand 6 w = twinSmoothExample273M ∧
      ∃ a₁ : Pell.Solution₁ (2 * (Δ : ℤ)),
        Pell.IsFundamental a₁ ∧ a₁.x = 2 * (w : ℤ) + 1 ∧ a₁.y = 2 ∧
        (a₁ ^ 6).x = 2 * (twinSmoothExample273M : ℤ) + 1 ∧
        IsSmoothNat 23603 (a₁ ^ 6).y.natAbs := by
  intro w Δ
  have hΔ : Δ ∈ pellDeltaFinset 23603 :=
    mem_pellDeltaFinset_of_distinct_primes
      [3, 5, 59, 1697, 2381, 4733, 16267, 18289, 23603]
      (by decide) (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  have hw_twin : IsTwinSmooth 23603 w :=
    isTwinSmooth_of_factors [(3, 1), (5, 1), (2381, 1), (18289, 1), (23603, 1)]
      [(2, 1), (59, 1), (1697, 1), (4733, 1), (16267, 1)]
      (by norm_num [w, prodPrimePows_def]) (by norm_num [w, prodPrimePows_def])
      (by simp only [List.forall_mem_cons]; norm_num)
      (by simp only [List.forall_mem_cons]; norm_num)
  let u6f : List (ℕ × ℕ) :=
    [(2, 1), (3, 2), (11, 2), (17, 1), (53, 1), (83, 1), (103, 1), (109, 1), (113, 1),
      (227, 1), (263, 1), (347, 1), (373, 1), (599, 1), (2341, 1), (2383, 1), (2399, 1),
      (3623, 1), (7883, 1), (9151, 1), (10223, 1), (10607, 1), (10883, 1), (12511, 1),
      (18059, 1)]
  have hpell1 : (2 * (w : ℤ) + 1) ^ 2 - 2 * (Δ : ℤ) * (2 : ℤ) ^ 2 = 1 := by
    norm_num [w, Δ]
  let a₁ : Pell.Solution₁ (2 * (Δ : ℤ)) := Pell.Solution₁.mk (2 * (w : ℤ) + 1) 2 hpell1
  have ha₁ : Pell.IsFundamental a₁ :=
    isFundamental_of_y_two a₁ (x := 2 * w + 1)
      (by push_cast; rfl) (by norm_num [w]) rfl (by norm_num [Δ])
  have h2_sm : IsSmoothNat 23603 2 :=
    isSmoothNat_of_le (by decide) (by decide : 2 ≤ 23603)
  obtain ⟨hu6_sm, hcand, ha6_x, ha6_y_sm⟩ :=
    sixth_order_pell_witness twinSmoothExample273M a₁ rfl rfl u6f
      (by simp only [u6f, List.forall_mem_cons]; norm_num) h2_sm
      (by rw [pellPolyU_six_eval]; norm_num [w, u6f, prodPrimePows_def])
      (by rw [pellPolyP_six_eval]; norm_num [w, twinSmoothExample273M])
  exact ⟨hΔ, hw_twin, hu6_sm, hcand, a₁, ha₁, rfl, rfl, ha6_x, ha6_y_sm⟩

end Papers.arxiv_2211_04315
