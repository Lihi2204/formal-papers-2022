module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04315.LehmerIndexBound

/-!
# Twin Smooth Pell Characterization and Finiteness

This module combines the twin-smooth / Pell bijection (`SmoothTwinCorrespondence`) and the
unconditional primitive-divisor index bound (`LehmerIndexBound`) to formalize Theorem 1 of Lehmer
(Theorem 3 of `arXiv:2211.04315v1`), descent and index bounds, Størmer--Lehmer finiteness of
`twinSmoothSet B`, and concrete positive/negative twin-smoothness witnesses from Section 3 of Buzek,
Hasan, Liu, Naehrig, and Vigil, *Finding twin smooth integers by solving Pell equations*
(`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.twin_smooth_iff_exists_pell_nth_sol`: full Lehmer equivalence between
  `IsTwinSmoothInt B m` (`B > 2`, `m > 0`) and `x_n = 2 * m + 1`, `y_n = y` for an `n`-th
  fundamental Pell solution `pellNthSol a₁ n` with `1 ≤ n ≤ max 3 ((largestPrimeLE B + 1) / 2)`.
* `Papers.arxiv_2211_04315.pell_nth_sol_mul_succ_eq`,
  `Papers.arxiv_2211_04315.isTwinSmooth_fundamental_of_nth_sol`, and
  `Papers.arxiv_2211_04315.pell_nth_sol_index_le_add_one_div_two`: product identity, descent to
  the fundamental solution, and absolute `(B + 1) / 2` bound.
* `Papers.arxiv_2211_04315.finite_pellTwinTripleSet`,
  `Papers.arxiv_2211_04315.finite_twinSmoothSet`, and
  `Papers.arxiv_2211_04315.finite_twinSmoothIntSet`: finiteness of the set of twin `B`-smooth
  pairs over `ℕ` and over `ℤ` (Størmer--Lehmer finiteness).
* `Papers.arxiv_2211_04315.isTwinSmooth_two_one`,
  `Papers.arxiv_2211_04315.isTwinSmooth_three_eight`,
  `Papers.arxiv_2211_04315.not_isTwinSmooth_three_four`, and
  `Papers.arxiv_2211_04315.twin_smooth_three_eight_pell_witness`: concrete twin-smoothness and
  Pell solution examples.

## Source correspondence

* `pell-twins.tex`, Section `\label{sec:intro}` (line 72) and
  Section `\label{sec:twins}` (lines 264–305):
  * Størmer finiteness over `ℤ` (line 72) and `P`/`T` finiteness (line 303):
    `finite_pellTwinTripleSet`, `finite_twinSmoothSet`, `finite_twinSmoothIntSet`.
  * Theorem `\label{thm:lehmer}`: `twin_smooth_iff_exists_pell_nth_sol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

private lemma odd_and_three_le_of_isFundamental {Δ : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) :
    Odd a₁.x ∧ 3 ≤ a₁.x := by
  have hx_sq : a₁.x ^ 2 = 1 + 2 * ((Δ : ℤ) * a₁.y ^ 2) := by linear_combination a₁.prop
  have hx_odd : Odd a₁.x := by
    rcases Int.even_or_odd a₁.x with ⟨k, hk⟩ | hx
    · exfalso
      have hsq : (k + k) ^ 2 = 1 + 2 * ((Δ : ℤ) * a₁.y ^ 2) := hk ▸ hx_sq
      have h2 : (2 : ℤ) ∣ 1 := ⟨2 * k ^ 2 - (Δ : ℤ) * a₁.y ^ 2, by linear_combination -hsq⟩
      omega
    · exact hx
  have hx3 : 3 ≤ a₁.x := by have h1 : 1 < a₁.x := ha₁.1; obtain ⟨k, hk⟩ := hx_odd; omega
  exact ⟨hx_odd, hx3⟩

private lemma exists_pow_of_mem_pellTwinTripleSet {B : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ pellTwinTripleSet B)
    (a₁ : Pell.Solution₁ (2 * (t.1 : ℤ))) (ha₁ : Pell.IsFundamental a₁) :
    ∃ n : ℕ, 1 ≤ n ∧ (pellNthSol a₁ n).x = (t.2.1 : ℤ) ∧
      (pellNthSol a₁ n).y = (t.2.2 : ℤ) := by
  rcases mem_pellTwinTripleSet.mp ht with ⟨_, hx, hy, hpell⟩
  set a : Pell.Solution₁ (2 * (t.1 : ℤ)) := Pell.Solution₁.mk (t.2.1 : ℤ) (t.2.2 : ℤ) hpell
  obtain ⟨n, hn⟩ :=
    ha₁.eq_pow_of_nonneg (a := a) (Int.natCast_pos.mpr hx) (Int.natCast_nonneg t.2.2)
  have hy_pos : 0 < t.2.2 := isSmoothNat_pos hy
  have hn_pos : 1 ≤ n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, pow_zero] at hn
    have hay := congrArg Pell.Solution₁.y hn
    simp [a] at hay
    omega
  exact ⟨n, hn_pos, by rw [pellNthSol_def, ← hn]; rfl, by rw [pellNthSol_def, ← hn]; rfl⟩

/-- Lehmer's Pell characterization of twin `B`-smooth integers: for `B > 2` and `0 < m ∈ ℤ`,
`(m, m + 1)` is a pair of twin `B`-smooth integers if and only if there exist a `B`-smooth
integer `y` and a squarefree `B`-smooth integer `Δ ≠ 2` such that
`((pellNthSol a₁ n).x, (pellNthSol a₁ n).y) = (2m + 1, y)` is the `n`-th solution to
`x ^ 2 - 2 * Δ * y ^ 2 = 1` with `1 ≤ n ≤ max 3 ((q + 1) / 2)`, where `q = largestPrimeLE B`. -/
theorem twin_smooth_iff_exists_pell_nth_sol {B : ℕ} (hB : 2 < B) {m : ℤ} (hm : 0 < m) :
    IsTwinSmoothInt B m ↔
      ∃ (Δ y : ℕ) (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))) (n : ℕ),
        Squarefree Δ ∧ IsSmoothNat B Δ ∧ Δ ≠ 2 ∧ IsSmoothNat B y ∧
          Pell.IsFundamental a₁ ∧ 1 ≤ n ∧ n ≤ max 3 ((largestPrimeLE B + 1) / 2) ∧
          (pellNthSol a₁ n).x = 2 * m + 1 ∧ (pellNthSol a₁ n).y = (y : ℤ) := by
  have hB2 : 2 ≤ B := by omega
  have hq3 : 3 ≤ largestPrimeLE B := three_le_largestPrimeLE hB
  constructor
  · intro htwin
    have htwin_nat : IsTwinSmooth B m.natAbs := (isTwinSmoothInt_of_pos_iff hm).mp htwin
    let t := (twinPellEquiv B).symm ⟨m.natAbs, mem_twinSmoothSet.mpr htwin_nat⟩
    have hx_symm : (t : ℕ × ℕ × ℕ).2.1 = 2 * m.natAbs + 1 := by simp [t]
    rcases t with ⟨⟨Δ, x, y⟩, ht⟩
    dsimp at hx_symm
    rcases mem_pellTwinTripleSet.mp ht with ⟨hΔ, _, hy, _⟩
    rcases mem_pellDeltaFinset.mp hΔ with ⟨hsq, hΔ_sm, hΔ2⟩
    have hΔ_pos : 0 < Δ := isSmoothNat_pos hΔ_sm
    have hnsq : ¬ IsSquare (2 * (Δ : ℤ)) := not_isSquare_two_mul_of_mem_pellDeltaFinset hΔ
    obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare (by positivity) hnsq
    obtain ⟨n, hn_pos, ha_x, ha_y⟩ := exists_pow_of_mem_pellTwinTripleSet ht a₁ ha₁
    have hpow_y : (pellNthSol a₁ n).y = a₁.y * pellLucasU a₁.x n :=
      pellNthSol_y_eq_mul_pellLucasU a₁ n
    have hu_dvd : (pellLucasU a₁.x n).natAbs ∣ y := by
      have hmul_abs : a₁.y.natAbs * (pellLucasU a₁.x n).natAbs = y := by
        rw [← Int.natAbs_mul, ← hpow_y, ha_y, Int.natAbs_natCast]
      exact ⟨a₁.y.natAbs, by rw [mul_comm, hmul_abs]⟩
    have hu_sm : IsSmoothNat B (pellLucasU a₁.x n).natAbs := hy.of_dvd hu_dvd
    obtain ⟨hx₁_odd, hx₁_3⟩ := odd_and_three_le_of_isFundamental ha₁
    have hn_le : n ≤ (largestPrimeLE B + 1) / 2 :=
      index_le_largestPrimeLE_add_one_div_two hB2 hx₁_3 hx₁_odd hn_pos hu_sm
    have hx_eq : (pellNthSol a₁ n).x = 2 * m + 1 := by
      rw [ha_x, hx_symm]
      push_cast
      rw [abs_of_pos hm]
    exact ⟨Δ, y, a₁, n, hsq, hΔ_sm, hΔ2, hy, ha₁, hn_pos,
      hn_le.trans (le_max_right 3 _), hx_eq, ha_y⟩
  · rintro ⟨Δ, y, a₁, n, hsq, hΔ_sm, hΔ2, hy, ha₁, _, _, hx, hy_eq⟩
    have hΔ : Δ ∈ pellDeltaFinset B := mem_pellDeltaFinset.mpr ⟨hsq, hΔ_sm, hΔ2⟩
    set k := m.natAbs
    have hk_eq : (k : ℤ) = m := Int.natAbs_of_nonneg hm.le
    have hpell : ((2 * k + 1 : ℕ) : ℤ) ^ 2 - 2 * (Δ : ℤ) * (y : ℤ) ^ 2 = 1 := by
      have hp := (pellNthSol a₁ n).prop
      rw [hx, hy_eq, ← hk_eq] at hp
      push_cast
      exact hp
    have ht : (Δ, 2 * k + 1, y) ∈ pellTwinTripleSet B :=
      mem_pellTwinTripleSet.mpr ⟨hΔ, Nat.succ_pos _, hy, hpell⟩
    have htwin_k : IsTwinSmooth B k := by
      have hmem := (twinPellEquiv B ⟨(Δ, 2 * k + 1, y), ht⟩).2
      rw [mem_twinSmoothSet, twinPellEquiv_apply] at hmem
      simpa [show (2 * k + 1 - 1) / 2 = k by omega] using hmem
    exact (isTwinSmoothInt_of_pos_iff hm).mpr htwin_k

/-- Product identity for successive Pell twin-smooth candidates: if `a₁.x = 2 * m₁ + 1` and
`(a₁ ^ n).x = 2 * mₙ + 1`, then
`mₙ * (mₙ + 1) = m₁ * (m₁ + 1) * (pellLucasU a₁.x n).natAbs ^ 2`. -/
theorem pell_nth_sol_mul_succ_eq {Δ : ℕ} (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))) (n : ℕ)
    {m₁ mₙ : ℕ} (hx₁ : a₁.x = 2 * (m₁ : ℤ) + 1) (hxₙ : (a₁ ^ n).x = 2 * (mₙ : ℤ) + 1) :
    mₙ * (mₙ + 1) = m₁ * (m₁ + 1) * (pellLucasU a₁.x n).natAbs ^ 2 := by
  have hp₁ := a₁.prop
  have hpₙ := (a₁ ^ n).prop
  have hpow : (a₁ ^ n).y = a₁.y * pellLucasU a₁.x n := by
    rw [← pellNthSol_def]
    exact pellNthSol_y_eq_mul_pellLucasU a₁ n
  rw [hx₁] at hp₁
  rw [hxₙ, hpow] at hpₙ
  have h4 : 4 * ((mₙ : ℤ) * ((mₙ : ℤ) + 1)) =
      4 * ((m₁ : ℤ) * ((m₁ : ℤ) + 1) * ((pellLucasU a₁.x n).natAbs : ℤ) ^ 2) := by
    rw [Int.natAbs_sq]
    linear_combination hpₙ - (pellLucasU a₁.x n) ^ 2 * hp₁
  exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h4)

/-- If the `n`-th solution of `x ^ 2 - 2 * Δ * y ^ 2 = 1` with fundamental solution `a₁`
yields a twin `B`-smooth pair `(m, m + 1)`, then the fundamental solution `a₁` also yields a
twin `B`-smooth pair `((a₁.x.natAbs - 1) / 2, (a₁.x.natAbs + 1) / 2)`. -/
theorem isTwinSmooth_fundamental_of_nth_sol {B Δ m n : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁)
    (hx : (a₁ ^ n).x = 2 * (m : ℤ) + 1) (hm : IsTwinSmooth B m) :
    IsTwinSmooth B ((a₁.x.natAbs - 1) / 2) := by
  obtain ⟨hx₁_odd, hx₁_3⟩ := odd_and_three_le_of_isFundamental ha₁
  set m₁ := (a₁.x.natAbs - 1) / 2
  have hx₁_eq : a₁.x = 2 * (m₁ : ℤ) + 1 := by
    obtain ⟨k, hk⟩ := hx₁_odd
    omega
  have hmul := pell_nth_sol_mul_succ_eq a₁ n hx₁_eq hx
  rw [isTwinSmooth_def]
  exact hm.of_dvd ⟨(pellLucasU a₁.x n).natAbs ^ 2, hmul⟩

/-- Absolute upper bound `n ≤ (B + 1) / 2` on the Pell solution index `n` yielding a twin
`B`-smooth pair `(m, m + 1)`. -/
theorem pell_nth_sol_index_le_add_one_div_two {B Δ m n : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁)
    (hx : (a₁ ^ n).x = 2 * (m : ℤ) + 1) (hm : IsTwinSmooth B m) :
    n ≤ (B + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · obtain ⟨hx₁_odd, hx₁_3⟩ := odd_and_three_le_of_isFundamental ha₁
    set m₁ := (a₁.x.natAbs - 1) / 2
    have hx₁_eq : a₁.x = 2 * (m₁ : ℤ) + 1 := by
      obtain ⟨k, hk⟩ := hx₁_odd
      omega
    have hmul := pell_nth_sol_mul_succ_eq a₁ n hx₁_eq hx
    have hu_dvd : (pellLucasU a₁.x n).natAbs ∣ m * (m + 1) :=
      dvd_trans (dvd_pow_self _ two_ne_zero) ⟨m₁ * (m₁ + 1), by rw [hmul]; ring⟩
    have hn_le : n ≤ (largestPrimeLE B + 1) / 2 :=
      index_le_largestPrimeLE_add_one_div_two (two_le_of_isTwinSmooth hm)
        hx₁_3 hx₁_odd hn (hm.of_dvd hu_dvd)
    have hqB : largestPrimeLE B ≤ B := largestPrimeLE_le B
    omega

/-- Finiteness of the set `pellTwinTripleSet B` of Pell coefficient-solution triples for any
smoothness bound `B : ℕ`. -/
theorem finite_pellTwinTripleSet (B : ℕ) : (pellTwinTripleSet B).Finite := by
  classical
  let N : ℕ := (B + 1) / 2
  let solAt : ℕ → ℕ → ℕ × ℕ × ℕ := fun Δ n ↦
    if h : 0 < 2 * (Δ : ℤ) ∧ ¬ IsSquare (2 * (Δ : ℤ)) then
      let a₁ := Classical.choose (Pell.IsFundamental.exists_of_not_isSquare h.1 h.2)
      (Δ, (pellNthSol a₁ n).x.natAbs, (pellNthSol a₁ n).y.natAbs)
    else
      (Δ, 0, 0)
  let S : Finset (ℕ × ℕ × ℕ) :=
    (pellDeltaFinset B).biUnion fun Δ ↦ (Finset.Icc 1 N).image (solAt Δ)
  refine Set.Finite.subset S.finite_toSet fun t ht ↦ ?_
  rcases t with ⟨Δ, x, y⟩
  rcases mem_pellTwinTripleSet.mp ht with ⟨hΔ, hx, hy, hpell⟩
  have hΔ_pos : 0 < Δ := isSmoothNat_pos (mem_pellDeltaFinset.mp hΔ).2.1
  have hcond : 0 < 2 * (Δ : ℤ) ∧ ¬ IsSquare (2 * (Δ : ℤ)) :=
    ⟨by positivity, not_isSquare_two_mul_of_mem_pellDeltaFinset hΔ⟩
  set a₁ := Classical.choose (Pell.IsFundamental.exists_of_not_isSquare hcond.1 hcond.2)
  have ha₁ : Pell.IsFundamental a₁ :=
    Classical.choose_spec (Pell.IsFundamental.exists_of_not_isSquare hcond.1 hcond.2)
  obtain ⟨n, hn_pos, ha_x, ha_y⟩ := exists_pow_of_mem_pellTwinTripleSet ht a₁ ha₁
  have htwin_m : IsTwinSmooth B ((x - 1) / 2) := by
    have hmem := (twinPellEquiv B ⟨(Δ, x, y), ht⟩).2
    simpa [mem_twinSmoothSet, twinPellEquiv_apply] using hmem
  obtain ⟨hx_odd, _⟩ := odd_x_and_even_y_of_twin_pell (mem_pellDeltaFinset.mp hΔ).1 hpell
  have hx_eq : (a₁ ^ n).x = 2 * (((x - 1) / 2 : ℕ) : ℤ) + 1 := by
    have hx_nat : x = 2 * ((x - 1) / 2) + 1 := by obtain ⟨k, rfl⟩ := hx_odd; omega
    rw [← pellNthSol_def, ha_x]
    conv_lhs => rw [hx_nat]
    push_cast
    ring
  have hn_le : n ≤ N := pell_nth_sol_index_le_add_one_div_two ha₁ hx_eq htwin_m
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨Δ, hΔ, Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩, ?_⟩⟩
  have hsol : solAt Δ n = (Δ, (pellNthSol a₁ n).x.natAbs, (pellNthSol a₁ n).y.natAbs) :=
    dite_eq_left_of_eq_true (eq_true hcond)
  rw [hsol, ha_x, ha_y, Int.natAbs_natCast, Int.natAbs_natCast]

/-- Finiteness of the set `twinSmoothSet B` of positive twin `B`-smooth integers for any `B : ℕ`
(Størmer--Lehmer finiteness theorem). -/
theorem finite_twinSmoothSet (B : ℕ) : (twinSmoothSet B).Finite := by
  have hfin : Finite (pellTwinTripleSet B) := (finite_pellTwinTripleSet B).to_subtype
  exact Set.finite_coe_iff.mpr (Finite.of_equiv (pellTwinTripleSet B) (twinPellEquiv B))

/-- Finiteness of `{m : ℤ | IsTwinSmoothInt B m}` over all integers `ℤ` for any `B : ℕ`
(Størmer's theorem). -/
theorem finite_twinSmoothIntSet (B : ℕ) : {m : ℤ | IsTwinSmoothInt B m}.Finite := by
  have hpos : ((fun k : ℕ ↦ (k : ℤ)) '' twinSmoothSet B).Finite :=
    (finite_twinSmoothSet B).image _
  have hneg : ((fun k : ℕ ↦ -(k : ℤ) - 1) '' twinSmoothSet B).Finite :=
    (finite_twinSmoothSet B).image _
  refine (hpos.union hneg).subset fun m hm ↦ ?_
  rcases hm.one_le_or_le_neg_two with hm_ge | hm_le
  · left
    have hnat : IsTwinSmooth B m.natAbs := (isTwinSmoothInt_of_pos_iff (by omega)).mp hm
    exact ⟨m.natAbs, mem_twinSmoothSet.mpr hnat, Int.natAbs_of_nonneg (by omega)⟩
  · right
    have hm' : IsTwinSmoothInt B (-m - 1) := isTwinSmoothInt_neg_sub_one_iff.mpr hm
    have hnat : IsTwinSmooth B (-m - 1).natAbs := (isTwinSmoothInt_of_pos_iff (by omega)).mp hm'
    refine ⟨(-m - 1).natAbs, mem_twinSmoothSet.mpr hnat, ?_⟩
    dsimp only
    have heq : ((-m - 1).natAbs : ℤ) = -m - 1 := Int.natAbs_of_nonneg (by omega)
    omega

/-! ### Concrete Examples and Separation Witnesses -/

section Witnesses

/-- Positive witness: `(1, 2)` is a twin `2`-smooth pair. -/
theorem isTwinSmooth_two_one : IsTwinSmooth 2 1 := by
  rw [isTwinSmooth_iff_and]
  exact ⟨isSmoothNat_one 2, isSmoothNat_of_le (by decide) (by decide)⟩

/-- Positive witness: `(8, 9)` is a twin `3`-smooth pair. -/
theorem isTwinSmooth_three_eight : IsTwinSmooth 3 8 := by
  rw [isTwinSmooth_iff_and]
  have h8 : IsSmoothNat 3 (2 ^ 3) := (isSmoothNat_of_le (by decide) (by decide)).pow 3
  have h9 : IsSmoothNat 3 (3 ^ 2) := (isSmoothNat_of_le (by decide) (by decide)).pow 2
  exact ⟨by simpa using h8, by simpa using h9⟩

/-- Negative witness: `(4, 5)` is not twin `3`-smooth because `5 ∣ 4 * 5`. -/
theorem not_isTwinSmooth_three_four : ¬ IsTwinSmooth 3 4 := by
  intro h
  rw [isTwinSmooth_def] at h
  have h5 : 5 ≤ 3 := (isSmoothNat_iff_pos_and_prime_le.mp h).2 5 (by decide) (by decide)
  omega

/-- Concrete `n = 2` witness for `twin_smooth_iff_exists_pell_nth_sol` at `B = 3`, `m = 8`:
`(17, 12) = (3, 2) ^ 2` is the second solution to `x ^ 2 - 2 * 1 * y ^ 2 = 1`. -/
theorem twin_smooth_three_eight_pell_witness :
    ∃ (a₁ : Pell.Solution₁ (2 * (1 : ℤ))),
      Pell.IsFundamental a₁ ∧ (pellNthSol a₁ 2).x = 2 * (8 : ℤ) + 1 ∧
        (pellNthSol a₁ 2).y = 12 := by
  have hpell1 : (3 : ℤ) ^ 2 - 2 * (1 : ℤ) * (2 : ℤ) ^ 2 = 1 := by norm_num
  set a₁ : Pell.Solution₁ (2 * (1 : ℤ)) := Pell.Solution₁.mk 3 2 hpell1
  have hx1 : (1 : ℤ) < 3 := by decide
  have hy1 : (0 : ℤ) < 2 := by decide
  have ha₁ : Pell.IsFundamental a₁ := by
    refine ⟨hx1, hy1, fun {b} hb ↦ ?_⟩
    by_contra! hlt
    have hax3 : a₁.x = 3 := rfl
    have hb2 : b.x = 2 := by omega
    have hbp := b.prop
    rw [hb2, ← Int.natAbs_sq b.y] at hbp
    have hy2 : b.y.natAbs ^ 2 * 2 = 3 := by
      exact_mod_cast (by linear_combination -hbp : ((b.y.natAbs : ℤ) ^ 2 * 2 = 3))
    have hy_le : b.y.natAbs ≤ 1 := by nlinarith
    interval_cases b.y.natAbs <;> simp at hy2
  exact ⟨a₁, ha₁, by simp [pellNthSol_def, a₁], by simp [pellNthSol_def, a₁]⟩

end Witnesses

end Papers.arxiv_2211_04315
