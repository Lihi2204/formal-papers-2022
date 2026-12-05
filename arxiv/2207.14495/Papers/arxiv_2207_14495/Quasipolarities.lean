module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "Wang-Sun
   Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$", arXiv:2207.14495 (2022-07-29),
   https://arxiv.org/abs/2207.14495 (published in Integers 23 (2023), Paper No. A37;
   DOI: https://doi.org/10.5281/zenodo.7997988). Original paper copyright (c) 2022-2023
   Octavio A. Agustín-Aquino, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2207_14495.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Classification and Counting of Quasipolarities in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$

Complete characterization and enumeration of quasipolarities $Q_k$ in
$\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$, proving the cited structure theorems of
Agustín-Aquino (`[oA12, Theorem 3.1]` and `[oA14, Proposition 2.3]`, $|Q_k| = s_1^*(k)$) and the
even unitary-divisor decomposition $s_1^*(2k) - s_1^*(k) = \sum_{d \parallel k,\, 2 \mid d} d$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_14495.sigmaParam_mul_tauParam_of_mem_quasipolarities`: every quasipolarity
  $e^u . v \in Q_k$ satisfies $\sigma(v) \tau(v) = 4k$, with $I_1 = \sigma(v)/2$ and
  $I_2 = \tau(v)/2$ forming a complementary pair of unitary divisors of $k$.
- `Papers.arxiv_2207_14495.exists_int_left_eq_of_mem_quasipolarities` and
  `Papers.arxiv_2207_14495.mem_quasipolarities_iff_carac`: exact modular characterization
  $u \equiv \sigma(v) q + 2k/\tau(v) \pmod{2k}$.
- `Papers.arxiv_2207_14495.unitaryRepUnit`: explicit Bezout construction of the unique unit
  $v \in (\mathbb{Z}/2k\mathbb{Z})^\times$ associated to a unitary divisor $I_1 \parallel k$.
- `Papers.arxiv_2207_14495.quasipolaritiesEquiv` and
  `Papers.arxiv_2207_14495.card_quasipolarities`: explicit bijection
  $Q_k \simeq \Sigma_{d \parallel k} \mathrm{Fin}(k / d)$ and enumeration $|Q_k| = s_1^*(k)$.
- `Papers.arxiv_2207_14495.unitarySigma_two_mul_sub_of_even`: for even $k \ge 2$,
  $s_1^*(2k) - s_1^*(k) = \sum_{d \parallel k,\, 2 \mid d} d$.

## Source correspondence

- `sun_sums.tex`: Equation , lines 74–77 and
  162–176 (structure of quasipolarities via $\sigma(v)$, $\tau(v)$, and unitary divisors),
  line 145 ($|Q_k| = s_1^*(k)$), and lines 200–212 (even unitary divisor decomposition).
-/

public section

namespace Papers.arxiv_2207_14495

open TauCeti

section StructureOfQuasipolarities

/-- Helper: if `m ∣ x * y`, then `m / gcd x m ∣ y`. -/
private lemma dvd_of_gcd_mul_dvd_mul {x m y : ℕ} (hm : 0 < m)
    (hdvd : m ∣ x * y) : m / Nat.gcd x m ∣ y := by
  set d := Nat.gcd x m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right x hm
  have hx : x = d * (x / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x m)).symm
  have hm' : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x m)).symm
  have hcop : Nat.Coprime (m / d) (x / d) := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
  have hdvd' : d * (m / d) ∣ d * ((x / d) * y) := by
    rw [← hm']
    calc
      m ∣ x * y := hdvd
      _ = d * (x / d) * y := by rw [← hx]
      _ = d * ((x / d) * y) := mul_assoc _ _ _
  exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd')

/-- For `g ∈ quasipolarities k`, `(2 * k) / tauParam k g.right` divides `g.left.toAdd.val`. -/
theorem div_tauParam_dvd_left_val_of_mem_quasipolarities {k : ℕ} [NeZero k]
    {g : AffineGroup (ZMod (2 * k))} (hg : g ∈ quasipolarities k) :
    2 * k / tauParam k g.right ∣ g.left.toAdd.val := by
  have hkpos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
  have hcoord := ((mem_quasipolarities_iff_coords g).mp hg).2.2
  have hdvd : 2 * k ∣ ((g.right : ZMod (2 * k)) + 1).val * g.left.toAdd.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hcoord
  rw [tauParam_def]
  exact dvd_of_gcd_mul_dvd_mul hkpos hdvd

/-- For `g ∈ quasipolarities k`, `sigmaParam k g.right * tauParam k g.right = 4 * k`. -/
theorem sigmaParam_mul_tauParam_of_mem_quasipolarities {k : ℕ} [NeZero k]
    {g : AffineGroup (ZMod (2 * k))} (hg : g ∈ quasipolarities k) :
    sigmaParam k g.right * tauParam k g.right = 4 * k := by
  have hkpos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
  obtain ⟨I₁, hI₁⟩ := two_dvd_sigmaParam k g.right
  obtain ⟨I₂, hI₂⟩ := two_dvd_tauParam k g.right
  have hcop12 : Nat.Coprime I₁ I₂ := by
    have hgcd := gcd_sigmaParam_tauParam k g.right
    rw [hI₁, hI₂, Nat.gcd_mul_left] at hgcd
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hI₁_dvd : I₁ ∣ k := by
    have h := sigmaParam_dvd k g.right
    rw [hI₁] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have hI₂_dvd : I₂ ∣ k := by
    have h := tauParam_dvd k g.right
    rw [hI₂] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have hprod_dvd : I₁ * I₂ ∣ k := hcop12.mul_dvd_of_dvd_of_dvd hI₁_dvd hI₂_dvd
  have hsq : ((g.right : ZMod (2 * k)) - 1) * ((g.right : ZMod (2 * k)) + 1) = 0 := by
    have hv2 := ((mem_quasipolarities_iff_coords g).mp hg).2.1
    have hval : ((g.right : ZMod (2 * k)) ^ 2) = 1 := by
      have h' : ((g.right ^ 2 : (ZMod (2 * k))ˣ) : ZMod (2 * k)) =
          ((1 : (ZMod (2 * k))ˣ) : ZMod (2 * k)) := congrArg Units.val hv2
      simpa using h'
    calc
      ((g.right : ZMod (2 * k)) - 1) * ((g.right : ZMod (2 * k)) + 1) =
          (g.right : ZMod (2 * k)) ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [hval]
      _ = 0 := sub_self 1
  have hdvd_mul :
      2 * k ∣ ((g.right : ZMod (2 * k)) - 1).val * ((g.right : ZMod (2 * k)) + 1).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hsq
  have h2k_div_dvd_add : 2 * k / sigmaParam k g.right ∣ ((g.right : ZMod (2 * k)) + 1).val := by
    rw [sigmaParam_def]
    exact dvd_of_gcd_mul_dvd_mul hkpos hdvd_mul
  have h2k_div_dvd_τ : 2 * k / sigmaParam k g.right ∣ tauParam k g.right := by
    rw [tauParam_def]
    exact Nat.dvd_gcd h2k_div_dvd_add (Nat.div_dvd_of_dvd (sigmaParam_dvd k g.right))
  have h2k_dvd_στ : 2 * k ∣ sigmaParam k g.right * tauParam k g.right := by
    have hmul_div := Nat.mul_div_cancel' (sigmaParam_dvd k g.right)
    calc
      2 * k = sigmaParam k g.right * (2 * k / sigmaParam k g.right) := hmul_div.symm
      _ ∣ sigmaParam k g.right * tauParam k g.right := Nat.mul_dvd_mul_left _ h2k_div_dvd_τ
  have hk_dvd_2I : k ∣ 2 * (I₁ * I₂) := by
    have h2 : 2 * k ∣ 2 * (2 * (I₁ * I₂)) := by
      calc
        2 * k ∣ sigmaParam k g.right * tauParam k g.right := h2k_dvd_στ
        _ = (2 * I₁) * (2 * I₂) := by rw [hI₁, hI₂]
        _ = 2 * (2 * (I₁ * I₂)) := by ring
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2
  have hIpos : 0 < I₁ * I₂ := Nat.pos_of_ne_zero fun h0 ↦
    (NeZero.ne k) (zero_dvd_iff.mp (h0 ▸ hprod_dvd))
  obtain ⟨c, hc⟩ := hprod_dvd
  have hc_dvd : c ∣ 2 := by
    have hk' : I₁ * I₂ * c ∣ I₁ * I₂ * 2 := by
      rw [← hc, mul_comm (I₁ * I₂) 2]
      exact hk_dvd_2I
    exact Nat.dvd_of_mul_dvd_mul_left hIpos hk'
  have hc_ne_two : c ≠ 2 := by
    intro hc2
    have hk_eq : k = 2 * I₁ * I₂ := by rw [hc, hc2]; ring
    have hdiv_eq : 2 * k / tauParam k g.right = sigmaParam k g.right := by
      apply Nat.div_eq_of_eq_mul_left (tauParam_pos k g.right)
      rw [hI₁, hI₂, hk_eq]
      ring
    have hnot := (mem_affineDerangements_iff_not_dvd g).mp
      (quasipolarities_subset_affineDerangements k hg)
    have hdvd_u := div_tauParam_dvd_left_val_of_mem_quasipolarities hg
    rw [hdiv_eq] at hdvd_u
    exact hnot hdvd_u
  have hc1 : c = 1 := ((Nat.dvd_prime Nat.prime_two).mp hc_dvd).resolve_right hc_ne_two
  have hk_eq : k = I₁ * I₂ := by rw [hc, hc1, mul_one]
  rw [hI₁, hI₂, hk_eq]
  ring

/-- For `g ∈ quasipolarities k`, `I₁ = sigmaParam k g.right / 2` and `I₂ = tauParam k g.right / 2`
are complementary unitary divisors of `k`, with `I₁ * I₂ = k` and `2 * k / τ = I₁`. -/
theorem quasipolarity_unitary_params {k : ℕ} [NeZero k] {g : AffineGroup (ZMod (2 * k))}
    (hg : g ∈ quasipolarities k) :
    sigmaParam k g.right / 2 ∈ k.unitaryDivisors ∧
      tauParam k g.right / 2 ∈ k.unitaryDivisors ∧
      (sigmaParam k g.right / 2) * (tauParam k g.right / 2) = k ∧
      2 * k / tauParam k g.right = sigmaParam k g.right / 2 := by
  obtain ⟨I₁, hI₁⟩ := two_dvd_sigmaParam k g.right
  obtain ⟨I₂, hI₂⟩ := two_dvd_tauParam k g.right
  have hI₁_eq : sigmaParam k g.right / 2 = I₁ := by
    rw [hI₁, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hI₂_eq : tauParam k g.right / 2 = I₂ := by
    rw [hI₂, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hmul := sigmaParam_mul_tauParam_of_mem_quasipolarities hg
  have hk_eq : I₁ * I₂ = k := by
    rw [hI₁, hI₂] at hmul
    have h4 : 4 * (I₁ * I₂) = 4 * k := by rw [← hmul]; ring
    exact Nat.mul_left_cancel (by decide : 0 < 4) h4
  have hcop : Nat.Coprime I₁ I₂ := by
    have hgcd := gcd_sigmaParam_tauParam k g.right
    rw [hI₁, hI₂, Nat.gcd_mul_left] at hgcd
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hk0 : k ≠ 0 := NeZero.ne k
  have hI₁_pos : 0 < I₁ := Nat.pos_of_ne_zero fun h0 ↦ hk0 (by rw [← hk_eq, h0, zero_mul])
  have hI₂_pos : 0 < I₂ := Nat.pos_of_ne_zero fun h0 ↦ hk0 (by rw [← hk_eq, h0, mul_zero])
  have hkI₁ : k / I₁ = I₂ := Nat.div_eq_of_eq_mul_left hI₁_pos (by rw [← hk_eq, mul_comm])
  have hkI₂ : k / I₂ = I₁ := Nat.div_eq_of_eq_mul_left hI₂_pos hk_eq.symm
  have hI₁_mem : I₁ ∈ k.unitaryDivisors :=
    Nat.mem_unitaryDivisors.mpr ⟨⟨I₂, hk_eq.symm⟩, by rw [hkI₁]; exact hcop, hk0⟩
  have hI₂_mem : I₂ ∈ k.unitaryDivisors :=
    Nat.mem_unitaryDivisors.mpr
      ⟨⟨I₁, by rw [← hk_eq, mul_comm]⟩, by rw [hkI₂]; exact hcop.symm, hk0⟩
  have hdiv_eq : 2 * k / tauParam k g.right = I₁ := by
    apply Nat.div_eq_of_eq_mul_left (tauParam_pos k g.right)
    rw [hI₂, ← hk_eq]
    ring
  exact ⟨hI₁_eq ▸ hI₁_mem, hI₂_eq ▸ hI₂_mem, hI₁_eq ▸ hI₂_eq ▸ hk_eq, hI₁_eq ▸ hdiv_eq⟩

/-- Modular characterization of quasipolarities: for every quasipolarity
$e^u . v \in Q_k$, there exists `q : Fin (k / (σ(v)/2))` such that
`u.val = σ(v) * q.val + 2 * k / τ(v)`. -/
theorem exists_nat_left_val_eq_of_mem_quasipolarities {k : ℕ} [NeZero k]
    {g : AffineGroup (ZMod (2 * k))} (hg : g ∈ quasipolarities k) :
    ∃ q : Fin (k / (sigmaParam k g.right / 2)),
      g.left.toAdd.val = sigmaParam k g.right * q.val + 2 * k / tauParam k g.right := by
  obtain ⟨_, _, hk_eq, hdiv_eq⟩ := quasipolarity_unitary_params hg
  obtain ⟨rσ, hrσ⟩ := two_dvd_sigmaParam k g.right
  obtain ⟨rτ, hrτ⟩ := two_dvd_tauParam k g.right
  have hI₁_eq : sigmaParam k g.right / 2 = rσ := by
    rw [hrσ, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hI₂_eq : tauParam k g.right / 2 = rτ := by
    rw [hrτ, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hσ_eq : sigmaParam k g.right = 2 * (sigmaParam k g.right / 2) :=
    (Nat.mul_div_cancel' (two_dvd_sigmaParam k g.right)).symm
  have hI₁_dvd_u : sigmaParam k g.right / 2 ∣ g.left.toAdd.val := by
    rw [← hdiv_eq]
    exact div_tauParam_dvd_left_val_of_mem_quasipolarities hg
  obtain ⟨m, hm⟩ := hI₁_dvd_u
  have hm_odd : ¬ 2 ∣ m := by
    rintro ⟨q, rfl⟩
    have hnot := (mem_affineDerangements_iff_not_dvd g).mp
      (quasipolarities_subset_affineDerangements k hg)
    apply hnot
    refine ⟨q, ?_⟩
    calc
      g.left.toAdd.val = sigmaParam k g.right / 2 * (2 * q) := hm
      _ = 2 * (sigmaParam k g.right / 2) * q := by ring
      _ = sigmaParam k g.right * q := by
        rw [Nat.mul_div_cancel' (two_dvd_sigmaParam k g.right)]
  have hm_mod : m % 2 = 1 := by omega
  let q_nat := m / 2
  have hm_decomp : m = 2 * q_nat + 1 := by
    have := Nat.div_add_mod m 2
    omega
  have hu_eq : g.left.toAdd.val = sigmaParam k g.right * q_nat + 2 * k / tauParam k g.right := by
    rw [hm, hm_decomp, hdiv_eq]
    calc
      sigmaParam k g.right / 2 * (2 * q_nat + 1) =
          (2 * (sigmaParam k g.right / 2)) * q_nat + sigmaParam k g.right / 2 := by ring
      _ = sigmaParam k g.right * q_nat + sigmaParam k g.right / 2 := by rw [← hσ_eq]
  have hq_lt : q_nat < k / (sigmaParam k g.right / 2) := by
    have hI₁_pos : 0 < rσ := by
      have hpos := sigmaParam_pos k g.right; omega
    have hr_mul : rσ * rτ = k := by rwa [hI₁_eq, hI₂_eq] at hk_eq
    have hk_div : k / (sigmaParam k g.right / 2) = rτ := by
      rw [hI₁_eq]
      exact Nat.div_eq_of_eq_mul_left hI₁_pos (by rw [← hr_mul, mul_comm])
    have hu_lt : g.left.toAdd.val < 2 * k := ZMod.val_lt _
    have hdiv_lt : 2 * k / tauParam k g.right < 2 * k := by
      rw [hdiv_eq, hI₁_eq]
      have : rσ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) ⟨rτ, hr_mul.symm⟩
      omega
    have h2k_eq : 2 * k = sigmaParam k g.right * rτ := by
      rw [hrσ, ← hr_mul]; ring
    have hmul_lt : sigmaParam k g.right * q_nat < sigmaParam k g.right * rτ := by
      omega
    have hq_lt_rτ : q_nat < rτ :=
      (Nat.mul_lt_mul_left (sigmaParam_pos k g.right)).mp hmul_lt
    rwa [hk_div]
  exact ⟨⟨q_nat, hq_lt⟩, hu_eq⟩

/-- Every quasipolarity $e^u . v \in Q_k$ satisfies
$u = \sigma(v) q + \frac{2k}{\tau(v)}$ in $\mathbb{Z}/2k\mathbb{Z}$ for some integer $q$. -/
theorem exists_int_left_eq_of_mem_quasipolarities {k : ℕ} [NeZero k]
    {g : AffineGroup (ZMod (2 * k))} (hg : g ∈ quasipolarities k) :
    ∃ q : ℤ, g.left.toAdd =
      ((((sigmaParam k g.right : ℤ) * q +
        ((2 * k / tauParam k g.right : ℕ) : ℤ)) : ℤ) : ZMod (2 * k)) := by
  obtain ⟨q, hq⟩ := exists_nat_left_val_eq_of_mem_quasipolarities hg
  refine ⟨q.val, ?_⟩
  rw [← ZMod.natCast_zmod_val g.left.toAdd, hq, Nat.cast_add, Nat.cast_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Characterization of quasipolarities: `g ∈ quasipolarities k` if and only if
`g.right ^ 2 = 1`, `sigmaParam k g.right * tauParam k g.right = 4 * k`, and
`g.left.toAdd` has the form `σ(v) * q + 2 * k / τ(v)` in `ZMod (2 * k)`. -/
theorem mem_quasipolarities_iff_carac {k : ℕ} [NeZero k] (g : AffineGroup (ZMod (2 * k))) :
    g ∈ quasipolarities k ↔
      g.right ^ 2 = 1 ∧ sigmaParam k g.right * tauParam k g.right = 4 * k ∧
        ∃ q : ℤ, g.left.toAdd =
          ((((sigmaParam k g.right : ℤ) * q +
            ((2 * k / tauParam k g.right : ℕ) : ℤ)) : ℤ) : ZMod (2 * k)) := by
  constructor
  · intro hg
    exact ⟨((mem_quasipolarities_iff_coords g).mp hg).2.1,
      sigmaParam_mul_tauParam_of_mem_quasipolarities hg,
      exists_int_left_eq_of_mem_quasipolarities hg⟩
  · rintro ⟨hv2, hστ, q, hq⟩
    rw [mem_quasipolarities_iff_coords]
    obtain ⟨I₁, hI₁⟩ := two_dvd_sigmaParam k g.right
    obtain ⟨I₂, hI₂⟩ := two_dvd_tauParam k g.right
    have hk_eq : I₁ * I₂ = k := by
      rw [hI₁, hI₂] at hστ
      have h4 : 4 * (I₁ * I₂) = 4 * k := by rw [← hστ]; ring
      exact Nat.mul_left_cancel (by decide : 0 < 4) h4
    have hdiv_eq : 2 * k / tauParam k g.right = I₁ := by
      apply Nat.div_eq_of_eq_mul_left (tauParam_pos k g.right)
      rw [hI₂, ← hk_eq]
      ring
    have hmem_der : ¬ sigmaParam k g.right ∣ g.left.toAdd.val := by
      intro hdvd
      have hu0 : (g.left.toAdd : ZMod (2 * k)) =
          ((((sigmaParam k g.right : ℤ) * q + (I₁ : ℤ) : ℤ) : ZMod (2 * k))) := by
        rwa [hdiv_eq] at hq
      have hI₁_pos : 0 < I₁ := by
        have hpos := sigmaParam_pos k g.right; omega
      have hσ_dvd_u_int : (sigmaParam k g.right : ℤ) ∣ (g.left.toAdd.val : ℤ) :=
        Int.natCast_dvd_natCast.mpr hdvd
      have hdiff_2k : ((2 * k : ℕ) : ℤ) ∣
          (g.left.toAdd.val : ℤ) - ((sigmaParam k g.right : ℤ) * q + (I₁ : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, hu0, sub_self]
      have hσ_dvd_diff : (sigmaParam k g.right : ℤ) ∣
          (g.left.toAdd.val : ℤ) - ((sigmaParam k g.right : ℤ) * q + (I₁ : ℤ)) :=
        (Int.natCast_dvd_natCast.mpr (sigmaParam_dvd k g.right)).trans hdiff_2k
      have hσ_dvd_rhs : (sigmaParam k g.right : ℤ) ∣ (sigmaParam k g.right : ℤ) * q + I₁ := by
        have := dvd_sub hσ_dvd_u_int hσ_dvd_diff
        simpa only [sub_sub_cancel] using this
      have hσ_dvd_I₁ : (sigmaParam k g.right : ℤ) ∣ I₁ := by
        have := dvd_sub hσ_dvd_rhs (dvd_mul_right (sigmaParam k g.right : ℤ) q)
        simpa only [add_sub_cancel_left] using this
      have hσ_le : sigmaParam k g.right ≤ I₁ :=
        Int.ofNat_le.mp (Int.le_of_dvd (by exact_mod_cast hI₁_pos) hσ_dvd_I₁)
      omega
    refine ⟨(mem_affineDerangements_iff g).mp ((mem_affineDerangements_iff_not_dvd g).mpr hmem_der),
      hv2, ?_⟩
    have hτ_dvd_add : tauParam k g.right ∣ ((g.right : ZMod (2 * k)) + 1).val := by
      rw [tauParam_def]; exact Nat.gcd_dvd_left _ _
    obtain ⟨m, hm⟩ := hτ_dvd_add
    have hmul_zero : ((g.right : ZMod (2 * k)) + 1) * (I₁ : ZMod (2 * k)) = 0 := by
      rw [← ZMod.natCast_zmod_val ((g.right : ZMod (2 * k)) + 1), hm]
      push_cast
      calc
        ((tauParam k g.right : ZMod (2 * k)) * m) * I₁ =
            ((tauParam k g.right * I₁ : ℕ) : ZMod (2 * k)) * m := by push_cast; ring
        _ = ((2 * k : ℕ) : ZMod (2 * k)) * m := by
          congr 2; rw [hI₂, ← hk_eq]; ring
        _ = 0 * m := by rw [ZMod.natCast_self]
        _ = 0 := zero_mul _
    have hσ_mul_zero :
        ((g.right : ZMod (2 * k)) + 1) * (sigmaParam k g.right : ZMod (2 * k)) = 0 := by
      rw [hI₁]
      calc
        ((g.right : ZMod (2 * k)) + 1) * ((2 * I₁ : ℕ) : ZMod (2 * k)) =
            2 * (((g.right : ZMod (2 * k)) + 1) * (I₁ : ZMod (2 * k))) := by push_cast; ring
        _ = 0 := by rw [hmul_zero, mul_zero]
    rw [hq, hdiv_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    calc
      ((g.right : ZMod (2 * k)) + 1) *
          ((sigmaParam k g.right : ZMod (2 * k)) * (q : ZMod (2 * k)) + (I₁ : ZMod (2 * k))) =
          (((g.right : ZMod (2 * k)) + 1) * (sigmaParam k g.right : ZMod (2 * k))) *
            (q : ZMod (2 * k)) + ((g.right : ZMod (2 * k)) + 1) * (I₁ : ZMod (2 * k)) := by ring
      _ = 0 * (q : ZMod (2 * k)) + 0 := by rw [hσ_mul_zero, hmul_zero]
      _ = 0 := by ring

end StructureOfQuasipolarities

section UnitaryDivisorBijection

/-- Helper: `x = 1 - 2 * gcdA d (k / d) * d` satisfies `2 * k ∣ x * x - 1`. -/
private lemma two_mul_dvd_unitaryRep_sq_sub_one {k d : ℕ} (hd : d ∈ k.unitaryDivisors) :
    ((2 * k : ℕ) : ℤ) ∣
      (1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)) * (1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)) - 1 := by
  obtain ⟨hd_dvd, hcop, _⟩ := Nat.mem_unitaryDivisors.mp hd
  set a := Nat.gcdA d (k / d)
  set b := Nat.gcdB d (k / d)
  set x : ℤ := 1 - 2 * a * (d : ℤ)
  have hdk_nat : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
  have hdk : (d : ℤ) * ((k / d : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast hdk_nat
  have hbez : (d : ℤ) * a + ((k / d : ℕ) : ℤ) * b = 1 := by
    have := Nat.gcd_eq_gcd_ab d (k / d)
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
    simpa [Nat.cast_one] using this.symm
  have hx1 : (2 * (d : ℤ)) ∣ x - 1 := ⟨-a, by dsimp [x]; ring⟩
  have hx2 : (2 * ((k / d : ℕ) : ℤ)) ∣ x + 1 := by
    refine ⟨b, ?_⟩
    have hmul_b : (2 * (d : ℤ)) * a + 2 * (((k / d : ℕ) : ℤ) * b) = 2 := by
      linarith
    dsimp [x]
    calc
      1 - 2 * a * (d : ℤ) + 1 = 2 - 2 * (d : ℤ) * a := by ring
      _ = 2 * (((k / d : ℕ) : ℤ) * b) := by linarith
      _ = 2 * ((k / d : ℕ) : ℤ) * b := by ring
  have h4k_dvd : (4 * (k : ℤ)) ∣ x * x - 1 := by
    have hmul : (2 * (d : ℤ)) * (2 * ((k / d : ℕ) : ℤ)) = 4 * (k : ℤ) := by
      calc
        (2 * (d : ℤ)) * (2 * ((k / d : ℕ) : ℤ)) = 4 * ((d : ℤ) * ((k / d : ℕ) : ℤ)) := by ring
        _ = 4 * (k : ℤ) := by rw [hdk]
    rw [← hmul, show x * x - 1 = (x - 1) * (x + 1) by ring]
    exact mul_dvd_mul hx1 hx2
  have h2k_4k : ((2 * k : ℕ) : ℤ) ∣ 4 * (k : ℤ) := ⟨2, by push_cast; ring⟩
  exact h2k_4k.trans h4k_dvd

/-- Given a unitary divisor `d ∈ k.unitaryDivisors`, construct the unique unit
`v ∈ (ZMod (2 * k))ˣ` satisfying `v ≡ 1 (mod 2d)` and `v ≡ -1 (mod 2(k/d))`, i.e.,
`sigmaParam k v = 2 * d` and `tauParam k v = 2 * (k / d)`. -/
def unitaryRepUnit (k : ℕ) (d : ℕ) (hd : d ∈ k.unitaryDivisors) : (ZMod (2 * k))ˣ :=
  let x : ℤ := 1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)
  have hmul_one : (x : ZMod (2 * k)) * (x : ZMod (2 * k)) = 1 := by
    rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact two_mul_dvd_unitaryRep_sq_sub_one hd
  { val := (x : ZMod (2 * k))
    inv := (x : ZMod (2 * k))
    val_inv := hmul_one
    inv_val := hmul_one }

/-- Underlying residue class of `unitaryRepUnit k d hd` in `ZMod (2 * k)`. -/
@[simp, grind =]
theorem coe_unitaryRepUnit (k : ℕ) (d : ℕ) (hd : d ∈ k.unitaryDivisors) :
    ((unitaryRepUnit k d hd : (ZMod (2 * k))ˣ) : ZMod (2 * k)) =
      ((1 - 2 * Nat.gcdA d (k / d) * (d : ℤ) : ℤ) : ZMod (2 * k)) := (rfl)

/-- `unitaryRepUnit k d hd` satisfies `v ^ 2 = 1`. -/
theorem unitaryRepUnit_sq (k : ℕ) (d : ℕ) (hd : d ∈ k.unitaryDivisors) :
    unitaryRepUnit k d hd ^ 2 = 1 := by
  apply Units.ext
  rw [sq, Units.val_mul, Units.val_one]
  exact (unitaryRepUnit k d hd).val_inv

/-- `sigmaParam k (unitaryRepUnit k d hd) = 2 * d` and
`tauParam k (unitaryRepUnit k d hd) = 2 * (k / d)`. -/
theorem sigmaParam_tauParam_unitaryRepUnit (k : ℕ) [NeZero k] (d : ℕ)
    (hd : d ∈ k.unitaryDivisors) :
    sigmaParam k (unitaryRepUnit k d hd) = 2 * d ∧
      tauParam k (unitaryRepUnit k d hd) = 2 * (k / d) := by
  set v := unitaryRepUnit k d hd
  obtain ⟨hd_dvd, hcop, _⟩ := Nat.mem_unitaryDivisors.mp hd
  have hdk : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
  have h2d_dvd_2k : 2 * d ∣ 2 * k := Nat.mul_dvd_mul_left 2 hd_dvd
  have h2e_dvd_2k : 2 * (k / d) ∣ 2 * k := Nat.mul_dvd_mul_left 2 (Nat.div_dvd_of_dvd hd_dvd)
  have hv_val :
      (v : ZMod (2 * k)) = ((1 - 2 * Nat.gcdA d (k / d) * (d : ℤ) : ℤ) : ZMod (2 * k)) := rfl
  have h2d_dvd_sub : 2 * d ∣ ((v : ZMod (2 * k)) - 1).val := by
    rw [← Int.natCast_dvd_natCast]
    have hdiff : ((2 * k : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)) - 1).val : ℤ) -
        ((1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_one, ← hv_val, sub_self]
    have h2d_2k : ((2 * d : ℕ) : ℤ) ∣ ((2 * k : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2d_dvd_2k
    have h2d_x : ((2 * d : ℕ) : ℤ) ∣ (1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)) - 1 :=
      ⟨-Nat.gcdA d (k / d), by push_cast; ring⟩
    have := dvd_add (h2d_2k.trans hdiff) h2d_x
    simpa only [sub_add_cancel] using this
  have h2e_dvd_add : 2 * (k / d) ∣ ((v : ZMod (2 * k)) + 1).val := by
    rw [← Int.natCast_dvd_natCast]
    have hdiff : ((2 * k : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)) + 1).val : ℤ) -
        ((1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)) + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, Int.cast_add, Int.cast_one, ← hv_val, sub_self]
    have h2e_2k : ((2 * (k / d) : ℕ) : ℤ) ∣ ((2 * k : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr h2e_dvd_2k
    have hbez : (d : ℤ) * Nat.gcdA d (k / d) + ((k / d : ℕ) : ℤ) * Nat.gcdB d (k / d) = 1 := by
      have := Nat.gcd_eq_gcd_ab d (k / d)
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
      simpa [Nat.cast_one] using this.symm
    have h2e_x : ((2 * (k / d) : ℕ) : ℤ) ∣ (1 - 2 * Nat.gcdA d (k / d) * (d : ℤ)) + 1 := by
      refine ⟨Nat.gcdB d (k / d), ?_⟩
      have h1 : 1 - 2 * Nat.gcdA d (k / d) * (d : ℤ) + 1 =
          2 * (1 - (d : ℤ) * Nat.gcdA d (k / d)) := by ring
      have h2 : 1 - (d : ℤ) * Nat.gcdA d (k / d) = ((k / d : ℕ) : ℤ) * Nat.gcdB d (k / d) := by
        linarith
      rw [h1, h2, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have := dvd_add (h2e_2k.trans hdiff) h2e_x
    simpa only [sub_add_cancel] using this
  have h2d_dvd_σ : 2 * d ∣ sigmaParam k v := by
    rw [sigmaParam_def]; exact Nat.dvd_gcd h2d_dvd_sub h2d_dvd_2k
  have h2e_dvd_τ : 2 * (k / d) ∣ tauParam k v := by
    rw [tauParam_def]; exact Nat.dvd_gcd h2e_dvd_add h2e_dvd_2k
  obtain ⟨s, hs⟩ := two_dvd_sigmaParam k v
  obtain ⟨t, ht⟩ := two_dvd_tauParam k v
  have hd_dvd_s : d ∣ s := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hs ▸ h2d_dvd_σ)
  have he_dvd_t : k / d ∣ t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (ht ▸ h2e_dvd_τ)
  have hs_dvd_k : s ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hs ▸ sigmaParam_dvd k v)
  have ht_dvd_k : t ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (ht ▸ tauParam_dvd k v)
  have hcop_st : Nat.Coprime s t := by
    have hgcd := gcd_sigmaParam_tauParam k v
    rw [hs, ht, Nat.gcd_mul_left] at hgcd
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hs_cop_e : Nat.Coprime s (k / d) := hcop_st.coprime_dvd_right he_dvd_t
  have ht_cop_d : Nat.Coprime t d := hcop_st.symm.coprime_dvd_right hd_dvd_s
  have hs_dvd_d : s ∣ d := hs_cop_e.dvd_of_dvd_mul_right (hdk.symm ▸ hs_dvd_k)
  have ht_dvd_e : t ∣ k / d := ht_cop_d.dvd_of_dvd_mul_left (hdk.symm ▸ ht_dvd_k)
  have hs_eq : s = d := Nat.dvd_antisymm hs_dvd_d hd_dvd_s
  have ht_eq : t = k / d := Nat.dvd_antisymm ht_dvd_e he_dvd_t
  exact ⟨by rw [hs, hs_eq], by rw [ht, ht_eq]⟩

/-- Any unit `v` satisfying `sigmaParam k v = 2 * d` and `tauParam k v = 2 * (k / d)` for
`d ∈ k.unitaryDivisors` must equal `unitaryRepUnit k d hd`. -/
theorem eq_unitaryRepUnit_of_sigmaParam_tauParam {k : ℕ} [NeZero k] {d : ℕ}
    (hd : d ∈ k.unitaryDivisors) {v : (ZMod (2 * k))ˣ} (hσ : sigmaParam k v = 2 * d)
    (hτ : tauParam k v = 2 * (k / d)) : v = unitaryRepUnit k d hd := by
  set w := unitaryRepUnit k d hd
  obtain ⟨hwσ, hwτ⟩ := sigmaParam_tauParam_unitaryRepUnit k d hd
  obtain ⟨hd_dvd, hcop, _⟩ := Nat.mem_unitaryDivisors.mp hd
  have h2d_sub_v : 2 * d ∣ ((v : ZMod (2 * k)) - 1).val := by
    rw [← hσ, sigmaParam_def]; exact Nat.gcd_dvd_left _ _
  have h2d_sub_w : 2 * d ∣ ((w : ZMod (2 * k)) - 1).val := by
    rw [← hwσ, sigmaParam_def]; exact Nat.gcd_dvd_left _ _
  have h2e_add_v : 2 * (k / d) ∣ ((v : ZMod (2 * k)) + 1).val := by
    rw [← hτ, tauParam_def]; exact Nat.gcd_dvd_left _ _
  have h2e_add_w : 2 * (k / d) ∣ ((w : ZMod (2 * k)) + 1).val := by
    rw [← hwτ, tauParam_def]; exact Nat.gcd_dvd_left _ _
  have h2d_dvd_diff : ((2 * d : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)).val : ℤ) -
      ((w : ZMod (2 * k)).val : ℤ)) := by
    have hdv : ((2 * d : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)) - 1).val : ℤ) :=
      Int.natCast_dvd_natCast.mpr h2d_sub_v
    have hdw : ((2 * d : ℕ) : ℤ) ∣ (((w : ZMod (2 * k)) - 1).val : ℤ) :=
      Int.natCast_dvd_natCast.mpr h2d_sub_w
    have h2d_2k : ((2 * d : ℕ) : ℤ) ∣ ((2 * k : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left 2 hd_dvd)
    have hmod_sub : ((2 * k : ℕ) : ℤ) ∣
        ((((v : ZMod (2 * k)).val : ℤ) - (w : ZMod (2 * k)).val) -
          ((((v : ZMod (2 * k)) - 1).val : ℤ) - ((w : ZMod (2 * k)) - 1).val)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      ring
    have := dvd_add (h2d_2k.trans hmod_sub) (dvd_sub hdv hdw)
    simpa only [sub_add_cancel] using this
  have h2e_dvd_diff : ((2 * (k / d) : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)).val : ℤ) -
      ((w : ZMod (2 * k)).val : ℤ)) := by
    have hev : ((2 * (k / d) : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)) + 1).val : ℤ) :=
      Int.natCast_dvd_natCast.mpr h2e_add_v
    have hew : ((2 * (k / d) : ℕ) : ℤ) ∣ (((w : ZMod (2 * k)) + 1).val : ℤ) :=
      Int.natCast_dvd_natCast.mpr h2e_add_w
    have h2e_2k : ((2 * (k / d) : ℕ) : ℤ) ∣ ((2 * k : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left 2 (Nat.div_dvd_of_dvd hd_dvd))
    have hmod_add : ((2 * k : ℕ) : ℤ) ∣
        ((((v : ZMod (2 * k)).val : ℤ) - (w : ZMod (2 * k)).val) -
          ((((v : ZMod (2 * k)) + 1).val : ℤ) - ((w : ZMod (2 * k)) + 1).val)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      ring
    have := dvd_add (h2e_2k.trans hmod_add) (dvd_sub hev hew)
    simpa only [sub_add_cancel] using this
  have hlcm : Nat.lcm (2 * d) (2 * (k / d)) = 2 * k := by
    rw [Nat.lcm_mul_left, hcop.lcm_eq_mul, Nat.mul_div_cancel' hd_dvd]
  have h2k_dvd : ((2 * k : ℕ) : ℤ) ∣ (((v : ZMod (2 * k)).val : ℤ) -
      ((w : ZMod (2 * k)).val : ℤ)) := by
    have hnat := Nat.lcm_dvd (Int.natCast_dvd.mp h2d_dvd_diff) (Int.natCast_dvd.mp h2e_dvd_diff)
    rw [hlcm] at hnat
    exact Int.natCast_dvd.mpr hnat
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2k_dvd
  apply Units.ext
  push_cast at h2k_dvd
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h2k_dvd
  exact sub_eq_zero.mp h2k_dvd

private lemma quasipolaritiesEquiv_toFun_lt {k : ℕ} [NeZero k]
    (g : {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}) :
    g.1.left.toAdd.val / sigmaParam k g.1.right < k / (sigmaParam k g.1.right / 2) := by
  obtain ⟨q, hq⟩ := exists_nat_left_val_eq_of_mem_quasipolarities g.2
  have hdiv_lt : 2 * k / tauParam k g.1.right < sigmaParam k g.1.right := by
    rw [(quasipolarity_unitary_params g.2).2.2.2]
    have hpos := sigmaParam_pos k g.1.right
    obtain ⟨m, hm⟩ := two_dvd_sigmaParam k g.1.right
    omega
  rw [hq, add_comm, Nat.add_mul_div_left _ _ (sigmaParam_pos k g.1.right),
    Nat.div_eq_of_lt hdiv_lt, zero_add]
  exact q.isLt

private lemma quasipolaritiesEquiv_invFun_mem {k : ℕ} [NeZero k]
    (p : Σ d : k.unitaryDivisors, Fin (k / d.1)) :
    affineElem ((2 * p.1.1 * p.2.val + p.1.1 : ℕ) : ZMod (2 * k))
      (unitaryRepUnit k p.1.1 p.1.2) ∈ quasipolarities k := by
  set d := p.1.1
  set hd := p.1.2
  set v := unitaryRepUnit k d hd
  rw [mem_quasipolarities_iff_carac]
  obtain ⟨hσ, hτ⟩ := sigmaParam_tauParam_unitaryRepUnit k d hd
  obtain ⟨hd_dvd, _, _⟩ := Nat.mem_unitaryDivisors.mp hd
  refine ⟨?_, ?_, ⟨p.2.val, ?_⟩⟩
  · rw [right_affineElem]; exact unitaryRepUnit_sq k d hd
  · rw [right_affineElem, hσ, hτ]
    have hdk : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
    nlinarith
  · have h2k_div : 2 * k / tauParam k v = d := by
      rw [hτ]
      have h2e : 2 * k = d * (2 * (k / d)) := by
        have := Nat.mul_div_cancel' hd_dvd
        nlinarith
      have h2e_pos : 0 < 2 * (k / d) := by
        have : k / d ≠ 0 := fun h0 ↦ by
          have := Nat.mul_div_cancel' hd_dvd
          rw [h0, mul_zero] at this
          exact NeZero.ne k this.symm
        omega
      rw [h2e, Nat.mul_div_cancel _ h2e_pos]
    rw [left_affineElem, right_affineElem, toAdd_ofAdd, hσ, h2k_div]
    change (((2 * d * p.2.val + d : ℕ) : ZMod (2 * k))) =
      ((((((2 * d : ℕ) : ℤ) * (p.2.val : ℤ) + (d : ℤ)) : ℤ) : ZMod (2 * k)))
    rw [Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

private lemma quasipolaritiesEquiv_left_inv {k : ℕ} [NeZero k]
    (g : {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}) :
    (⟨affineElem
        ((2 * (sigmaParam k g.1.right / 2) *
          (g.1.left.toAdd.val / sigmaParam k g.1.right) +
          sigmaParam k g.1.right / 2 : ℕ) : ZMod (2 * k))
        (unitaryRepUnit k (sigmaParam k g.1.right / 2)
          (quasipolarity_unitary_params g.2).1),
      quasipolaritiesEquiv_invFun_mem
        ⟨⟨sigmaParam k g.1.right / 2, (quasipolarity_unitary_params g.2).1⟩,
          ⟨g.1.left.toAdd.val / sigmaParam k g.1.right,
            quasipolaritiesEquiv_toFun_lt g⟩⟩⟩ :
      {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}) = g := by
  apply Subtype.ext
  obtain ⟨q, hq⟩ := exists_nat_left_val_eq_of_mem_quasipolarities g.2
  obtain ⟨hI₁, _, hk_eq, hdiv_eq⟩ := quasipolarity_unitary_params g.2
  obtain ⟨rσ, hrσ⟩ := two_dvd_sigmaParam k g.1.right
  obtain ⟨rτ, hrτ⟩ := two_dvd_tauParam k g.1.right
  have hI₁_eq : sigmaParam k g.1.right / 2 = rσ := by
    rw [hrσ, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hI₂_eq : tauParam k g.1.right / 2 = rτ := by
    rw [hrτ, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hσ_eq : sigmaParam k g.1.right = 2 * (sigmaParam k g.1.right / 2) :=
    (Nat.mul_div_cancel' (two_dvd_sigmaParam k g.1.right)).symm
  have hτ_eq : tauParam k g.1.right = 2 * (k / (sigmaParam k g.1.right / 2)) := by
    have hI₁_pos : 0 < rσ := by have := sigmaParam_pos k g.1.right; omega
    have hrmul : rσ * rτ = k := by rwa [hI₁_eq, hI₂_eq] at hk_eq
    have hdivk : k / (sigmaParam k g.1.right / 2) = rτ := by
      rw [hI₁_eq]
      exact Nat.div_eq_of_eq_mul_left hI₁_pos (by rw [← hrmul, mul_comm])
    rw [hdivk, hrτ]
  have hv : g.1.right = unitaryRepUnit k (sigmaParam k g.1.right / 2) hI₁ :=
    eq_unitaryRepUnit_of_sigmaParam_tauParam hI₁ hσ_eq hτ_eq
  have hdiv_lt : 2 * k / tauParam k g.1.right < sigmaParam k g.1.right := by
    rw [hdiv_eq, hI₁_eq, hrσ]
    have := sigmaParam_pos k g.1.right
    omega
  have hq_val : g.1.left.toAdd.val / sigmaParam k g.1.right = q.val := by
    rw [hq, add_comm, Nat.add_mul_div_left _ _ (sigmaParam_pos k g.1.right),
      Nat.div_eq_of_lt hdiv_lt, zero_add]
  have hu_nat : 2 * (sigmaParam k g.1.right / 2) *
        (g.1.left.toAdd.val / sigmaParam k g.1.right) + sigmaParam k g.1.right / 2 =
      g.1.left.toAdd.val := by
    calc
      2 * (sigmaParam k g.1.right / 2) * (g.1.left.toAdd.val / sigmaParam k g.1.right) +
          sigmaParam k g.1.right / 2
          = sigmaParam k g.1.right * q.val + sigmaParam k g.1.right / 2 := by
        rw [hq_val, Nat.mul_div_cancel' (two_dvd_sigmaParam k g.1.right)]
      _ = sigmaParam k g.1.right * q.val + 2 * k / tauParam k g.1.right :=
        congrArg (sigmaParam k g.1.right * q.val + ·) hdiv_eq.symm
      _ = g.1.left.toAdd.val := hq.symm
  conv_rhs => rw [← affineElem_left_right g.1]
  rw [affineElem_inj]
  refine ⟨?_, hv.symm⟩
  rw [hu_nat, ZMod.natCast_zmod_val]

private lemma quasipolaritiesEquiv_right_inv {k : ℕ} [NeZero k]
    (p : Σ d : k.unitaryDivisors, Fin (k / d.1)) :
    (⟨⟨sigmaParam k (affineElem ((2 * p.1.1 * p.2.val + p.1.1 : ℕ) : ZMod (2 * k))
          (unitaryRepUnit k p.1.1 p.1.2)).right / 2,
        (quasipolarity_unitary_params (quasipolaritiesEquiv_invFun_mem p)).1⟩,
      ⟨(affineElem ((2 * p.1.1 * p.2.val + p.1.1 : ℕ) : ZMod (2 * k))
          (unitaryRepUnit k p.1.1 p.1.2)).left.toAdd.val /
          sigmaParam k (affineElem ((2 * p.1.1 * p.2.val + p.1.1 : ℕ) : ZMod (2 * k))
            (unitaryRepUnit k p.1.1 p.1.2)).right,
        quasipolaritiesEquiv_toFun_lt
          ⟨_, quasipolaritiesEquiv_invFun_mem p⟩⟩⟩ :
      Σ d : k.unitaryDivisors, Fin (k / d.1)) = p := by
  rcases p with ⟨⟨d, hd⟩, q⟩
  dsimp only
  set v := unitaryRepUnit k d hd
  have hv_r : (affineElem ((2 * d * q.val + d : ℕ) : ZMod (2 * k)) v).right = v :=
    right_affineElem _ v
  obtain ⟨hσ, _⟩ := sigmaParam_tauParam_unitaryRepUnit k d hd
  have hI₁_eq : sigmaParam k (affineElem ((2 * d * q.val + d : ℕ) : ZMod (2 * k)) v).right / 2 =
      d := by
    rw [hv_r, hσ]
    omega
  obtain ⟨hd_dvd, _, _⟩ := Nat.mem_unitaryDivisors.mp hd
  have hd_pos : 0 < d := ((Nat.mem_unitaryDivisors_iff_isExactDivisor (NeZero.ne k)).mp hd).pos
  have hlt_2k : 2 * d * q.val + d < 2 * k := by
    have hq_lt : q.val + 1 ≤ k / d := q.isLt
    calc
      2 * d * q.val + d < 2 * d * q.val + 2 * d := by omega
      _ = 2 * d * (q.val + 1) := by ring
      _ ≤ 2 * d * (k / d) := Nat.mul_le_mul_left _ hq_lt
      _ = 2 * (d * (k / d)) := by ring
      _ = 2 * k := by rw [Nat.mul_div_cancel' hd_dvd]
  have hval_u : (affineElem ((2 * d * q.val + d : ℕ) : ZMod (2 * k)) v).left.toAdd.val =
      2 * d * q.val + d := by
    rw [left_affineElem, toAdd_ofAdd, ZMod.val_natCast_of_lt hlt_2k]
  have hq_eq : (affineElem ((2 * d * q.val + d : ℕ) : ZMod (2 * k)) v).left.toAdd.val /
      sigmaParam k (affineElem ((2 * d * q.val + d : ℕ) : ZMod (2 * k)) v).right = q.val := by
    rw [hval_u, hv_r, hσ, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * d),
      Nat.div_eq_of_lt (by omega : d < 2 * d), zero_add]
  refine Sigma.ext (Subtype.ext hI₁_eq) ?_
  exact (Fin.heq_ext_iff
    (congrArg (fun s : k.unitaryDivisors ↦ k / s.1) (Subtype.ext hI₁_eq))).mpr hq_eq

/-- Explicit bijection `Q_k ≃ Σ d ∈ k.unitaryDivisors, Fin (k / d)`. -/
def quasipolaritiesEquiv (k : ℕ) [NeZero k] :
    {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k} ≃
      Σ d : k.unitaryDivisors, Fin (k / d.1) where
  toFun g :=
    ⟨⟨sigmaParam k g.1.right / 2, (quasipolarity_unitary_params g.2).1⟩,
      ⟨g.1.left.toAdd.val / sigmaParam k g.1.right, quasipolaritiesEquiv_toFun_lt g⟩⟩
  invFun p :=
    ⟨affineElem ((2 * p.1.1 * p.2.val + p.1.1 : ℕ) : ZMod (2 * k))
        (unitaryRepUnit k p.1.1 p.1.2),
      quasipolaritiesEquiv_invFun_mem p⟩
  left_inv g := quasipolaritiesEquiv_left_inv g
  right_inv p := quasipolaritiesEquiv_right_inv p

/-- First coordinate (unitary divisor of `k`) under `quasipolaritiesEquiv k`. -/
@[simp, grind =]
theorem quasipolaritiesEquiv_apply_fst_coe (k : ℕ) [NeZero k]
    (g : {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}) :
    ((quasipolaritiesEquiv k g).1 : ℕ) = sigmaParam k g.1.right / 2 := (rfl)

/-- Second coordinate value under `quasipolaritiesEquiv k`. -/
@[simp, grind =]
theorem quasipolaritiesEquiv_apply_snd_val (k : ℕ) [NeZero k]
    (g : {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}) :
    (quasipolaritiesEquiv k g).2.val = g.1.left.toAdd.val / sigmaParam k g.1.right := (rfl)

/-- Underlying affine-group element of `(quasipolaritiesEquiv k).symm p`. -/
@[simp, grind =]
theorem quasipolaritiesEquiv_symm_apply_coe (k : ℕ) [NeZero k]
    (p : Σ d : k.unitaryDivisors, Fin (k / d.1)) :
    ((quasipolaritiesEquiv k).symm p : AffineGroup (ZMod (2 * k))) =
      affineElem ((2 * p.1.1 * p.2.val + p.1.1 : ℕ) : ZMod (2 * k))
        (unitaryRepUnit k p.1.1 p.1.2) := (rfl)

/-- The number of quasipolarities in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$ equals
the sum of unitary divisors $s_1^*(k) = \sum_{d \parallel k} d$. -/
theorem card_quasipolarities (k : ℕ) [NeZero k] :
    (quasipolarities k).card = ArithmeticFunction.unitarySigma 1 k := by
  have hk0 : k ≠ 0 := NeZero.ne k
  rw [← Fintype.card_coe, Fintype.card_congr (quasipolaritiesEquiv k), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have himg : k.unitaryDivisors.image (fun d ↦ k / d) = k.unitaryDivisors := by
    ext d
    simp only [Finset.mem_image, Nat.mem_unitaryDivisors_iff_isExactDivisor hk0]
    exact ⟨fun ⟨e, he, hed⟩ ↦ hed ▸ he.div hk0,
      fun hd ↦ ⟨k / d, hd.div hk0, Nat.div_div_self hd.dvd hk0⟩⟩
  rw [ArithmeticFunction.unitarySigma_apply]
  have hsum : (∑ d : k.unitaryDivisors, k / d.1) = ∑ d ∈ k.unitaryDivisors, k / d := by
    rw [Finset.univ_eq_attach, Finset.sum_attach k.unitaryDivisors (fun d ↦ k / d)]
  rw [hsum]
  calc
    ∑ d ∈ k.unitaryDivisors, k / d =
        ∑ d ∈ k.unitaryDivisors.image (fun d ↦ k / d), d := by
      symm
      refine Finset.sum_image fun x hx y hy hxy ↦ ?_
      exact (Nat.div_eq_iff_eq_of_dvd_dvd hk0 (Nat.mem_unitaryDivisors.mp hx).1
        (Nat.mem_unitaryDivisors.mp hy).1).mp hxy
    _ = ∑ d ∈ k.unitaryDivisors, d := by rw [himg]
    _ = ∑ d ∈ k.unitaryDivisors, d ^ 1 := by simp

/-- Monotonicity of quasipolarity counts from `k` to `2 * k`: `|Q_k| ≤ |Q_{2k}|`. -/
theorem card_quasipolarities_le_two_mul (k : ℕ) [NeZero k] :
    (quasipolarities k).card ≤ (quasipolarities (2 * k)).card := by
  rw [card_quasipolarities k, card_quasipolarities (2 * k),
    ArithmeticFunction.unitarySigma_apply, ArithmeticFunction.unitarySigma_apply]
  simp only [pow_one]
  by_cases heven : Even k
  · have hk0 : k ≠ 0 := NeZero.ne k
    have hsub : k.unitaryDivisors.filter Odd ⊆ (2 * k).unitaryDivisors := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_unitaryDivisors_iff_isExactDivisor hk0] at hd
      rw [Nat.mem_unitaryDivisors_iff_isExactDivisor (NeZero.ne (2 * k)),
        TauCeti.Nat.isExactDivisor_iff]
      refine ⟨hd.1.dvd.trans (dvd_mul_left k 2), ?_⟩
      rw [Nat.mul_div_assoc 2 hd.1.dvd]
      exact (Nat.coprime_two_right.mpr hd.2).mul_right hd.1.coprime
    have hmul2 : (k.unitaryDivisors.filter Even).image (2 * ·) ⊆ (2 * k).unitaryDivisors := by
      rintro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨e, he, rfl⟩
      rw [Finset.mem_filter, Nat.mem_unitaryDivisors_iff_isExactDivisor hk0] at he
      rw [Nat.mem_unitaryDivisors_iff_isExactDivisor (NeZero.ne (2 * k)),
        TauCeti.Nat.isExactDivisor_iff]
      refine ⟨mul_dvd_mul_left 2 he.1.dvd, ?_⟩
      rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      have hcop2 : Nat.Coprime 2 (k / e) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
        Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) he.2.two_dvd h2 he.1.coprime
      exact hcop2.mul_left he.1.coprime
    have hdisj : Disjoint (k.unitaryDivisors.filter Odd)
        ((k.unitaryDivisors.filter Even).image (2 * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_filter] at hd1
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨e, _, rfl⟩
      exact (Nat.not_odd_iff_even.mpr (even_two_mul e)) hd1.2
    have hle : ∑ d ∈ (k.unitaryDivisors.filter Odd) ∪
          ((k.unitaryDivisors.filter Even).image (2 * ·)), d ≤
        ∑ d ∈ (2 * k).unitaryDivisors, d :=
      Finset.sum_le_sum_of_subset (Finset.union_subset hsub hmul2)
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦ by omega)] at hle
    have hsplit : ∑ d ∈ k.unitaryDivisors, d =
        ∑ d ∈ k.unitaryDivisors.filter Odd, d + ∑ d ∈ k.unitaryDivisors.filter Even, d := by
      rw [← Finset.sum_filter_add_sum_filter_not k.unitaryDivisors Odd]
      refine congrArg _ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      ext x; simp [Nat.not_odd_iff_even]
    calc
      ∑ d ∈ k.unitaryDivisors, d =
          ∑ d ∈ k.unitaryDivisors.filter Odd, d + ∑ d ∈ k.unitaryDivisors.filter Even, d := hsplit
      _ ≤ ∑ d ∈ k.unitaryDivisors.filter Odd, d + ∑ d ∈ k.unitaryDivisors.filter Even, 2 * d :=
        Nat.add_le_add_left (Finset.sum_le_sum fun d _ ↦ by omega) _
      _ ≤ ∑ d ∈ (2 * k).unitaryDivisors, d := hle
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    have hk0 : k ≠ 0 := NeZero.ne k
    have hsub : k.unitaryDivisors ⊆ (2 * k).unitaryDivisors := by
      intro d hd
      rw [Nat.mem_unitaryDivisors_iff_isExactDivisor hk0] at hd
      rw [Nat.mem_unitaryDivisors_iff_isExactDivisor (NeZero.ne (2 * k)),
        TauCeti.Nat.isExactDivisor_iff]
      refine ⟨hd.dvd.trans (dvd_mul_left k 2), ?_⟩
      rw [Nat.mul_div_assoc 2 hd.dvd]
      have hd_odd : Odd d := hodd.of_dvd_nat hd.dvd
      exact (Nat.coprime_two_right.mpr hd_odd).mul_right hd.coprime
    exact Finset.sum_le_sum_of_subset hsub

/-- When `k` is even (`k ≠ 0`), `(2 * k).unitaryDivisors` decomposes into odd unitary divisors
of `k` and doubled even unitary divisors of `k`, giving
`s_1^*(2k) - s_1^*(k) = ∑ d ∈ k.unitaryDivisors with Even d, d`. -/
theorem unitarySigma_two_mul_sub_of_even {k : ℕ} [NeZero k] (hk : Even k) :
    ArithmeticFunction.unitarySigma 1 (2 * k) - ArithmeticFunction.unitarySigma 1 k =
      ∑ d ∈ k.unitaryDivisors with Even d, d := by
  have hk0 : k ≠ 0 := NeZero.ne k
  have h2k0 : 2 * k ≠ 0 := NeZero.ne (2 * k)
  have hpart : (2 * k).unitaryDivisors =
      (k.unitaryDivisors.filter Odd) ∪ ((k.unitaryDivisors.filter Even).image (2 * ·)) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Nat.mem_unitaryDivisors_iff_isExactDivisor h2k0,
      Nat.mem_unitaryDivisors_iff_isExactDivisor hk0]
    constructor
    · intro hd
      rcases Nat.even_or_odd d with hd_even | hd_odd
      · right
        obtain ⟨e, he_eq⟩ := even_iff_two_dvd.mp hd_even
        have h2e_dvd : 2 * e ∣ 2 * k := he_eq ▸ hd.dvd
        have he_dvd : e ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2e_dvd
        have hcop_2e : Nat.Coprime (2 * e) (k / e) := by
          have h := hd.coprime
          rw [he_eq, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at h
          exact h
        have he_cop : Nat.Coprime e (k / e) := (Nat.coprime_mul_iff_left.mp hcop_2e).2
        have h2_cop : Nat.Coprime 2 (k / e) := (Nat.coprime_mul_iff_left.mp hcop_2e).1
        have hke_odd : Odd (k / e) := Nat.coprime_two_left.mp h2_cop
        have he_even : Even e := by
          by_contra he_not
          have he_odd : Odd e := Nat.not_even_iff_odd.mp he_not
          have hk_odd : Odd k := by
            rw [← Nat.mul_div_cancel' he_dvd]
            exact he_odd.mul hke_odd
          exact (Nat.not_odd_iff_even.mpr hk) hk_odd
        exact ⟨e, ⟨⟨he_dvd, he_cop⟩, he_even⟩, he_eq.symm⟩
      · left
        have hd_dvd : d ∣ k :=
          (Nat.coprime_two_left.mpr hd_odd).symm.dvd_of_dvd_mul_left hd.dvd
        have hdiv : 2 * k / d = 2 * (k / d) := Nat.mul_div_assoc 2 hd_dvd
        have hd_cop : Nat.Coprime d (k / d) := by
          have h := hd.coprime
          rw [hdiv] at h
          exact (Nat.coprime_mul_iff_right.mp h).2
        exact ⟨⟨hd_dvd, hd_cop⟩, hd_odd⟩
    · rintro (⟨hd, hd_odd⟩ | ⟨e, ⟨he, he_even⟩, rfl⟩)
      · rw [TauCeti.Nat.isExactDivisor_iff]
        refine ⟨hd.dvd.trans (dvd_mul_left k 2), ?_⟩
        rw [Nat.mul_div_assoc 2 hd.dvd]
        exact (Nat.coprime_two_right.mpr hd_odd).mul_right hd.coprime
      · rw [TauCeti.Nat.isExactDivisor_iff]
        refine ⟨mul_dvd_mul_left 2 he.dvd, ?_⟩
        rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
        have hcop2 : Nat.Coprime 2 (k / e) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
          Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) he_even.two_dvd h2 he.coprime
        exact hcop2.mul_left he.coprime
  have hdisj : Disjoint (k.unitaryDivisors.filter Odd)
      ((k.unitaryDivisors.filter Even).image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_filter] at hd1
    rw [Finset.mem_image] at hd2
    rcases hd2 with ⟨e, _, rfl⟩
    exact (Nat.not_odd_iff_even.mpr (even_two_mul e)) hd1.2
  rw [ArithmeticFunction.unitarySigma_apply, ArithmeticFunction.unitarySigma_apply]
  simp only [pow_one]
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hsplit : ∑ d ∈ k.unitaryDivisors, d =
      ∑ d ∈ k.unitaryDivisors.filter Odd, d + ∑ d ∈ k.unitaryDivisors.filter Even, d := by
    rw [← Finset.sum_filter_add_sum_filter_not k.unitaryDivisors Odd]
    refine congrArg _ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext x; simp [Nat.not_odd_iff_even]
  have hdouble : ∑ d ∈ k.unitaryDivisors.filter Even, 2 * d =
      2 * ∑ d ∈ k.unitaryDivisors.filter Even, d := by
    rw [Finset.mul_sum]
  rw [hdouble, hsplit]
  set SO := ∑ d ∈ k.unitaryDivisors.filter Odd, d
  set SE := ∑ d ∈ k.unitaryDivisors.filter Even, d
  have hadd : SO + 2 * SE = (SO + SE) + SE := by ring
  rw [hadd, Nat.add_sub_cancel_left]

end UnitaryDivisorBijection

end Papers.arxiv_2207_14495
