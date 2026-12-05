module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14032.Defs
public import Papers.arxiv_2202_14032.SteppingUp
public import Papers.arxiv_2202_14032.HedgehogUpper
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 4 Hedgehog Lower Bounds (`arXiv:2202.14032v2`)

Formalizes the lower-bound results of Section 4 of Dubroff–Girão–Hurley–Yap under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `balancedHedgehog_ramsey_lower` — tower lower bound of height $\Omega(\log \log k)$ for the
  multicolour Ramsey number of the `(2 * k + 1)`-uniform balanced hedgehog $\hat{H}_t^{(2k+1)}$,
  via iterated `two_r_step_up` and `balancedHedgehog_ramsey_le`.
* `theorem_hedgehogs_upper_lower` — combined upper and lower bounds for $\hat{H}_t^{(2k+1)}$,
  pairing `balancedHedgehog_ramsey_upper` with `balancedHedgehog_ramsey_lower`.
* `cfrHedgehog_lemma_counterexample` — counterexample at `k = 7, t = 6` showing the literal
  unrestricted-`t` lower bound for the Conlon–Fox–Rödl hedgehog $H_t^{(k)}$ fails.
* `cfrHedgehog_ramsey_lower` — repaired tower lower bound of height `k - 3` for $H_t^{(k)}$ when
  `5 ≤ k ≤ 13` and `t` is sufficiently large, via `r_plus_one_step_up_second` and
  `gen_hedgehogs_ramsey_le`.
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### Shared Monotonicity and Tower-Stepping Helpers -/

/-- `rainbowRamsey` of a generalized hedgehog is monotone in its body size `t`. -/
private lemma rainbowRamsey_generalizedHedgehog_mono_t {t₁ t₂ k s q p : ℕ}
    (hsk : s ≤ k) (hp : 2 ≤ p) (ht : t₁ ≤ t₂) :
    rainbowRamsey k (generalizedHedgehog t₁ k s hsk) q p ≤
      rainbowRamsey k (generalizedHedgehog t₂ k s hsk) q p := by
  classical
  let n := rainbowRamsey k (generalizedHedgehog t₂ k s hsk) q p
  have hR₂ : IsRainbowRamsey k (generalizedHedgehog t₂ k s hsk) q p n :=
    (rainbowRamsey_le_iff hp).mp le_rfl
  rw [rainbowRamsey_le_iff hp, isRainbowRamsey_iff]
  intro c
  obtain ⟨f₂, hf₂⟩ := isRainbowRamsey_iff.mp hR₂ c
  let embT : Fin t₁ ↪ Fin t₂ := Fin.castLEEmb ht
  let mapSub : {X : Finset (Fin t₁) // X.card = s} → {Y : Finset (Fin t₂) // Y.card = s} :=
    fun X => ⟨X.1.map embT, by rw [Finset.card_map, X.2]⟩
  have hmapSub_inj : Function.Injective mapSub := by
    intro X₁ X₂ h
    apply Subtype.ext
    have h1 : X₁.1.map embT = X₂.1.map embT := congrArg Subtype.val h
    exact Finset.map_injective embT h1
  let ιFun : GeneralizedHedgehogVert t₁ k s → GeneralizedHedgehogVert t₂ k s := fun x =>
    match x with
    | Sum.inl i => Sum.inl (embT i)
    | Sum.inr (X, j) => Sum.inr (mapSub X, j)
  have hι_inj : Function.Injective ιFun := by
    rintro (i₁ | ⟨X₁, j₁⟩) (i₂ | ⟨X₂, j₂⟩) h
    · exact congrArg Sum.inl (embT.injective (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h.symm).elim
    · have hp' := Prod.mk.inj (Sum.inr.inj h)
      rw [hmapSub_inj hp'.1, hp'.2]
  let ι : GeneralizedHedgehogVert t₁ k s ↪ GeneralizedHedgehogVert t₂ k s := ⟨ιFun, hι_inj⟩
  refine ⟨ι.trans f₂, ?_⟩
  rw [spansFewColors_iff] at hf₂ ⊢
  have hsub : colorSet (generalizedHedgehog t₁ k s hsk) c (ι.trans f₂) ⊆
      colorSet (generalizedHedgehog t₂ k s hsk) c f₂ := by
    intro col hcol
    rw [mem_colorSet_iff] at hcol ⊢
    obtain ⟨e, he, rfl⟩ := hcol
    rw [mem_edges_generalizedHedgehog] at he
    obtain ⟨X, rfl⟩ := he
    refine ⟨hedgehogEdge t₂ k s (mapSub X), mem_edges_generalizedHedgehog.mpr ⟨mapSub X, rfl⟩, ?_⟩
    have hmap : (hedgehogEdge t₁ k s X).map (ι.trans f₂) =
        (hedgehogEdge t₂ k s (mapSub X)).map f₂ := by
      rw [← Finset.map_map]
      congr 1
      ext y
      simp only [Finset.mem_map, mem_hedgehogEdge_iff]
      constructor
      · rintro ⟨x, (⟨i, hi, rfl⟩ | ⟨j, rfl⟩), rfl⟩
        · exact Or.inl ⟨embT i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨j, rfl⟩)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hb
          exact ⟨Sum.inl i, Or.inl ⟨i, hi, rfl⟩, rfl⟩
        · exact ⟨Sum.inr (X, j), Or.inr ⟨j, rfl⟩, rfl⟩
    congr 1
    exact Subtype.ext hmap.symm
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hf₂

/-- Trivial body-size lower bound on `rainbowRamsey` of a generalized hedgehog. -/
private lemma body_le_rainbowRamsey_generalizedHedgehog {t k s q p : ℕ}
    (hsk : s ≤ k) (hq : 1 ≤ q) (hp : 2 ≤ p) :
    t ≤ rainbowRamsey k (generalizedHedgehog t k s hsk) q p := by
  have hcard := card_le_rainbowRamsey (generalizedHedgehog t k s hsk) hq hp
  have ht : t ≤ Fintype.card (GeneralizedHedgehogVert t k s) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.le_add_right _ _
  exact ht.trans hcard

/-- Base case for tower inductions from `cliqueRainbowRamsey_fmm`: for `k ≥ 3` and `q ≥ 2`,
`Real.binaryTower 2 t + 1 ≤ r_k(t; q, q)` for all sufficiently large `t`. -/
private lemma tower_two_add_one_le_cliqueRainbowRamsey {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower 2 (t : ℝ) + 1 ≤ (cliqueRainbowRamsey k t q q : ℝ) := by
  obtain ⟨ε, hε, t₁, h⟩ := cliqueRainbowRamsey_fmm (by omega : 2 ≤ k) hq
  let t₀ : ℕ := max (t₁ + 1) (max 2 (Nat.ceil (2 / ε)))
  refine ⟨t₀, fun t ht => ?_⟩
  have ht1 : t > t₁ := by omega
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
  have hteps : 2 / ε ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / ε) ≤ t by omega))
  have hmul : 2 ≤ ε * (t : ℝ) := by linarith [(div_le_iff₀ hε).mp hteps]
  have hpow_le : (t : ℝ) ^ (2 : ℕ) ≤ (t : ℝ) ^ (k - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hexp : (t : ℝ) + 1 ≤ ε * (t : ℝ) ^ (k - 1) := by
    have h1 : (t : ℝ) + 1 ≤ ε * (t : ℝ) ^ (2 : ℕ) := by
      have : ε * (t : ℝ) ^ (2 : ℕ) = (ε * (t : ℝ)) * (t : ℝ) := by ring
      rw [this]
      nlinarith
    have h2 : ε * (t : ℝ) ^ (2 : ℕ) ≤ ε * (t : ℝ) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hpow_le (le_of_lt hε)
    exact h1.trans h2
  have h2t_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hstep1 : Real.binaryTower 2 (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((t : ℝ) + 1) := by
    rw [Real.binaryTower_two, Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  have hstep2 : (2 : ℝ) ^ ((t : ℝ) + 1) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact le_trans hstep1 (le_trans hstep2 (le_of_lt (h t ht1)))

/-- Generic tower-lifting step from a Ramsey stepping-up inequality. -/
private lemma tower_step_from_ramsey {h k k' q q' p C c' s₁ t₂ : ℕ}
    (hh : 1 ≤ h) (hC1 : 1 ≤ C)
    (hs₁ : ∀ s ≥ s₁,
      Real.binaryTower h (s : ℝ) + 1 ≤ (cliqueRainbowRamsey k (s ^ C) q p : ℝ))
    (hstep : ∀ u > t₂,
      2 ^ (cliqueRainbowRamsey k u q p - 1) < cliqueRainbowRamsey k' (u ^ c') q' p) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      Real.binaryTower (h + 1) (s : ℝ) + 1 ≤ (cliqueRainbowRamsey k' (s ^ (C * c')) q' p : ℝ) := by
  refine ⟨max (max s₁ 1) (t₂ + 1), fun s hs => ?_⟩
  have hs_s₁ : s₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_1 : 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs_t₂ : t₂ < s ^ C := by
    have h1 : t₂ + 1 ≤ s := le_trans (le_max_right _ _) hs
    have h2 : s ≤ s ^ C :=
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ C := Nat.pow_le_pow_right hs_1 hC1
    omega
  have hih_s := hs₁ s hs_s₁
  have hst := hstep (s ^ C) hs_t₂
  rw [← pow_mul] at hst
  have htw_pos : (1 : ℝ) ≤ Real.binaryTower h (s : ℝ) :=
    Real.one_le_binaryTower (by exact_mod_cast hs_1)
  have hr_ge1 : 1 ≤ cliqueRainbowRamsey k (s ^ C) q p := by
    have : (2 : ℝ) ≤ (cliqueRainbowRamsey k (s ^ C) q p : ℝ) := by linarith
    have h2 : 2 ≤ cliqueRainbowRamsey k (s ^ C) q p := by exact_mod_cast this
    omega
  have hexp_le : Real.binaryTower h (s : ℝ) ≤
      ((cliqueRainbowRamsey k (s ^ C) q p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr_ge1, Nat.cast_one]
    linarith
  have h2_le : Real.binaryTower (h + 1) (s : ℝ) ≤
      ((2 ^ (cliqueRainbowRamsey k (s ^ C) q p - 1) : ℕ) : ℝ) := by
    rw [Real.binaryTower_succ_of_one_le hh]
    calc (2 : ℝ) ^ Real.binaryTower h (s : ℝ)
        ≤ (2 : ℝ) ^ ((cliqueRainbowRamsey k (s ^ C) q p - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ (cliqueRainbowRamsey k (s ^ C) q p - 1) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          norm_cast
  have hnext : ((2 ^ (cliqueRainbowRamsey k (s ^ C) q p - 1) : ℕ) : ℝ) + 1 ≤
      (cliqueRainbowRamsey k' (s ^ (C * c')) q' p : ℝ) := by
    exact_mod_cast hst
  linarith

/-- Shifting the base `2 ^ x` into the tower height:
`Real.binaryTower (n + 1) (2 ^ x) = Real.binaryTower (n + 2) x`. -/
private lemma tower_two_rpow (n : ℕ) (x : ℝ) :
    Real.binaryTower (n + 1) ((2 : ℝ) ^ x) = Real.binaryTower (n + 2) x := by
  rw [Real.binaryTower_add_one_eq_iterExpTwo, Real.binaryTower_add_one_eq_iterExpTwo,
    Real.iterExpTwo_succ_apply]

/-! ### Elementary Arithmetic and Factorial Bounds -/

/-- For `n ≥ 3`, `2 * n + 2 ≤ 2 ^ n`. -/
private lemma two_mul_add_two_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n + 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h3 | hgt
    · have hn2 : n = 2 := by omega
      subst hn2
      norm_num
    · have ih' := ih (by omega)
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

/-- Elementary product lower bound: `a ^ b * a! ≤ (a + b)!`. -/
private lemma pow_mul_factorial_le_add_factorial (a b : ℕ) :
    a ^ b * a.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : a * (a ^ b * a.factorial) ≤ (a + b + 1) * (a + b).factorial :=
      Nat.mul_le_mul (by omega) ih
    have hlhs : a ^ (b + 1) * a.factorial = a * (a ^ b * a.factorial) := by
      rw [pow_succ']; ring
    rw [hlhs, ← Nat.add_assoc, Nat.factorial_succ]
    exact hstep

/-- Elementary Stirling-free lower bound: `(m / 2) ^ (m / 2) ≤ m!`. -/
private lemma half_pow_half_le_factorial (m : ℕ) : (m / 2) ^ (m / 2) ≤ m.factorial := by
  have h1 : (m / 2) ^ (m / 2) ≤ (m / 2) ^ (m / 2) * (m / 2).factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have h2 := pow_mul_factorial_le_add_factorial (m / 2) (m / 2)
  have h3 : (m / 2 + m / 2).factorial ≤ m.factorial := Nat.factorial_le (by omega)
  exact h1.trans (h2.trans h3)

/-- Binomial bound `(2 * k + 1).choose (k + 1) + 1 ≤ 2 ^ (2 * k + 2)`. -/
private lemma central_choose_add_one_le_two_pow (k : ℕ) :
    (2 * k + 1).choose (k + 1) + 1 ≤ 2 ^ (2 * k + 2) := by
  have hch : (2 * k + 1).choose (k + 1) ≤ 2 ^ (2 * k + 1) := by
    calc (2 * k + 1).choose (k + 1)
        ≤ ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * k + 1) := Nat.sum_range_choose (2 * k + 1)
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ]
  omega

/-- For `C ≥ 1` and `s ≥ max (6 * C) (2 * C * C)`, `(s + 1) ^ C ≤ 2 ^ s`. -/
private lemma succ_pow_le_two_pow {C s : ℕ} (hC : 1 ≤ C) (hs : max (6 * C) (2 * C * C) ≤ s) :
    (s + 1) ^ C ≤ 2 ^ s := by
  have hs6 : 6 * C ≤ s := le_trans (le_max_left _ _) hs
  have hs2 : 2 * C * C ≤ s := le_trans (le_max_right _ _) hs
  let u := s / C
  have hu6 : 6 ≤ u := (Nat.le_div_iff_mul_le hC).mpr (by linarith)
  have hu2C : 2 * C ≤ u := (Nat.le_div_iff_mul_le hC).mpr (by linarith)
  let n := u / 2
  have hn3 : 3 ≤ n := by omega
  have hu1_le : u + 1 ≤ 2 ^ n := by
    have := two_mul_add_two_le_two_pow hn3
    omega
  have hC_le : C ≤ 2 ^ n := by
    have hCn : C ≤ n := by omega
    exact hCn.trans Nat.lt_two_pow_self.le
  have hs_lt : s + 1 ≤ C * (u + 1) := by
    have hdiv := Nat.div_add_mod s C
    have hmod := Nat.mod_lt s hC
    change C * u + s % C = s at hdiv
    rw [mul_add, mul_one]
    omega
  have hbase : s + 1 ≤ 2 ^ u := by
    calc s + 1 ≤ C * (u + 1) := hs_lt
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hC_le hu1_le
      _ = 2 ^ (n + n) := (pow_add 2 n n).symm
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (s + 1) ^ C ≤ (2 ^ u) ^ C := Nat.pow_le_pow_left hbase C
    _ = 2 ^ (u * C) := (pow_mul 2 u C).symm
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self s C)

/-! ### Section 4 Part 1: Balanced Hedgehog Lower Bound and Combined Theorem -/

/-- For `k < 2 ^ 64`, `⌊(1 / 16) * log₂(log₂ k)⌋₊ = 0`. -/
private lemma floor_loglog_eq_zero_of_lt {k : ℕ} (hk : k < 2 ^ 64) :
    ⌊(1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))⌋₊ = 0 := by
  apply Nat.floor_eq_zero.mpr
  by_cases hk1 : k ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;>
      norm_num [Real.logb_zero, Real.logb_one]
  · push Not at hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hlog1_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) hk_gt1
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ (64 : ℝ) := by
      rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hk
    have hlog1_lt : Real.logb 2 (k : ℝ) < (2 : ℝ) ^ (6 : ℝ) := by
      have h1 : Real.logb 2 (k : ℝ) < Real.logb 2 ((2 : ℝ) ^ (64 : ℝ)) :=
        Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hk_pos hk_lt
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
      norm_num at h1 ⊢
      linarith
    have hlog2_lt : Real.logb 2 (Real.logb 2 (k : ℝ)) < 6 := by
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hlog1_pos hlog1_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    linarith

/-- Iterated doubling step-up via `two_r_step_up`: for `3 ≤ m` and every `r : ℕ`,
`Real.binaryTower (r + 2) s + 1 ≤ r_{2^r * m}(s^C; q, m!)` for some `q ≥ m!`, `C ≥ 1`, and
large `s`. -/
private lemma iterated_two_r_step_up {m : ℕ} (hm : 3 ≤ m) (r : ℕ) :
    ∃ q : ℕ, m.factorial ≤ q ∧ ∃ C : ℕ, 1 ≤ C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      Real.binaryTower (r + 2) (s : ℝ) + 1 ≤
        (cliqueRainbowRamsey (2 ^ r * m) (s ^ C) q m.factorial : ℝ) := by
  have hmfac3 : 3 ≤ m.factorial := by
    have : (3 : ℕ).factorial ≤ m.factorial := Nat.factorial_le hm
    exact le_trans (by norm_num) this
  induction r with
  | zero =>
    obtain ⟨s₀, hs₀⟩ := tower_two_add_one_le_cliqueRainbowRamsey hm (by omega : 2 ≤ m.factorial)
    refine ⟨m.factorial, le_rfl, 1, le_rfl, s₀, fun s hs => ?_⟩
    simpa only [pow_zero, one_mul, pow_one, zero_add] using hs₀ s hs
  | succ r ih =>
    obtain ⟨q, hq, C, hC, s₁, hs₁⟩ := ih
    have hk3 : 3 ≤ 2 ^ r * m := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      calc 3 ≤ 1 * m := by omega
        _ ≤ 2 ^ r * m := Nat.mul_le_mul_right m h1
    have hfac : m.factorial ≤ (2 ^ r * m).factorial := by
      apply Nat.factorial_le
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      calc m = 1 * m := (one_mul m).symm
        _ ≤ 2 ^ r * m := Nat.mul_le_mul_right m h1
    obtain ⟨c', hc', t₂, hstep⟩ :=
      two_r_step_up (k := 2 ^ r * m) (q := q) (p := m.factorial) hk3 (by omega) hmfac3 hfac
    obtain ⟨s₀, hs₀⟩ := tower_step_from_ramsey (by omega : 1 ≤ r + 2) hC hs₁ hstep
    have hq' : m.factorial ≤ q * m.factorial := Nat.le_mul_of_pos_left _ (by omega)
    have hmul2 : 2 * (2 ^ r * m) = 2 ^ (r + 1) * m := by rw [pow_succ']; ring
    refine ⟨q * m.factorial, hq', C * c', Nat.mul_pos hC hc', s₀, fun s hs => ?_⟩
    have h := hs₀ s hs
    rw [hmul2] at h
    have hadd : r + 1 + 2 = r + 2 + 1 := by omega
    rw [hadd]
    exact h

/-- Per-`k` lower bound for balanced hedgehogs at `c = 1 / 16`. -/
private lemma balancedHedgehog_ramsey_lower_for_k (k : ℕ) :
    ∃ q : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower ⌊(1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))⌋₊ (t : ℝ) ≤
        (rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) q 2 : ℝ) := by
  by_cases hk : k < 2 ^ 64
  · refine ⟨2, 0, fun t _ => ?_⟩
    rw [floor_loglog_eq_zero_of_lt hk, Real.binaryTower_def, Nat.zero_sub, Real.iterExpTwo_zero,
      balancedHedgehog_def]
    exact_mod_cast body_le_rainbowRamsey_generalizedHedgehog (by omega)
      (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 2)
  · push Not at hk
    let L : ℕ := Nat.log 2 (k + 1)
    have hL64 : 64 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h2L_le : 2 ^ L ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
    have hk_lt_2L1 : k + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
    let m : ℕ := 16 * (k + 1) / L + 2
    have hL_le_k1 : L ≤ k + 1 := Nat.lt_two_pow_self.le.trans h2L_le
    have hm3 : 3 ≤ m := by
      have h1 : 1 ≤ 16 * (k + 1) / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    -- Show `(2 * k + 1).choose (k + 1) + 1 ≤ m!`
    have hchoose_le_mfac : (2 * k + 1).choose (k + 1) + 1 ≤ m.factorial := by
      have hm2_eq : m / 2 = 8 * (k + 1) / L + 1 := by
        have hdiv : 16 * (k + 1) / L / 2 = 8 * (k + 1) / L := by
          rw [Nat.div_div_eq_div_mul]
          have h1 : 16 * (k + 1) = 2 * (8 * (k + 1)) := by ring
          have h2 : L * 2 = 2 * L := by ring
          rw [h1, h2, Nat.mul_div_mul_left _ _ (by norm_num)]
        have hadd : (16 * (k + 1) / L + 2) / 2 = 16 * (k + 1) / L / 2 + 1 := by omega
        exact hadd.trans (by rw [hdiv])
      have hL_le_half_pow : L ≤ 2 ^ (L / 2) := by
        have h := two_mul_add_two_le_two_pow (by omega : 3 ≤ L / 2)
        omega
      have h2half_le_m2 : 2 ^ (L / 2) ≤ m / 2 := by
        have hmul : 2 ^ (L / 2) * L ≤ 8 * (k + 1) := by
          calc 2 ^ (L / 2) * L ≤ 2 ^ (L / 2) * 2 ^ (L / 2) :=
                Nat.mul_le_mul_left _ hL_le_half_pow
            _ = 2 ^ (L / 2 + L / 2) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ k + 1 := h2L_le
            _ ≤ 8 * (k + 1) := by omega
        have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hmul
        omega
      have hexp_ge : 2 * k + 2 ≤ (L / 2) * (m / 2) := by
        have hL_m2 : 8 * (k + 1) ≤ L * (m / 2) := by
          rw [hm2_eq]
          have hmod := Nat.mod_lt (8 * (k + 1)) (by omega : 0 < L)
          calc 8 * (k + 1) = L * (8 * (k + 1) / L) + 8 * (k + 1) % L :=
                (Nat.div_add_mod (8 * (k + 1)) L).symm
            _ ≤ L * (8 * (k + 1) / L) + L := Nat.add_le_add_left (le_of_lt hmod) _
            _ = L * (8 * (k + 1) / L + 1) := by ring
        have h3 : 3 * (2 * k + 2) ≤ 3 * ((L / 2) * (m / 2)) := by
          calc 3 * (2 * k + 2) = 6 * (k + 1) := by ring
            _ ≤ 8 * (k + 1) := by omega
            _ ≤ L * (m / 2) := hL_m2
            _ ≤ (3 * (L / 2)) * (m / 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 3 * ((L / 2) * (m / 2)) := by ring
        omega
      calc (2 * k + 1).choose (k + 1) + 1
          ≤ 2 ^ (2 * k + 2) := central_choose_add_one_le_two_pow k
        _ ≤ 2 ^ ((L / 2) * (m / 2)) := Nat.pow_le_pow_right (by norm_num) hexp_ge
        _ = (2 ^ (L / 2)) ^ (m / 2) := pow_mul 2 (L / 2) (m / 2)
        _ ≤ (m / 2) ^ (m / 2) := Nat.pow_le_pow_left h2half_le_m2 (m / 2)
        _ ≤ m.factorial := half_pow_half_le_factorial m
    -- Choose `j := Nat.log 2 (L / 32)` so `2 ^ j * m ≤ k + 1`
    let j : ℕ := Nat.log 2 (L / 32)
    have h2j_le_div : 2 ^ j ≤ L / 32 := Nat.pow_log_le_self 2 (by omega)
    have h32_2j_le : 32 * 2 ^ j ≤ L := by omega
    have h2jm_le : 2 ^ j * m ≤ k + 1 := by
      have hterm1 : 32 * (2 ^ j * (16 * (k + 1) / L)) ≤ 16 * (k + 1) := by
        calc 32 * (2 ^ j * (16 * (k + 1) / L))
            = (32 * 2 ^ j) * (16 * (k + 1) / L) := by ring
          _ ≤ L * (16 * (k + 1) / L) := Nat.mul_le_mul_right _ h32_2j_le
          _ ≤ 16 * (k + 1) := Nat.mul_div_le (16 * (k + 1)) L
      have h2t1 : 2 * (2 ^ j * (16 * (k + 1) / L)) ≤ k + 1 := by omega
      have h4t2 : 4 * 2 ^ j ≤ k + 1 := by omega
      have h2m : 2 * (2 ^ j * m) = 2 * (2 ^ j * (16 * (k + 1) / L)) + 4 * 2 ^ j := by
        dsimp only [m]; ring
      omega
    -- Apply `iterated_two_r_step_up` at `r = j`
    obtain ⟨q₁, hq₁_ge, C, hC1, s₀, hs₀⟩ := iterated_two_r_step_up hm3 j
    let qk : ℕ := q₁.choose ((2 * k + 1).choose (k + 1))
    let C' : ℕ := C + 1
    have hC'1 : 1 ≤ C' := by omega
    have hC'pos : (0 : ℝ) < (C' : ℝ) := Nat.cast_pos.mpr hC'1
    -- Lift from `2 ^ j * m` to `k + 1` and transfer to `balancedHedgehog`
    let s₁ : ℕ := max s₀ (max (k + 1) 2)
    have hbal_pow : ∀ s ≥ s₁, Real.binaryTower (j + 2) (s : ℝ) ≤
        (rainbowRamsey (2 * k + 1) (balancedHedgehog (s ^ C') (2 * k + 1)) qk 2 : ℝ) := by
      intro s hs
      have hs_s0 : s₀ ≤ s := le_trans (le_max_left _ _) hs
      have hs_k1 : k + 1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
      have hs_2 : 2 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
      have hbase := hs₀ s hs_s0
      have hmfac2 : 2 ≤ m.factorial := by
        have := Nat.factorial_le hm3
        norm_num at this
        omega
      have hch_ge2 : 2 ≤ (2 * k + 1).choose (k + 1) + 1 := by
        have := Nat.choose_pos (by omega : k + 1 ≤ 2 * k + 1)
        omega
      have hchain : cliqueRainbowRamsey (2 ^ j * m) (s ^ C) q₁ m.factorial ≤
          rainbowRamsey (2 * k + 1) (balancedHedgehog (s ^ C') (2 * k + 1)) qk 2 := by
        have hstep1 := cliqueRainbowRamsey_le_of_le_k (t := s ^ C) (q := q₁) h2jm_le hmfac2
        have hstep2 := cliqueRainbowRamsey_antitone_p
          (k := k + 1) (t := s ^ C + (k + 1 - 2 ^ j * m)) (q := q₁) hch_ge2 hchoose_le_mfac
        have hstep3 := balancedHedgehog_ramsey_le (k := k) (q := q₁)
          (t := s ^ C + (k + 1 - 2 ^ j * m)) (by omega)
        have htsize : s ^ C + (k + 1 - 2 ^ j * m) ≤ s ^ C' := by
          have hs_pow : s ≤ s ^ C :=
            calc s = s ^ 1 := (pow_one s).symm
              _ ≤ s ^ C := Nat.pow_le_pow_right (by omega) hC1
          have h2s : 2 * s ^ C ≤ s ^ C' := by
            dsimp only [C']
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ hs_2
          omega
        have hstep4 : rainbowRamsey (2 * k + 1)
            (balancedHedgehog (s ^ C + (k + 1 - 2 ^ j * m)) (2 * k + 1)) qk 2 ≤
            rainbowRamsey (2 * k + 1) (balancedHedgehog (s ^ C') (2 * k + 1)) qk 2 := by
          rw [balancedHedgehog_def, balancedHedgehog_def]
          exact rainbowRamsey_generalizedHedgehog_mono_t (by omega) (by norm_num) htsize
        exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
      have hchainR : (cliqueRainbowRamsey (2 ^ j * m) (s ^ C) q₁ m.factorial : ℝ) ≤
          (rainbowRamsey (2 * k + 1) (balancedHedgehog (s ^ C') (2 * k + 1)) qk 2 : ℝ) := by
        exact_mod_cast hchain
      linarith
    -- Remove exponent `C'` at the cost of 1 tower height
    let sMin : ℕ := max s₁ (max (6 * C') (2 * C' * C'))
    refine ⟨qk, sMin ^ C', fun t ht => ?_⟩
    let s : ℕ := ⌊(t : ℝ) ^ (1 / (C' : ℝ))⌋₊
    have hs_pow_le : s ^ C' ≤ t := by
      have h1 : (s : ℝ) ≤ (t : ℝ) ^ (1 / (C' : ℝ)) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg t) _)
      have h2 : (s : ℝ) ^ C' ≤ ((t : ℝ) ^ (1 / (C' : ℝ))) ^ C' :=
        pow_le_pow_left₀ (Nat.cast_nonneg s) h1 C'
      have h3 : ((t : ℝ) ^ (1 / (C' : ℝ))) ^ C' = (t : ℝ) := by
        rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg t),
          one_div_mul_cancel (ne_of_gt hC'pos), Real.rpow_one]
      rw [h3] at h2
      exact_mod_cast h2
    have hs_ge_min : sMin ≤ s := by
      apply Nat.le_floor
      have ht1 : (sMin : ℝ) ^ C' ≤ (t : ℝ) := by exact_mod_cast ht
      have h1 := Real.rpow_le_rpow (by positivity) ht1 (by positivity : (0 : ℝ) ≤ 1 / (C' : ℝ))
      have hlhs : ((sMin : ℝ) ^ C') ^ (1 / (C' : ℝ)) = (sMin : ℝ) := by
        rw [← Real.rpow_natCast (sMin : ℝ), ← Real.rpow_mul (Nat.cast_nonneg sMin),
          mul_one_div_cancel (ne_of_gt hC'pos), Real.rpow_one]
      rwa [hlhs] at h1
    have ht_le_two_s : (t : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by
      have hlt : (t : ℝ) ^ (1 / (C' : ℝ)) < ((s + 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one ((t : ℝ) ^ (1 / (C' : ℝ)))
      have hpow_lt : (t : ℝ) < ((s + 1 : ℕ) : ℝ) ^ C' := by
        have h1 : ((t : ℝ) ^ (1 / (C' : ℝ))) ^ C' < ((s + 1 : ℕ) : ℝ) ^ C' :=
          pow_lt_pow_left₀ hlt (Real.rpow_nonneg (Nat.cast_nonneg t) _) (by omega)
        have h2 : ((t : ℝ) ^ (1 / (C' : ℝ))) ^ C' = (t : ℝ) := by
          rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg t),
            one_div_mul_cancel (ne_of_gt hC'pos), Real.rpow_one]
        rwa [h2] at h1
      have ht_le_nat : t ≤ (s + 1) ^ C' := by
        have : t < (s + 1) ^ C' := by exact_mod_cast hpow_lt
        omega
      have hnat : t ≤ 2 ^ s :=
        ht_le_nat.trans (succ_pow_le_two_pow hC'1 (le_trans (le_max_right _ _) hs_ge_min))
      rw [Real.rpow_natCast]
      exact_mod_cast hnat
    -- Bound the tower height `⌊(1 / 16) * log₂(log₂ k)⌋₊ ≤ j + 1`
    have hheight : ⌊(1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))⌋₊ ≤ j + 1 := by
      have hdiv_lt : L / 32 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L / 32)
      have hL_lt : L + 1 < 2 ^ (j + 7) := by
        have hL32 : L < 2 ^ (j + 1) * 32 := (Nat.div_lt_iff_lt_mul (by norm_num)).mp hdiv_lt
        have hpow : 2 ^ (j + 1) * 32 = 2 ^ (j + 6) := by
          rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
        have hpow2 : 2 ^ (j + 7) = 2 * 2 ^ (j + 6) := by
          rw [show j + 7 = (j + 6) + 1 by omega, pow_succ']
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := by
          have : 1 ≤ 2 ^ 64 := Nat.one_le_pow _ _ (by norm_num)
          omega
        exact_mod_cast this
      have hk_gt1 : (1 : ℝ) < (k : ℝ) := by
        have : 2 ≤ 2 ^ 64 := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        exact_mod_cast (show 1 < k by omega)
      have hlog1_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) hk_gt1
      have hk_lt_real : (k : ℝ) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (show k < 2 ^ (L + 1) by omega)
      have hlog1_lt : Real.logb 2 (k : ℝ) < (2 : ℝ) ^ ((j + 7 : ℕ) : ℝ) := by
        have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hk_pos hk_lt_real
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
        have h2 : ((L + 1 : ℕ) : ℝ) < (2 : ℝ) ^ ((j + 7 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hL_lt
        exact h1.trans h2
      have hlog2_lt : Real.logb 2 (Real.logb 2 (k : ℝ)) < ((j + 7 : ℕ) : ℝ) := by
        have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hlog1_pos hlog1_lt
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
      have hprod_lt : (1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ)) < ((j + 1 + 1 : ℕ) : ℝ) := by
        push_cast at hlog2_lt ⊢
        linarith
      exact Nat.le_of_lt_succ ((Nat.floor_lt' (by omega)).mpr hprod_lt)
    -- Combine all bounds
    calc Real.binaryTower ⌊(1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))⌋₊ (t : ℝ)
        ≤ Real.binaryTower (j + 1) (t : ℝ) := by
          rw [Real.binaryTower_def, Real.binaryTower_def]
          exact Real.iterExpTwo_le_of_le (by omega) (t : ℝ)
      _ ≤ Real.binaryTower (j + 1) ((2 : ℝ) ^ (s : ℝ)) :=
          Real.monotone_binaryTower (j + 1) ht_le_two_s
      _ = Real.binaryTower (j + 2) (s : ℝ) := tower_two_rpow j (s : ℝ)
      _ ≤ (rainbowRamsey (2 * k + 1) (balancedHedgehog (s ^ C') (2 * k + 1)) qk 2 : ℝ) :=
          hbal_pow s (le_trans (le_max_left _ _) hs_ge_min)
      _ ≤ (rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) qk 2 : ℝ) := by
          rw [balancedHedgehog_def, balancedHedgehog_def]
          exact_mod_cast rainbowRamsey_generalizedHedgehog_mono_t (by omega)
            (by norm_num) hs_pow_le

/-- **Theorem `thm:hedgehogs_upper` (part (b))**: There exist an absolute constant `c > 0` and a
colour-count function `q : ℕ → ℕ` such that for every `k` and all sufficiently large `t`, the
multicolour Ramsey number of the `(2 * k + 1)`-uniform balanced hedgehog $\hat{H}_t^{(2k+1)}$ is
at least `Real.binaryTower ⌊c * log₂(log₂ k)⌋₊ t`. -/
theorem balancedHedgehog_ramsey_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℕ → ℕ, ∀ k : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower ⌊c * Real.logb 2 (Real.logb 2 (k : ℝ))⌋₊ (t : ℝ) ≤
        (rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) (q k) 2 : ℝ) := by
  classical
  refine ⟨1 / 16, by norm_num, fun k => (balancedHedgehog_ramsey_lower_for_k k).choose,
    fun k => (balancedHedgehog_ramsey_lower_for_k k).choose_spec⟩

/-- **Theorem `thm:hedgehogs_upper` (combined)**: For odd-uniform balanced hedgehogs
$\hat{H}_t^{(2k+1)}$, the two-colour Ramsey number is polynomial ($\le t^{k+3}$), whereas the
`q(k)`-colour Ramsey number grows at least as a tower of height $\Omega(\log \log k)$. -/
theorem theorem_hedgehogs_upper_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℕ → ℕ, ∀ k : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) 2 2 ≤ t ^ (k + 3) ∧
      Real.binaryTower ⌊c * Real.logb 2 (Real.logb 2 (k : ℝ))⌋₊ (t : ℝ) ≤
        (rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) (q k) 2 : ℝ) := by
  obtain ⟨c, hc, q, hlow⟩ := balancedHedgehog_ramsey_lower
  refine ⟨c, hc, q, fun k => ?_⟩
  obtain ⟨t₁, hup⟩ := balancedHedgehog_ramsey_upper k
  obtain ⟨t₂, hlo⟩ := hlow k
  exact ⟨max t₁ t₂, fun t ht =>
    ⟨hup t (le_trans (le_max_left _ _) ht), hlo t (le_trans (le_max_right _ _) ht)⟩⟩

/-! ### Section 4 Part 2: Conlon–Fox–Rödl Hedgehog Counterexample and Repaired Bound -/

/-- Counterexample to the literal unrestricted-`t` lower bound for Conlon–Fox–Rödl hedgehogs at
`k = 7, t = 6`: `cfrHedgehog 6 7` has `7` vertices and only `1` edge, so its `q`-colour Ramsey
number is at most `7`, whereas `Real.binaryTower (7 - 3) (6 ^ c) ≥ Real.binaryTower 4 1 = 16 > 7`
for all `c > 0`. -/
theorem cfrHedgehog_lemma_counterexample :
    ∀ (c : ℝ) (q : ℕ), 0 < c → 1 ≤ q →
      (rainbowRamsey 7 (cfrHedgehog 6 7) q 2 : ℝ) < Real.binaryTower (7 - 3) ((6 : ℝ) ^ c) := by
  classical
  intro c q hc _
  have hramsey_le : rainbowRamsey 7 (cfrHedgehog 6 7) q 2 ≤ 7 := by
    rw [cfrHedgehog_def, rainbowRamsey_le_iff (by norm_num), isRainbowRamsey_iff]
    intro χ
    let X₀ : {X : Finset (Fin 6) // X.card = 7 - 1} := ⟨Finset.univ, by simp⟩
    have huniq : ∀ X : {X : Finset (Fin 6) // X.card = 7 - 1}, X = X₀ := fun X =>
      Subtype.ext (Finset.eq_univ_of_card X.1 (by simpa using X.2))
    have hcardSub : Fintype.card {X : Finset (Fin 6) // X.card = 7 - 1} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨X₀, huniq⟩
    have hcardVert : Fintype.card (GeneralizedHedgehogVert 6 7 (7 - 1)) = 7 := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcardSub]
    let f : GeneralizedHedgehogVert 6 7 (7 - 1) ↪ Fin 7 :=
      (Fintype.equivFinOfCardEq hcardVert).toEmbedding
    refine ⟨f, ?_⟩
    rw [spansFewColors_iff]
    let col₀ : Fin q :=
      χ ⟨(hedgehogEdge 6 7 (7 - 1) X₀).map f, by
        rw [Finset.card_map]; exact card_hedgehogEdge (Nat.sub_le 7 1) X₀⟩
    have hsub : colorSet (generalizedHedgehog 6 7 (7 - 1) (Nat.sub_le 7 1)) χ f ⊆ {col₀} := by
      intro col hcol
      rw [mem_colorSet_iff] at hcol
      obtain ⟨e, he, rfl⟩ := hcol
      rw [mem_edges_generalizedHedgehog] at he
      obtain ⟨X, rfl⟩ := he
      rw [Finset.mem_singleton]
      have hX : X = X₀ := huniq X
      subst hX
      rfl
    calc (colorSet (generalizedHedgehog 6 7 (7 - 1) (Nat.sub_le 7 1)) χ f).card
        ≤ ({col₀} : Finset (Fin q)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton col₀
      _ < 2 := by norm_num
  have hramsey_real : (rainbowRamsey 7 (cfrHedgehog 6 7) q 2 : ℝ) ≤ 7 := by
    exact_mod_cast hramsey_le
  have h6c : (1 : ℝ) ≤ (6 : ℝ) ^ c := le_of_lt (Real.one_lt_rpow (by norm_num) hc)
  have htw4 : Real.binaryTower 4 (1 : ℝ) = 16 := by
    rw [Real.binaryTower_succ_of_one_le (by norm_num : 1 ≤ 3),
      Real.binaryTower_succ_of_one_le (by norm_num : 1 ≤ 2), Real.binaryTower_two]
    norm_num
  have htw_ge : (16 : ℝ) ≤ Real.binaryTower (7 - 3) ((6 : ℝ) ^ c) := by
    rw [show (7 - 3 : ℕ) = 4 by norm_num, ← htw4]
    exact Real.monotone_binaryTower 4 h6c
  linarith

/-- `catalan` is monotone: `catalan n ≤ catalan (n + 1)`. -/
private lemma catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have h := Finset.single_le_sum (f := fun i : Fin (n + 1) => catalan i * catalan (n - i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 1)))
  simpa [catalan_zero] using h

/-- For `4 ≤ ℓ`, `14 ≤ catalan ℓ`. -/
private lemma fourteen_le_catalan {ℓ : ℕ} (hℓ : 4 ≤ ℓ) : 14 ≤ catalan ℓ := by
  have hmono : Monotone catalan := monotone_nat_of_le_succ catalan_le_succ
  have h4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div]
    decide
  exact h4 ▸ hmono hℓ

/-- Repaired lower bound for Conlon–Fox–Rödl hedgehogs (`5 ≤ k ≤ 13`, sufficiently large `t`):
there exist `c > 0`, `q : ℕ`, and `t₀ : ℕ` such that for all `t ≥ t₀`,
`Real.binaryTower (k - 3) (t ^ c) ≤ rainbowRamsey k (cfrHedgehog t k) q 2`. -/
theorem cfrHedgehog_ramsey_lower {k : ℕ} (hk5 : 5 ≤ k) (hk13 : k ≤ 13) :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower (k - 3) ((t : ℝ) ^ c) ≤ (rainbowRamsey k (cfrHedgehog t k) q 2 : ℝ) := by
  have hind : ∀ m : ℕ, 4 ≤ m →
      ∃ q : ℕ, 14 ≤ q ∧ ∃ C : ℕ, 1 ≤ C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
        Real.binaryTower (m - 2) (s : ℝ) + 1 ≤ (cliqueRainbowRamsey m (s ^ C) q 14 : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h4 | hgt
      · have hm3 : m = 3 := by omega
        subst hm3
        obtain ⟨s₀, hs₀⟩ :=
          tower_two_add_one_le_cliqueRainbowRamsey (k := 4) (q := 14) (by norm_num) (by norm_num)
        exact ⟨14, le_rfl, 1, le_rfl, s₀, fun s hs => by simpa only [pow_one] using hs₀ s hs⟩
      · obtain ⟨q, hq14, C, hC1, s₁, hs₁⟩ := ih (by omega)
        obtain ⟨c', hc'1, t₂, hstep⟩ :=
          r_plus_one_step_up_second (k := m) (q := q) (p := 14) (by omega) (by omega)
            (by norm_num) (fourteen_le_catalan (by omega))
        obtain ⟨s₀, hs₀⟩ := tower_step_from_ramsey (by omega : 1 ≤ m - 2) hC1 hs₁ hstep
        refine ⟨2 * q + 14, by omega, C * c', Nat.mul_pos hC1 hc'1, s₀, fun s hs => ?_⟩
        have hsub : m + 1 - 2 = m - 2 + 1 := by omega
        rw [hsub]
        exact hs₀ s hs
  obtain ⟨q', hq'14, C, hC1, s₀, hs₀⟩ := hind (k - 1) (by omega)
  have hchoose_eq : k.choose (k - 1) = k := by
    rw [← Nat.choose_symm (Nat.sub_le k 1)]
    have hsub : k - (k - 1) = 1 := by omega
    rw [hsub, Nat.choose_one_right]
  let q : ℕ := q'.choose (k.choose (k - 1))
  have hcfr_pow : ∀ s ≥ s₀, Real.binaryTower (k - 3) (s : ℝ) ≤
      (rainbowRamsey k (cfrHedgehog (s ^ C) k) q 2 : ℝ) := by
    intro s hs
    have h1 := hs₀ s hs
    have hsub : k - 1 - 2 = k - 3 := by omega
    rw [hsub] at h1
    have hanti : cliqueRainbowRamsey (k - 1) (s ^ C) q' 14 ≤
        cliqueRainbowRamsey (k - 1) (s ^ C) q' (1 * k.choose (k - 1) + 1) :=
      cliqueRainbowRamsey_antitone_p (by rw [hchoose_eq]; omega) (by rw [hchoose_eq]; omega)
    have hred : cliqueRainbowRamsey (k - 1) (s ^ C) q' (1 * k.choose (k - 1) + 1) ≤
        rainbowRamsey k (cfrHedgehog (s ^ C) k) q 2 := by
      rw [cfrHedgehog_def]
      exact gen_hedgehogs_ramsey_le (k := k) (s := k - 1) (q := q') (p' := 1) (t := s ^ C)
        (Nat.sub_le k 1) le_rfl (by rw [hchoose_eq]; omega)
    have hchain : (cliqueRainbowRamsey (k - 1) (s ^ C) q' 14 : ℝ) ≤
        (rainbowRamsey k (cfrHedgehog (s ^ C) k) q 2 : ℝ) := by
      exact_mod_cast hanti.trans hred
    linarith
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  let c : ℝ := 1 / (2 * (C : ℝ))
  refine ⟨c, by positivity, q, max (s₀ ^ C) (2 ^ (2 * C)), fun t ht => ?_⟩
  let s : ℕ := ⌊(t : ℝ) ^ (1 / (C : ℝ))⌋₊
  have hs_pow_le : s ^ C ≤ t := by
    have h1 : (s : ℝ) ≤ (t : ℝ) ^ (1 / (C : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg t) _)
    have h2 : (s : ℝ) ^ C ≤ ((t : ℝ) ^ (1 / (C : ℝ))) ^ C :=
      pow_le_pow_left₀ (Nat.cast_nonneg s) h1 C
    have h3 : ((t : ℝ) ^ (1 / (C : ℝ))) ^ C = (t : ℝ) := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg t),
        one_div_mul_cancel (ne_of_gt hCpos), Real.rpow_one]
    rw [h3] at h2
    exact_mod_cast h2
  have hs_ge_s₀ : s₀ ≤ s := by
    apply Nat.le_floor
    have ht1 : (s₀ : ℝ) ^ C ≤ (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht)
    have h1 := Real.rpow_le_rpow (by positivity) ht1 (by positivity : (0 : ℝ) ≤ 1 / (C : ℝ))
    have hlhs : ((s₀ : ℝ) ^ C) ^ (1 / (C : ℝ)) = (s₀ : ℝ) := by
      rw [← Real.rpow_natCast (s₀ : ℝ), ← Real.rpow_mul (Nat.cast_nonneg s₀),
        mul_one_div_cancel (ne_of_gt hCpos), Real.rpow_one]
    rwa [hlhs] at h1
  have hu_le_s : (t : ℝ) ^ c ≤ (s : ℝ) := by
    let u : ℝ := (t : ℝ) ^ c
    have hu2_eq : u ^ 2 = (t : ℝ) ^ (1 / (C : ℝ)) := by
      dsimp only [u, c]
      rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg t)]
      congr 1
      push_cast
      field_simp [ne_of_gt hCpos]
    have hu_ge2 : (2 : ℝ) ≤ u := by
      have ht2 : ((2 : ℝ) ^ (2 * C)) ≤ (t : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) ht)
      have h1 := Real.rpow_le_rpow (by positivity) ht2 (by positivity : (0 : ℝ) ≤ c)
      have hlhs : ((2 : ℝ) ^ (2 * C)) ^ c = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
        have hmul : ((2 * C : ℕ) : ℝ) * c = 1 := by
          dsimp only [c]
          push_cast
          field_simp [ne_of_gt hCpos]
        rw [hmul, Real.rpow_one]
      rwa [hlhs] at h1
    have hfl : (t : ℝ) ^ (1 / (C : ℝ)) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
    rw [← hu2_eq] at hfl
    nlinarith
  calc Real.binaryTower (k - 3) ((t : ℝ) ^ c)
      ≤ Real.binaryTower (k - 3) (s : ℝ) := Real.monotone_binaryTower (k - 3) hu_le_s
    _ ≤ (rainbowRamsey k (cfrHedgehog (s ^ C) k) q 2 : ℝ) := hcfr_pow s hs_ge_s₀
    _ ≤ (rainbowRamsey k (cfrHedgehog t k) q 2 : ℝ) := by
        rw [cfrHedgehog_def, cfrHedgehog_def]
        exact_mod_cast rainbowRamsey_generalizedHedgehog_mono_t (Nat.sub_le k 1)
          (by norm_num) hs_pow_le

end Papers.arxiv_2202_14032

end
