module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawoud Ahmadi Dastjerdi, Mahdi Aghaee,
   "Shift limits of a non-autonomous system", arXiv:2206.10511,
   https://arxiv.org/abs/2206.10511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_10511.Defs

/-!
# Counterexamples to Literal Source Wording (`arXiv:2206.10511`)

This module formalizes compiling counterexamples on genuine intended-domain carriers for the first
three discrepancies in `main.tex` (`arXiv:2206.10511`) (the fourth,
on strong specification shift-limit transfer, is in
`Papers.arxiv_2206_10511.SSPTransferCounterexample`):

1. **Literal Definition 3.2(3) (`\label{defn local Spi}`) and Vasisht–Das Theorem 4.1 (cited
   before Corollary 3.11)**:
   The source writes the unshifted blocks $f_{\sigma_1\cdots\sigma_n}(x_k)$ and
   $f_{\sigma_1\cdots\sigma_{j-kn}}(x_{k+1})$ (`HasLiteralLWSAlong`) instead of the time-shifted
   blocks $f_{\sigma_{kn+1}\cdots\sigma_{(k+1)n}}(x_{k+1})$ and
   $f_{\sigma_{kn+1}\cdots\sigma_j}(x_{k+1})$ (`HasLWSAlong`, Vasisht–Das [20, Definition 3.2]).
   On the compact metric unit interval `UnitInterval = Set.Icc (0 : ℝ) 1` with the surjective
   tent maps $f_0(x) = \min(2x, 2 - 2x)$ and $f_1(x) = 1 - f_0(x)$ over the full shift
   `⊤ : Subshift Bool ℕ`, repaired `HasLWSAlong` holds along every sequence (in particular along
   every transitive point `t`), whereas literal `HasLiteralLWSAlong` fails even along a transitive
   point `t` (`erratum_literal_lws_counterexample`).
2. **Definition 4.1(1) (`\label{def orbitdefn}`)**:
   Quantifying regular periodicity only over $i \ge 1$ fails to imply periodicity
   (`IsPeriodicAlong`, which requires $f_{\sigma_1\cdots\sigma_p}(x) = x$, corresponding to
   $i = 0$). On `Bool` with `f₀ _ = false`, `f₁ = id`, `σ = 0 1^∞`, `p = 1`, `x = true`, every
   $i \ge 1$ satisfies `ndsBlock f σ i true = false = ndsBlock f σ (i + 1) true`, while
   `ndsBlock f σ 1 true = false` (`erratum_regular_periodic_pos_counterexample`).
3. **Proposition 4.9 (`\label{prop transPer}`)**:
   The lower bound $1 \le k < p$ fails both at $p = 1$ (where
   `{k : ℕ | 1 ≤ k ∧ k < 1} = ∅`) and at $p = 2$ on `UnitInterval` with `f₀ = id`,
   `f₁(x) = 1 - x`, `σ = (0011)^∞`, where `1` has period $2$ along a transitive point $t$ and
   along $\tau^0(\sigma) = \sigma$, but is not periodic of period $2$ along
   $\tau^1(\sigma) = (0110)^∞$ (`erratum_transPer_lower_bound_counterexample`).
-/

@[expose] public section

noncomputable section

open Function Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2206_10511

/-! ### 1. Literal Definition 3.2(3) and Vasisht–Das Theorem 4.1 (before Corollary 3.11) -/

section LiteralLWS

/-- The compact metric unit interval `[0, 1]`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- Left endpoint `0 ∈ [0, 1]`. -/
def unitZero : UnitInterval := ⟨0, by norm_num, by norm_num⟩

/-- Right endpoint `1 ∈ [0, 1]`. -/
def unitOne : UnitInterval := ⟨1, by norm_num, by norm_num⟩

/-- Reflection `x ↦ 1 - x` on `UnitInterval`. -/
def unitReflect (x : UnitInterval) : UnitInterval :=
  ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩

/-- Continuity of `unitReflect`. -/
theorem continuous_unitReflect : Continuous unitReflect :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

/-- `unitReflect` is an involution. -/
theorem unitReflect_unitReflect (x : UnitInterval) : unitReflect (unitReflect x) = x := by
  ext
  simp [unitReflect]

/-- Up-tent map `x ↦ min (2 * x) (2 - 2 * x)` on `UnitInterval`. -/
def tentMap (x : UnitInterval) : UnitInterval :=
  ⟨min (2 * x.1) (2 - 2 * x.1),
    le_min (by linarith [x.2.1]) (by linarith [x.2.2]),
    by
      rcases le_total x.1 (1 / 2) with hx | hx
      · exact min_le_of_left_le (by linarith)
      · exact min_le_of_right_le (by linarith)⟩

/-- Continuity of `tentMap`. -/
theorem continuous_tentMap : Continuous tentMap :=
  Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))) _

/-- Binary tent-map pair `false ↦ tentMap`, `true ↦ unitReflect ∘ tentMap` on `UnitInterval`. -/
def tentMaps : Bool → UnitInterval → UnitInterval
  | false => tentMap
  | true => unitReflect ∘ tentMap

/-- Continuity of `tentMaps a`. -/
theorem continuous_tentMaps (a : Bool) : Continuous (tentMaps a) := by
  cases a
  · exact continuous_tentMap
  · exact continuous_unitReflect.comp continuous_tentMap

private theorem dist_tentMaps_le (a : Bool) (x y : UnitInterval) :
    dist (tentMaps a x) (tentMaps a y) ≤ 2 * dist x y := by
  simp only [Subtype.dist_eq, Real.dist_eq]
  have htent : |min (2 * x.1) (2 - 2 * x.1) - min (2 * y.1) (2 - 2 * y.1)| ≤ 2 * |x.1 - y.1| := by
    rw [abs_le]
    rcases le_total x.1 (1 / 2) with hx | hx <;> rcases le_total y.1 (1 / 2) with hy | hy
    · have h1 : min (2 * x.1) (2 - 2 * x.1) = 2 * x.1 := min_eq_left (by linarith)
      have h2 : min (2 * y.1) (2 - 2 * y.1) = 2 * y.1 := min_eq_left (by linarith)
      rw [h1, h2]
      rcases le_total x.1 y.1 with hxy | hxy
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
    · have h1 : min (2 * x.1) (2 - 2 * x.1) = 2 * x.1 := min_eq_left (by linarith)
      have h2 : min (2 * y.1) (2 - 2 * y.1) = 2 - 2 * y.1 := min_eq_right (by linarith)
      rw [h1, h2, abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · have h1 : min (2 * x.1) (2 - 2 * x.1) = 2 - 2 * x.1 := min_eq_right (by linarith)
      have h2 : min (2 * y.1) (2 - 2 * y.1) = 2 * y.1 := min_eq_left (by linarith)
      rw [h1, h2, abs_of_nonneg (by linarith)]
      constructor <;> linarith
    · have h1 : min (2 * x.1) (2 - 2 * x.1) = 2 - 2 * x.1 := min_eq_right (by linarith)
      have h2 : min (2 * y.1) (2 - 2 * y.1) = 2 - 2 * y.1 := min_eq_right (by linarith)
      rw [h1, h2]
      rcases le_total x.1 y.1 with hxy | hxy
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
  cases a
  · exact htent
  · simp only [tentMaps, comp_apply, unitReflect, tentMap]
    have heq : 1 - min (2 * x.1) (2 - 2 * x.1) - (1 - min (2 * y.1) (2 - 2 * y.1)) =
        -(min (2 * x.1) (2 - 2 * x.1) - min (2 * y.1) (2 - 2 * y.1)) := by ring
    rw [heq, abs_neg]
    exact htent

private theorem dist_ndsBlock_tentMaps_le (σ : ℕ → Bool) (r : ℕ) (x y : UnitInterval) :
    dist (ndsBlock tentMaps σ r x) (ndsBlock tentMaps σ r y) ≤ (2 : ℝ) ^ r * dist x y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ndsBlock_succ, comp_apply, comp_apply, pow_succ', mul_assoc]
    exact (dist_tentMaps_le _ _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem exists_preimage_tentMaps_close (a : Bool) (u z : UnitInterval) :
    ∃ w : UnitInterval,
      tentMaps a w = z ∧ dist w u ≤ dist z (tentMaps a u) / 2 := by
  cases a
  · rcases le_total u.1 (1 / 2) with hu | hu
    · refine ⟨⟨z.1 / 2, by linarith [z.2.1], by linarith [z.2.2]⟩, ?_, ?_⟩
      · ext
        simp only [tentMaps, tentMap]
        have : 2 * (z.1 / 2) = z.1 := by ring
        rw [this]
        exact min_eq_left (by linarith [z.2.2])
      · simp only [Subtype.dist_eq, Real.dist_eq, tentMaps, tentMap,
          min_eq_left (by linarith : 2 * u.1 ≤ 2 - 2 * u.1)]
        have heq : z.1 / 2 - u.1 = (z.1 - 2 * u.1) / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · refine ⟨⟨1 - z.1 / 2, by linarith [z.2.2], by linarith [z.2.1]⟩, ?_, ?_⟩
      · ext
        simp only [tentMaps, tentMap]
        have hmin : min (2 * (1 - z.1 / 2)) (2 - 2 * (1 - z.1 / 2)) = z.1 := by
          have : 2 - 2 * (1 - z.1 / 2) = z.1 := by ring
          rw [this]
          exact min_eq_right (by linarith [z.2.2])
        exact hmin
      · simp only [Subtype.dist_eq, Real.dist_eq, tentMaps, tentMap,
          min_eq_right (by linarith : 2 - 2 * u.1 ≤ 2 * u.1)]
        have heq : 1 - z.1 / 2 - u.1 = -(z.1 - (2 - 2 * u.1)) / 2 := by ring
        rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rcases le_total u.1 (1 / 2) with hu | hu
    · refine ⟨⟨(1 - z.1) / 2, by linarith [z.2.2], by linarith [z.2.1]⟩, ?_, ?_⟩
      · ext
        simp only [tentMaps, comp_apply, unitReflect, tentMap]
        have hmin : min (2 * ((1 - z.1) / 2)) (2 - 2 * ((1 - z.1) / 2)) = 1 - z.1 := by
          have : 2 * ((1 - z.1) / 2) = 1 - z.1 := by ring
          rw [this]
          exact min_eq_left (by linarith [z.2.1])
        linarith
      · simp only [Subtype.dist_eq, Real.dist_eq, tentMaps, comp_apply, unitReflect, tentMap,
          min_eq_left (by linarith : 2 * u.1 ≤ 2 - 2 * u.1)]
        have heq : (1 - z.1) / 2 - u.1 = -(z.1 - (1 - 2 * u.1)) / 2 := by ring
        rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · refine ⟨⟨(1 + z.1) / 2, by linarith [z.2.1], by linarith [z.2.2]⟩, ?_, ?_⟩
      · ext
        simp only [tentMaps, comp_apply, unitReflect, tentMap]
        have hmin : min (2 * ((1 + z.1) / 2)) (2 - 2 * ((1 + z.1) / 2)) = 1 - z.1 := by
          have : 2 - 2 * ((1 + z.1) / 2) = 1 - z.1 := by ring
          rw [this]
          exact min_eq_right (by linarith [z.2.1])
        linarith
      · simp only [Subtype.dist_eq, Real.dist_eq, tentMaps, comp_apply, unitReflect, tentMap,
          min_eq_right (by linarith : 2 - 2 * u.1 ≤ 2 * u.1)]
        have heq : (1 + z.1) / 2 - u.1 = (z.1 - (1 - (2 - 2 * u.1))) / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Surjectivity of `tentMaps a`. -/
theorem surjective_tentMaps (a : Bool) : Surjective (tentMaps a) := fun z ↦
  let ⟨w, hw, _⟩ := exists_preimage_tentMaps_close a unitZero z
  ⟨w, hw⟩

private theorem exists_ndsBlock_tentMaps_close (σ : ℕ → Bool) (n : ℕ) (u z : UnitInterval) :
    ∃ w : UnitInterval,
      ndsBlock tentMaps σ n w = z ∧ dist w u ≤ dist z (ndsBlock tentMaps σ n u) / (2 : ℝ) ^ n := by
  induction n generalizing z with
  | zero =>
    exact ⟨z, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy_map, hy_dist⟩ := exists_preimage_tentMaps_close (σ n) (ndsBlock tentMaps σ n u) z
    obtain ⟨w, hw_map, hw_dist⟩ := ih y
    refine ⟨w, ?_, ?_⟩
    · rw [ndsBlock_succ, comp_apply, hw_map, hy_map]
    · calc
        dist w u ≤ dist y (ndsBlock tentMaps σ n u) / (2 : ℝ) ^ n := hw_dist
        _ ≤ (dist z (tentMaps (σ n) (ndsBlock tentMaps σ n u)) / 2) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hy_dist (by positivity)
        _ = dist z (ndsBlock tentMaps σ (n + 1) u) / (2 : ℝ) ^ (n + 1) := by
          rw [ndsBlock_succ, comp_apply, pow_succ', div_div, mul_comm (2 : ℝ)]

private def tentPullChain (σ : ℕ → Bool) (n s : ℕ) (x_seq : Fin s → UnitInterval) (hs : 1 ≤ s) :
    (m : ℕ) → m < s → UnitInterval
  | 0, _ => x_seq ⟨s - 1, by omega⟩
  | m + 1, hm =>
    let idx : ℕ := s - 1 - (m + 1)
    (exists_ndsBlock_tentMaps_close (shift (idx * n) σ) n
      (x_seq ⟨idx, by omega⟩) (tentPullChain σ n s x_seq hs m (by omega))).choose

private theorem tentPullChain_congr (σ : ℕ → Bool) (n s : ℕ) (x_seq : Fin s → UnitInterval)
    (hs : 1 ≤ s) {m₁ m₂ : ℕ} (hm₁ : m₁ < s) (hm₂ : m₂ < s) (h : m₁ = m₂) :
    tentPullChain σ n s x_seq hs m₁ hm₁ = tentPullChain σ n s x_seq hs m₂ hm₂ := by
  subst h
  rfl

private theorem tentPullChain_step (σ : ℕ → Bool) (n s : ℕ) (x_seq : Fin s → UnitInterval)
    (hs : 1 ≤ s) (m : ℕ) (hm : m + 1 < s) :
    ndsBlock tentMaps (shift ((s - 1 - (m + 1)) * n) σ) n
        (tentPullChain σ n s x_seq hs (m + 1) hm) =
      tentPullChain σ n s x_seq hs m (by omega) ∧
    dist (tentPullChain σ n s x_seq hs (m + 1) hm) (x_seq ⟨s - 1 - (m + 1), by omega⟩) ≤
      dist (tentPullChain σ n s x_seq hs m (by omega))
        (ndsBlock tentMaps (shift ((s - 1 - (m + 1)) * n) σ) n
          (x_seq ⟨s - 1 - (m + 1), by omega⟩)) / (2 : ℝ) ^ n :=
  (exists_ndsBlock_tentMaps_close (shift ((s - 1 - (m + 1)) * n) σ) n
    (x_seq ⟨s - 1 - (m + 1), by omega⟩) (tentPullChain σ n s x_seq hs m (by omega))).choose_spec

/-- Repaired local weak specification `HasLWSAlong` holds for `tentMaps` along **every**
sequence `σ : ℕ → Bool` (with `N = 1` and `δ = ε / 2`). -/
theorem hasLWSAlong_tentMaps (σ : ℕ → Bool) : HasLWSAlong tentMaps σ := by
  intro ε hε
  refine ⟨1, Nat.zero_lt_one, ε / 2, half_pos hε, ?_⟩
  intro s hs x_seq n hn hchain
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ n' => simp [pow_succ']
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
  have hchain_dist : ∀ (m : ℕ) (hm : m < s),
      dist (tentPullChain σ n s x_seq hs m hm) (x_seq ⟨s - 1 - m, by omega⟩) <
        (ε / 2) / (2 : ℝ) ^ (n - 1) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfin0 : (⟨s - 1, by omega⟩ : Fin s) = ⟨s - 1 - 0, by omega⟩ := by
        ext
        simp
      simp only [tentPullChain, hfin0, dist_self]
      positivity
    | succ m ih =>
      intro hm
      obtain ⟨_, hstep_d⟩ := tentPullChain_step σ n s x_seq hs m hm
      let idx : ℕ := s - 1 - (m + 1)
      have hidx_succ : idx + 1 = s - 1 - m := by omega
      have hch := hchain idx (by omega)
      have hfin : (⟨idx + 1, by omega⟩ : Fin s) = ⟨s - 1 - m, by omega⟩ := by
        ext
        dsimp
        exact hidx_succ
      have hch' : dist (ndsBlock tentMaps (shift (idx * n) σ) n (x_seq ⟨idx, by omega⟩))
          (x_seq ⟨s - 1 - m, by omega⟩) < ε / 2 := by
        rwa [hfin] at hch
      have htri : dist (tentPullChain σ n s x_seq hs m (by omega))
          (ndsBlock tentMaps (shift (idx * n) σ) n (x_seq ⟨idx, by omega⟩)) <
          (ε / 2) / (2 : ℝ) ^ (n - 1) + ε / 2 := by
        calc
          dist (tentPullChain σ n s x_seq hs m (by omega))
              (ndsBlock tentMaps (shift (idx * n) σ) n (x_seq ⟨idx, by omega⟩))
            ≤ dist (tentPullChain σ n s x_seq hs m (by omega)) (x_seq ⟨s - 1 - m, by omega⟩) +
                dist (x_seq ⟨s - 1 - m, by omega⟩)
                  (ndsBlock tentMaps (shift (idx * n) σ) n (x_seq ⟨idx, by omega⟩)) :=
              dist_triangle _ _ _
          _ = dist (tentPullChain σ n s x_seq hs m (by omega)) (x_seq ⟨s - 1 - m, by omega⟩) +
                dist (ndsBlock tentMaps (shift (idx * n) σ) n (x_seq ⟨idx, by omega⟩))
                  (x_seq ⟨s - 1 - m, by omega⟩) := by
              rw [dist_comm (x_seq _)]
          _ < (ε / 2) / (2 : ℝ) ^ (n - 1) + ε / 2 := add_lt_add (ih (by omega)) hch'
      have hnum : (ε / 2) / (2 : ℝ) ^ (n - 1) + ε / 2 ≤ 2 * (ε / 2) := by
        have : (ε / 2) / (2 : ℝ) ^ (n - 1) ≤ ε / 2 := div_le_self (by positivity) hpow_ge
        linarith
      calc
        dist (tentPullChain σ n s x_seq hs (m + 1) hm) (x_seq ⟨idx, by omega⟩)
          ≤ dist (tentPullChain σ n s x_seq hs m (by omega))
              (ndsBlock tentMaps (shift (idx * n) σ) n (x_seq ⟨idx, by omega⟩)) / (2 : ℝ) ^ n :=
            hstep_d
        _ < ((ε / 2) / (2 : ℝ) ^ (n - 1) + ε / 2) / (2 : ℝ) ^ n :=
          div_lt_div_of_pos_right htri (by positivity)
        _ = ((ε / 2) / (2 : ℝ) ^ (n - 1) + ε / 2) / (2 * (2 : ℝ) ^ (n - 1)) := by rw [h2n]
        _ ≤ (2 * (ε / 2)) / (2 * (2 : ℝ) ^ (n - 1)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ = (ε / 2) / (2 : ℝ) ^ (n - 1) := by ring
  let x : UnitInterval := tentPullChain σ n s x_seq hs (s - 1) (by omega)
  have horb_eq : ∀ (k : ℕ) (hk : k < s),
      ndsBlock tentMaps σ (k * n) x = tentPullChain σ n s x_seq hs (s - 1 - k) (by omega) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [x]
    | succ k ih =>
      intro hk
      have hmul : (k + 1) * n = k * n + n := Nat.succ_mul k n
      rw [hmul, ndsBlock_add, ih (by omega)]
      have hsub : s - 1 - k = (s - 1 - (k + 1)) + 1 := by omega
      have hidx_eq : s - 1 - (s - 1 - (k + 1) + 1) = k := by omega
      have hstep := (tentPullChain_step σ n s x_seq hs (s - 1 - (k + 1)) (by omega)).1
      rw [hidx_eq] at hstep
      rw [tentPullChain_congr σ n s x_seq hs (by omega) (by omega) hsub, hstep]
  have hx0 : dist x (x_seq ⟨0, by omega⟩) < ε := by
    have hc := hchain_dist (s - 1) (by omega)
    have h0_eq : s - 1 - (s - 1) = 0 := Nat.sub_self _
    have hc' : dist x (x_seq ⟨0, by omega⟩) < (ε / 2) / (2 : ℝ) ^ (n - 1) := by
      convert hc using 2
      simp
    calc
      dist x (x_seq ⟨0, by omega⟩) < (ε / 2) / (2 : ℝ) ^ (n - 1) := hc'
      _ ≤ ε / 2 := div_le_self (by positivity) hpow_ge
      _ < ε := half_lt_self hε
  refine ⟨x, hx0, fun k hk j hlo hhi ↦ ?_⟩
  let r : ℕ := j - k * n
  have hj : j = k * n + r := (Nat.add_sub_of_le hlo).symm
  have hr_sub : j - k * n = r := rfl
  rw [hr_sub, hj, ndsBlock_add, horb_eq k hk]
  have hc := hchain_dist (s - 1 - k) (by omega)
  have hidx_eq : (⟨s - 1 - (s - 1 - k), by omega⟩ : Fin s) = ⟨k, hk⟩ := by
    ext
    dsimp
    omega
  have hc' : dist (tentPullChain σ n s x_seq hs (s - 1 - k) (by omega)) (x_seq ⟨k, hk⟩) <
      (ε / 2) / (2 : ℝ) ^ (n - 1) := by
    rwa [hidx_eq] at hc
  have hr_lt : r < n := by
    dsimp [r]
    have hmul : (k + 1) * n = k * n + n := Nat.succ_mul k n
    omega
  have hr_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (n - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    dist (ndsBlock tentMaps (shift (k * n) σ) r
        (tentPullChain σ n s x_seq hs (s - 1 - k) (by omega)))
        (ndsBlock tentMaps (shift (k * n) σ) r (x_seq ⟨k, hk⟩))
      ≤ (2 : ℝ) ^ r * dist (tentPullChain σ n s x_seq hs (s - 1 - k) (by omega))
          (x_seq ⟨k, hk⟩) :=
        dist_ndsBlock_tentMaps_le _ _ _ _
    _ ≤ (2 : ℝ) ^ (n - 1) * dist (tentPullChain σ n s x_seq hs (s - 1 - k) (by omega))
          (x_seq ⟨k, hk⟩) :=
        mul_le_mul_of_nonneg_right hr_le dist_nonneg
    _ < (2 : ℝ) ^ (n - 1) * ((ε / 2) / (2 : ℝ) ^ (n - 1)) :=
        mul_lt_mul_of_pos_left hc' (by positivity)
    _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
    _ < ε := half_lt_self hε

private theorem ndsBlock_tentMaps_endpoints (σ : ℕ → Bool) (m : ℕ) :
    ndsBlock tentMaps σ m unitZero = unitZero ∨ ndsBlock tentMaps σ m unitZero = unitOne := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [ndsBlock_succ, comp_apply]
    rcases ih with h0 | h1
    · rw [h0]
      cases σ m
      · refine Or.inl ?_; ext; simp [tentMaps, tentMap, unitZero]
      · refine Or.inr ?_; ext; simp [tentMaps, tentMap, unitReflect, unitZero, unitOne]
    · rw [h1]
      cases σ m
      · refine Or.inl ?_; ext; simp [tentMaps, tentMap, unitOne, unitZero]
      · refine Or.inr ?_; ext; simp [tentMaps, tentMap, unitReflect, unitOne]

/-- Literal Definition 3.2(3) (`HasLiteralLWSAlong`) fails for `tentMaps` along any sequence
`t : ℕ → Bool` attaining both `false` and `true` infinitely often. -/
theorem not_hasLiteralLWSAlong_tentMaps {t : ℕ → Bool}
    (ht : ∀ b : Bool, ∀ N : ℕ, ∃ n ≥ N, t n = b) :
    ¬ HasLiteralLWSAlong tentMaps t := by
  intro hlit
  obtain ⟨N, δ, hδ, hspec⟩ := hlit (1 / 4) (by norm_num)
  obtain ⟨n, hnN, htn⟩ := ht (!(t 0)) (N + 2)
  let x₁ : UnitInterval := ndsBlock tentMaps t n unitZero
  let x_seq : Fin 2 → UnitInterval := ![unitZero, x₁]
  have hchain : ∀ (k : ℕ) (hk : k + 1 < 2),
      dist (ndsBlock tentMaps t n (x_seq ⟨k, by omega⟩)) (x_seq ⟨k + 1, hk⟩) < δ := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    change dist x₁ x₁ < δ
    simpa using hδ
  obtain ⟨x, _, hblock⟩ := hspec 2 (by decide) x_seq n (by omega) hchain
  have hlo0 : 1 * n ≤ n := by simp
  have hhi0 : n < (1 + 1) * n := by
    have : (1 + 1) * n = n + n := by ring
    omega
  have hlo1 : 1 * n ≤ n + 1 := by simp
  have hhi1 : n + 1 < (1 + 1) * n := by
    have : (1 + 1) * n = n + n := by ring
    omega
  have h1_0 := hblock 1 (by decide) n hlo0 hhi0
  have h1_1 := hblock 1 (by decide) (n + 1) hlo1 hhi1
  simp only [Nat.one_mul, Nat.sub_self, ndsBlock_zero, id_eq, x_seq] at h1_0
  have hsub1 : n + 1 - 1 * n = 1 := by omega
  rw [hsub1] at h1_1
  simp only [ndsBlock_succ, comp_apply, x_seq, htn] at h1_1
  let y : UnitInterval := ndsBlock tentMaps t n x
  change dist y x₁ < 1 / 4 at h1_0
  change dist (tentMaps (!(t 0)) y) (tentMaps (t 0) x₁) < 1 / 4 at h1_1
  simp only [Subtype.dist_eq, Real.dist_eq, abs_lt] at h1_0 h1_1
  rcases ndsBlock_tentMaps_endpoints t n with hx₁0 | hx₁1
  · change x₁ = unitZero at hx₁0
    rw [hx₁0] at h1_0 h1_1
    dsimp [unitZero] at h1_0
    cases ht0 : t 0 <;> rw [ht0] at h1_1
    · simp only [Bool.not_false, tentMaps, comp_apply, unitReflect, tentMap, unitZero] at h1_1
      have hmin0 : min (2 * (0 : ℝ)) (2 - 2 * 0) = 0 := by norm_num
      have hminy : min (2 * y.1) (2 - 2 * y.1) = 2 * y.1 := min_eq_left (by linarith [h1_0.2])
      rw [hmin0, hminy] at h1_1
      linarith [y.2.1, h1_0.2, h1_1.1]
    · simp only [Bool.not_true, tentMaps, comp_apply, unitReflect, tentMap, unitZero] at h1_1
      have hmin0 : min (2 * (0 : ℝ)) (2 - 2 * 0) = 0 := by norm_num
      have hminy : min (2 * y.1) (2 - 2 * y.1) = 2 * y.1 := min_eq_left (by linarith [h1_0.2])
      rw [hmin0, hminy] at h1_1
      linarith [y.2.1, h1_0.2, h1_1.2]
  · change x₁ = unitOne at hx₁1
    rw [hx₁1] at h1_0 h1_1
    dsimp [unitOne] at h1_0
    cases ht0 : t 0 <;> rw [ht0] at h1_1
    · simp only [Bool.not_false, tentMaps, comp_apply, unitReflect, tentMap, unitOne] at h1_1
      have hmin1 : min (2 * (1 : ℝ)) (2 - 2 * 1) = 0 := by norm_num
      have hminy : min (2 * y.1) (2 - 2 * y.1) = 2 - 2 * y.1 :=
        min_eq_right (by linarith [h1_0.1])
      rw [hmin1, hminy] at h1_1
      linarith [y.2.2, h1_0.1, h1_1.1]
    · simp only [Bool.not_true, tentMaps, comp_apply, unitReflect, tentMap, unitOne] at h1_1
      have hmin1 : min (2 * (1 : ℝ)) (2 - 2 * 1) = 0 := by norm_num
      have hminy : min (2 * y.1) (2 - 2 * y.1) = 2 - 2 * y.1 :=
        min_eq_right (by linarith [h1_0.1])
      rw [hmin1, hminy] at h1_1
      linarith [y.2.2, h1_0.1, h1_1.2]

private def binaryChampernowne (n : ℕ) : Bool :=
  let s := Nat.sqrt n
  decide (((s / 2 ^ (n - s * s)) % 2) = 1)

private theorem binaryChampernowne_transitive :
    IsTransitivePt (⊤ : Subshift Bool ℕ) binaryChampernowne := by
  refine ⟨trivial, fun w _ M ↦ ?_⟩
  let L : ℕ := w.length
  let code : ℕ := ∑ i ∈ Finset.range L, if h : i < L then (if w[i] then 2 ^ i else 0) else 0
  let b : ℕ := 2 ^ (L + M) + code
  have hsum_lt : ∀ (m : ℕ),
      (∑ i ∈ Finset.range m, if h : i < L then (if w[i] then 2 ^ i else 0) else 0) < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hterm : (if h : m < L then (if w[m] then 2 ^ m else 0) else 0) ≤ 2 ^ m := by
        split_ifs <;> simp
      omega
  have hcode_lt : code < 2 ^ L := hsum_lt L
  have hb_ge : 2 ^ (L + M) ≤ b := Nat.le_add_right _ _
  have hpow_ge : L + M < 2 ^ (L + M) := Nat.lt_two_pow_self
  have hk_ge : M ≤ b * b := by
    have hb1 : M ≤ b := by omega
    nlinarith
  refine ⟨b * b, hk_ge, prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩⟩
  rw [shift_apply, binaryChampernowne]
  have hsqrt : Nat.sqrt (b * b + i) = b := by
    refine (Nat.eq_sqrt.mpr ⟨Nat.le_add_right _ _, ?_⟩).symm
    have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
    omega
  rw [hsqrt, Nat.add_sub_cancel_left]
  have hsum_bit : ∀ (m : ℕ) (hm : m ≤ L),
      ((∑ j ∈ Finset.range m,
          if h : j < L then (if w[j] then 2 ^ j else 0) else 0) / 2 ^ i) % 2 =
        if i < m then (if w[i] then 1 else 0) else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have hih := ih (by omega)
      have hlt_pow := hsum_lt m
      by_cases him : i < m
      · have hm_eq : m = i + ((m - 1 - i) + 1) := by omega
        have hpow_eq : 2 ^ m = 2 ^ i * (2 * 2 ^ (m - 1 - i)) := by
          conv_lhs => rw [hm_eq, pow_add, pow_succ']
        have hterm_eq : (if h : m < L then (if w[m] then 2 ^ m else 0) else 0) =
            2 ^ i * (if w[m]'(by omega) then 2 * 2 ^ (m - 1 - i) else 0) := by
          have hmL : m < L := by omega
          simp only [hmL, ↓reduceDIte]
          cases w[m] <;> simp [hpow_eq]
        rw [Nat.add_comm, hterm_eq, Nat.mul_add_div (Nat.two_pow_pos i)]
        have him1 : i < m + 1 := by omega
        simp only [him, him1, ↓reduceIte] at hih ⊢
        cases w[m]'(by omega) <;> simp <;> omega
      · by_cases hieq : i = m
        · subst hieq
          have hmL : i < L := by omega
          have hterm_eq : (if h : i < L then (if w[i] then 2 ^ i else 0) else 0) =
              2 ^ i * (if w[i] then 1 else 0) := by
            simp only [hmL, ↓reduceDIte]
            cases w[i] <;> simp
          rw [Nat.add_comm, hterm_eq, Nat.mul_add_div (Nat.two_pow_pos i),
            Nat.div_eq_of_lt hlt_pow]
          simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, Nat.add_zero]
          cases w[i] <;> decide
        · have him1 : ¬ i < m + 1 := by omega
          have hlt_i :
              (∑ j ∈ Finset.range m,
                if h : j < L then (if w[j] then 2 ^ j else 0) else 0) +
                (if h : m < L then (if w[m] then 2 ^ m else 0) else 0) < 2 ^ i := by
            rw [← Finset.sum_range_succ]
            exact lt_of_lt_of_le (hsum_lt (m + 1))
              (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
          rw [Nat.div_eq_of_lt hlt_i]
          simp [him1]
  have hLM_eq : L + M = i + ((L - 1 - i + M) + 1) := by omega
  have hpow_LM : 2 ^ (L + M) = 2 ^ i * (2 * 2 ^ (L - 1 - i + M)) := by
    conv_lhs => rw [hLM_eq, pow_add, pow_succ']
  have hb_div : (b / 2 ^ i) % 2 = (code / 2 ^ i) % 2 := by
    dsimp only [b]
    rw [hpow_LM, Nat.mul_add_div (Nat.two_pow_pos i)]
    omega
  rw [hb_div, hsum_bit L (le_refl _)]
  have hiL : i < L := hi
  simp only [hiL, ↓reduceIte]
  cases w[i] <;> decide

/-- **Counterexample to literal Definition 3.2(3) and equivalence with shadowing (Vasisht–Das
Theorem 4.1, cited before Corollary 3.11)**: on `UnitInterval` with surjective tent maps
`tentMaps` over the full shift `⊤ : Subshift Bool ℕ`, the transitive point `binaryChampernowne`
satisfies the repaired `HasLWSAlong` (as does every `σ ∈ ⊤`), yet fails the literal
`HasLiteralLWSAlong` (refuting equivalence with shadowing and falsifying the antecedent of
Corollary 3.11 under the literal wording). -/
theorem erratum_literal_lws_counterexample :
    ∃ (I : GeneralizedIFS UnitInterval Bool) (t : ℕ → Bool),
      I.IsSurjective ∧
      IsIrreducibleSubshift I.subshift ∧
      IsTransitivePt I.subshift t ∧
      (∀ σ ∈ I.subshift, HasLWSAlong I.maps σ) ∧
      ¬ HasLiteralLWSAlong I.maps t := by
  let I : GeneralizedIFS UnitInterval Bool := {
    maps := tentMaps
    continuous_maps := continuous_tentMaps
    subshift := ⊤
  }
  have hirr : IsIrreducibleSubshift (⊤ : Subshift Bool ℕ) := by
    intro u _ v _
    refine ⟨[], PiNat.prependWord (u ++ v) (fun _ ↦ false), trivial, ?_⟩
    simpa using prefixWord_prependWord (u ++ v) (fun _ ↦ false)
  refine ⟨I, binaryChampernowne, surjective_tentMaps, hirr, binaryChampernowne_transitive,
    fun σ _ ↦ hasLWSAlong_tentMaps σ, ?_⟩
  refine not_hasLiteralLWSAlong_tentMaps fun b N ↦ ?_
  let w : List Bool := List.replicate (N + 1) b
  have hw_adm : w ∈ prefixLanguage ((⊤ : Subshift Bool ℕ) : Set (ℕ → Bool)) := by
    refine ⟨fun _ ↦ b, trivial, prefixWord_eq_iff.mpr ⟨by simp [w], fun i hi ↦ ?_⟩⟩
    simp [w]
  obtain ⟨m, hm⟩ := binaryChampernowne_transitive.2 w hw_adm 0
  have hget := (prefixWord_eq_iff.mp hm.2).2 N (by simp [w])
  rw [shift_apply] at hget
  simp only [w, List.getElem_replicate] at hget
  exact ⟨m + N, by omega, hget⟩

end LiteralLWS

/-! ### 2. Definition 4.1(1): `i ≥ 1` vs. `i ≥ 0` in Regular Periodicity -/

section RegularPeriodicityPos

/-- Constant-`false` vs. identity maps on `Bool`. -/
def resetMaps : Bool → Bool → Bool
  | false, _ => false
  | true, x => x

/-- Eventual `true` sequence `0 1 1 1 ⋯`. -/
def zeroThenOnes : ℕ → Bool :=
  PiNat.prependWord [false] (fun _ ↦ true)

private theorem zeroThenOnes_zero : zeroThenOnes 0 = false :=
  PiNat.prependWord_apply_of_lt (by decide : 0 < [false].length)

private theorem ndsBlock_resetMaps_zeroThenOnes {i : ℕ} (hi : 1 ≤ i) :
    ndsBlock resetMaps zeroThenOnes i true = false := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [ndsBlock_one, zeroThenOnes_zero]
    rfl
  | succ i hi ih =>
    rw [ndsBlock_succ, comp_apply, ih]
    have hsi : zeroThenOnes i = true := PiNat.prependWord_apply_of_le (by omega)
    rw [hsi]
    rfl

/-- **Counterexample to literal Definition 4.1(1)**: with `i ≥ 1` instead of `i ≥ 0`, `x = true`
satisfies `ndsBlock resetMaps zeroThenOnes i true = ndsBlock resetMaps zeroThenOnes (i + 1) true`
for every `i ≥ 1`, yet `true` is not periodic of period `1` along `zeroThenOnes`. -/
theorem erratum_regular_periodic_pos_counterexample :
    (∀ i : ℕ, 1 ≤ i →
      ndsBlock resetMaps zeroThenOnes i true = ndsBlock resetMaps zeroThenOnes (i + 1) true) ∧
    ¬ IsPeriodicAlong resetMaps zeroThenOnes 1 true := by
  refine ⟨fun i hi ↦ ?_, fun ⟨_, hper⟩ ↦ ?_⟩
  · rw [ndsBlock_resetMaps_zeroThenOnes hi, ndsBlock_resetMaps_zeroThenOnes (by omega)]
  · have h1 := hper 1 (by decide)
    rw [one_mul, ndsBlock_one, zeroThenOnes_zero] at h1
    exact Bool.false_ne_true h1

end RegularPeriodicityPos

/-! ### 3. Proposition 4.9: Lower Bound `1 ≤ k < p` -/

section TransPerLowerBound

/-- Binary isometric involutions `false ↦ id`, `true ↦ unitReflect` on `UnitInterval`. -/
def flipIntervalMaps : Bool → UnitInterval → UnitInterval
  | false => id
  | true => unitReflect

/-- Continuity of `flipIntervalMaps a`. -/
theorem continuous_flipIntervalMaps (a : Bool) : Continuous (flipIntervalMaps a) := by
  cases a
  · exact continuous_id
  · exact continuous_unitReflect

/-- Surjectivity of `flipIntervalMaps a`. -/
theorem surjective_flipIntervalMaps (a : Bool) : Surjective (flipIntervalMaps a) := by
  intro y
  cases a
  · exact ⟨y, rfl⟩
  · exact ⟨unitReflect y, unitReflect_unitReflect y⟩

/-- **Counterexample to Proposition 4.9 (`1 ≤ k < p`)**:
1. For `p = 1`, the interval `{k : ℕ | 1 ≤ k ∧ k < 1}` is empty, so no `1 ≤ k < 1` exists.
2. For `p = 2`, on `UnitInterval` with `flipIntervalMaps` (`0 ↦ id`, `1 ↦ (1 - ·)`),
   `t = σ = (0011)^∞` is a transitive point of `S = Subshift.hull {σ}` along which `unitOne` has
   period `2`; `unitOne` is periodic of period `2` along `shift 0 σ = σ`, yet `unitOne` is **not**
   periodic of period `2` along `shift 1 σ = (0110)^∞` (the unique shift with `1 ≤ k < 2`). -/
theorem erratum_transPer_lower_bound_counterexample :
    ({k : ℕ | 1 ≤ k ∧ k < 1} = ∅) ∧
    ∃ (I : GeneralizedIFS UnitInterval Bool) (t σ : ℕ → Bool),
      I.IsSurjective ∧
      IsTransitivePt I.subshift t ∧
      σ ∈ I.subshift ∧
      IsPeriodicAlong I.maps t 2 unitOne ∧
      IsPeriodicAlong I.maps (shift 0 σ) 2 unitOne ∧
      ¬ IsPeriodicAlong I.maps (shift 1 σ) 2 unitOne := by
  refine ⟨by ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega, ?_⟩
  let u : List Bool := [false, false, true, true]
  have hu : 0 < u.length := by decide
  let σ : ℕ → Bool := periodicSeq u hu
  let S : Subshift Bool ℕ := Subshift.hull {σ}
  let I : GeneralizedIFS UnitInterval Bool := {
    maps := flipIntervalMaps
    continuous_maps := continuous_flipIntervalMaps
    subshift := S
  }
  have hσ_mem : σ ∈ S := Subshift.subset_hull {σ} rfl
  have hσ_shift4 : ∀ m : ℕ, shift (4 * m) σ = σ := fun m ↦ by
    have hmul : 4 * m = m * u.length := by simp [u]; ring
    rw [hmul, shift_mul_periodicSeq]
  have ht_trans : IsTransitivePt S σ := by
    refine ⟨hσ_mem, fun w hw M ↦ ?_⟩
    rw [mem_prefixLanguage_iff] at hw
    obtain ⟨z, hz, hpre⟩ := hw
    rw [Subshift.coe_hull, mem_closure_iff] at hz
    obtain ⟨y, hyU, hyOrb⟩ := hz {y : ℕ → Bool | prefixWord y w.length = w}
      (isOpen_pi_iff.mpr fun a ha ↦ ⟨Finset.range w.length, fun i ↦ {a i},
        fun _ _ ↦ ⟨isOpen_discrete _, rfl⟩, fun b hb ↦ by
          refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
          have hbi := hb i (Finset.mem_range.mpr hi)
          simp only [mem_singleton_iff] at hbi
          exact hbi.trans ((prefixWord_eq_iff.mp ha).2 i hi)⟩) hpre
    rw [mem_iUnion] at hyOrb
    obtain ⟨k, x0, hx0, rfl⟩ := hyOrb
    simp only [mem_singleton_iff] at hx0
    subst hx0
    refine ⟨4 * M + k, by omega, ?_⟩
    have hshift_eq : shift (4 * M + k) σ = shift k (shift (4 * M) σ) := by
      ext n
      simp [shift_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hshift_eq, hσ_shift4]
    exact hyU
  have hσ_per : IsPeriodicAlong flipIntervalMaps σ 2 unitOne := by
    refine ⟨by decide, fun l hl ↦ ?_⟩
    induction l, hl using Nat.le_induction with
    | base =>
      rw [show Nat.succ 0 * 2 = 2 by rfl, ndsBlock_succ, comp_apply, ndsBlock_one]
      have hs0 : σ 0 = false := rfl
      have hs1 : σ 1 = false := rfl
      rw [hs0, hs1]
      rfl
    | succ l hl ih =>
      have hmul : (l + 1) * 2 = l * 2 + 2 := by omega
      rw [hmul, ndsBlock_add, ih, ndsBlock_succ, comp_apply, ndsBlock_one]
      have hmod2 : (l * 2) % 4 = 0 ∨ (l * 2) % 4 = 2 := by omega
      rcases hmod2 with h0 | h2
      · have hs0 : shift (l * 2) σ 0 = false := by
          simp [σ, periodicSeq_apply, u, h0]
        have hs1 : shift (l * 2) σ 1 = false := by
          have h1 : (l * 2 + 1) % 4 = 1 := by omega
          simp [σ, periodicSeq_apply, u, h1]
        rw [hs0, hs1]
        rfl
      · have hs0 : shift (l * 2) σ 0 = true := by
          simp [σ, periodicSeq_apply, u, h2]
        have hs1 : shift (l * 2) σ 1 = true := by
          have h1 : (l * 2 + 1) % 4 = 3 := by omega
          simp [σ, periodicSeq_apply, u, h1]
        rw [hs0, hs1]
        exact unitReflect_unitReflect unitOne
  have hσ0_per : IsPeriodicAlong flipIntervalMaps (shift 0 σ) 2 unitOne := by
    rwa [shift_zero]
  have hσ1_not_per : ¬ IsPeriodicAlong flipIntervalMaps (shift 1 σ) 2 unitOne := by
    rintro ⟨_, hper⟩
    have h1 := hper 1 (by decide)
    rw [one_mul, ndsBlock_succ, comp_apply, ndsBlock_one] at h1
    have hs0 : shift 1 σ 0 = false := rfl
    have hs1 : shift 1 σ 1 = true := rfl
    rw [hs0, hs1] at h1
    have hval : (unitReflect unitOne).1 = (0 : ℝ) := by
      simp [unitReflect, unitOne]
    have h01 := congrArg Subtype.val h1
    rw [flipIntervalMaps, flipIntervalMaps, id_eq, hval] at h01
    norm_num [unitOne] at h01
  refine ⟨I, σ, σ, surjective_flipIntervalMaps, ht_trans, hσ_mem, hσ_per, hσ0_per, hσ1_not_per⟩

end TransPerLowerBound

end Papers.arxiv_2206_10511
