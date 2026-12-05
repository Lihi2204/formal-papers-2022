module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Computing the extremal
   nonnegative solutions of the M-tensor equation with a nonnegative right side vector",
   arXiv:2210.15171, https://arxiv.org/abs/2210.15171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15171.Defs

/-!
# Zero-Pattern Stabilization and Subtensor Reduction for `arXiv:2210.15171`

Zero-pattern stabilization, index-set reducibility, subtensor reduction compatibility, and positive
reduced-diagonal guarantees for Section 3 (`rateMin`, `rateMax`, `LiRed`) of `arXiv:2210.15171v1`:

1. **Zero patterns (`SameZeroPattern`, `zeroSet`)**: stabilization bounds `k₀ ≤ n` (monotone from
   `0`) and `k₀ ≤ n - 1` (antitone from `x₀ > 0` with nonzero iterates), plus invariance of
   `SameZeroPattern` under `splitStep` and persistence for all `k ≥ k₀`.
2. **Reducibility and reduction (`IsReducibleWrt`, `zeroExtend`)**: equivalence with
   `Hypermatrix.IsReducibleOn` on nonempty proper subsets, extraction of `IsReducibleWrt` from a
   stabilized `splitStep`, zero-extension of reduced solutions, subtensor iteration matching, and
   positivity of all diagonal entries on the reduced tensor in `rateMin`.
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

/-! ### Section 1: Zero patterns and stabilization bounds -/

section ZeroPatterns

variable {V : Type*}

/-- Two vectors share the same zero pattern if they vanish at the exact same coordinates. -/
def SameZeroPattern (x y : V → ℝ) : Prop :=
  ∀ i : V, x i = 0 ↔ y i = 0

theorem sameZeroPattern_def (x y : V → ℝ) :
    SameZeroPattern x y ↔ ∀ i : V, x i = 0 ↔ y i = 0 := by rfl

@[simp, grind =]
theorem sameZeroPattern_iff (x y : V → ℝ) :
    SameZeroPattern x y ↔ ∀ i : V, x i = 0 ↔ y i = 0 := by rfl

theorem SameZeroPattern.refl (x : V → ℝ) : SameZeroPattern x x := fun _ ↦ Iff.rfl

theorem SameZeroPattern.symm {x y : V → ℝ} (h : SameZeroPattern x y) : SameZeroPattern y x :=
  fun i ↦ (h i).symm

theorem SameZeroPattern.trans {x y z : V → ℝ} (hxy : SameZeroPattern x y)
    (hyz : SameZeroPattern y z) : SameZeroPattern x z :=
  fun i ↦ (hxy i).trans (hyz i)

/-- Zero set `I = {i | x i = 0}` of a vector `x : V → ℝ`. -/
def zeroSet (x : V → ℝ) : Set V :=
  {i | x i = 0}

theorem zeroSet_def (x : V → ℝ) : zeroSet x = {i | x i = 0} := by rfl

@[simp, grind =]
theorem mem_zeroSet_iff (x : V → ℝ) (i : V) : i ∈ zeroSet x ↔ x i = 0 := by rfl

theorem sameZeroPattern_iff_zeroSet_eq (x y : V → ℝ) :
    SameZeroPattern x y ↔ zeroSet x = zeroSet y := by
  simp only [SameZeroPattern, Set.ext_iff, mem_zeroSet_iff]

theorem zeroSet_antitone_of_le {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i) :
    zeroSet y ⊆ zeroSet x := fun i hi ↦
  le_antisymm ((hxy i).trans_eq hi) (hx i)

theorem pos_of_nonneg_of_not_mem_zeroSet {x : V → ℝ} (hx : x ∈ nonnegOrthant V) {i : V}
    (hi : i ∉ zeroSet x) : 0 < x i :=
  lt_of_le_of_ne (hx i) (Ne.symm hi)

theorem zeroSet_eq_empty_iff_pos {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    zeroSet x = ∅ ↔ x ∈ posOrthant V := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_zeroSet_iff, mem_posOrthant]
  exact ⟨fun h i ↦ lt_of_le_of_ne (hx i) (Ne.symm (h i)), fun h i ↦ (h i).ne'⟩

theorem exists_pos_smul_le_of_sameZeroPattern [Finite V] {x y : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant V) (hxy : SameZeroPattern x y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : V, c * x i ≤ y i := by
  classical
  have := Fintype.ofFinite V
  let nz : Finset V := Finset.univ.filter fun i ↦ x i ≠ 0
  rcases nz.eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, one_pos, fun i ↦ ?_⟩
    have hxi0 : x i = 0 := by
      by_contra hne
      have hmem : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [h_empty] at hmem
      simp at hmem
    rw [hxi0, mul_zero]
    exact hy i
  · let r := nz.inf' h_ne fun i ↦ y i / x i
    have hr_pos : 0 < r := (Finset.lt_inf'_iff h_ne).mpr fun i hi ↦ by
      have hxi : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm (Finset.mem_filter.mp hi).2)
      have hyi : 0 < y i :=
        lt_of_le_of_ne (hy i) (Ne.symm fun hy0 ↦ (Finset.mem_filter.mp hi).2 ((hxy i).mpr hy0))
      exact div_pos hyi hxi
    refine ⟨r, hr_pos, fun i ↦ ?_⟩
    by_cases hxi0 : x i = 0
    · rw [hxi0, mul_zero]
      exact hy i
    · have hmem : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0⟩
      have hle : r ≤ y i / x i := Finset.inf'_le (fun j ↦ y j / x j) hmem
      exact (le_div_iff₀ (lt_of_le_of_ne (hx i) (Ne.symm hxi0))).mp hle

theorem exists_pos_le_smul_of_sameZeroPattern [Finite V] {x y : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant V) (hxy : SameZeroPattern x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : V, y i ≤ C * x i := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_smul_le_of_sameZeroPattern hy hx hxy.symm
  exact ⟨c⁻¹, inv_pos.mpr hc_pos, fun i ↦ (le_inv_mul_iff₀ hc_pos).mpr (hc_le i)⟩

private noncomputable def supportCount [Fintype V] (x : V → ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun i : V ↦ x i ≠ 0).card

private lemma supportCount_le_card [Fintype V] (x : V → ℝ) :
    supportCount x ≤ Fintype.card V := by
  classical
  simpa [supportCount] using Finset.card_filter_le (Finset.univ : Finset V) (fun i ↦ x i ≠ 0)

private lemma supportCount_lt_of_le_not_same [Fintype V] {x y : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i) (hne : ¬ SameZeroPattern x y) :
    supportCount x < supportCount y := by
  classical
  have hsub : Finset.univ.filter (fun i : V ↦ x i ≠ 0) ⊂
      Finset.univ.filter (fun i : V ↦ y i ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · simp only [SameZeroPattern, not_forall] at hne
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, fun hm ↦ ?_⟩
      · intro hy0
        have hx0 : x i = 0 := le_antisymm ((hxy i).trans_eq hy0) (hx i)
        exact hi ⟨fun _ ↦ hy0, fun _ ↦ hx0⟩
      · have hxne : x i ≠ 0 := (Finset.mem_filter.mp hm).2
        have hyne : y i ≠ 0 := fun hy0 ↦ hxne (le_antisymm ((hxy i).trans_eq hy0) (hx i))
        exact hi ⟨fun h ↦ absurd h hxne, fun h ↦ absurd h hyne⟩
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, fun hy0 ↦ hi.2 (le_antisymm ((hxy i).trans_eq hy0) (hx i))⟩
  exact Finset.card_lt_card hsub

/-- For a monotone sequence in `nonnegOrthant V`, stabilization of zero patterns occurs at some
first index `k₀ ≤ Fintype.card V`. -/
theorem exists_sameZeroPattern_step_mono [Fintype V] {x : ℕ → V → ℝ}
    (hx_nn : ∀ k, x k ∈ nonnegOrthant V) (hmono : ∀ k i, x k i ≤ x (k + 1) i) :
    ∃ k₀ ≤ Fintype.card V, SameZeroPattern (x k₀) (x (k₀ + 1)) ∧
      ∀ j < k₀, ¬ SameZeroPattern (x j) (x (j + 1)) := by
  classical
  let P : ℕ → Prop := fun k ↦ SameZeroPattern (x k) (x (k + 1))
  have hex : ∃ k ≤ Fintype.card V, P k := by
    by_contra hno
    push Not at hno
    have hstep : ∀ k ≤ Fintype.card V + 1, k ≤ supportCount (x k) := fun k hk ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt := supportCount_lt_of_le_not_same (hx_nn k) (hmono k) (hno k (by omega))
        have ihk := ih (by omega)
        omega
    have hbig := hstep (Fintype.card V + 1) le_rfl
    have hcap := supportCount_le_card (x (Fintype.card V + 1))
    omega
  let k₀ := Nat.find hex
  obtain ⟨hk₀_le, hk₀_eq⟩ := Nat.find_spec hex
  refine ⟨k₀, hk₀_le, hk₀_eq, fun j hj hsame ↦ ?_⟩
  have hj_le : j ≤ Fintype.card V := le_trans hj.le hk₀_le
  exact Nat.find_min hex hj ⟨hj_le, hsame⟩

/-- If `x 0 = 0` and `x 1 ≠ 0` for a sequence, any stabilized index `k₀` satisfies `1 ≤ k₀`. -/
theorem one_le_of_zero_ne_one {x : ℕ → V → ℝ} {k₀ : ℕ}
    (h0 : x 0 = 0) (h1 : x 1 ≠ 0) (hsame : SameZeroPattern (x k₀) (x (k₀ + 1))) : 1 ≤ k₀ := by
  by_contra hk0
  have hk0_eq : k₀ = 0 := by omega
  subst hk0_eq
  apply h1
  ext i
  exact (hsame i).mp (congrFun h0 i)

/-- For an antitone sequence in `nonnegOrthant V` starting in `posOrthant V` with every iterate
nonzero, stabilization of zero patterns occurs at some first index `k₀ ≤ Fintype.card V - 1`. -/
theorem exists_sameZeroPattern_step_antitone [Fintype V] {x : ℕ → V → ℝ}
    (hx_nn : ∀ k, x k ∈ nonnegOrthant V) (hanti : ∀ k i, x (k + 1) i ≤ x k i)
    (hx0 : x 0 ∈ posOrthant V) (hne0 : ∀ k, x k ≠ 0) :
    ∃ k₀ ≤ Fintype.card V - 1, SameZeroPattern (x k₀) (x (k₀ + 1)) ∧
      ∀ j < k₀, ¬ SameZeroPattern (x j) (x (j + 1)) := by
  classical
  have hsupp0 : supportCount (x 0) = Fintype.card V := by
    simp only [supportCount]
    rw [Finset.filter_true_of_mem fun i _ ↦ (hx0 i).ne', Finset.card_univ]
  have hsupp_pos : ∀ k, 1 ≤ supportCount (x k) := fun k ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hne0 k)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let P : ℕ → Prop := fun k ↦ SameZeroPattern (x k) (x (k + 1))
  have hex : ∃ k ≤ Fintype.card V - 1, P k := by
    by_contra hno
    push Not at hno
    have hstep : ∀ k ≤ Fintype.card V, supportCount (x k) ≤ Fintype.card V - k := fun k hk ↦ by
      induction k with
      | zero => simpa using hsupp0.le
      | succ k ih =>
        have hlt := supportCount_lt_of_le_not_same (hx_nn (k + 1)) (hanti k)
          fun hs ↦ hno k (by omega) hs.symm
        have ihk := ih (by omega)
        omega
    have hsmall := hstep (Fintype.card V) le_rfl
    have h1 := hsupp_pos (Fintype.card V)
    omega
  let k₀ := Nat.find hex
  obtain ⟨hk₀_le, hk₀_eq⟩ := Nat.find_spec hex
  refine ⟨k₀, hk₀_le, hk₀_eq, fun j hj hsame ↦ ?_⟩
  exact Nat.find_min hex hj ⟨le_trans hj.le hk₀_le, hsame⟩

/-- A monotone sequence in `nonnegOrthant V` whose zero pattern stabilizes from `k₀` onward
converges to a limit sharing the same zero pattern as `x k₀`. -/
theorem sameZeroPattern_tendsto_of_mono {x : ℕ → V → ℝ} {xStar : V → ℝ} {k₀ : ℕ}
    (hxk₀ : x k₀ ∈ nonnegOrthant V) (hmono : ∀ k i, x k i ≤ x (k + 1) i)
    (hlim : Tendsto x atTop (𝓝 xStar))
    (hsame : ∀ k, k₀ ≤ k → SameZeroPattern (x k) (x k₀)) :
    SameZeroPattern xStar (x k₀) := by
  have hle_star : ∀ k i, x k i ≤ xStar i := fun k i ↦
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (eventually_atTop.mpr ⟨k, fun j hj ↦ by
        induction hj with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hmono _ i)⟩)
  intro i
  constructor
  · intro hxStar
    exact le_antisymm (hxStar ▸ hle_star k₀ i) (hxk₀ i)
  · intro hxk0
    have hzero : ∀ k ≥ k₀, x k i = 0 := fun k hk ↦ ((hsame k hk) i).mpr hxk0
    exact tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hzero k hk).symm⟩))

end ZeroPatterns

/-! ### Section 2: Zero-pattern invariance and persistence under `splitStep` -/

section SplitStepInvariance

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma mulVec_mono_red {M : Matrix V V ℝ} (hM : M.IsEntrywiseNonneg)
    {x y : V → ℝ} (hxy : ∀ i, x i ≤ y i) (i : V) : (M *ᵥ x) i ≤ (M *ᵥ y) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hM i j)

private lemma splitStep_eq_zero_iff {A : Hypermatrix m V ℝ} {P Q : Matrix V V ℝ}
    {b x : V → ℝ} (hm : 2 ≤ m)
    (harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) (i : V) :
    splitStep m A P Q b x i = 0 ↔ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i = 0 := by
  have hpow_ne : (((m - 1 : ℕ) : ℝ)⁻¹) ≠ 0 := by
    have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    exact inv_ne_zero this.ne'
  rw [splitStep_apply]
  exact Real.rpow_eq_zero (harg i) hpow_ne

/-- If `x` and `splitStep m A P Q b x` share the same zero pattern, then `splitStep m A P Q b x`
and `splitStep m A P Q b (splitStep m A P Q b x)` also share the same zero pattern. -/
theorem sameZeroPattern_splitStep_of_sameZeroPattern (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b x : V → ℝ} (hb : b ∈ nonnegOrthant V) (hx : x ∈ nonnegOrthant V)
    (hsame : SameZeroPattern x (splitStep m A P Q b x)) :
    SameZeroPattern (splitStep m A P Q b x) (splitStep m A P Q b (splitStep m A P Q b x)) := by
  let y := splitStep m A P Q b x
  obtain ⟨_, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hy_nn : y ∈ nonnegOrthant V := splitStep_nonneg_of_nonneg hm hA hPQ hb hx
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
  have hinv_nn : P⁻¹.IsEntrywiseNonneg := hP.isEntrywiseNonneg_inv
  have harg_x : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := fun i ↦
    hinv_nn.mulVec_nonneg (fun j ↦ add_nonneg (contract_nonneg hL hx j) (hb j)) i
  have harg_y : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) y + b)) i := fun i ↦
    hinv_nn.mulVec_nonneg (fun j ↦ add_nonneg (contract_nonneg hL hy_nn j) (hb j)) i
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_pos_smul_le_of_sameZeroPattern hx hy_nn hsame
  obtain ⟨c₂, hc₂_pos, hc₂_le⟩ := exists_pos_le_smul_of_sameZeroPattern hx hy_nn hsame
  let d₁ : ℝ := min (c₁ ^ (m - 1)) 1
  have hd₁_pos : 0 < d₁ := lt_min (pow_pos hc₁_pos _) one_pos
  have hd₁_le_one : d₁ ≤ 1 := min_le_right _ _
  have hd₁_le_pow : d₁ ≤ c₁ ^ (m - 1) := min_le_left _ _
  let d₂ : ℝ := max (c₂ ^ (m - 1)) 1
  have h_one_le_d₂ : 1 ≤ d₂ := le_max_right _ _
  have hpow_le_d₂ : c₂ ^ (m - 1) ≤ d₂ := le_max_left _ _
  have hlow : ∀ i : V, d₁ * (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i ≤
      (P⁻¹ *ᵥ (contract (splitTensor m A Q) y + b)) i := fun i ↦ by
    have hsm : ∀ j, (d₁ • (contract (splitTensor m A Q) x + b)) j ≤
        (contract (splitTensor m A Q) y + b) j := fun j ↦ by
      have hcon : c₁ ^ (m - 1) * contract (splitTensor m A Q) x j ≤
          contract (splitTensor m A Q) y j := by
        calc c₁ ^ (m - 1) * contract (splitTensor m A Q) x j
            = contract (splitTensor m A Q) (c₁ • x) j := by
              rw [contract_smul_right (by omega), Pi.smul_apply, smul_eq_mul]
          _ ≤ contract (splitTensor m A Q) y j :=
              contract_mono_vec hL (fun r ↦ mul_nonneg hc₁_pos.le (hx r)) hc₁_le j
      have hcon' : d₁ * contract (splitTensor m A Q) x j ≤ contract (splitTensor m A Q) y j :=
        (mul_le_mul_of_nonneg_right hd₁_le_pow (contract_nonneg hL hx j)).trans hcon
      have hb' : d₁ * b j ≤ b j := mul_le_of_le_one_left (hb j) hd₁_le_one
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add] using add_le_add hcon' hb'
    calc d₁ * (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i
        = (P⁻¹ *ᵥ (d₁ • (contract (splitTensor m A Q) x + b))) i := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) y + b)) i := mulVec_mono_red hinv_nn hsm i
  have hhigh : ∀ i : V, (P⁻¹ *ᵥ (contract (splitTensor m A Q) y + b)) i ≤
      d₂ * (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := fun i ↦ by
    have hsm : ∀ j, (contract (splitTensor m A Q) y + b) j ≤
        (d₂ • (contract (splitTensor m A Q) x + b)) j := fun j ↦ by
      have hcon : contract (splitTensor m A Q) y j ≤
          c₂ ^ (m - 1) * contract (splitTensor m A Q) x j := by
        calc contract (splitTensor m A Q) y j
            ≤ contract (splitTensor m A Q) (c₂ • x) j := contract_mono_vec hL hy_nn hc₂_le j
          _ = c₂ ^ (m - 1) * contract (splitTensor m A Q) x j := by
              rw [contract_smul_right (by omega), Pi.smul_apply, smul_eq_mul]
      have hcon' : contract (splitTensor m A Q) y j ≤ d₂ * contract (splitTensor m A Q) x j :=
        hcon.trans (mul_le_mul_of_nonneg_right hpow_le_d₂ (contract_nonneg hL hx j))
      have hb' : b j ≤ d₂ * b j := le_mul_of_one_le_left (hb j) h_one_le_d₂
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add] using add_le_add hcon' hb'
    calc (P⁻¹ *ᵥ (contract (splitTensor m A Q) y + b)) i
        ≤ (P⁻¹ *ᵥ (d₂ • (contract (splitTensor m A Q) x + b))) i := mulVec_mono_red hinv_nn hsm i
      _ = d₂ * (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  intro i
  rw [splitStep_eq_zero_iff hm harg_x i, splitStep_eq_zero_iff hm harg_y i]
  constructor
  · intro hx0
    have hhi := hhigh i
    rw [hx0, mul_zero] at hhi
    exact le_antisymm hhi (harg_y i)
  · intro hy0
    have hlo := hlow i
    rw [hy0] at hlo
    have hle0 : (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i ≤ 0 := by nlinarith
    exact le_antisymm hle0 (harg_x i)

private lemma splitIter_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b x₀ : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hx₀ : x₀ ∈ nonnegOrthant V) (k : ℕ) :
    splitIter m A P Q b x₀ k ∈ nonnegOrthant V := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [splitIter_succ]
    exact splitStep_nonneg_of_nonneg hm hA hPQ hb ih

/-- Once two consecutive iterates `x k₀` and `x (k₀ + 1)` of `splitIter` share the same zero
pattern, every `x k` (`k ≥ k₀`) shares that zero pattern with `x k₀`. -/
theorem sameZeroPattern_splitIter_ge (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b x₀ : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hx₀ : x₀ ∈ nonnegOrthant V) {k₀ : ℕ}
    (hsame : SameZeroPattern (splitIter m A P Q b x₀ k₀) (splitIter m A P Q b x₀ (k₀ + 1))) :
    ∀ k, k₀ ≤ k → SameZeroPattern (splitIter m A P Q b x₀ k) (splitIter m A P Q b x₀ k₀) := by
  have hstep : ∀ n : ℕ, SameZeroPattern (splitIter m A P Q b x₀ (k₀ + n))
      (splitIter m A P Q b x₀ (k₀ + n + 1)) := by
    intro n
    induction n with
    | zero => simpa using hsame
    | succ n ih =>
      have ih' : SameZeroPattern (splitIter m A P Q b x₀ (k₀ + n))
          (splitStep m A P Q b (splitIter m A P Q b x₀ (k₀ + n))) := fun j ↦ by
        have hj := ih j
        rw [splitIter_succ] at hj
        exact hj
      have h1 := sameZeroPattern_splitStep_of_sameZeroPattern hm hA hPQ hb
        (splitIter_nonneg hm hA hPQ hb hx₀ (k₀ + n)) ih'
      intro j
      have hj1 := h1 j
      rw [← splitIter_succ, ← splitIter_succ] at hj1
      simpa only [Nat.add_assoc] using hj1
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => exact SameZeroPattern.refl _
  | succ n ih =>
    have hnn := (hstep n).symm
    rw [Nat.add_assoc] at hnn
    exact hnn.trans (ih (Nat.le_add_right k₀ n))

/-- From stabilization index `k₀` onward, restricting `splitIter` to `S = (zeroSet (x k₀))ᶜ` agrees
with running `splitIter` on the principal subtensor `A.subtensor S`. -/
theorem splitIter_subtensor_eq_of_sameZeroPattern (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b x₀ : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hx₀ : x₀ ∈ nonnegOrthant V) {k₀ : ℕ}
    (hsame_ge : ∀ k, k₀ ≤ k →
      SameZeroPattern (splitIter m A P Q b x₀ k) (splitIter m A P Q b x₀ k₀))
    (S : Set V) [Fintype S] [DecidableEq S]
    (hS : S = (zeroSet (splitIter m A P Q b x₀ k₀))ᶜ) :
    ∀ n : ℕ,
      (splitIter m A P Q b x₀ (k₀ + n)) ∘ Subtype.val =
        splitIter m (A.subtensor S) (P.submatrix Subtype.val Subtype.val)
          (Q.submatrix Subtype.val Subtype.val) (b ∘ Subtype.val)
          ((splitIter m A P Q b x₀ k₀) ∘ Subtype.val) n := by
  obtain ⟨_, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hzero : ∀ k, k₀ ≤ k → ∀ i ∉ S, splitIter m A P Q b x₀ k i = 0 := by
    intro k hk i hi
    have hiZ : i ∈ zeroSet (splitIter m A P Q b x₀ k₀) := by simpa [hS] using hi
    exact (hsame_ge k hk i).mpr hiZ
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, splitIter_succ, splitIter_succ, ← ih]
    ext j
    have harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q)
        (splitIter m A P Q b x₀ (k₀ + n)) + b)) i := fun i ↦
      hP.isEntrywiseNonneg_inv.mulVec_nonneg (fun r ↦
        add_nonneg (contract_nonneg hL (splitIter_nonneg hm hA hPQ hb hx₀ (k₀ + n)) r) (hb r)) i
    exact splitStep_subtensor_eq hm hP S
      (hzero (k₀ + n) (Nat.le_add_right k₀ n))
      (fun i hi ↦ by simpa [splitIter_succ] using hzero (k₀ + n + 1) (by omega) i hi)
      harg j

end SplitStepInvariance

/-! ### Section 3: Reducibility wrt `I`, zero extension, and positive reduced diagonal -/

section ReducibilityAndReduction

variable {m : ℕ} {V : Type*}

/-- Tensor `A` is reducible with respect to `I ⊆ V` (including `I = ∅` or `I = Set.univ`) if
`A idx = 0` whenever `idx 0 ∈ I` and `idx k ∉ I` for all `k ≠ 0` (`main.tex` line 700). -/
def IsReducibleWrt (hm : 0 < m) (A : Hypermatrix m V ℝ) (I : Set V) : Prop :=
  ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I) → A idx = 0

theorem isReducibleWrt_def (hm : 0 < m) (A : Hypermatrix m V ℝ) (I : Set V) :
    IsReducibleWrt hm A I ↔
      ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I) → A idx = 0 := by
  rfl

@[simp, grind =]
theorem isReducibleWrt_iff (hm : 0 < m) (A : Hypermatrix m V ℝ) (I : Set V) :
    IsReducibleWrt hm A I ↔
      ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I) → A idx = 0 := by
  rfl

theorem isReducibleWrt_empty (hm : 0 < m) (A : Hypermatrix m V ℝ) :
    IsReducibleWrt hm A ∅ := fun _ h0 _ ↦ False.elim h0

theorem isReducibleWrt_iff_isReducibleOn (hm : 0 < m) (A : Hypermatrix m V ℝ)
    {I : Set V} (hne : I.Nonempty) (hu : I ≠ Set.univ) :
    IsReducibleWrt hm A I ↔ A.IsReducibleOn I :=
  ⟨fun h ↦ ⟨hm, hne, hu, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩

/-- Extension of `y : S → ℝ` to `V → ℝ` by zero outside `S`. -/
noncomputable def zeroExtend (S : Set V) (y : S → ℝ) (i : V) : ℝ :=
  by classical exact if h : i ∈ S then y ⟨i, h⟩ else 0

theorem zeroExtend_def (S : Set V) (y : S → ℝ) (i : V) :
    zeroExtend S y i = by classical exact if h : i ∈ S then y ⟨i, h⟩ else 0 := by rfl

@[simp, grind =]
theorem zeroExtend_of_mem {S : Set V} {y : S → ℝ} {i : V} (hi : i ∈ S) :
    zeroExtend S y i = y ⟨i, hi⟩ := by
  classical
  simp [zeroExtend_def, hi]

@[simp, grind =]
theorem zeroExtend_of_notMem {S : Set V} {y : S → ℝ} {i : V} (hi : i ∉ S) :
    zeroExtend S y i = 0 := by
  classical
  simp [zeroExtend_def, hi]

@[simp]
theorem zeroExtend_comp_val (S : Set V) (y : S → ℝ) :
    zeroExtend S y ∘ Subtype.val = y := by
  ext j
  exact zeroExtend_of_mem j.2

theorem zeroExtend_mem_nonnegOrthant {S : Set V} {y : S → ℝ} (hy : y ∈ nonnegOrthant S) :
    zeroExtend S y ∈ nonnegOrthant V := fun i ↦ by
  classical
  by_cases hi : i ∈ S
  · simpa [hi] using hy ⟨i, hi⟩
  · simp [hi]

theorem contract_zeroExtend_of_isReducibleWrt [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} {b : V → ℝ} {I : Set V} [Fintype (Iᶜ : Set V)]
    (hred : IsReducibleWrt (by omega : 0 < m) A I) (hbI : I ⊆ zeroSet b)
    (y : (Iᶜ : Set V) → ℝ) (hy_sol : contract (A.subtensor Iᶜ) y = b ∘ Subtype.val) :
    contract A (zeroExtend Iᶜ y) = b := by
  ext i
  by_cases hi : i ∈ I
  · have hbi0 : b i = 0 := hbI hi
    rw [hbi0]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [contract_apply_succ]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hall : ∀ l : Fin (k + 1), t l ∉ I
    · have hA0 : A (Fin.cons i t) = 0 := hred (Fin.cons i t) hi fun s hs ↦ by
        cases s using Fin.cases with
        | zero => exact absurd rfl hs
        | succ l => exact hall l
      rw [hA0, zero_mul]
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      have hprod0 : ∏ s : Fin (k + 1), zeroExtend Iᶜ y (t s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (zeroExtend_of_notMem (by simpa using hl))
      rw [hprod0, mul_zero]
  · have hi_compl : i ∈ (Iᶜ : Set V) := hi
    rw [contract_subtensor_eq_of_zero_compl hm A Iᶜ (fun j hj ↦ zeroExtend_of_notMem hj)
      ⟨i, hi_compl⟩, zeroExtend_comp_val, hy_sol, Function.comp_apply]

/-- When `x` and `y = splitStep m A P Q b x` share the same zero pattern, `A` is reducible with
respect to `zeroSet x`, and rows in `zeroSet x` of `P` and `Q` vanish on `(zeroSet x)ᶜ`. -/
theorem reducibility_of_sameZeroPattern_step [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hx : x ∈ nonnegOrthant V) (hsame : SameZeroPattern x (splitStep m A P Q b x)) :
    IsReducibleWrt (by omega : 0 < m) A (zeroSet x) ∧
      ∀ i ∈ zeroSet x, ∀ j ∉ zeroSet x, P i j = 0 ∧ Q i j = 0 := by
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  let y := splitStep m A P Q b x
  have hy_nn : y ∈ nonnegOrthant V := splitStep_nonneg_of_nonneg hm hA hPQ hb hx
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
  have harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := fun i ↦
    hP.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦
      add_nonneg (contract_nonneg hL hx j) (hb j)) i
  have hmul := mulVec_powVec_splitStep hm hP harg
  have hN_nn : (levelOneOff m A).IsNonneg := levelOneOff_nonneg hm hA
  have hPQ_block : ∀ i ∈ zeroSet x, ∀ j ∉ zeroSet x, P i j = 0 ∧ Q i j = 0 := by
    intro i hi
    have hxi0 : x i = 0 := hi
    have hyi0 : y i = 0 := (hsame i).mp hxi0
    have hrow := congrFun hmul i
    rw [contract_splitTensor hm, Pi.add_apply, Pi.add_apply] at hrow
    have hL_le0 : (P *ᵥ powVec (m - 1) y) i ≤ 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonpos fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri
        rw [powVec_apply, hyi0, zero_pow (by omega), mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hP.isZMatrix.offDiag_nonpos (Ne.symm hri))
          (pow_nonneg (hy_nn r) _)
    have hR_ge0 : 0 ≤ (Q *ᵥ powVec (m - 1) x) i + contract (levelOneOff m A) x i + b i := by
      refine add_nonneg (add_nonneg ?_ (contract_nonneg hN_nn hx i)) (hb i)
      exact hQ.mulVec_nonneg (fun r ↦ pow_nonneg (hx r) _) i
    have hL_eq0 : (P *ᵥ powVec (m - 1) y) i = 0 := by linarith
    have hR_eq0 : (Q *ᵥ powVec (m - 1) x) i + contract (levelOneOff m A) x i + b i = 0 := by
      linarith
    have hQ_eq0 : (Q *ᵥ powVec (m - 1) x) i = 0 := by
      have h1 : 0 ≤ (Q *ᵥ powVec (m - 1) x) i :=
        hQ.mulVec_nonneg (fun r ↦ pow_nonneg (hx r) _) i
      have h2 : 0 ≤ contract (levelOneOff m A) x i := contract_nonneg hN_nn hx i
      linarith [hb i]
    intro j hj
    have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
    have hxj_pos : 0 < x j := pos_of_nonneg_of_not_mem_zeroSet hx hj
    have hyj_pos : 0 < y j :=
      lt_of_le_of_ne (hy_nn j) (Ne.symm fun hy0 ↦ hj ((hsame j).mpr hy0))
    have hP_term : P i j * y j ^ (m - 1) = 0 := by
      have hle : (P *ᵥ powVec (m - 1) y) i ≤ P i j * y j ^ (m - 1) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∑ r ∈ Finset.univ.erase j, P i r * powVec (m - 1) y r ≤ 0 := by
          refine Finset.sum_nonpos fun r _ ↦ ?_
          by_cases hri : r = i
          · subst hri
            rw [powVec_apply, hyi0, zero_pow (by omega), mul_zero]
          · exact mul_nonpos_of_nonpos_of_nonneg
              (hP.isZMatrix.offDiag_nonpos (Ne.symm hri)) (pow_nonneg (hy_nn r) _)
        simp only [powVec_apply] at hrest ⊢
        linarith
      have hnonpos : P i j * y j ^ (m - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (hP.isZMatrix.offDiag_nonpos hji.symm) (pow_nonneg hyj_pos.le _)
      linarith
    have hQ_term : Q i j * x j ^ (m - 1) = 0 := by
      have hge : Q i j * x j ^ (m - 1) ≤ (Q *ᵥ powVec (m - 1) x) i := by
        simpa [Matrix.mulVec, dotProduct, powVec_apply] using
          Finset.single_le_sum (fun r _ ↦ mul_nonneg (hQ i r)
            (pow_nonneg (hx r) _)) (Finset.mem_univ j)
      have hnn : 0 ≤ Q i j * x j ^ (m - 1) :=
        mul_nonneg (hQ i j) (pow_nonneg hxj_pos.le _)
      linarith
    exact ⟨(mul_eq_zero.mp hP_term).resolve_right (pow_pos hyj_pos _).ne',
      (mul_eq_zero.mp hQ_term).resolve_right (pow_pos hxj_pos _).ne'⟩
  refine ⟨fun idx h0 htail ↦ ?_, hPQ_block⟩
  have hrow := congrFun hmul (idx ⟨0, by omega⟩)
  rw [contract_splitTensor hm, Pi.add_apply, Pi.add_apply] at hrow
  have hxi0 : x (idx ⟨0, by omega⟩) = 0 := h0
  have hyi0 : y (idx ⟨0, by omega⟩) = 0 := (hsame _).mp hxi0
  have hL_le0 : (P *ᵥ powVec (m - 1) y) (idx ⟨0, by omega⟩) ≤ 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonpos fun r _ ↦ ?_
    by_cases hri : r = idx ⟨0, by omega⟩
    · subst hri
      rw [powVec_apply, hyi0, zero_pow (by omega), mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hP.isZMatrix.offDiag_nonpos (Ne.symm hri))
        (pow_nonneg (hy_nn r) _)
  have hN_eq0 : contract (levelOneOff m A) x (idx ⟨0, by omega⟩) = 0 := by
    have h1 : 0 ≤ (Q *ᵥ powVec (m - 1) x) (idx ⟨0, by omega⟩) :=
      hQ.mulVec_nonneg (fun r ↦ pow_nonneg (hx r) _) _
    have h2 : 0 ≤ contract (levelOneOff m A) x (idx ⟨0, by omega⟩) :=
      contract_nonneg hN_nn hx _
    have h3 : 0 ≤ b (idx ⟨0, by omega⟩) := hb _
    linarith
  have hm1 : 1 < m := by omega
  by_cases h_const_tail : ∀ a b : Fin m, (a : ℕ) ≠ 0 → (b : ℕ) ≠ 0 → idx a = idx b
  · have hj_not : idx ⟨1, hm1⟩ ∉ zeroSet x := htail ⟨1, hm1⟩ (by intro h; simp [Fin.ext_iff] at h)
    have hPQ0 := hPQ_block (idx ⟨0, by omega⟩) h0 (idx ⟨1, hm1⟩) hj_not
    have hmaj0 : A.majorizationMatrix (idx ⟨0, by omega⟩) (idx ⟨1, hm1⟩) = 0 := by
      have hm_eq := congr_fun₂ hPQ_eq (idx ⟨0, by omega⟩) (idx ⟨1, hm1⟩)
      rw [Matrix.sub_apply, hPQ0.1, hPQ0.2, sub_zero] at hm_eq
      exact hm_eq
    have hidx_eq : idx = majorizationIdx m (idx ⟨0, by omega⟩) (idx ⟨1, hm1⟩) := by
      ext s
      rw [majorizationIdx_apply]
      split_ifs with hs0
      · exact congrArg idx (Fin.ext hs0)
      · exact h_const_tail s ⟨1, hm1⟩ hs0 Nat.one_ne_zero
    rw [hidx_eq]
    simpa [majorizationMatrix_apply] using hmaj0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    let t : Fin (k + 1) → V := Fin.tail idx
    have hidx_cons : Fin.cons (idx 0) t = idx := Fin.cons_self_tail idx
    have hprod_pos : 0 < ∏ l : Fin (k + 1), x (t l) :=
      Finset.prod_pos fun l _ ↦ pos_of_nonneg_of_not_mem_zeroSet hx
        (htail l.succ (Fin.succ_ne_zero l))
    have hterm0 : levelOneOff (k + 2) A (Fin.cons (idx 0) t) * ∏ l : Fin (k + 1), x (t l) = 0 := by
      rw [contract_apply_succ,
        show (⟨0, (by omega : 0 < k + 2)⟩ : Fin (k + 2)) = 0 from rfl] at hN_eq0
      have hle := Finset.single_le_sum (fun u _ ↦ mul_nonneg (hN_nn (Fin.cons (idx 0) u))
        (Finset.prod_nonneg (s := Finset.univ) fun l _ ↦ hx (u l))) (Finset.mem_univ t)
      have hge : 0 ≤ levelOneOff (k + 2) A (Fin.cons (idx 0) t) * ∏ l : Fin (k + 1), x (t l) :=
        mul_nonneg (hN_nn _) hprod_pos.le
      linarith
    have hN0 : levelOneOff (k + 2) A idx = 0 := by
      rw [← hidx_cons]
      exact (mul_eq_zero.mp hterm0).resolve_right hprod_pos.ne'
    have hM0 : levelOneDiag (k + 2) A idx = 0 := by
      have hk0 : 0 < k + 2 := by omega
      have hk1 : 1 < k + 2 := by omega
      rw [levelOneDiag_apply, ofMajorizationMatrix_apply]
      split_ifs; rfl
    have hA0 : levelOneDiag (k + 2) A idx - levelOneOff (k + 2) A idx = 0 := by
      rw [hM0, hN0, sub_zero]
    simpa [levelOneDiag_sub_levelOneOff] using hA0

/-- For the minimal-solution sequence `x_k` starting from `x₀ = 0` with limit `xMin` solving
`𝒜 x^{m-1} = b` (`b ≥ 0`, `A` a Z-tensor), every coordinate `i` with `0 < xMin i` has
`0 < A_{i...i}` (`main.tex` line 505: all diagonal entries of the reduced tensor are positive). -/
theorem pos_diag_reduced_of_minSol [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hxMin_nn : xMin ∈ nonnegOrthant V) (hxMin_sol : contract A xMin = b)
    (hxMin_ge : ∀ k i, splitIter m A P Q b 0 k i ≤ xMin i)
    (hlim : Tendsto (splitIter m A P Q b 0) atTop (𝓝 xMin)) {i : V} (hi_pos : 0 < xMin i) :
    0 < A (fun _ ↦ i) := by
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  by_contra hdiag_le
  push Not at hdiag_le
  let Z₀ : Set V := {r | A (fun _ ↦ r) ≤ 0}
  have hr_props : ∀ r ∈ Z₀, b r = 0 ∧ A (fun _ ↦ r) * xMin r ^ (m - 1) = 0 ∧
      ∀ j ≠ r, A.majorizationMatrix r j * xMin j ^ (m - 1) = 0 := by
    intro r hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hcon_r : contract A xMin r = b r := congrFun hxMin_sol r
    have hterm_le : ∀ t : Fin (k + 1) → V,
        A (Fin.cons r t) * ∏ l : Fin (k + 1), xMin (t l) ≤ 0 := fun t ↦ by
      by_cases ht : t = fun _ ↦ r
      · subst ht
        have hcons_eq : Fin.cons r (fun _ : Fin (k + 1) ↦ r) = fun _ ↦ r := by
          ext s; cases s using Fin.cases <;> rfl
        have hprod : ∏ l : Fin (k + 1), xMin r = xMin r ^ (k + 1) := by
          simp [Finset.prod_const, Fintype.card_fin]
        rw [hcons_eq, hprod]
        exact mul_nonpos_of_nonpos_of_nonneg hr (pow_nonneg (hxMin_nn r) _)
      · obtain ⟨l, hl⟩ := Function.ne_iff.mp ht
        have hoff : A (Fin.cons r t) ≤ 0 :=
          hA.offDiag_nonpos (j := 0) (k := l.succ) (by simpa using Ne.symm hl)
        exact mul_nonpos_of_nonpos_of_nonneg hoff (Finset.prod_nonneg fun s _ ↦ hxMin_nn (t s))
    have hsum_le : contract A xMin r ≤ 0 := by
      rw [contract_apply_succ]
      exact Finset.sum_nonpos fun t _ ↦ hterm_le t
    have hbr0 : b r = 0 := le_antisymm (hcon_r ▸ hsum_le) (hb r)
    have hterm0 : ∀ t : Fin (k + 1) → V,
        A (Fin.cons r t) * ∏ l : Fin (k + 1), xMin (t l) = 0 := fun t ↦ by
      rw [contract_apply_succ, hbr0] at hcon_r
      have hge := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ {t})
        (fun u _ _ ↦ hterm_le u) (s := {t})
      simp only [Finset.sum_singleton] at hge
      linarith [hterm_le t]
    refine ⟨hbr0, ?_, fun j hj ↦ ?_⟩
    · have h0 := hterm0 (fun _ ↦ r)
      have hcons_eq : Fin.cons r (fun _ : Fin (k + 1) ↦ r) = fun _ ↦ r := by
        ext s; cases s using Fin.cases <;> rfl
      simpa [hcons_eq, Finset.prod_const, Fintype.card_fin] using h0
    · have hj0 := hterm0 (fun _ ↦ j)
      have hcons_eq : Fin.cons r (fun _ : Fin (k + 1) ↦ j) = majorizationIdx (k + 2) r j := by
        ext s; cases s using Fin.cases <;> simp [majorizationIdx_apply]
      simpa [majorizationMatrix_apply, hcons_eq, Finset.prod_const, Fintype.card_fin] using hj0
  have hiter0 : ∀ n : ℕ, ∀ r ∈ Z₀, splitIter m A P Q b 0 n r = 0 := fun n ↦ by
    induction n with
    | zero => intro r _; simp
    | succ n ih =>
      intro r hr
      obtain ⟨hbr0, hdiag0, hmaj0⟩ := hr_props r hr
      let xn := splitIter m A P Q b 0 n
      let xn1 := splitIter m A P Q b 0 (n + 1)
      have hxn_nn : xn ∈ nonnegOrthant V := splitIter_nonneg hm hA hPQ hb (fun _ ↦ le_rfl) n
      have hxn1_nn : xn1 ∈ nonnegOrthant V :=
        splitIter_nonneg hm hA hPQ hb (fun _ ↦ le_rfl) (n + 1)
      have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
      have harg : ∀ s, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) xn + b)) s := fun s ↦
        hP.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦
          add_nonneg (contract_nonneg hL hxn_nn j) (hb j)) s
      have hmul := congrFun (mulVec_powVec_splitStep hm hP harg) r
      rw [← splitIter_succ] at hmul
      change (P *ᵥ powVec (m - 1) xn1) r = (contract (splitTensor m A Q) xn + b) r at hmul
      rw [contract_splitTensor hm, Pi.add_apply, Pi.add_apply, hbr0, add_zero] at hmul
      have hN_eq0 : contract (levelOneOff m A) xn r = 0 := by
        have hN_nn : (levelOneOff m A).IsNonneg := levelOneOff_nonneg hm hA
        have hle_min : contract (levelOneOff m A) xn r ≤ contract (levelOneOff m A) xMin r :=
          contract_mono_vec hN_nn hxn_nn (hxMin_ge n) r
        have hadd : contract A xMin r + contract (levelOneOff m A) xMin r =
            (A.majorizationMatrix *ᵥ powVec (m - 1) xMin) r := by
          rw [← Pi.add_apply, ← contract_add, levelOneOff_def, add_sub_cancel,
            contract_levelOneDiag hm]
        have hmaj_sum : (A.majorizationMatrix *ᵥ powVec (m - 1) xMin) r = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjr : j = r
          · subst hjr
            simpa [powVec_apply, majorizationMatrix_apply,
              show majorizationIdx m j j = fun _ ↦ j from by ext; simp] using hdiag0
          · simpa [powVec_apply] using hmaj0 j hjr
        have hcon_r : contract A xMin r = 0 := (congrFun hxMin_sol r).trans hbr0
        have hmin0 : contract (levelOneOff m A) xMin r = 0 := by linarith
        exact le_antisymm (hle_min.trans_eq hmin0) (contract_nonneg hN_nn hxn_nn r)
      have hPQ_term0 : ∀ j : V, j ≠ r → P r j * xn1 j ^ (m - 1) = 0 ∧
          Q r j * xn j ^ (m - 1) = 0 := fun j hjr ↦ by
        by_cases hxj0 : xMin j = 0
        · have h1 : xn1 j = 0 := le_antisymm ((hxMin_ge (n + 1) j).trans_eq hxj0) (hxn1_nn j)
          have h2 : xn j = 0 := le_antisymm ((hxMin_ge n j).trans_eq hxj0) (hxn_nn j)
          rw [h1, h2, zero_pow (by omega), mul_zero, mul_zero]
          exact ⟨rfl, rfl⟩
        · have hxj_pos : 0 < xMin j := lt_of_le_of_ne (hxMin_nn j) (Ne.symm hxj0)
          have hmaj_rj : A.majorizationMatrix r j = 0 :=
            (mul_eq_zero.mp (hmaj0 j hjr)).resolve_right (pow_pos hxj_pos _).ne'
          have hsub_rj := congr_fun₂ hPQ_eq r j
          rw [hmaj_rj, Matrix.sub_apply] at hsub_rj
          have hP_le : P r j ≤ 0 := hP.isZMatrix.offDiag_nonpos hjr.symm
          have hQ_ge : 0 ≤ Q r j := hQ r j
          have hP0 : P r j = 0 := by linarith
          have hQ0 : Q r j = 0 := by linarith
          simp [hP0, hQ0]
      have hQ_eq0 : (Q *ᵥ powVec (m - 1) xn) r = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjr : j = r
        · subst hjr
          rw [powVec_apply, show xn j = 0 from ih j hr, zero_pow (by omega), mul_zero]
        · simpa [powVec_apply] using (hPQ_term0 j hjr).2
      have hLHS : (P *ᵥ powVec (m - 1) xn1) r = P r r * xn1 r ^ (m - 1) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        have hrest : ∑ j ∈ Finset.univ.erase r, P r j * xn1 j ^ (m - 1) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact (hPQ_term0 j (Finset.mem_erase.mp hj).1).1
        simp only [powVec_apply]
        rw [hrest, add_zero]
      rw [hLHS, hQ_eq0, hN_eq0, add_zero] at hmul
      have hPrr : 0 < P r r := hP.isPMatrix.diag_pos r
      have hpow0 : xn1 r ^ (m - 1) = 0 := (mul_eq_zero.mp hmul).resolve_left hPrr.ne'
      exact eq_zero_of_pow_eq_zero hpow0
  have hxMin_i0 : xMin i = 0 :=
    tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr fun n ↦ (hiter0 n i hdiag_le).symm)
  exact hi_pos.ne' hxMin_i0

end ReducibilityAndReduction

end Papers.arxiv_2210_15171
