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

public import Mathlib.Topology.Baire.Lemmas
public import Papers.arxiv_2206_10511.Defs
public import Papers.arxiv_2206_10511.MorseCounterexample
public import Papers.arxiv_2206_10511.SpecificationShadowing

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Counterexample to Strong Specification Shift-Limit Transfer (`arXiv:2206.10511`)

This module formalizes a compiling counterexample on a genuine intended-domain carrier for the
fourth discrepancy in `main.tex` (`arXiv:2206.10511`):

- **Strong Specification Shift-Limit Transfer and Baire Dichotomy (Proposition 3.6, Corollary 3.7,
  Corollary 3.12, Proposition 3.13)**:
  In Proposition 3.6 (`\label{prop tranSP}`, lines 351–355), the manuscript asserts that strong
  specification (SSP) along a transitive $t \in \Sigma$ transfers to every $\sigma \in \Sigma$
  (*"Similar proof works for SSP as well"*), and applies this in Corollary 3.7, Corollary 3.12
  for $\gamma = \mathrm{SSP}$, and Proposition 3.13 (`\label{prop all3}`) for $\gamma =
  \mathrm{SSP}$.
  On the compact metric circle `AddCircle (1 : ℝ)` with the surjective maps $f_0(x) = 2x \bmod 1$
  and $f_1(x) = -2x \bmod 1$ over the minimal Thue–Morse subshift `thueMorseSubshift`, strong
  specification holds along the transitive point `thueMorseWord` (where rationals
  $k / (2^{4m} - 1)$ have period $4m$) and indeed on the entire nonempty open cylinder
  `[0110] ∩ thueMorseSubshift`, yet fails along the shifted point
  `shift 1 thueMorseWord ∈ thueMorseSubshift`, whose only periodic points in `AddCircle (1 : ℝ)`
  are the two points satisfying $2x = 0$ (`erratum_ssp_transfer_counterexample`). Consequently,
  `thueMorseNegDoublingIFS.propertyLocus .strongSpecification` is neither `univ` nor meagre,
  refuting Proposition 3.13 for $\gamma = \mathrm{SSP}$
  (`erratum_ssp_baire_dichotomy_counterexample`).
-/

@[expose] public section

noncomputable section

open Function Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2206_10511

/-! ### Strong Specification Shift-Limit Transfer (Proposition 3.6, Corollaries 3.7 & 3.12) -/

section SSPTransferCounterexample

/-- The circle maps `f₀(x) = 2x` and `f₁(x) = -2x` on `AddCircle (1 : ℝ)`. -/
def negDoublingMaps : Bool → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)
  | false => fun x ↦ (2 : ℕ) • x
  | true => fun x ↦ -((2 : ℕ) • x)

/-- The surjective generalized IFS `(AddCircle (1 : ℝ), {f₀, f₁}, thueMorseSubshift)` refuting
unconditional shift-limit transfer of strong specification and Devaney chaos. -/
def thueMorseNegDoublingIFS : GeneralizedIFS (AddCircle (1 : ℝ)) Bool where
  maps := negDoublingMaps
  continuous_maps := fun b ↦ by
    cases b with
    | false => exact continuous_nsmul 2
    | true => exact (continuous_nsmul 2).neg
  subshift := thueMorseSubshift

private lemma coe_add_intCast' (x : ℝ) (n : ℤ) :
    ((x + (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add, ← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

private lemma coe_nsmul_mul' (k : ℕ) (x : ℝ) :
    (k : ℕ) • (x : AddCircle (1 : ℝ)) = (↑((k : ℝ) * x) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

private lemma dist_coe_addCircle_le' (x y : ℝ) :
    dist (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  rcases le_or_gt |x - y| (1 / 2) with h | h
  · rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using h)]
  · exact (AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero).trans (by norm_num; linarith)

/-- Both maps in `negDoublingMaps` are surjective on `AddCircle (1 : ℝ)`. -/
theorem surjective_negDoublingMaps : thueMorseNegDoublingIFS.IsSurjective := by
  intro b y
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  cases b with
  | false =>
    refine ⟨((r / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    change (2 : ℕ) • ((r / 2 : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
    rw [coe_nsmul_mul', Nat.cast_ofNat, mul_div_cancel₀ r two_ne_zero]
  | true =>
    refine ⟨((-(r / 2) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    change -((2 : ℕ) • ((-(r / 2) : ℝ) : AddCircle (1 : ℝ))) = (r : AddCircle (1 : ℝ))
    rw [coe_nsmul_mul', Nat.cast_ofNat, mul_neg, mul_div_cancel₀ r two_ne_zero,
      AddCircle.coe_neg, neg_neg]

private lemma shift_thueMorseWord_mem (k : ℕ) : shift k thueMorseWord ∈ thueMorseSubshift :=
  Subshift.mem_hull_iff.mpr (subset_closure (mem_iUnion.mpr ⟨k, thueMorseWord, rfl, rfl⟩))

/-- `thueMorseWord` is a transitive point of `thueMorseSubshift`. -/
theorem isTransitivePt_thueMorseWord : IsTransitivePt thueMorseSubshift thueMorseWord := by
  refine ⟨by simpa using shift_thueMorseWord_mem 0, fun w hw M ↦ ?_⟩
  rw [mem_prefixLanguage_iff] at hw
  obtain ⟨z, hz, hpre⟩ := hw
  obtain ⟨n, hn⟩ := exists_shift_thueMorseWord_eq_of_mem hz w.length
  obtain ⟨e, he⟩ := exists_nat_gt (max (n + w.length) M)
  have h2e : max (n + w.length) M < 2 ^ e := lt_of_lt_of_le he (le_of_lt Nat.lt_two_pow_self)
  refine ⟨2 ^ e * 3 + n, by omega, ?_⟩
  have hsh : prefixWord (shift (2 ^ e * 3 + n) thueMorseWord) w.length =
      prefixWord (shift n thueMorseWord) w.length := by
    refine prefixWord_eq_iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
    rw [length_prefixWord] at hi
    simp only [getElem_prefixWord, shift_apply]
    have hidx : 2 ^ e * 3 + n + i = 2 ^ e * 3 + (n + i) := by omega
    rw [hidx, thueMorseWord_pow_two_mul_add (by omega : n + i < 2 ^ e)]
    have hm3 : thueMorseWord 3 = false := by
      rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, thueMorseWord_two_mul_add_one,
        show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorseWord_two_mul_add_one, thueMorseWord_zero]
      rfl
    rw [hm3]
    simp
  rw [hsh, hn, hpre]

/-- `thueMorseSubshift` is irreducible. -/
theorem isIrreducibleSubshift_thueMorseSubshift : IsIrreducibleSubshift thueMorseSubshift := by
  intro u hu v hv
  obtain ⟨k₁, _, hk₁⟩ := isTransitivePt_thueMorseWord.2 u hu 0
  obtain ⟨k₂, hk₂_ge, hk₂⟩ := isTransitivePt_thueMorseWord.2 v hv (k₁ + u.length)
  refine ⟨prefixWord (shift (k₁ + u.length) thueMorseWord) (k₂ - (k₁ + u.length)), ?_⟩
  have hcat : u ++ (prefixWord (shift (k₁ + u.length) thueMorseWord) (k₂ - (k₁ + u.length)) ++ v) =
      prefixWord (shift k₁ thueMorseWord) (k₂ + v.length - k₁) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_append, getElem_prefixWord, shift_apply]
    split_ifs with h1 h2
    · have hget := (prefixWord_eq_iff.mp hk₁).2 i h1
      simpa [shift_apply] using hget.symm
    · congr 1; omega
    · rw [length_prefixWord] at h2 hi₂
      have hget := (prefixWord_eq_iff.mp hk₂).2 (i - u.length - (k₂ - (k₁ + u.length))) (by omega)
      have hidx : k₂ + (i - u.length - (k₂ - (k₁ + u.length))) = k₁ + i := by omega
      rw [shift_apply, hidx] at hget
      simp only [length_prefixWord]
      exact hget.symm
  rw [List.append_assoc, hcat]
  exact ⟨shift k₁ thueMorseWord, shift_thueMorseWord_mem k₁, by simp⟩

private def onesCount (σ : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => onesCount σ n + if σ n then 1 else 0

private lemma ndsBlock_negDoublingMaps (σ : ℕ → Bool) (n : ℕ) (x : AddCircle (1 : ℝ)) :
    ndsBlock negDoublingMaps σ n x =
      if Even (onesCount σ n) then (2 ^ n : ℕ) • x else -((2 ^ n : ℕ) • x) := by
  induction n with
  | zero => simp [onesCount]
  | succ n ih =>
    rw [ndsBlock_succ, comp_apply, ih]
    cases hσ : σ n
    · have hcnt : onesCount σ (n + 1) = onesCount σ n := by simp [onesCount, hσ]
      rw [hcnt]
      by_cases hev : Even (onesCount σ n)
      · simp only [hev, ↓reduceIte]
        change (2 : ℕ) • ((2 ^ n : ℕ) • x) = (2 ^ (n + 1) : ℕ) • x
        rw [← mul_nsmul', pow_succ']
      · simp only [hev, ↓reduceIte]
        change (2 : ℕ) • (-((2 ^ n : ℕ) • x)) = -((2 ^ (n + 1) : ℕ) • x)
        rw [smul_neg, ← mul_nsmul', pow_succ']
    · have hcnt : onesCount σ (n + 1) = onesCount σ n + 1 := by simp [onesCount, hσ]
      rw [hcnt]
      by_cases hev : Even (onesCount σ n)
      · have hev' : ¬ Even (onesCount σ n + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [hev, hev', ↓reduceIte]
        change -((2 : ℕ) • ((2 ^ n : ℕ) • x)) = -((2 ^ (n + 1) : ℕ) • x)
        rw [← mul_nsmul', pow_succ']
      · have hev' : Even (onesCount σ n + 1) := by
          rw [Nat.even_add_one]; exact hev
        simp only [hev, hev', ↓reduceIte]
        change -((2 : ℕ) • (-((2 ^ n : ℕ) • x))) = (2 ^ (n + 1) : ℕ) • x
        rw [smul_neg, neg_neg, ← mul_nsmul', pow_succ']

private lemma negDoubling_image_ball_eq_univ (σ : ℕ → Bool) {m : ℕ} {η : ℝ}
    (hm : 1 / (2 : ℝ) ^ m < η) (z₀ : AddCircle (1 : ℝ)) :
    ndsBlock negDoublingMaps σ m '' Metric.ball z₀ η = univ := by
  ext w
  simp only [mem_image, mem_univ, iff_true]
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
  obtain ⟨s₀, rfl⟩ := QuotientAddGroup.mk_surjective w
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let sgn : ℝ := if Even (onesCount σ m) then 1 else -1
  let d : ℤ := ⌊(2 : ℝ) ^ m * r₀ - sgn * s₀⌋ + 1
  let q : ℝ := (sgn * s₀ + (d : ℝ)) / (2 : ℝ) ^ m
  refine ⟨(q : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_coe_addCircle_le' q r₀) ?_
    have hlt : (2 : ℝ) ^ m * r₀ - sgn * s₀ < (d : ℝ) := by
      simp only [d, Int.cast_add, Int.cast_one]
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * r₀ - sgn * s₀)]
    have hle : (d : ℝ) ≤ (2 : ℝ) ^ m * r₀ - sgn * s₀ + 1 := by
      simp only [d, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le ((2 : ℝ) ^ m * r₀ - sgn * s₀)]
    have hdiff_pos : 0 < q - r₀ := by
      dsimp only [q]; rw [sub_pos, lt_div_iff₀ h2m_pos]; linarith
    have hdiff_le : q - r₀ ≤ 1 / (2 : ℝ) ^ m := by
      rw [sub_le_iff_le_add, div_le_iff₀ h2m_pos]
      have hmul : (1 / (2 : ℝ) ^ m + r₀) * (2 : ℝ) ^ m = 1 + (2 : ℝ) ^ m * r₀ := by
        field_simp [h2m_pos.ne']
      linarith
    rw [abs_of_pos hdiff_pos]
    exact lt_of_le_of_lt hdiff_le hm
  · rw [ndsBlock_negDoublingMaps]
    split_ifs with hev
    · have hs1 : sgn = 1 := by simp [sgn, hev]
      rw [coe_nsmul_mul', Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2m_pos.ne',
        hs1, one_mul, coe_add_intCast']
    · have hsm1 : sgn = -1 := by simp [sgn, hev]
      rw [coe_nsmul_mul', Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2m_pos.ne',
        ← AddCircle.coe_neg, hsm1]
      have hring : -((-1 : ℝ) * s₀ + (d : ℝ)) = s₀ + ((-d : ℤ) : ℝ) := by push_cast; ring
      rw [hring, coe_add_intCast']

private lemma exists_negDoubling_preimage_dist_le (b : Bool) (y₀ w : AddCircle (1 : ℝ)) :
    ∃ y₁ : AddCircle (1 : ℝ),
      negDoublingMaps b y₁ = w ∧ dist y₁ y₀ ≤ dist w (negDoublingMaps b y₀) := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective y₀
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective w
  let sgn : ℝ := if b then -1 else 1
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hmap_coe : negDoublingMaps b (r₀ : AddCircle (1 : ℝ)) =
      (↑(sgn * 2 * r₀) : AddCircle (1 : ℝ)) := by
    cases b
    · simp [negDoublingMaps, sgn, coe_nsmul_mul']
    · simp only [negDoublingMaps, sgn, ↓reduceIte, coe_nsmul_mul', Nat.cast_ofNat,
        ← AddCircle.coe_neg]
      congr 1; ring
  let diff : ℝ := s - sgn * 2 * r₀
  let δ : ℝ := diff - round diff
  have hnorm : dist (s : AddCircle (1 : ℝ)) (negDoublingMaps b (r₀ : AddCircle (1 : ℝ))) = |δ| := by
    rw [hmap_coe, dist_eq_norm, ← AddCircle.coe_sub]
    simpa [δ, diff] using AddCircle.norm_eq (p := (1 : ℝ)) (x := diff)
  refine ⟨((r₀ + sgn * (δ / 2) : ℝ) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · cases b
    · have hs1 : sgn = 1 := rfl
      change (2 : ℕ) • ((r₀ + sgn * (δ / 2) : ℝ) : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ))
      rw [coe_nsmul_mul', Nat.cast_ofNat, hs1]
      have hring : (2 : ℝ) * (r₀ + 1 * (δ / 2)) = s + ((-round diff : ℤ) : ℝ) := by
        dsimp only [sgn, δ, diff]; push_cast; ring
      rw [hring, coe_add_intCast']
    · have hsm1 : sgn = -1 := rfl
      change -((2 : ℕ) • ((r₀ + sgn * (δ / 2) : ℝ) : AddCircle (1 : ℝ))) = (s : AddCircle (1 : ℝ))
      rw [coe_nsmul_mul', Nat.cast_ofNat, ← AddCircle.coe_neg, hsm1]
      have hring : -((2 : ℝ) * (r₀ + (-1) * (δ / 2))) = s + ((-round diff : ℤ) : ℝ) := by
        dsimp only [δ, diff]; rw [hsm1]; push_cast; ring
      rw [hring, coe_add_intCast']
  · rw [hnorm]
    refine le_trans (dist_coe_addCircle_le' _ r₀) ?_
    rw [add_sub_cancel_left, abs_mul, hsgn_abs, one_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg δ]

private lemma exists_ndsBlock_negDoubling_preimage_dist_le (σ : ℕ → Bool) (k : ℕ)
    (y₀ u : AddCircle (1 : ℝ)) :
    ∃ z : AddCircle (1 : ℝ),
      ndsBlock negDoublingMaps σ k z = u ∧
      ∀ i ≤ k, dist (ndsBlock negDoublingMaps σ i z) (ndsBlock negDoublingMaps σ i y₀) ≤
        dist u (ndsBlock negDoublingMaps σ k y₀) := by
  induction k generalizing u with
  | zero =>
    refine ⟨u, rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ k ih =>
    obtain ⟨v, hv_eq, hv_dist⟩ :=
      exists_negDoubling_preimage_dist_le (σ k) (ndsBlock negDoublingMaps σ k y₀) u
    obtain ⟨z, hz_eq, hz_dist⟩ := ih v
    refine ⟨z, ?_, fun i hi ↦ ?_⟩
    · rw [ndsBlock_succ, comp_apply, hz_eq, hv_eq]
    · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact (hz_dist i (Nat.le_of_lt_succ hlt)).trans hv_dist
      · rw [ndsBlock_succ, comp_apply, hz_eq, hv_eq]

/-- Every sequence `σ : ℕ → Bool` has ordinary specification for `negDoublingMaps`. -/
theorem hasSpecificationAlong_negDoublingMaps (σ : ℕ → Bool) :
    HasSpecificationAlong negDoublingMaps σ := by
  intro ε hε
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN_bound : 1 / (2 : ℝ) ^ N < η := by
    have hpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
    nlinarith
  refine ⟨N, fun s hs x_seq j k hj0 hjk hgap ↦ ?_⟩
  suffices h : ∀ d r (hr : r < s), s - 1 - r = d →
      ∃ z : AddCircle (1 : ℝ),
        ∀ (m : Fin s) (i : ℕ), r ≤ m.1 → j m ≤ i → i ≤ k m →
          dist (ndsBlock negDoublingMaps σ i z) (ndsBlock negDoublingMaps σ i (x_seq m)) < ε by
    obtain ⟨z, hz⟩ := h (s - 1) 0 (by omega) (by omega)
    have hk0 : j ⟨0, by omega⟩ ≤ k ⟨0, by omega⟩ := hjk ⟨0, by omega⟩
    rw [hj0] at hk0
    have h0 := hz ⟨0, by omega⟩ 0 le_rfl (by rw [hj0]) hk0
    rw [ndsBlock_zero, id_eq, id_eq] at h0
    exact ⟨z, h0, fun m i hjm hikm ↦ hz m i (Nat.zero_le _) hjm hikm⟩
  intro d
  induction d with
  | zero =>
    intro r hr hd
    have hr_eq : r = s - 1 := by omega
    subst hr_eq
    refine ⟨x_seq ⟨s - 1, hr⟩, fun m i hm hjm hikm ↦ ?_⟩
    have hm_eq : m = ⟨s - 1, hr⟩ := by ext; simp at hm ⊢; omega
    subst hm_eq
    simpa using hε
  | succ d ih =>
    intro r hr hd
    obtain ⟨z_next, hz_next⟩ := ih (r + 1) (by omega) (by omega)
    let kr := k ⟨r, hr⟩
    let jr1 := j ⟨r + 1, by omega⟩
    have hkr_lt : kr < jr1 ∧ N ≤ jr1 - kr := hgap r (by omega)
    have hgap_bound : 1 / (2 : ℝ) ^ (jr1 - kr) < η :=
      lt_of_le_of_lt (one_div_pow_le_one_div_pow_of_le (by norm_num) hkr_lt.2) hN_bound
    have hsurj_ball := negDoubling_image_ball_eq_univ (shift kr σ) hgap_bound
      (ndsBlock negDoublingMaps σ kr (x_seq ⟨r, hr⟩))
    have hmem_img : ndsBlock negDoublingMaps σ jr1 z_next ∈
        ndsBlock negDoublingMaps (shift kr σ) (jr1 - kr) ''
          Metric.ball (ndsBlock negDoublingMaps σ kr (x_seq ⟨r, hr⟩)) η := by
      rw [hsurj_ball]; trivial
    obtain ⟨u_r, hu_ball, hu_eq⟩ := hmem_img
    obtain ⟨z_r, hz_r_eq, hz_r_dist⟩ :=
      exists_ndsBlock_negDoubling_preimage_dist_le σ kr (x_seq ⟨r, hr⟩) u_r
    refine ⟨z_r, fun m i hm hjm hikm ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hgt
    · rw [Metric.mem_ball] at hu_ball
      exact lt_of_le_of_lt (hz_r_dist i hikm) (lt_of_lt_of_le hu_ball (min_le_left _ _))
    · have hjr1_le : jr1 ≤ j m := by
        suffices ∀ a (ha : a < s), r + 1 ≤ a → jr1 ≤ j ⟨a, ha⟩ from this m.1 m.2 hgt
        intro a ha ha_ge
        induction a, ha_ge using Nat.le_induction with
        | base => exact le_rfl
        | succ a ha_ge ih_a =>
          exact (ih_a (by omega)).trans
            ((hjk ⟨a, by omega⟩).trans (le_of_lt (hgap a ha).1))
      have hi_ge : jr1 ≤ i := hjr1_le.trans hjm
      obtain ⟨t_rem, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
      have hsync : ndsBlock negDoublingMaps σ (jr1 + t_rem) z_r =
          ndsBlock negDoublingMaps σ (jr1 + t_rem) z_next := by
        rw [ndsBlock_add, ndsBlock_add]
        congr 1
        have hkr_add : kr + (jr1 - kr) = jr1 := Nat.add_sub_of_le (le_of_lt hkr_lt.1)
        calc
          ndsBlock negDoublingMaps σ jr1 z_r
              = ndsBlock negDoublingMaps σ (kr + (jr1 - kr)) z_r := by rw [hkr_add]
          _ = ndsBlock negDoublingMaps (shift kr σ) (jr1 - kr)
                (ndsBlock negDoublingMaps σ kr z_r) :=
              ndsBlock_add negDoublingMaps σ kr (jr1 - kr) z_r
          _ = ndsBlock negDoublingMaps (shift kr σ) (jr1 - kr) u_r := by rw [hz_r_eq]
          _ = ndsBlock negDoublingMaps σ jr1 z_next := hu_eq
      rw [hsync]
      exact hz_next m (jr1 + t_rem) hgt hjm hikm

private lemma onesCount_thueMorseWord_two_mul (k : ℕ) :
    onesCount thueMorseWord (2 * k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsplit, onesCount, onesCount, ih, thueMorseWord_two_mul, thueMorseWord_two_mul_add_one]
    cases thueMorseWord k <;> simp

private lemma even_of_prefixWord_shift_thueMorseWord {n : ℕ}
    (h : prefixWord (shift n thueMorseWord) 4 = [false, true, true, false]) :
    Even n := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, rfl⟩ := hodd
  have h1 : thueMorseWord (2 * (k + 1)) = true := by
    have hget := (prefixWord_eq_iff.mp h).2 1 (by decide)
    rw [shift_apply, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hget
    exact hget
  have h2 : thueMorseWord (2 * (k + 1) + 1) = true := by
    have hget := (prefixWord_eq_iff.mp h).2 2 (by decide)
    rw [shift_apply, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega] at hget
    exact hget
  rw [thueMorseWord_two_mul] at h1
  rw [thueMorseWord_two_mul_add_one, h1] at h2
  exact Bool.noConfusion h2

private lemma shift_pair_complement_of_mem_cyl0110 {σ : ℕ → Bool}
    (hσ : σ ∈ thueMorseSubshift)
    (hpre : prefixWord σ 4 = [false, true, true, false]) (r : ℕ) :
    σ (2 * r + 1) = !(σ (2 * r)) := by
  let L : ℕ := max 4 (2 * r + 2)
  obtain ⟨n, hn⟩ := exists_shift_thueMorseWord_eq_of_mem hσ L
  have hn4 : prefixWord (shift n thueMorseWord) 4 = [false, true, true, false] := by
    rw [← hpre]
    refine prefixWord_eq_iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
    have hi4 : i < 4 := by simpa using hi
    have hlt : i < L := lt_of_lt_of_le hi4 (le_max_left _ _)
    have hget := (prefixWord_eq_iff.mp hn).2 i (by simpa using hlt)
    simpa using hget
  obtain ⟨k, rfl⟩ := even_of_prefixWord_shift_thueMorseWord hn4
  have hev : σ (2 * r) = thueMorseWord (2 * (k + r)) := by
    have hlt : 2 * r < L := lt_of_lt_of_le (by omega) (le_max_right _ _)
    have hget := (prefixWord_eq_iff.mp hn).2 (2 * r) (by simpa using hlt)
    rw [getElem_prefixWord, shift_apply] at hget
    rw [← hget]
    congr 1; ring
  have hodd : σ (2 * r + 1) = thueMorseWord (2 * (k + r) + 1) := by
    have hlt : 2 * r + 1 < L := lt_of_lt_of_le (by omega) (le_max_right _ _)
    have hget := (prefixWord_eq_iff.mp hn).2 (2 * r + 1) (by simpa using hlt)
    rw [getElem_prefixWord, shift_apply] at hget
    rw [← hget]
    congr 1; ring
  rw [hev, hodd, thueMorseWord_two_mul, thueMorseWord_two_mul_add_one]

private lemma onesCount_two_mul_of_mem_cyl0110 {σ : ℕ → Bool}
    (hσ : σ ∈ thueMorseSubshift)
    (hpre : prefixWord σ 4 = [false, true, true, false]) (m : ℕ) :
    onesCount σ (2 * m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hsplit : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hsplit, onesCount, onesCount, ih, shift_pair_complement_of_mem_cyl0110 hσ hpre m]
    cases σ (2 * m) <;> simp

/-- Strong specification holds along every `σ ∈ thueMorseSubshift` in the cylinder `[0110]`. -/
theorem hasStrongSpecificationAlong_negDoublingMaps_of_mem_cyl0110 {σ : ℕ → Bool}
    (hσ : σ ∈ thueMorseSubshift)
    (hpre : prefixWord σ 4 = [false, true, true, false]) :
    HasStrongSpecificationAlong negDoublingMaps σ := by
  refine (hasSpecificationAlong_negDoublingMaps σ)
    |>.hasStrongSpecificationAlong_of_dense_periodicPts
      thueMorseNegDoublingIFS.continuous_maps (Metric.dense_iff.mpr fun y₀ ε hε ↦ ?_)
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective y₀
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let p : ℕ := 4 * (m + 1)
  have hp_pos : 0 < p := by omega
  have h2p_gt : (1 : ℝ) < (2 : ℝ) ^ p := by
    have : (1 : ℕ) < 2 ^ p := Nat.one_lt_two_pow hp_pos.ne'
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ p - 1 := by linarith
  have hstep_lt : 1 / ((2 : ℝ) ^ p - 1) < ε := by
    have hpow_ge : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have hm1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_lt_iff₀ hden_pos]
    have hp_ge : (4 : ℝ) * ((m : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast le_rfl
    nlinarith
  let k : ℤ := ⌊r₀ * ((2 : ℝ) ^ p - 1)⌋
  let x : AddCircle (1 : ℝ) := ((k : ℝ) / ((2 : ℝ) ^ p - 1) : AddCircle (1 : ℝ))
  refine ⟨x, ?_, ⟨p, hp_pos, fun l hl ↦ ?_⟩⟩
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_coe_addCircle_le' _ r₀) ?_
    have hk_le : (k : ℝ) ≤ r₀ * ((2 : ℝ) ^ p - 1) := Int.floor_le _
    have hk_gt : r₀ * ((2 : ℝ) ^ p - 1) - 1 < (k : ℝ) := by
      linarith [Int.lt_floor_add_one (r₀ * ((2 : ℝ) ^ p - 1))]
    rw [abs_sub_comm, abs_of_nonneg (by
      rw [sub_nonneg, div_le_iff₀ hden_pos]; exact hk_le)]
    have hdiff_lt : r₀ - (k : ℝ) / ((2 : ℝ) ^ p - 1) < 1 / ((2 : ℝ) ^ p - 1) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hden_pos]; linarith
    exact hdiff_lt.trans hstep_lt
  · have hlp_even : Even (onesCount σ (l * p)) := by
      have hmul2 : l * p = 2 * (l * (2 * (m + 1))) := by dsimp only [p]; ring
      rw [hmul2, onesCount_two_mul_of_mem_cyl0110 hσ hpre]
      exact ⟨l * (m + 1), by ring⟩
    change ndsBlock negDoublingMaps σ (l * p) x = x
    rw [ndsBlock_negDoublingMaps]
    simp only [hlp_even, ↓reduceIte]
    have hdvd : (2 ^ p - 1) ∣ (2 ^ (l * p) - 1) := by
      have h1 := Nat.sub_one_dvd_pow_sub_one (2 ^ p) l
      rwa [← pow_mul, Nat.mul_comm] at h1
    obtain ⟨q, hq⟩ := hdvd
    have hq_real : ((2 : ℝ) ^ (l * p) - 1) = ((2 : ℝ) ^ p - 1) * (q : ℝ) := by
      have h1 : (2 ^ (l * p) - 1 : ℕ) = (2 ^ p - 1) * q := hq
      have hcast : ((2 ^ (l * p) - 1 : ℕ) : ℝ) = (((2 ^ p - 1) * q : ℕ) : ℝ) :=
        congrArg Nat.cast h1
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow] at hcast
      push_cast at hcast
      exact hcast
    change (2 ^ (l * p) : ℕ) • ((k : ℝ) / ((2 : ℝ) ^ p - 1) : AddCircle (1 : ℝ)) =
      ((k : ℝ) / ((2 : ℝ) ^ p - 1) : AddCircle (1 : ℝ))
    rw [coe_nsmul_mul', Nat.cast_pow, Nat.cast_ofNat]
    have hring : (2 : ℝ) ^ (l * p) * ((k : ℝ) / ((2 : ℝ) ^ p - 1)) =
        (k : ℝ) / ((2 : ℝ) ^ p - 1) + ((k * (q : ℤ) : ℤ) : ℝ) := by
      have h2 : (2 : ℝ) ^ (l * p) = 1 + ((2 : ℝ) ^ p - 1) * (q : ℝ) := by linarith
      rw [h2]
      push_cast
      field_simp [hden_pos.ne']
    rw [hring, coe_add_intCast']

private lemma prefixWord_thueMorseWord_four :
    prefixWord thueMorseWord 4 = [false, true, true, false] := by
  have h0 : thueMorseWord 0 = false := thueMorseWord_zero
  have h1 : thueMorseWord 1 = true := by
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorseWord_two_mul_add_one, h0]; rfl
  have h2 : thueMorseWord 2 = true := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, thueMorseWord_two_mul, h1]
  have h3 : thueMorseWord 3 = false := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, thueMorseWord_two_mul_add_one, h1]; rfl
  refine prefixWord_eq_iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
  have hi4 : i < 4 := by simpa using hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Strong specification holds along the transitive point `thueMorseWord`. -/
theorem hasStrongSpecificationAlong_negDoublingMaps_thueMorseWord :
    HasStrongSpecificationAlong negDoublingMaps thueMorseWord :=
  hasStrongSpecificationAlong_negDoublingMaps_of_mem_cyl0110
    isTransitivePt_thueMorseWord.1 prefixWord_thueMorseWord_four

private lemma onesCount_shift_one_thueMorseWord (n : ℕ) :
    onesCount (shift 1 thueMorseWord) n = onesCount thueMorseWord (n + 1) := by
  induction n with
  | zero => simp [onesCount, thueMorseWord_zero]
  | succ n ih =>
    rw [onesCount, onesCount, ih, shift_apply]
    congr 2; rw [Nat.add_comm 1 n]

private def bitWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitWeight ((n + 1) / 2) + (n + 1) % 2
termination_by n => n

private lemma bitWeight_two_mul (m : ℕ) : bitWeight (2 * m) = bitWeight m := by
  cases m with
  | zero => rfl
  | succ m =>
    have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hpos, bitWeight]
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    simp [hdiv, hmod]

private lemma bitWeight_two_mul_add_one (m : ℕ) : bitWeight (2 * m + 1) = bitWeight m + 1 := by
  rw [bitWeight]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

private lemma thueMorseWord_eq_bitWeight_mod_two (n : ℕ) :
    thueMorseWord n = (bitWeight n % 2 == 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [thueMorseWord_zero, bitWeight]
    | succ n =>
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_lt : m < n + 1 := by omega
        have h2m : n + 1 = 2 * m := by omega
        rw [h2m, thueMorseWord_two_mul, ih m hm_lt, bitWeight_two_mul]
      · have hm_lt : m < n + 1 := by omega
        rw [hm, thueMorseWord_two_mul_add_one, ih m hm_lt, bitWeight_two_mul_add_one]
        rcases Nat.mod_two_eq_zero_or_one (bitWeight m) with h0 | h1 <;> simp [*, Nat.add_mod]

private lemma onesCount_thueMorseWord_two_mul_add_one (m : ℕ) :
    onesCount thueMorseWord (2 * m + 1) = m + bitWeight m % 2 := by
  rw [onesCount, onesCount_thueMorseWord_two_mul, thueMorseWord_two_mul,
    thueMorseWord_eq_bitWeight_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (bitWeight m) with h0 | h1 <;> simp [*]

private lemma bitWeight_two_pow_sub_one (k : ℕ) : bitWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [bitWeight]
  | succ k ih =>
    have hsplit : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']; omega
    rw [hsplit, bitWeight_two_mul_add_one, ih]

private lemma bitWeight_two_pow_add {r x : ℕ} (hx : x < 2 ^ r) :
    bitWeight (2 ^ r + x) = bitWeight x + 1 := by
  induction r generalizing x with
  | zero =>
    have hx0 : x = 0 := by rw [pow_zero] at hx; omega
    subst hx0
    rw [pow_zero, add_zero]
    exact bitWeight_two_mul_add_one 0
  | succ r ih =>
    have hsplit : 2 ^ (r + 1) + x = 2 * (2 ^ r + x / 2) + x % 2 := by
      rw [pow_succ']; omega
    have hx_div : x / 2 < 2 ^ r := by rw [pow_succ'] at hx; omega
    rw [hsplit]
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · rw [h0, add_zero, bitWeight_two_mul, ih hx_div]
      have hx_eq : x = 2 * (x / 2) := by omega
      conv_rhs => rw [hx_eq, bitWeight_two_mul]
    · rw [h1, bitWeight_two_mul_add_one, ih hx_div]
      have hx_eq : x = 2 * (x / 2) + 1 := by omega
      conv_rhs => rw [hx_eq, bitWeight_two_mul_add_one]

private lemma exists_mul_odd_bitWeight {u : ℕ} (hu : Odd u) :
    ∃ l' : ℕ, 0 < l' ∧ Odd (bitWeight (l' * u)) := by
  have hu_pos : 0 < u := by obtain ⟨b, rfl⟩ := hu; omega
  have hne0 : NeZero u := ⟨hu_pos.ne'⟩
  obtain ⟨i, j, hij, hmod_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨2 ^ n % u, Nat.mod_lt _ hu_pos⟩ : Fin u))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hmod_eq.symm (by omega)
  let k := j - i
  have hk_pos : 0 < k := by omega
  have hmod_val : 2 ^ i % u = 2 ^ j % u := congrArg Fin.val hmod_eq
  have hdvd_diff : u ∣ 2 ^ j - 2 ^ i := by
    have hle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt.le
    obtain ⟨q₁, r₁, hr₁⟩ : ∃ q₁ r₁, 2 ^ i = u * q₁ + r₁ ∧ r₁ < u :=
      ⟨2 ^ i / u, 2 ^ i % u, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hu_pos⟩
    obtain ⟨q₂, r₂, hr₂⟩ : ∃ q₂ r₂, 2 ^ j = u * q₂ + r₂ ∧ r₂ < u :=
      ⟨2 ^ j / u, 2 ^ j % u, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hu_pos⟩
    have hr_eq : r₁ = r₂ := by
      have h1 : 2 ^ i % u = r₁ := by
        rw [hr₁.1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₁.2]
      have h2 : 2 ^ j % u = r₂ := by
        rw [hr₂.1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₂.2]
      omega
    refine ⟨q₂ - q₁, ?_⟩
    zify [hle, show q₁ ≤ q₂ by nlinarith]
    zify at hr₁ hr₂
    linarith
  have hdiff_eq : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ k - 1) := by
    have hj_eq : j = i + k := by omega
    rw [hj_eq, pow_add, Nat.mul_sub_one]
  rw [hdiff_eq] at hdvd_diff
  have hcop : Nat.Coprime u (2 ^ i) := (Nat.coprime_two_left.mpr hu).symm.pow_right i
  have hdvd : u ∣ 2 ^ k - 1 := hcop.dvd_of_dvd_mul_left hdvd_diff
  let q := (2 ^ k - 1) / u
  have hqu : q * u = 2 ^ k - 1 := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq, zero_mul] at hqu
    have h2k_gt : 1 < 2 ^ k := Nat.one_lt_two_pow hk_pos.ne'
    exact absurd hqu.symm (Nat.sub_ne_zero_of_lt h2k_gt)
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hk2 : 2 ≤ k := by
      dsimp only [k]
      obtain ⟨c, hc⟩ := hk_even
      change j - i = c + c at hc
      omega
    refine ⟨q * (2 ^ k + 3), by positivity, ?_⟩
    have hprod : q * (2 ^ k + 3) * u = 2 ^ (2 * k) + (2 ^ (k + 1) - 3) := by
      have hpow1 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      have hpow2 : 8 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
      calc
        q * (2 ^ k + 3) * u = (q * u) * (2 ^ k + 3) := by ring
        _ = (2 ^ k - 1) * (2 ^ k + 3) := by rw [hqu]
        _ = 2 ^ (2 * k) + (2 ^ (k + 1) - 3) := by
          zify [Nat.one_le_two_pow, show 3 ≤ 2 ^ (k + 1) by linarith]
          rw [show 2 * k = k + k by omega, pow_add, pow_succ']
          ring
    have hlt2 : 2 ^ (k + 1) - 3 < 2 ^ (2 * k) := by
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (2 * k) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [k] at hk2 ⊢; omega)
      have hpow_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      omega
    have hpop3 : bitWeight (2 ^ (k + 1) - 3) = k := by
      have hpow_ge : 2 ≤ 2 ^ (k - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [k] at hk2 ⊢; omega)
      have hsplit : 2 ^ (k + 1) - 3 = 2 * (2 * (2 ^ (k - 1) - 1)) + 1 := by
        have hpk : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
          rw [show k + 1 = (k - 1) + 2 by dsimp only [k] at hk2 ⊢; omega, pow_add]; ring
        rw [hpk]
        have h4m : 3 ≤ 4 * 2 ^ (k - 1) := by linarith
        have hm1 : 1 ≤ 2 ^ (k - 1) := by linarith
        zify [h4m, hm1]
        ring
      rw [hsplit, bitWeight_two_mul_add_one, bitWeight_two_mul, bitWeight_two_pow_sub_one]
      dsimp only [k] at hk2 ⊢; omega
    rw [hprod, bitWeight_two_pow_add hlt2, hpop3]
    obtain ⟨c, hc⟩ := hk_even
    exact ⟨c, by omega⟩
  · refine ⟨q, hq_pos, ?_⟩
    rw [hqu, bitWeight_two_pow_sub_one]
    exact hk_odd

private lemma exists_odd_onesCount_shift_one {p : ℕ} (hp : 0 < p) :
    ∃ l : ℕ, 0 < l ∧ ¬ Even (onesCount (shift 1 thueMorseWord) (l * p)) := by
  obtain ⟨a, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  cases a with
  | zero =>
    simp only [pow_zero, one_mul]
    obtain ⟨b, rfl⟩ := hu_odd
    rcases Nat.even_or_odd (b + 1) with hb_ev | hb_odd
    · refine ⟨3, by decide, ?_⟩
      rw [onesCount_shift_one_thueMorseWord, show 3 * (2 * b + 1) + 1 = 2 * (3 * b + 2) by omega,
        onesCount_thueMorseWord_two_mul]
      obtain ⟨c, hc⟩ := hb_ev
      intro ⟨d, hd⟩; omega
    · refine ⟨1, by decide, ?_⟩
      rw [onesCount_shift_one_thueMorseWord, show 1 * (2 * b + 1) + 1 = 2 * (b + 1) by omega,
        onesCount_thueMorseWord_two_mul]
      obtain ⟨c, hc⟩ := hb_odd
      intro ⟨d, hd⟩; omega
  | succ a =>
    obtain ⟨l', hl'_pos, hl'_odd⟩ := exists_mul_odd_bitWeight hu_odd
    refine ⟨2 * l', by omega, ?_⟩
    have hmul : 2 * l' * (2 ^ (a + 1) * u) = 2 * (2 * (2 ^ a * (l' * u))) := by
      rw [pow_succ']; ring
    rw [onesCount_shift_one_thueMorseWord, hmul, onesCount_thueMorseWord_two_mul_add_one,
      bitWeight_two_mul]
    clear hp hmul
    have hpop_pow : bitWeight (2 ^ a * (l' * u)) = bitWeight (l' * u) := by
      induction a with
      | zero => simp
      | succ a iha => rw [pow_succ', Nat.mul_assoc, bitWeight_two_mul, iha]
    rw [hpop_pow]
    obtain ⟨c, hc⟩ := hl'_odd
    have hmod : (2 * c + 1) % 2 = 1 := by omega
    rw [hc, hmod]
    intro ⟨d, hd⟩; omega

private lemma exists_even_mul_odd_onesCount_shift_one {p : ℕ} (hp : 0 < p) :
    ∃ m : ℕ, 0 < m ∧ ¬ Even (onesCount (shift 1 thueMorseWord) (4 * m * p)) := by
  obtain ⟨a, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  obtain ⟨l', hl'_pos, hl'_odd⟩ := exists_mul_odd_bitWeight hu_odd
  refine ⟨l', hl'_pos, ?_⟩
  have hmul : 4 * l' * (2 ^ a * u) = 2 * (2 * (2 ^ a * (l' * u))) := by ring
  rw [onesCount_shift_one_thueMorseWord, hmul, onesCount_thueMorseWord_two_mul_add_one,
    bitWeight_two_mul]
  clear hp hmul
  have hpop_pow : bitWeight (2 ^ a * (l' * u)) = bitWeight (l' * u) := by
    induction a with
    | zero => simp
    | succ a iha => rw [pow_succ', Nat.mul_assoc, bitWeight_two_mul, iha]
  rw [hpop_pow]
  obtain ⟨c, hc⟩ := hl'_odd
  have hmod : (2 * c + 1) % 2 = 1 := by omega
  rw [hc, hmod]
  intro ⟨d, hd⟩; omega

private lemma neg_eq_self_of_isPeriodicAlong_shift_one {p : ℕ} {x : AddCircle (1 : ℝ)}
    (hper : IsPeriodicAlong negDoublingMaps (shift 1 thueMorseWord) p x) : -x = x := by
  obtain ⟨hp, hper⟩ := hper
  have h1 := hper 1 (by decide)
  rw [one_mul, ndsBlock_negDoublingMaps] at h1
  split_ifs at h1 with hev
  · obtain ⟨l, hl, hodd⟩ := exists_odd_onesCount_shift_one hp
    have hpow : ∀ k : ℕ, (2 ^ (k * p) : ℕ) • x = x := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, pow_add, mul_nsmul', h1, ih]
    have hl_eq := hper l hl
    rw [ndsBlock_negDoublingMaps] at hl_eq
    simp only [hodd, ↓reduceIte, hpow l] at hl_eq
    exact hl_eq
  · obtain ⟨m, hm, hodd4⟩ := exists_even_mul_odd_onesCount_shift_one hp
    have h1' : (2 ^ p : ℕ) • x = -x := neg_eq_iff_eq_neg.mp h1
    have hpow2 : (2 ^ (2 * p) : ℕ) • x = x := by
      rw [two_mul, pow_add, mul_nsmul', h1', smul_neg, h1', neg_neg]
    have hpow4 : ∀ k : ℕ, (2 ^ (4 * k * p) : ℕ) • x = x := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : 4 * (k + 1) * p = (2 * p + 2 * p) + 4 * k * p := by ring
        rw [hsplit, pow_add, pow_add, mul_nsmul', mul_nsmul', ih, hpow2, hpow2]
    have h4m_eq := hper (4 * m) (by omega)
    rw [ndsBlock_negDoublingMaps] at h4m_eq
    simp only [hodd4, ↓reduceIte, hpow4 m] at h4m_eq
    exact h4m_eq

/-- Strong specification and Devaney chaos fail along `shift 1 thueMorseWord`. -/
theorem not_hasStrongSpecificationAlong_negDoublingMaps_shift_one :
    ¬ HasStrongSpecificationAlong negDoublingMaps (shift 1 thueMorseWord) := by
  intro hssp
  let y₀ : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  obtain ⟨N, hN⟩ := hssp (1 / 8) (by norm_num)
  obtain ⟨x, ⟨p, _, hper⟩, hx0, _⟩ := hN 2 (le_rfl) (fun _ ↦ y₀) ![0, N + 1] ![0, N + 1]
    rfl (fun m ↦ by fin_cases m <;> rfl) (fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0; exact ⟨by simp, by simp⟩)
  have hneg : -x = x := neg_eq_self_of_isPeriodicAlong_shift_one ⟨‹0 < p›, hper⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h2r_int : ∃ k : ℤ, (2 : ℝ) * r = (k : ℝ) := by
    have hzero : ((2 * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h2x : (2 : ℕ) • (r : AddCircle (1 : ℝ)) = 0 := by
        rw [two_nsmul]
        calc (r : AddCircle (1 : ℝ)) + (r : AddCircle (1 : ℝ))
            = (r : AddCircle (1 : ℝ)) + (-(r : AddCircle (1 : ℝ))) := by rw [hneg]
          _ = 0 := add_neg_cancel _
      rwa [coe_nsmul_mul', Nat.cast_ofNat] at h2x
    rw [QuotientAddGroup.eq_zero_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  obtain ⟨k, hk⟩ := h2r_int
  have hnorm : ‖((r - 1 / 4 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 4 := by
    let m : ℤ := ⌊r - 1 / 4 + 1 / 2⌋
    have hshift : ((r - 1 / 4 : ℝ) : AddCircle (1 : ℝ)) =
        ((r - 1 / 4 - (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 := coe_add_intCast' (r - 1 / 4 - (m : ℝ)) m
      rwa [sub_add_cancel] at h1
    have hbound : |r - 1 / 4 - (m : ℝ)| ≤ 1 / 2 := by
      have h1 : r - 1 / 4 + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (r - 1 / 4 + 1 / 2)
      have h2 : (m : ℝ) ≤ r - 1 / 4 + 1 / 2 := Int.floor_le (r - 1 / 4 + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    rw [hshift,
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hbound)]
    have h4 : 4 * (r - 1 / 4 - (m : ℝ)) = ((2 * k - 1 - 4 * m : ℤ) : ℝ) := by push_cast; linarith
    have h4abs : 4 * |r - 1 / 4 - (m : ℝ)| = |(2 * k - 1 - 4 * m : ℤ)| := by
      calc
        4 * |r - 1 / 4 - (m : ℝ)| = |4| * |r - 1 / 4 - (m : ℝ)| := by norm_num
        _ = |4 * (r - 1 / 4 - (m : ℝ))| := (abs_mul _ _).symm
        _ = |(2 * k - 1 - 4 * m : ℤ)| := by rw [h4, Int.cast_abs]
    have h4_le : |(2 * k - 1 - 4 * m : ℤ)| ≤ 2 := by
      have hreal : ((|(2 * k - 1 - 4 * m : ℤ)| : ℤ) : ℝ) ≤ 2 := by
        rw [← h4abs]; linarith
      exact_mod_cast hreal
    have habs_eq_one : |(2 * k - 1 - 4 * m : ℤ)| = 1 := by
      have h_le : -(2 : ℤ) ≤ 2 * k - 1 - 4 * m ∧ 2 * k - 1 - 4 * m ≤ 2 := abs_le.mp h4_le
      have h_cases : 2 * k - 1 - 4 * m = 1 ∨ 2 * k - 1 - 4 * m = -1 := by omega
      rcases h_cases with hpos | hneg1
      · rw [hpos]; rfl
      · rw [hneg1]; rfl
    rw [habs_eq_one, Int.cast_one] at h4abs
    linarith
  change dist (r : AddCircle (1 : ℝ)) ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) < 1 / 8 at hx0
  rw [dist_eq_norm, ← AddCircle.coe_sub, hnorm] at hx0
  norm_num at hx0

/-- **Counterexample to unconditional SSP shift-limit transfer (Proposition 3.6, Corollary 3.7,
Corollary 3.12)**: on the compact metric circle
`AddCircle (1 : ℝ)` with the two surjective maps `f₀(x) = 2x` and `f₁(x) = -2x` over the
minimal irreducible Thue–Morse subshift `thueMorseSubshift`, strong specification holds along
the transitive point `thueMorseWord`, yet both strong specification and Devaney chaos fail along
`shift 1 thueMorseWord ∈ thueMorseSubshift`. -/
theorem erratum_ssp_transfer_counterexample :
    ∃ (I : GeneralizedIFS (AddCircle (1 : ℝ)) Bool) (t σ : ℕ → Bool),
      I.IsSurjective ∧
      IsIrreducibleSubshift I.subshift ∧
      IsTransitivePt I.subshift t ∧
      σ ∈ I.subshift ∧
      HasStrongSpecificationAlong I.maps t ∧
      ¬ HasStrongSpecificationAlong I.maps σ ∧
      ¬ HasDevaneyChaosAlong I.maps σ :=
  ⟨thueMorseNegDoublingIFS, thueMorseWord, shift 1 thueMorseWord,
    surjective_negDoublingMaps, isIrreducibleSubshift_thueMorseSubshift,
    isTransitivePt_thueMorseWord, shift_thueMorseWord_mem 1,
    hasStrongSpecificationAlong_negDoublingMaps_thueMorseWord,
    not_hasStrongSpecificationAlong_negDoublingMaps_shift_one,
    fun hchaos ↦ not_hasStrongSpecificationAlong_negDoublingMaps_shift_one
      ((hasSpecificationAlong_negDoublingMaps (shift 1 thueMorseWord))
        |>.hasStrongSpecificationAlong_of_dense_periodicPts
          thueMorseNegDoublingIFS.continuous_maps hchaos.1)⟩

/-- The nonempty open cylinder `[0110] ∩ thueMorseSubshift` is contained in
`thueMorseNegDoublingIFS.propertyLocus .strongSpecification`. -/
theorem wordCylinder_0110_subset_propertyLocus_ssp :
    (Subtype.val ⁻¹' PiNat.wordCylinder [false, true, true, false] :
        Set thueMorseNegDoublingIFS.subshift) ⊆
      thueMorseNegDoublingIFS.propertyLocus .strongSpecification := by
  intro σ hσ
  rw [mem_preimage, mem_wordCylinder_iff_prefixWord] at hσ
  exact hasStrongSpecificationAlong_negDoublingMaps_of_mem_cyl0110 σ.2 hσ

/-- `thueMorseNegDoublingIFS.propertyLocus .strongSpecification` is a proper subset of
`thueMorseSubshift` because `shift 1 thueMorseWord` lies outside it. -/
theorem thueMorseNegDoublingIFS_propertyLocus_ssp_ne_univ :
    thueMorseNegDoublingIFS.propertyLocus .strongSpecification ≠ univ := by
  intro h
  have hmem : (⟨shift 1 thueMorseWord, shift_thueMorseWord_mem 1⟩ :
        thueMorseNegDoublingIFS.subshift) ∈
      thueMorseNegDoublingIFS.propertyLocus .strongSpecification := by
    rw [h]
    exact mem_univ _
  exact not_hasStrongSpecificationAlong_negDoublingMaps_shift_one hmem

/-- `thueMorseNegDoublingIFS.propertyLocus .strongSpecification` is not meagre in
`thueMorseSubshift` because it contains the nonempty open cylinder `[0110] ∩ thueMorseSubshift`. -/
theorem not_isMeagre_thueMorseNegDoublingIFS_propertyLocus_ssp :
    ¬ IsMeagre (thueMorseNegDoublingIFS.propertyLocus .strongSpecification) := by
  intro hm
  have _ : BaireSpace thueMorseNegDoublingIFS.subshift := by
    change BaireSpace thueMorseSubshift
    exact BaireSpace.of_t2Space_locallyCompactSpace
  let U : Set thueMorseNegDoublingIFS.subshift :=
    Subtype.val ⁻¹' PiNat.wordCylinder [false, true, true, false]
  have hU_open : IsOpen U :=
    (PiNat.isOpen_wordCylinder [false, true, true, false]).preimage continuous_subtype_val
  have hU_ne : U.Nonempty :=
    ⟨⟨thueMorseWord, isTransitivePt_thueMorseWord.1⟩, by
      rw [mem_preimage, mem_wordCylinder_iff_prefixWord]
      exact prefixWord_thueMorseWord_four⟩
  have hU_compl_res : Uᶜ ∈ residual thueMorseNegDoublingIFS.subshift :=
    Filter.mem_of_superset
      (show (thueMorseNegDoublingIFS.propertyLocus .strongSpecification)ᶜ ∈
          residual thueMorseNegDoublingIFS.subshift from hm)
      fun σ hσ hσU ↦ hσ (wordCylinder_0110_subset_propertyLocus_ssp hσU)
  obtain ⟨σ, hσU, hσUc⟩ :=
    (dense_iff_inter_open.mp (dense_of_mem_residual hU_compl_res)) U hU_open hU_ne
  exact hσUc hσU

/-- **Counterexample to the SSP Baire dichotomy (Proposition 3.13)**: on `AddCircle (1 : ℝ)` with
`negDoublingMaps` over the irreducible Thue–Morse subshift `thueMorseSubshift`, the strong
specification locus `thueMorseNegDoublingIFS.propertyLocus .strongSpecification` contains the
nonempty open cylinder `[0110] ∩ thueMorseSubshift` (so it is not meagre) while missing
`shift 1 thueMorseWord` (so it is not `univ`), refuting Proposition 3.13 (`\label{prop all3}`)
for `γ = .strongSpecification`. -/
theorem erratum_ssp_baire_dichotomy_counterexample :
    ∃ (I : GeneralizedIFS (AddCircle (1 : ℝ)) Bool),
      I.IsSurjective ∧
      IsIrreducibleSubshift I.subshift ∧
      I.propertyLocus .strongSpecification ≠ univ ∧
      ¬ IsMeagre (I.propertyLocus .strongSpecification) :=
  ⟨thueMorseNegDoublingIFS, surjective_negDoublingMaps, isIrreducibleSubshift_thueMorseSubshift,
    thueMorseNegDoublingIFS_propertyLocus_ssp_ne_univ,
    not_isMeagre_thueMorseNegDoublingIFS_propertyLocus_ssp⟩

end SSPTransferCounterexample

end Papers.arxiv_2206_10511
