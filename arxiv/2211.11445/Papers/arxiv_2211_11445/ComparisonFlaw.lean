module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Kumar Upadhyaya, Srinivas Vivek,
   "Revisiting a Privacy-Preserving Location-based Service Protocol using Edge Computing",
   arXiv:2211.11445, https://arxiv.org/abs/2211.11445, DOI:
   https://doi.org/10.1145/3538969.3544432. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2211_11445.Protocol

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Correctness Flaw in Ma et al.'s Comparison Protocol (`arXiv:2211.11445` §3)

Formalizes Section 3 of Upadhyaya and Vivek (`arXiv:2211.11445`):

* **Fact 1** (`main.tex:312-314`): `z_l` is independent of `w̄` and `ρ̄`, proved both
  deterministically (`wBar_eq_mod_add`, `wBar_add_two_pow`, `wBar_xor_two_pow_and_testBit`) and
  probabilistically (`obsChannel_eq_of_mod_eq`, `posterior_msb_eq_prior`,
  `uniform_msb_joint_eq_prod`).
* **Corollary 1** (`main.tex:316-318`): Ma et al.'s comparison protocol fails to distinguish
  `dₐ < d_b` from `d_b ≤ dₐ` (proved for arbitrary deterministic and randomized decoders,
  for concrete integer planar POI coordinates, and for `maComparisonOutput`).
* **Examples 1 & 2** (`main.tex:323-356`): Concrete numerical witnesses `z = 3` and `z = 7`
  with `l = 2, ρ = 31` producing identical `(w̄, ρ̄) = (2, 3)` and opposite `z_2`.
-/

public section

namespace Papers.arxiv_2211_11445

open Cslib.Probability.PMF

section Fact1Deterministic

/-- Reduction identity (`main.tex:315`): `w̄ = (z + ρ) mod 2^l` is determined solely by `z mod 2^l`
and `ρ̄ = ρ mod 2^l`. -/
theorem wBar_eq_mod_add (l z ρ : ℕ) :
    wBar l z ρ = (z % 2 ^ l + rhoBar l ρ) % 2 ^ l :=
  Nat.add_mod z ρ (2 ^ l)

/-- Congruence invariance of `w̄`: any two values `z, z'` with `z ≡ z' [MOD 2^l]` produce the
identical reduced masked value `w̄`. -/
theorem wBar_eq_of_mod_eq {l z z' : ℕ} (hmod : z % 2 ^ l = z' % 2 ^ l) (ρ : ℕ) :
    wBar l z ρ = wBar l z' ρ := by
  rw [wBar_eq_mod_add, hmod, ← wBar_eq_mod_add]

/-- Adding `2 ^ l` preserves `w̄` identically for every mask `ρ`. -/
theorem wBar_add_two_pow (l z ρ : ℕ) :
    wBar l (z + 2 ^ l) ρ = wBar l z ρ :=
  wBar_eq_of_mod_eq (by simp) ρ

/-- Flipping bit `l` via XOR preserves `z mod 2 ^ l`, and hence preserves `w̄` identically for
every mask `ρ`. -/
theorem mod_two_pow_xor_two_pow (l z : ℕ) :
    (z ^^^ 2 ^ l) % 2 ^ l = z % 2 ^ l := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < l
  · have hne : l ≠ i := Nat.ne_of_gt hi
    simp [hi, Nat.testBit_xor, hne]
  · simp [hi]

/-- Flipping the MSB `z_l` of `z` changes `z.testBit l` while leaving both `w̄` and `ρ̄`
completely unchanged (`main.tex:312-315`, Fact 1). -/
theorem wBar_xor_two_pow_and_testBit (l z ρ : ℕ) :
    wBar l (z ^^^ 2 ^ l) ρ = wBar l z ρ ∧
      (z ^^^ 2 ^ l).testBit l = !z.testBit l := by
  refine ⟨wBar_eq_of_mod_eq (mod_two_pow_xor_two_pow l z) ρ, ?_⟩
  simp [Nat.testBit_xor]

/-- Explicit decomposition `z = (z.testBit l).toNat * 2 ^ l + z % 2 ^ l` for `z < 2 ^ (l + 1)`. -/
theorem eq_msb_mul_two_pow_add_mod {l z : ℕ} (hz : z < 2 ^ (l + 1)) :
    z = (z.testBit l).toNat * 2 ^ l + z % 2 ^ l := by
  have hlt2 : z / 2 ^ l < 2 := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) l)]
    simpa [pow_succ, mul_comm] using hz
  set q := z / 2 ^ l
  have hdiv_cases : q = 0 ∨ q = 1 := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hlt2) hpos)
  have hdiv : q = (z.testBit l).toNat := by
    rcases hdiv_cases with h0 | h1
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, q, h0]
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, q, h1]
  calc z = 2 ^ l * q + z % 2 ^ l := (Nat.div_add_mod z (2 ^ l)).symm
    _ = (z.testBit l).toNat * 2 ^ l + z % 2 ^ l := by rw [hdiv, mul_comm]

end Fact1Deterministic

section Fact1Probabilistic

/-- Joint `PMF` of the observable pair `(w̄, ρ̄)` produced by a mask distribution `D : PMF ℕ`
on input `z`. -/
noncomputable def obsChannel (l : ℕ) (D : PMF ℕ) (z : ℕ) : PMF (ℕ × ℕ) :=
  D.map fun ρ ↦ (wBar l z ρ, rhoBar l ρ)

/-- The canonical uniform `(k + l + 1)`-bit mask distribution (`main.tex:257`). -/
noncomputable def uniformMask (k l : ℕ) : PMF ℕ :=
  (uniformOfFintype (Fin (2 ^ (k + l + 1)))).map Fin.val

/-- If `z ≡ z' [MOD 2^l]`, then `obsChannel l D z = obsChannel l D z'` for every mask
distribution `D`. -/
theorem obsChannel_eq_of_mod_eq (l : ℕ) (D : PMF ℕ) {z z' : ℕ}
    (hmod : z % 2 ^ l = z' % 2 ^ l) :
    obsChannel l D z = obsChannel l D z' := by
  unfold obsChannel
  congr 1
  funext ρ
  simp [wBar_eq_of_mod_eq hmod ρ]

/-- Flipping bit `l` leaves the entire distribution of `(w̄, ρ̄)` invariant. -/
theorem obsChannel_xor_two_pow (l : ℕ) (D : PMF ℕ) (z : ℕ) :
    obsChannel l D (z ^^^ 2 ^ l) = obsChannel l D z :=
  obsChannel_eq_of_mod_eq l D (mod_two_pow_xor_two_pow l z)

/-- Observable channel from the MSB `b : Bool` alone, marginalizing a uniformly random low-order
`l`-bit part `r : Fin (2 ^ l)` and an independent mask `ρ ← D`. -/
noncomputable def msbObsChannel (l : ℕ) (D : PMF ℕ) (b : Bool) : PMF (ℕ × ℕ) :=
  (uniformOfFintype (Fin (2 ^ l))).bind fun r ↦ obsChannel l D (b.toNat * 2 ^ l + r.val)

/-- `msbObsChannel` is completely constant in the MSB `b : Bool`. -/
theorem msbObsChannel_eq (l : ℕ) (D : PMF ℕ) (b₀ b₁ : Bool) :
    msbObsChannel l D b₀ = msbObsChannel l D b₁ := by
  unfold msbObsChannel
  congr 1
  funext r
  apply obsChannel_eq_of_mod_eq
  simp [Nat.add_mod]

/-- **Fact 1 (Posterior form, `main.tex:312-314`)**: for any prior `p : PMF Bool` on `z_l`,
uniform independent lower bits `z mod 2^l`, and any independent mask distribution `D` (including
`uniformMask k l`), conditioning on any observed `(w̄, ρ̄)` leaves the distribution of `z_l`
equal to its prior `p`. -/
theorem posterior_msb_eq_prior (l : ℕ) (p : PMF Bool) (D : PMF ℕ) (obs : ℕ × ℕ)
    (hobs : obs ∈ (p.bind (msbObsChannel l D)).support) :
    posteriorDist p (msbObsChannel l D) obs hobs = p :=
  posteriorDist_eq_prior_of_outputIndist p (msbObsChannel l D) (msbObsChannel_eq l D) obs hobs

/-- Non-vacuity witness for `posterior_msb_eq_prior`: with `l = 2`, uniform prior on `z_2`, and
`uniformMask 2 2` (5-bit mask containing `ρ = 31`), `(2, 3)` lies in the observation support, so
the posterior equals the uniform prior on `Bool`. -/
theorem posterior_msb_eq_prior_nonvacuity :
    ∃ hobs : (2, 3) ∈ ((uniformOfFintype Bool).bind (msbObsChannel 2 (uniformMask 2 2))).support,
      posteriorDist (uniformOfFintype Bool) (msbObsChannel 2 (uniformMask 2 2)) (2, 3) hobs =
        uniformOfFintype Bool := by
  have hobs : (2, 3) ∈
      ((uniformOfFintype Bool).bind (msbObsChannel 2 (uniformMask 2 2))).support := by
    rw [PMF.mem_support_bind_iff]
    refine ⟨false, by simp, ?_⟩
    rw [msbObsChannel, PMF.mem_support_bind_iff]
    refine ⟨⟨3, by decide⟩, by simp, ?_⟩
    rw [obsChannel, PMF.mem_support_map_iff]
    refine ⟨31, ?_, by decide⟩
    rw [uniformMask, PMF.mem_support_map_iff]
    exact ⟨⟨31, by decide⟩, by simp, rfl⟩
  exact ⟨hobs, posterior_msb_eq_prior 2 (uniformOfFintype Bool) (uniformMask 2 2) (2, 3) hobs⟩

/-- Equivalence decomposing `Bool × Fin (2 ^ l)` into `(l + 1)`-bit integers `Fin (2 ^ (l + 1))`. -/
def bitSplitEquiv (l : ℕ) : Bool × Fin (2 ^ l) ≃ Fin (2 ^ (l + 1)) where
  toFun br := ⟨br.1.toNat * 2 ^ l + br.2.val, by
    rcases br with ⟨b, r⟩
    cases b <;> simp [pow_succ, mul_comm] <;> omega⟩
  invFun z := (z.val.testBit l, ⟨z.val % 2 ^ l, Nat.mod_lt _ (pow_pos (by decide) l)⟩)
  left_inv br := by
    rcases br with ⟨b, r⟩
    have hmod : (b.toNat * 2 ^ l + r.val) % 2 ^ l = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (b.toNat * 2 ^ l + r.val) / 2 ^ l = b.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide) l),
        Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hbit : (b.toNat * 2 ^ l + r.val).testBit l = b := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      cases b <;> simp
    ext
    · simp [hbit]
    · simp [hmod]
  right_inv z := by
    ext
    exact (eq_msb_mul_two_pow_add_mod z.isLt).symm

/-- **Fact 1 (Exact statistical independence for uniform `(l + 1)`-bit `z`, `main.tex:312-314`)**:
when `z` is uniformly distributed on `Fin (2 ^ (l + 1))` and `ρ ← D` is independent (e.g.
`D = uniformMask k l`), the joint law of `(z_l, (w̄, ρ̄))` equals the product of the uniform
distribution on `z_l` and the marginal distribution of `(w̄, ρ̄)`. -/
theorem uniform_msb_joint_eq_prod (l : ℕ) (D : PMF ℕ) :
    let distZ := uniformOfFintype (Fin (2 ^ (l + 1)))
    let joint := distZ.bind fun z ↦
      (obsChannel l D z.val).map fun obs ↦ (z.val.testBit l, obs)
    joint = (uniformOfFintype Bool).bind fun b ↦
      (msbObsChannel l D false).map fun obs ↦ (b, obs) := by
  intro distZ joint
  have hsplit : distZ = (uniformOfFintype (Bool × Fin (2 ^ l))).map (bitSplitEquiv l) :=
    (uniformOfFintype_map_equiv (bitSplitEquiv l)).symm
  have hprod : uniformOfFintype (Bool × Fin (2 ^ l)) =
      (uniformOfFintype Bool).bind fun b ↦
        (uniformOfFintype (Fin (2 ^ l))).map fun r ↦ (b, r) :=
    (uniformOfFintype_prod Bool (Fin (2 ^ l))).symm
  dsimp only [joint]
  rw [hsplit, hprod, PMF.bind_map, PMF.bind_bind]
  congr 1
  funext b
  rw [PMF.bind_map]
  change ((uniformOfFintype (Fin (2 ^ l))).bind fun r ↦
      (obsChannel l D (bitSplitEquiv l (b, r)).val).map
        fun obs ↦ ((bitSplitEquiv l (b, r)).val.testBit l, obs)) =
    (msbObsChannel l D false).map fun obs ↦ (b, obs)
  rw [msbObsChannel, PMF.map_bind]
  congr 1
  funext r
  have hbit : (bitSplitEquiv l (b, r)).val.testBit l = b := by
    have h := congrArg Prod.fst ((bitSplitEquiv l).left_inv (b, r))
    simpa [bitSplitEquiv] using h
  have hval : (bitSplitEquiv l (b, r)).val = b.toNat * 2 ^ l + r.val := rfl
  rw [hbit, hval]
  have hobs : obsChannel l D (b.toNat * 2 ^ l + r.val) =
      obsChannel l D (false.toNat * 2 ^ l + r.val) := by
    apply obsChannel_eq_of_mod_eq
    simp [Nat.add_mod]
  rw [hobs]

end Fact1Probabilistic

section Corollary1

/-- Any randomized comparison procedure `dec : ℕ → ℕ → PMF Bool` taking only `(w̄, ρ̄)` produces
the exact same output distribution on any `z, z'` with `z ≡ z' [MOD 2^l]`. -/
theorem randomized_decoder_eq_of_mod_eq (l : ℕ) (D : PMF ℕ) (dec : ℕ → ℕ → PMF Bool)
    {z z' : ℕ} (hmod : z % 2 ^ l = z' % 2 ^ l) :
    (obsChannel l D z).bind (fun p ↦ dec p.1 p.2) =
      (obsChannel l D z').bind (fun p ↦ dec p.1 p.2) := by
  rw [obsChannel_eq_of_mod_eq l D hmod]

/-- Existence of distance pairs `(dₐ < d_b)` and `(d'ₐ ≥ d'_b)` with `dₐ, d_b, d'ₐ, d'_b < 2^l`
whose shifted differences `z` and `z'` have opposite `l`-th bits yet agree modulo `2 ^ l`. -/
theorem exists_distance_pairs_mod_eq {l : ℕ} (hl : 1 ≤ l) :
    ∃ dₐ d_b d'ₐ d'_b : ℕ,
      dₐ < 2 ^ l ∧ d_b < 2 ^ l ∧ d'ₐ < 2 ^ l ∧ d'_b < 2 ^ l ∧
      dₐ < d_b ∧ d'_b ≤ d'ₐ ∧
      (shiftedDiff l dₐ d_b).testBit l = false ∧
      (shiftedDiff l d'ₐ d'_b).testBit l = true ∧
      shiftedDiff l dₐ d_b % 2 ^ l = shiftedDiff l d'ₐ d'_b % 2 ^ l := by
  have hpow : 2 ≤ 2 ^ l := Nat.one_lt_two_pow (by omega)
  refine ⟨0, 1, 2 ^ l - 1, 0, by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_⟩
  · rw [testBit_shiftedDiff_eq (by omega) (by omega)]
    decide
  · rw [testBit_shiftedDiff_eq (by omega) (by omega)]
    simp
  · exact shiftedDiff_zero_one_mod_eq hl

/-- **Corollary 1 (Deterministic impossibility, `main.tex:316-318`)**: for every `l ≥ 1` and
every deterministic decision rule `dec : ℕ → ℕ → Bool` on `(w̄, ρ̄)`, there exist valid distances
`dₐ, d_b < 2^l` (and any mask `ρ`) on which `dec` returns the wrong comparison
`decide (d_b ≤ dₐ)`. -/
theorem deterministic_comparison_fails {l : ℕ} (hl : 1 ≤ l) (dec : ℕ → ℕ → Bool) (ρ : ℕ) :
    ∃ dₐ d_b : ℕ, dₐ < 2 ^ l ∧ d_b < 2 ^ l ∧
      dec (wBar l (shiftedDiff l dₐ d_b) ρ) (rhoBar l ρ) ≠ decide (d_b ≤ dₐ) := by
  obtain ⟨dₐ, d_b, d'ₐ, d'_b, ha, hb, ha', hb', hlt, hge, _, _, hmod⟩ :=
    exists_distance_pairs_mod_eq hl
  have hw : wBar l (shiftedDiff l dₐ d_b) ρ = wBar l (shiftedDiff l d'ₐ d'_b) ρ :=
    wBar_eq_of_mod_eq hmod ρ
  by_cases hc : dec (wBar l (shiftedDiff l dₐ d_b) ρ) (rhoBar l ρ) = true
  · refine ⟨dₐ, d_b, ha, hb, ?_⟩
    rw [hc]
    simp [hlt]
  · refine ⟨d'ₐ, d'_b, ha', hb', ?_⟩
    rw [← hw]
    simp at hc
    simp [hc, hge]

/-- **Corollary 1 (Randomized impossibility, `main.tex:316-318`)**: for every `l ≥ 1`, every
mask distribution `D : PMF ℕ`, and every randomized protocol `dec : ℕ → ℕ → PMF Bool` seeing only
`(w̄, ρ̄)`, there exist valid distance pairs `(dₐ < d_b)` and `(d'ₐ ≥ d'_b)` whose success
probabilities sum to `1` (hence at least one is at most `1 / 2`). -/
theorem randomized_comparison_fails_half {l : ℕ} (hl : 1 ≤ l) (D : PMF ℕ)
    (dec : ℕ → ℕ → PMF Bool) :
    ∃ dₐ d_b d'ₐ d'_b : ℕ,
      dₐ < 2 ^ l ∧ d_b < 2 ^ l ∧ d'ₐ < 2 ^ l ∧ d'_b < 2 ^ l ∧
      dₐ < d_b ∧ d'_b ≤ d'ₐ ∧
      ((obsChannel l D (shiftedDiff l dₐ d_b)).bind (fun p ↦ dec p.1 p.2) false +
       (obsChannel l D (shiftedDiff l d'ₐ d'_b)).bind (fun p ↦ dec p.1 p.2) true = 1) := by
  obtain ⟨dₐ, d_b, d'ₐ, d'_b, ha, hb, ha', hb', hlt, hge, _, _, hmod⟩ :=
    exists_distance_pairs_mod_eq hl
  refine ⟨dₐ, d_b, d'ₐ, d'_b, ha, hb, ha', hb', hlt, hge, ?_⟩
  let q := (obsChannel l D (shiftedDiff l dₐ d_b)).bind (fun p ↦ dec p.1 p.2)
  rw [← randomized_decoder_eq_of_mod_eq l D dec hmod]
  change q false + q true = 1
  have ht := q.tsum_coe
  rw [tsum_bool] at ht
  exact ht

/-- **Corollary 1 (Planar Euclidean realization & Ma et al.'s DGK failure, `main.tex:316-318`)**:
for every `l ≥ 1`, there exist concrete points of interest in `EuclideanSpace ℝ (Fin 2)` whose
squared Euclidean distances `d₁ = 0 < d₂ = 1` and `d'₁ = 2^l - 1 ≥ d'₂ = 0` (`< 2 ^ l`) satisfy
that Ma et al.'s protocol `maComparisonOutput` produces the exact same output on both instances
for every `ρ`, `ε`, and `ξ`, and thus fails on at least one of them. -/
theorem exists_euclidean_poi_comparison_failure {l : ℕ} (hl : 1 ≤ l)
    (ρ : ℕ) (ε : ℤ) (ξ : Fin l → ℤ) :
    ∃ (va p₁ p₂ p'₁ p'₂ : EuclideanSpace ℝ (Fin 2)),
      let d₁ : ℕ := 0
      let d₂ : ℕ := 1
      let d'₁ : ℕ := 2 ^ l - 1
      let d'₂ : ℕ := 0
      sqDist va p₁ = d₁ ∧ sqDist va p₂ = d₂ ∧
      sqDist va p'₁ = d'₁ ∧ sqDist va p'₂ = d'₂ ∧
      d₁ < 2 ^ l ∧ d₂ < 2 ^ l ∧ d'₁ < 2 ^ l ∧ d'₂ < 2 ^ l ∧
      d₁ < d₂ ∧ d'₂ ≤ d'₁ ∧
      maComparisonOutput l d₁ d₂ ρ ε ξ = maComparisonOutput l d'₁ d'₂ ρ ε ξ ∧
      (maComparisonOutput l d₁ d₂ ρ ε ξ ≠ decide (d₂ ≤ d₁) ∨
       maComparisonOutput l d'₁ d'₂ ρ ε ξ ≠ decide (d'₂ ≤ d'₁)) := by
  have hpow : 2 ≤ 2 ^ l := Nat.one_lt_two_pow (by omega)
  let va : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p'₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt ((2 ^ l - 1 : ℕ) : ℝ), 0]
  let p'₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  refine ⟨va, p₁, p₂, p'₁, p'₂, ?_⟩
  have hsq1 : sqDist va p₁ = (0 : ℕ) := by
    rw [sqDist_eq_coords]
    norm_num [va, p₁]
  have hsq2 : sqDist va p₂ = (1 : ℕ) := by
    rw [sqDist_eq_coords]
    norm_num [va, p₂]
  have hsq1' : sqDist va p'₁ = ((2 ^ l - 1 : ℕ) : ℝ) := by
    rw [sqDist_eq_coords]
    have hnonneg : (0 : ℝ) ≤ ((2 ^ l - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [va, p'₁, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sq_sqrt hnonneg
  have hsq2' : sqDist va p'₂ = (0 : ℕ) := by
    rw [sqDist_eq_coords]
    norm_num [va, p'₂]
  have hmod : shiftedDiff l 0 1 % 2 ^ l = shiftedDiff l (2 ^ l - 1) 0 % 2 ^ l :=
    shiftedDiff_zero_one_mod_eq hl
  have hw : wBar l (shiftedDiff l 0 1) ρ = wBar l (shiftedDiff l (2 ^ l - 1) 0) ρ :=
    wBar_eq_of_mod_eq hmod ρ
  have heq : maComparisonOutput l 0 1 ρ ε ξ = maComparisonOutput l (2 ^ l - 1) 0 ρ ε ξ :=
    maComparisonOutput_congr_wBar ε ξ hw
  refine ⟨hsq1, hsq2, hsq1', hsq2', by omega, by omega, by omega, by omega,
    by decide, Nat.zero_le _, heq, ?_⟩
  rw [← heq]
  cases maComparisonOutput l 0 1 ρ ε ξ
  · right; simp
  · left; decide

/-- Integer-coordinate planar witness (`l = 3`): points `va = (0,0), p₁ = (0,0), p₂ = (2,0)`
produce squared distances `0 < 4 < 2^3` and reversed pair `4 ≥ 0` on which `maComparisonOutput`
gives identical outputs for all `ρ, ε, ξ` and therefore fails on one pair. -/
theorem exists_integer_poi_comparison_failure_three (ρ : ℕ) (ε : ℤ) (ξ : Fin 3 → ℤ) :
    ∃ (va p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      sqDist va p₁ = (0 : ℕ) ∧ sqDist va p₂ = (4 : ℕ) ∧
      maComparisonOutput 3 0 4 ρ ε ξ = maComparisonOutput 3 4 0 ρ ε ξ ∧
      (maComparisonOutput 3 0 4 ρ ε ξ ≠ decide ((4 : ℕ) ≤ 0) ∨
       maComparisonOutput 3 4 0 ρ ε ξ ≠ decide ((0 : ℕ) ≤ 4)) := by
  let va : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have heq : maComparisonOutput 3 0 4 ρ ε ξ = maComparisonOutput 3 4 0 ρ ε ξ := by
    apply maComparisonOutput_congr_wBar
    apply wBar_eq_of_mod_eq
    decide
  refine ⟨va, p₁, p₂, ?_, ?_, heq, ?_⟩
  · rw [sqDist_eq_coords]; norm_num [va, p₁]
  · rw [sqDist_eq_coords]; norm_num [va, p₂]
  · rw [← heq]
    cases maComparisonOutput 3 0 4 ρ ε ξ
    · right; decide
    · left; decide

end Corollary1

section Examples

/-- **Example 1 (`main.tex:323-337`)**: `z = 3, l = 2, ρ = 31` gives `w = 34`, `ρ̄ = 3`, `w̄ = 2`,
and MSB `z_2 = false` (`0`). -/
theorem example1_eval :
    let l := 2
    let z := 3
    let ρ := 31
    wValue z ρ = 34 ∧ rhoBar l ρ = 3 ∧ wBar l z ρ = 2 ∧ z.testBit l = false := by
  decide

/-- **Example 2 (`main.tex:339-355`)**: `z = 7, l = 2, ρ = 31` gives `w = 38`, `ρ̄ = 3`, `w̄ = 2`,
and MSB `z_2 = true` (`1`). -/
theorem example2_eval :
    let l := 2
    let z := 7
    let ρ := 31
    wValue z ρ = 38 ∧ rhoBar l ρ = 3 ∧ wBar l z ρ = 2 ∧ z.testBit l = true := by
  decide

/-- Joint statement of Examples 1 and 2 (`main.tex:356`): both `z = 3` and `z = 7` yield identical
`w̄ = 2` and `ρ̄ = 3`, while `z_2` takes both `0` and `1`. -/
theorem examples_same_wBar_rhoBar_diff_msb :
    wBar 2 3 31 = wBar 2 7 31 ∧ rhoBar 2 31 = 3 ∧
      Nat.testBit 3 2 = false ∧ Nat.testBit 7 2 = true := by
  decide

/-- Realizing Example 2 with distances `dₐ = 3, d_b = 0` (`l = 2, ρ = 31`): `shiftedDiff 2 3 0 = 7`
with `d_b ≤ dₐ` (`z_2 = true`), yet Ma et al.'s protocol (`ε = -1`, nonzero `ξ`) outputs `false`
since `w̄ = 2 ≤ 3 = ρ̄`. -/
theorem example2_maComparisonOutput_false {ξ : Fin 2 → ℤ} (hξ : ∀ j, ξ j ≠ 0) :
    shiftedDiff 2 3 0 = 7 ∧ (0 : ℕ) ≤ 3 ∧
      maComparisonOutput 2 3 0 31 (-1) ξ = false := by
  refine ⟨by decide, by decide, ?_⟩
  rw [maComparisonOutput_neg_one_eq hξ]
  decide

end Examples

end Papers.arxiv_2211_11445
