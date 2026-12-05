module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Hiroki Takahasi, "Hausdorff
   dimension of sets with restricted, slowly growing partial quotients in semi-regular continued
   fractions", arXiv:2209.08318, https://arxiv.org/abs/2209.08318. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_08318.LowerBound
public import Papers.arxiv_2209_08318.UpperBound

/-!
# Main Theorems: Hausdorff Dimension of Restricted Slowly Growing SRCF Sets

Formalizes Section 1 (`Statements of the results`, Main Theorem `renbun`, and Good's theorem
corollary) and Section 3.3 (`Proof of the Main Theorem`, `pfthms`) of Nakajima and Takahasi
(`arXiv:2209.08318`), combining `UpperBound` and `LowerBound`:

- `dimH_srcfRestrictedSet_eq`: unconditional equality `dimH E_σ(B) = τ(B) / 2` for all
  `σ ∈ {-1, 1}^ℕ` and infinite `B ⊆ ℕ`.
- `mainTheorem_srcf_repaired`: repaired Main Theorem under pointwise admissible growth bounds
  `∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n`.
- `mainTheorem_srcf_of_two_le`, `mainTheorem_rcf`: valid un-repaired regimes (either `B ⊆ [2, ∞)`
  or regular continued fractions `σ ≡ 1`).
- `dimH_srcfDivergent_eq_half`: SRCF analogue of Good's theorem (`B = [1, ∞)`).
- `counterexample_mainTheorem`: compiling counterexample when `1 ∈ B`, `σ 0 = -1`, and `f 0 = 1`.
- `nonvacuity_alternating_srcf`: joint satisfiability witness with non-eventually-constant signs.

All declarations live in `namespace Papers.arxiv_2209_08318` under the standard Lean axioms.
-/

namespace Papers.arxiv_2209_08318
open Filter Topology
public section

/-! ### Unconditional Dimension Formula for `E_σ(B)` -/

/-- Exact Hausdorff dimension of `E_σ(B)` for any sign sequence `σ` and any infinite `B ⊆ ℕ`:
`dimH E_σ(B) = τ(B) / 2` (unconditional part of Main Theorem `\ref{renbun}`). -/
theorem dimH_srcfRestrictedSet_eq {σ : ℕ → ℤ} (hσ : IsSignSeq σ)
    {B : Set ℕ} (hB : B.Infinite) :
    dimH (srcfRestrictedSet σ B) = ENNReal.ofReal (exponentOfConvergence B / 2) := by
  refine le_antisymm (dimH_srcfRestrictedSet_le hσ B) ?_
  obtain ⟨k₃, hk₃B, hk₃_gt⟩ := hB.exists_gt 2
  have hk₃_adm : ∀ n : ℕ, IsAdmissibleStep (σ n) k₃ := fun n ↦ by
    rcases (isSignSeq_iff σ).1 hσ n with hs | hs
    · rw [hs]; exact (isAdmissibleStep_one_iff k₃).2 (by omega)
    · rw [hs]; exact (isAdmissibleStep_neg_one_iff k₃).2 (by omega)
  let f₀ : ℕ → ℝ := fun n ↦ (n : ℝ) + k₃
  have hf₀_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f₀ n := fun n ↦
    ⟨k₃, hk₃B, hk₃_adm n, by dsimp only [f₀]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hf₀_tend : Tendsto f₀ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (dimH_srcfSlowGrowthSet_ge hσ hB hf₀_adm hf₀_tend).trans
    (dimH_mono (srcfSlowGrowthSet_subset_srcfRestrictedSet σ B f₀))

/-! ### Repaired Main Theorem `\ref{renbun}` and Specializations -/

/-- Exact Hausdorff dimension of `G_σ(B, f)` under pointwise admissible growth bounds. -/
theorem dimH_srcfSlowGrowthSet_eq {σ : ℕ → ℤ} (hσ : IsSignSeq σ) {B : Set ℕ} (hB : B.Infinite)
    {f : ℕ → ℝ} (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) :
    dimH (srcfSlowGrowthSet σ B f) = ENNReal.ofReal (exponentOfConvergence B / 2) :=
  le_antisymm
    ((dimH_mono (srcfSlowGrowthSet_subset_srcfRestrictedSet σ B f)).trans
      (dimH_srcfRestrictedSet_le hσ B))
    (dimH_srcfSlowGrowthSet_ge hσ hB hf_adm hf_tend)

/-- Repaired Main Theorem `\ref{renbun}` of Nakajima–Takahasi: for any `σ ∈ {-1, 1}^ℕ`, any
infinite `B ⊆ ℕ`, and any `f : ℕ → ℝ` with `f n → ∞` such that every coordinate admits a
`σ`-admissible digit in `B` at most `f n`, `dimH E_σ(B) = dimH G_σ(B, f) = τ(B) / 2`. -/
theorem mainTheorem_srcf_repaired {σ : ℕ → ℤ} (hσ : IsSignSeq σ) {B : Set ℕ} (hB : B.Infinite)
    {f : ℕ → ℝ} (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) :
    dimH (srcfRestrictedSet σ B) = dimH (srcfSlowGrowthSet σ B f) ∧
      dimH (srcfSlowGrowthSet σ B f) = ENNReal.ofReal (exponentOfConvergence B / 2) := by
  have hE := dimH_srcfRestrictedSet_eq hσ hB
  have hG := dimH_srcfSlowGrowthSet_eq hσ hB hf_adm hf_tend
  exact ⟨hE.trans hG.symm, hG⟩

/-- Un-repaired Main Theorem `\ref{renbun}` holds verbatim whenever `B ⊆ [2, ∞)`. -/
theorem mainTheorem_srcf_of_two_le {σ : ℕ → ℤ} (hσ : IsSignSeq σ) {B : Set ℕ} (hB : B.Infinite)
    (hB2 : ∀ b ∈ B, 2 ≤ b) {f : ℕ → ℝ} (hf_min : ∀ n : ℕ, ((sInf B : ℕ) : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) :
    dimH (srcfRestrictedSet σ B) = dimH (srcfSlowGrowthSet σ B f) ∧
      dimH (srcfSlowGrowthSet σ B f) = ENNReal.ofReal (exponentOfConvergence B / 2) := by
  have hmem : sInf B ∈ B := Nat.sInf_mem hB.nonempty
  refine mainTheorem_srcf_repaired hσ hB (fun n ↦ ⟨sInf B, hmem, ?_, hf_min n⟩) hf_tend
  have h2 : 2 ≤ sInf B := hB2 (sInf B) hmem
  rcases (isSignSeq_iff σ).1 hσ n with hs | hs
  · rw [hs]; exact (isAdmissibleStep_one_iff (sInf B)).2 (by omega)
  · rw [hs]; exact (isAdmissibleStep_neg_one_iff (sInf B)).2 h2

/-- Un-repaired Main Theorem `\ref{renbun}` holds verbatim for the regular continued fraction
`σ ≡ 1` and any infinite `B ⊆ [1, ∞)` (Takahasi 2023 and Wang–Wu 2008). -/
theorem mainTheorem_rcf {B : Set ℕ} (hB : B.Infinite) (hB1 : ∀ b ∈ B, 1 ≤ b)
    {f : ℕ → ℝ} (hf_min : ∀ n : ℕ, ((sInf B : ℕ) : ℝ) ≤ f n) (hf_tend : Tendsto f atTop atTop) :
    dimH (srcfRestrictedSet (fun _ ↦ 1) B) = dimH (srcfSlowGrowthSet (fun _ ↦ 1) B f) ∧
      dimH (srcfSlowGrowthSet (fun _ ↦ 1) B f) = ENNReal.ofReal (exponentOfConvergence B / 2) := by
  have hmem : sInf B ∈ B := Nat.sInf_mem hB.nonempty
  have hσ1 : IsSignSeq (fun _ ↦ 1) := (isSignSeq_iff _).2 fun _ ↦ Or.inl rfl
  refine mainTheorem_srcf_repaired hσ1 hB
    (fun n ↦ ⟨sInf B, hmem, (isAdmissibleStep_one_iff _).2 (hB1 _ hmem), hf_min n⟩) hf_tend

/-! ### Good's Theorem for SRCF (Section 1 Corollary) -/

/-- Corollary of Nakajima–Takahasi (SRCF analogue of Good's theorem): for every sign sequence
`σ ∈ {-1, 1}^ℕ`, the set of irrationals in `(0, 1)` with `a_{σ, n}(x) → ∞` has Hausdorff
dimension `1 / 2`. -/
theorem dimH_srcfDivergent_eq_half {σ : ℕ → ℤ} (hσ : IsSignSeq σ) :
    dimH {x ∈ irrationalUnit | Tendsto (srcfDigit σ x) atTop atTop} = ENNReal.ofReal (1 / 2) := by
  have hset : {x ∈ irrationalUnit | Tendsto (srcfDigit σ x) atTop atTop} =
      srcfRestrictedSet σ (Set.Ici 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_srcfRestrictedSet_iff, Set.mem_Ici]
    refine ⟨fun ⟨hx, ht⟩ ↦ ⟨hx, fun n ↦ ((isAdmissibleStep_iff _ _).1
      ((isAdmissibleSeq_iff σ _).1 (srcfDigit_admissible hσ hx) n)).1, ht⟩,
      fun ⟨hx, _, ht⟩ ↦ ⟨hx, ht⟩⟩
  rw [hset, dimH_srcfRestrictedSet_eq hσ (Set.Ici_infinite 1), exponentOfConvergence_Ici_one]

/-! ### Counterexample to Un-repaired Main Theorem `\ref{renbun}` and Non-Vacuity Witness -/

/-- Counterexample showing Main Theorem `\ref{renbun}` fails as literally stated when `1 ∈ B`,
`σ 0 = -1`, and `f 0 < 2`: taking `B = [1, ∞)`, `σ ≡ -1`, and `f n = n + 1` yields
`dimH G_σ(B, f) = 0 ≠ 1/2 = dimH E_σ(B) = τ(B)/2`. -/
theorem counterexample_mainTheorem :
    ∃ (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ),
      IsSignSeq σ ∧ B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ sInf B ∈ B ∧
        (∀ n : ℕ, ((sInf B : ℕ) : ℝ) ≤ f n) ∧ Tendsto f atTop atTop ∧
        dimH (srcfRestrictedSet σ B) = ENNReal.ofReal (exponentOfConvergence B / 2) ∧
        dimH (srcfSlowGrowthSet σ B f) ≠ dimH (srcfRestrictedSet σ B) := by
  obtain ⟨σ, B, f, hσ, hB, hB1, hinf_mem, hf_min, hf_tend, hlt⟩ := counterexample_lower_prop
  have hE := dimH_srcfRestrictedSet_eq hσ hB
  exact ⟨σ, B, f, hσ, hB, hB1, hinf_mem, hf_min, hf_tend, hE, (hlt.trans_eq hE.symm).ne⟩

/-- Joint non-vacuity witness: alternating signs `σ n = (-1)^n` (not eventually constant),
`B = [1, ∞)`, and `f n = n + 2` satisfy all hypotheses of `mainTheorem_srcf_repaired`, yielding
Hausdorff dimension `1 / 2`. -/
theorem nonvacuity_alternating_srcf :
    dimH (srcfSlowGrowthSet (fun n ↦ (-1 : ℤ) ^ n) (Set.Ici 1) (fun n ↦ (n : ℝ) + 2)) =
      ENNReal.ofReal (1 / 2) := by
  have hσ : IsSignSeq (fun n ↦ (-1 : ℤ) ^ n) := (isSignSeq_iff _).2 fun n ↦ by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]
  have hf_adm : ∀ n : ℕ, ∃ k ∈ Set.Ici (1 : ℕ),
      IsAdmissibleStep ((-1 : ℤ) ^ n) k ∧ (k : ℝ) ≤ (n : ℝ) + 2 := fun n ↦ by
    refine ⟨2, by simp, ?_, ?_⟩
    · rcases (isSignSeq_iff _).1 hσ n with h | h
      · rw [h, isAdmissibleStep_one_iff]; decide
      · rw [h, isAdmissibleStep_neg_one_iff]
    · rw [Nat.cast_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rw [dimH_srcfSlowGrowthSet_eq hσ (Set.Ici_infinite 1) hf_adm hf_tend,
    exponentOfConvergence_Ici_one]

end
end Papers.arxiv_2209_08318
