module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.GeneralQuality

/-!
# Concrete Table 3 Composite Axion Models

Constructs genuine `𝔰𝔲(3)` and `𝔰𝔲(5)` unitary-representation realizations and maximal-quality
chiral `U(1)` charge assignments for all 7 three-flavor composite QCD axion models in Table 3
(`\label{tab:nf3}`, lines 663–680) of Podo and Revello (`arXiv:2205.03428v3`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2205_03428.table3_concrete_chiral_multiplets`: for every row in `table3Entries`,
  realizes the SM/GUT representations (`1`, `3`, `6`, `8` of `𝔰𝔲(3)` or `1`, `5̄`, `10`, `15` of
  `𝔰𝔲(5)`) as `UnitaryRep`s and constructs chiral anomaly-free charges (`p_i + q_i ≠ 0`) with
  minimal single-insertion dimension `e.deltaPQMax`, universal protection against all generic local
  operators `(κ, ε)`, and subdominance of all nonlocal multiple insertions (`nonlocalEffDim`).
- `Papers.arxiv_2205_03428.su5_1_10_15_exists_quality_18`: main composite-axion headline
  theorem establishing Peccei–Quinn protection up to operator dimension `18` for `SU(5)_GUT`
  `(1, 10, 15)`.

## Source correspondence

- `integers.tex`, Section 5.2, Table 3 (`\label{tab:nf3}`, lines
  663–680) and abstract / conclusion (lines 526, 676, 761).

## Formalization Notes

None (uses the corrected `GeneralQuality.exists_max_quality_with_single_insertion_bound` theorem).
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

section ConcreteTable3

private lemma hasDynkinIndex_cast {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V} {T : ℤ} (T' : ℤ)
    (h : HasDynkinIndex ρ (suFundTraceForm N) T) (heq : T = T') :
    HasDynkinIndex ρ (suFundTraceForm N) T' := heq ▸ h

private lemma table3_model_witness.{u} {N : ℕ} {V₁ V₂ V₃ : Type u}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    (ρ₁ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V₁)
    (ρ₂ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V₂)
    (ρ₃ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V₃)
    {T₁ T₂ T₃ : ℤ}
    (hT₁ : HasDynkinIndex ρ₁ (suFundTraceForm N) T₁)
    (hT₂ : HasDynkinIndex ρ₂ (suFundTraceForm N) T₂)
    (hT₃ : HasDynkinIndex ρ₃ (suFundTraceForm N) T₃)
    (d₁ d₂ d₃ D₁₂ D₂₃ D₃₁ Δmax : ℤ)
    (hd₁ : (repDim ρ₁ : ℤ) = d₁) (hd₂ : (repDim ρ₂ : ℤ) = d₂) (hd₃ : (repDim ρ₃ : ℤ) = d₃)
    (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂) (hd₃_pos : 0 < d₃)
    (hD12_eq : dynkinDet d₁ T₁ d₂ T₂ = D₁₂)
    (hD23_eq : dynkinDet d₂ T₂ d₃ T₃ = D₂₃)
    (hD31_eq : dynkinDet d₃ T₃ d₁ T₁ = D₃₁)
    (hD12 : D₁₂ ≠ 0) (hD23 : D₂₃ ≠ 0) (hD31 : D₃₁ ≠ 0) (hΔ4 : 4 ≤ Δmax)
    (hwit : ∃ κ₀ : Fin 3 → ℤ, κ₀ ≠ 0 ∧
      κ₀ 0 * D₂₃ + κ₀ 1 * D₃₁ + κ₀ 2 * D₁₂ = 0 ∧ singleInsertionDim κ₀ = Δmax)
    (hmin : ∀ κ : Fin 3 → ℤ, κ ≠ 0 →
      κ 0 * D₂₃ + κ 1 * D₃₁ + κ 2 * D₁₂ = 0 → Δmax ≤ singleInsertionDim κ) :
    let ρSM := repTriple ρ₁ ρ₂ ρ₃
    let Tvec : Fin 3 → ℤ := ![T₁, T₂, T₃]
    ∃ p q : Fin 3 → ℤ,
      let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM Tvec p q
      M.dimSM = ![d₁, d₂, d₃] ∧ IsGaugeAnomalyFree M ∧
      (∀ x y : LieAlgebra.Unitary.su (Fin N), (repDim (suFundRep 3) : ℝ) *
        ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
      (∀ i : Fin 3, p i + q i ≠ 0) ∧
      IsMinimalSingleInsertionDim p q Δmax ∧
      (∀ κ ε : Fin 3 → ℤ, (κ ≠ 0 ∨ ε ≠ 0) → IsGenericOperatorNeutral p q κ ε →
        Δmax ≤ genericOperatorDim κ ε) ∧
      (∀ dims : List ℤ, dims ≠ [] →
        (∀ δ ∈ dims, ∃ κ ε : Fin 3 → ℤ, (κ ≠ 0 ∨ ε ≠ 0) ∧
          IsGenericOperatorNeutral p q κ ε ∧ δ = genericOperatorDim κ ε) →
        Δmax ≤ nonlocalEffDim dims) := by
  intro ρSM Tvec
  let dvec : Fin 3 → ℤ := ![d₁, d₂, d₃]
  have hd_pos : ∀ i : Fin 3, 0 < dvec i
    | ⟨0, _⟩ => hd₁_pos
    | ⟨1, _⟩ => hd₂_pos
    | ⟨2, _⟩ => hd₃_pos
  have hD12_det : dynkinDet d₁ T₁ d₂ T₂ ≠ 0 := by rw [hD12_eq]; exact hD12
  have hD23_det : dynkinDet d₂ T₂ d₃ T₃ ≠ 0 := by rw [hD23_eq]; exact hD23
  have hD31_det : dynkinDet d₃ T₃ d₁ T₁ ≠ 0 := by rw [hD31_eq]; exact hD31
  have hD_last : dynkinDet (dvec ⟨1, by omega⟩) (Tvec ⟨1, by omega⟩)
      (dvec ⟨2, by omega⟩) (Tvec ⟨2, by omega⟩) ≠ 0 := hD23_det
  have hd_last_ne : dvec ⟨3 - 1, by omega⟩ ≠ 0 := by
    change d₃ ≠ 0
    exact hd₃_pos.ne'
  have hmin_J : ∀ κ : Fin 3 → ℤ, κ ≠ 0 →
      (∀ j : Fin (3 - 2), generalOperatorJ dvec Tvec (by omega) κ j = 0) →
      Δmax ≤ singleInsertionDim κ := by
    intro κ hκ_ne hJ
    have hdet := (generalOperatorJ_eq_zero_iff dvec Tvec (by omega) hd_last_ne κ
      ⟨0, by omega⟩).mp (hJ ⟨0, by omega⟩)
    change κ 0 * dynkinDet d₂ T₂ d₃ T₃ + κ 1 * dynkinDet d₃ T₃ d₁ T₁ +
      κ 2 * dynkinDet d₁ T₁ d₂ T₂ = 0 at hdet
    rw [hD12_eq, hD23_eq, hD31_eq] at hdet
    exact hmin κ hκ_ne hdet
  rcases exists_max_quality_with_single_insertion_bound dvec Tvec le_rfl hd_pos hD_last Δmax hΔ4
    hmin_J with ⟨p, q, hcan, hch0, hgen, hnl⟩
  have hdim_eq : (fun i : Fin 3 ↦ (repDim (ρSM i) : ℤ)) = dvec := by
    ext i
    match i with
    | ⟨0, _⟩ => exact hd₁
    | ⟨1, _⟩ => exact hd₂
    | ⟨2, _⟩ => exact hd₃
  have hT_vec : ∀ i : Fin 3, HasDynkinIndex (ρSM i) (suFundTraceForm N) (Tvec i)
    | ⟨0, _⟩ => hT₁
    | ⟨1, _⟩ => hT₂
    | ⟨2, _⟩ => hT₃
  have hcan_rep : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) Tvec p q := by
    rw [hdim_eq]; exact hcan
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan_rep
  have hlin_rel : (p 1 + q 1) * dynkinDet d₂ T₂ d₃ T₃ =
      dynkinDet d₃ T₃ d₁ T₁ * (p 0 + q 0) ∧
      (p 2 + q 2) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₁ T₁ d₂ T₂ * (p 0 + q 0) := by
    rw [isAnomalyCancelled_def] at hcan
    rcases hcan with ⟨hT_eq, hd_eq, _⟩
    rw [Fin.sum_univ_three] at hT_eq hd_eq
    change (p 0 + q 0) * T₁ + (p 1 + q 1) * T₂ + (p 2 + q 2) * T₃ = 0 at hT_eq
    change (p 0 + q 0) * d₁ + (p 1 + q 1) * d₂ + (p 2 + q 2) * d₃ = 0 at hd_eq
    refine ⟨?_, ?_⟩
    · simp only [dynkinDet_apply]; linear_combination -d₃ * hT_eq + T₃ * hd_eq
    · simp only [dynkinDet_apply]; linear_combination d₂ * hT_eq - T₂ * hd_eq
  have hch_all : ∀ i : Fin 3, p i + q i ≠ 0 := by
    intro i; fin_cases i
    · exact hch0
    · intro h1
      have h1' : p 1 + q 1 = 0 := h1
      have : dynkinDet d₃ T₃ d₁ T₁ * (p 0 + q 0) = 0 := by
        rw [← hlin_rel.1, h1', zero_mul]
      exact mul_ne_zero hD31_det hch0 this
    · intro h2
      have h2' : p 2 + q 2 = 0 := h2
      have : dynkinDet d₁ T₁ d₂ T₂ * (p 0 + q 0) = 0 := by
        rw [← hlin_rel.2, h2', zero_mul]
      exact mul_ne_zero hD12_det hch0 this
  have hsingle_min : IsMinimalSingleInsertionDim p q Δmax := by
    rcases hwit with ⟨κ₀, hκ₀_ne, hκ₀_det, hκ₀_dim⟩
    rw [← hD12_eq, ← hD23_eq, ← hD31_eq] at hκ₀_det
    rw [isMinimalSingleInsertionDim_iff]
    refine ⟨⟨κ₀, hκ₀_ne, ?_, hκ₀_dim⟩, fun κ hκ_ne hκ_neut ↦ ?_⟩
    · rw [isSingleInsertionNeutral_iff, Fin.sum_univ_three]
      apply mul_left_cancel₀ hD23_det
      rw [mul_zero, mul_add, mul_add]
      calc
        dynkinDet d₂ T₂ d₃ T₃ * (κ₀ 0 * (p 0 + q 0)) +
            dynkinDet d₂ T₂ d₃ T₃ * (κ₀ 1 * (p 1 + q 1)) +
            dynkinDet d₂ T₂ d₃ T₃ * (κ₀ 2 * (p 2 + q 2)) =
          κ₀ 0 * dynkinDet d₂ T₂ d₃ T₃ * (p 0 + q 0) +
            κ₀ 1 * ((p 1 + q 1) * dynkinDet d₂ T₂ d₃ T₃) +
            κ₀ 2 * ((p 2 + q 2) * dynkinDet d₂ T₂ d₃ T₃) := by ring
        _ = (κ₀ 0 * dynkinDet d₂ T₂ d₃ T₃ + κ₀ 1 * dynkinDet d₃ T₃ d₁ T₁ +
              κ₀ 2 * dynkinDet d₁ T₁ d₂ T₂) * (p 0 + q 0) := by
          rw [hlin_rel.1, hlin_rel.2]; ring
        _ = 0 := by rw [hκ₀_det, zero_mul]
    · have hneut0 : IsGenericOperatorNeutral p q κ 0 := by
        rw [isGenericOperatorNeutral_iff]
        refine ⟨by simp, ?_⟩
        rw [isSingleInsertionNeutral_iff] at hκ_neut
        simpa only [Pi.zero_apply, zero_mul, add_zero] using hκ_neut
      have := hgen κ 0 (Or.inl hκ_ne) hneut0
      rwa [genericOperatorDim_zero_eps] at this
  refine ⟨p, q, ?_, hphys.1, hphys.2.1, hch_all, hsingle_min, hgen, hnl⟩
  ext i
  simp only [chiralMultipletOfReps_dimSM]
  exact congrFun hdim_eq i

/-- Concrete representation-theoretic realizations for all 7 models of Table 3 (`\label{tab:nf3}`,
lines 663–680): constructs explicit `𝔰𝔲(3)` / `𝔰𝔲(5)` unitary representations, all-flavor chiral
anomaly-free charges `p, q : Fin 3 → ℤ` (`p_i + q_i ≠ 0`), minimal single-insertion dimension
`e.deltaPQMax`, universal protection against all generic local operators (`κ, ε`), and
subdominance of all nonlocal multiple insertions (`nonlocalEffDim`). -/
theorem table3_concrete_chiral_multiplets :
    ∀ e ∈ table3Entries,
      ∃ (N : ℕ) (V : Fin 3 → Type) (_ : ∀ i, Fintype (V i)) (_ : ∀ i, DecidableEq (V i))
        (ρSM : ∀ i : Fin 3, UnitaryRep (LieAlgebra.Unitary.su (Fin N)) (V i))
        (T p q : Fin 3 → ℤ),
        (∀ i, HasDynkinIndex (ρSM i) (suFundTraceForm N) (T i)) ∧
        let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
        M.dimSM = ![e.d₁, e.d₂, e.d₃] ∧ IsGaugeAnomalyFree M ∧
        (∀ x y : LieAlgebra.Unitary.su (Fin N), (repDim (suFundRep 3) : ℝ) *
          ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
        (∀ i : Fin 3, p i + q i ≠ 0) ∧
        IsMinimalSingleInsertionDim p q e.deltaPQMax ∧
        (∀ κ ε : Fin 3 → ℤ, (κ ≠ 0 ∨ ε ≠ 0) → IsGenericOperatorNeutral p q κ ε →
          e.deltaPQMax ≤ genericOperatorDim κ ε) ∧
        (∀ dims : List ℤ, dims ≠ [] →
          (∀ δ ∈ dims, ∃ κ ε : Fin 3 → ℤ, (κ ≠ 0 ∨ ε ≠ 0) ∧
            IsGenericOperatorNeutral p q κ ε ∧ δ = genericOperatorDim κ ε) →
          e.deltaPQMax ≤ nonlocalEffDim dims) := by
  have htab := table3_all_rows_verified
  intro e he
  have hrow := htab e he
  rw [table3Entries_def] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hrow ⊢
  · rcases table3_model_witness (suTrivialRep 3) (suFundRep 3) (suSymRep 3)
      (hasDynkinIndex_suTrivialRep 3) (hasDynkinIndex_suFundRep 3) (hasDynkinIndex_suSymRep 3)
      1 3 6 1 9 (-5) 12
      (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suFundRep]; norm_num)
      (by rw [repDim_suSymRep]; decide) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨3, _, _, _, _, ![0, 1, 5], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 3
          | ⟨1, _⟩ => hasDynkinIndex_suFundRep 3
          | ⟨2, _⟩ => hasDynkinIndex_cast 5 (hasDynkinIndex_suSymRep 3) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩
  · rcases table3_model_witness (suAdjointRep 3) (suFundRep 3) (suSymRep 3)
      (hasDynkinIndex_suAdjointRep 3) (hasDynkinIndex_suFundRep 3) (hasDynkinIndex_suSymRep 3)
      8 3 6 (-10) 9 (-4) 15
      (by rw [repDim_suAdjointRep]; norm_num) (by rw [repDim_suFundRep]; norm_num)
      (by rw [repDim_suSymRep]; decide) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨3, _, _, _, _, ![6, 1, 5], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_cast 6 (hasDynkinIndex_suAdjointRep 3) (by norm_num)
          | ⟨1, _⟩ => hasDynkinIndex_suFundRep 3
          | ⟨2, _⟩ => hasDynkinIndex_cast 5 (hasDynkinIndex_suSymRep 3) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩
  · rcases table3_model_witness (suTrivialRep 3) (suFundRep 3) (suAdjointRep 3)
      (hasDynkinIndex_suTrivialRep 3) (hasDynkinIndex_suFundRep 3) (hasDynkinIndex_suAdjointRep 3)
      1 3 8 1 10 (-6) 15
      (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suFundRep]; norm_num)
      (by rw [repDim_suAdjointRep]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨3, _, _, _, _, ![0, 1, 6], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 3
          | ⟨1, _⟩ => hasDynkinIndex_suFundRep 3
          | ⟨2, _⟩ => hasDynkinIndex_cast 6 (hasDynkinIndex_suAdjointRep 3) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩
  · rcases table3_model_witness (suTrivialRep 3) (suSymRep 3) (suAdjointRep 3)
      (hasDynkinIndex_suTrivialRep 3) (hasDynkinIndex_suSymRep 3) (hasDynkinIndex_suAdjointRep 3)
      1 6 8 5 (-4) (-6) 12
      (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suSymRep]; decide)
      (by rw [repDim_suAdjointRep]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨3, _, _, _, _, ![0, 5, 6], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 3
          | ⟨1, _⟩ => hasDynkinIndex_cast 5 (hasDynkinIndex_suSymRep 3) (by norm_num)
          | ⟨2, _⟩ => hasDynkinIndex_cast 6 (hasDynkinIndex_suAdjointRep 3) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩
  · rcases table3_model_witness (suTrivialRep 5) (suAntiFundRep 5) (suAntisymRep 5)
      (hasDynkinIndex_suTrivialRep 5) (hasDynkinIndex_suAntiFundRep 5)
      (hasDynkinIndex_suAntisymRep 5 (by decide))
      1 5 10 1 5 (-3) 12
      (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suAntiFundRep]; norm_num)
      (by rw [repDim_suAntisymRep]; decide) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨5, _, _, _, _, ![0, 1, 3], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 5
          | ⟨1, _⟩ => hasDynkinIndex_suAntiFundRep 5
          | ⟨2, _⟩ =>
            hasDynkinIndex_cast 3 (hasDynkinIndex_suAntisymRep 5 (by decide)) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩
  · rcases table3_model_witness (suTrivialRep 5) (suAntiFundRep 5) (suSymRep 5)
      (hasDynkinIndex_suTrivialRep 5) (hasDynkinIndex_suAntiFundRep 5) (hasDynkinIndex_suSymRep 5)
      1 5 15 1 20 (-7) 15
      (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suAntiFundRep]; norm_num)
      (by rw [repDim_suSymRep]; decide) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨5, _, _, _, _, ![0, 1, 7], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 5
          | ⟨1, _⟩ => hasDynkinIndex_suAntiFundRep 5
          | ⟨2, _⟩ => hasDynkinIndex_cast 7 (hasDynkinIndex_suSymRep 5) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩
  · rcases table3_model_witness (suTrivialRep 5) (suAntisymRep 5) (suSymRep 5)
      (hasDynkinIndex_suTrivialRep 5) (hasDynkinIndex_suAntisymRep 5 (by decide))
      (hasDynkinIndex_suSymRep 5)
      1 10 15 3 25 (-7) 18
      (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suAntisymRep]; decide)
      (by rw [repDim_suSymRep]; decide) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
      (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2 with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hgen, hnl⟩
    exact ⟨5, _, _, _, _, ![0, 3, 7], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 5
          | ⟨1, _⟩ =>
            hasDynkinIndex_cast 3 (hasDynkinIndex_suAntisymRep 5 (by decide)) (by norm_num)
          | ⟨2, _⟩ => hasDynkinIndex_cast 7 (hasDynkinIndex_suSymRep 5) (by norm_num),
      hdim, hgf, htr, hch, hmin, hgen, hnl⟩

/-- Main composite-axion headline theorem (abstract and Section 5.2, lines 526, 676, 761):
for `SU(3) × U(1) × SU(5)` with `(1, 10, 15)` SM/GUT representations (`suTrivialRep 5`,
`suAntisymRep 5`, `suSymRep 5`), there exist chiral anomaly-free integer `U(1)` charges
`(p, q)` (`∀ i, p i + q i ≠ 0`) whose Peccei–Quinn symmetry is protected up to operator
dimension `18` (`IsMinimalSingleInsertionDim p q 18`, every nontrivial generic local operator has
dimension `≥ 18`, and every multiple insertion has `nonlocalEffDim dims ≥ 18`). -/
theorem su5_1_10_15_exists_quality_18 :
    let ρSM := repTriple (suTrivialRep 5) (suAntisymRep 5) (suSymRep 5)
    let T : Fin 3 → ℤ := ![0, 3, 7]
    ∃ p q : Fin 3 → ℤ,
      let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
      M.dimSM = ![1, 10, 15] ∧ IsGaugeAnomalyFree M ∧
      (∀ x y : LieAlgebra.Unitary.su (Fin 5), (repDim (suFundRep 3) : ℝ) *
        ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
      (∀ i : Fin 3, p i + q i ≠ 0) ∧
      IsMinimalSingleInsertionDim p q 18 ∧
      (∀ κ ε : Fin 3 → ℤ, (κ ≠ 0 ∨ ε ≠ 0) → IsGenericOperatorNeutral p q κ ε →
        18 ≤ genericOperatorDim κ ε) ∧
      (∀ dims : List ℤ, dims ≠ [] →
        (∀ δ ∈ dims, ∃ κ ε : Fin 3 → ℤ, (κ ≠ 0 ∨ ε ≠ 0) ∧
          IsGenericOperatorNeutral p q κ ε ∧ δ = genericOperatorDim κ ε) →
        18 ≤ nonlocalEffDim dims) := by
  have htab := table3_all_rows_verified
  have hrow := htab ⟨"SU(5)_GUT", "1", "10", "15", 1, 10, 15, 0, 3, 7, 3, 25, -7, 18, ![1, 4, 1]⟩
    (by rw [table3Entries_def]; simp)
  dsimp only at hrow
  exact table3_model_witness (suTrivialRep 5) (suAntisymRep 5) (suSymRep 5)
    (hasDynkinIndex_suTrivialRep 5) (hasDynkinIndex_suAntisymRep 5 (by decide))
    (hasDynkinIndex_suSymRep 5)
    1 10 15 3 25 (-7) 18
    (by rw [repDim_suTrivialRep]; norm_num) (by rw [repDim_suAntisymRep]; decide)
    (by rw [repDim_suSymRep]; decide) (by norm_num) (by norm_num) (by norm_num)
    (by rw [dynkinDet_apply]; norm_num) (by rw [dynkinDet_apply]; norm_num)
    (by rw [dynkinDet_apply]; norm_num) (by decide) (by decide) (by decide) (by norm_num)
    ⟨_, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1⟩ hrow.2.2.2.2.2.2

end ConcreteTable3

end Papers.arxiv_2205_03428
