module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixin Ye, Tongxin Li, and Steven H. Low,
   "Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks",
   arXiv:2205.10499 (v1), https://arxiv.org/abs/2205.10499. Copyright © 2022 Zixin Ye,
   Tongxin Li, and Steven H. Low, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10499.PhaseRelaxation

/-!
# Selection Matrices and MISOCP Relaxation Inclusion Hierarchy

Formalization of Section V-A of Zixin Ye, Tongxin Li, and Steven H. Low,
*Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks*
(`arXiv:2205.10499v1`).

1. **Binary selection matrices**: `selectionMatrix` formalizes the `(m, T)`-selection matrix
   `M(m, T) ∈ {0, 1}^{T × C(T, m)}` indexing all `m`-element subsets of `{1, ..., T}`, and
   `allSelectionMatrix` formalizes the concatenation `M_𝒯 ∈ {0, 1}^{T × (2^T - 1)}` over all
   nonempty time-step subsets.
2. **All-subset, reduced, and charger-rate MISOCP relaxations**: `ChargingNetwork.demandRateMatrix`,
   `ChargingNetwork.allSelectionRhs`, `ChargingNetwork.tildeSelectionMatrix`, and
   `ChargingNetwork.tildeRelaxationRhs` construct the constraint pairs `(M_𝒯, W₃)`, `(M̃, W₂)`,
   and `(I_T, r_max E)`, defining `ChargingNetwork.pxaRelaxationP3`,
   `ChargingNetwork.pxaRelaxationP2`, and `ChargingNetwork.pxaRelaxationP1`.
3. **Feasible-set inclusion chain and optimal-value inequalities**: we establish
   `pxaImageSet ⊆ pxaRelaxationP3 ⊆ pxaRelaxationP2 ⊆ pxaRelaxationP1`, derive the optimal-value
   ordering `p₂*(𝒫₁) ≤ p₂*(𝒫₂) ≤ p₂*(𝒫₃) ≤ p₁*`, and instantiate the relaxation on
   `caltechSampleNetwork`.

## Main declarations

- `selectionSubsetEquiv`, `selectionMatrix`, `nonemptySubsetEquiv`, `allSelectionMatrix`,
  `exists_col_allSelectionMatrix_of_selectionMatrix`.
- `ChargingNetwork.demandRateMatrix`, `ChargingNetwork.allSelectionRhs`,
  `ChargingNetwork.tildeSelectionMatrix`, `ChargingNetwork.tildeRelaxationRhs`,
  `ChargingNetwork.exists_col_allSelectionMatrix_of_tildeSelectionMatrix`.
- `ChargingNetwork.pxaImageSet`, `ChargingNetwork.pxaRelaxationP3`,
  `ChargingNetwork.pxaRelaxationP2`, `ChargingNetwork.pxaRelaxationP1`.
- `ChargingNetwork.pxaImageSet_subset_pxaRelaxationP3`,
  `ChargingNetwork.pxaRelaxationP3_subset_pxaRelaxationP2`,
  `ChargingNetwork.pxaRelaxationP2_subset_pxaRelaxationP1`,
  `ChargingNetwork.pxaRelaxationP3_subset_pxaRelaxationP1`,
  `ChargingNetwork.pxaImageSet_subset_pxaRelaxationP2`.
- `ChargingNetwork.pxaOptVal_P3_le_optVal`, `ChargingNetwork.pxaOptVal_P1_le_P3`,
  `ChargingNetwork.pxaOptVal_P1_le_P2`, `ChargingNetwork.pxaOptVal_P2_le_P3`,
  `caltechSampleNetwork_pxaOptVal_lt_zero`, `caltechSampleNetwork_exists_isPXAOutcome`.

## Source correspondence

- `main.tex` (`arXiv:2205.10499v1`, Section V-A): `selectionSubsetEquiv`, `selectionMatrix`,
  `nonemptySubsetEquiv`, `allSelectionMatrix`, `ChargingNetwork.demandRateMatrix`,
  `ChargingNetwork.allSelectionRhs`, `ChargingNetwork.tildeSelectionMatrix`,
  `ChargingNetwork.tildeRelaxationRhs`, `ChargingNetwork.pxaImageSet`,
  `ChargingNetwork.pxaRelaxationP3`, `ChargingNetwork.pxaRelaxationP2`,
  `ChargingNetwork.pxaRelaxationP1`, `ChargingNetwork.pxaImageSet_subset_pxaRelaxationP3`,
  `ChargingNetwork.pxaRelaxationP3_subset_pxaRelaxationP2`,
  `ChargingNetwork.pxaRelaxationP2_subset_pxaRelaxationP1`,
  `ChargingNetwork.pxaRelaxationP3_subset_pxaRelaxationP1`.

## Formalization Notes

- In Section V-A (`main.tex`, line 671, `arXiv:2205.10499v1`), $M(m, T) \in
  \{0, 1\}^{n \times \binom{T}{m}}$ uses $n$ as a notational slip for the time horizon $T$
  (formalized with `Fin T` in `selectionMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10499

open scoped BigOperators Matrix

/-! ### Selection matrices and relaxation inclusion hierarchy -/

/-- Explicit equivalence between `m`-element subsets of `Fin T` and `Fin (T.choose m)`. -/
noncomputable def selectionSubsetEquiv (m T : ℕ) :
    {S : Finset (Fin T) // S.card = m} ≃ Fin (T.choose m) :=
  Fintype.equivFinOfCardEq <| by
    have hfilter : Finset.univ.filter (fun S : Finset (Fin T) ↦ S.card = m) =
        (Finset.univ : Finset (Fin T)).powersetCard m := by ext S; simp
    rw [Fintype.card_subtype, hfilter, Finset.card_powersetCard, Finset.card_fin]

/-- Binary `(m, T)`-selection matrix `M(m, T) ∈ {0, 1}^{T × C(T, m)}` whose columns are the
indicator vectors of all `m`-element subsets of `Fin T`. -/
noncomputable def selectionMatrix (m T : ℕ) : Matrix (Fin T) (Fin (T.choose m)) ℝ :=
  Matrix.of fun i c ↦ if i ∈ ((selectionSubsetEquiv m T).symm c).1 then 1 else 0

lemma selectionMatrix_def (m T : ℕ) : selectionMatrix m T =
    Matrix.of fun i c ↦ if i ∈ ((selectionSubsetEquiv m T).symm c).1 then 1 else 0 := rfl

@[simp, grind =] lemma selectionMatrix_apply (m T : ℕ) (i : Fin T) (c : Fin (T.choose m)) :
    selectionMatrix m T i c = if i ∈ ((selectionSubsetEquiv m T).symm c).1 then 1 else 0 := rfl

/-- Every entry of `selectionMatrix m T` is either `0` or `1`. -/
theorem selectionMatrix_eq_zero_or_one (m T : ℕ) (i : Fin T) (c : Fin (T.choose m)) :
    selectionMatrix m T i c = 0 ∨ selectionMatrix m T i c = 1 := by
  rw [selectionMatrix_apply]; split_ifs <;> simp

/-- Every column of `selectionMatrix m T` sums to `m`. -/
theorem selectionMatrix_col_sum (m T : ℕ) (c : Fin (T.choose m)) :
    ∑ i : Fin T, selectionMatrix m T i c = m := by
  simp only [selectionMatrix_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_inj]
  exact ((selectionSubsetEquiv m T).symm c).2

/-- Distinct column indices of `selectionMatrix m T` have distinct columns. -/
theorem selectionMatrix_col_inj (m T : ℕ) :
    Function.Injective fun c (i : Fin T) ↦ selectionMatrix m T i c := by
  intro c₁ c₂ hcol; apply (selectionSubsetEquiv m T).symm.injective; ext i
  have hi := congrFun hcol i; simp only [selectionMatrix_apply] at hi
  by_cases h1 : i ∈ ((selectionSubsetEquiv m T).symm c₁).1 <;>
    by_cases h2 : i ∈ ((selectionSubsetEquiv m T).symm c₂).1 <;> simp [h1, h2] at hi ⊢

/-- Every `m`-element subset `S ⊆ Fin T` appears as a column of `selectionMatrix`. -/
theorem exists_col_selectionMatrix_of_card {m T : ℕ} {S : Finset (Fin T)} (hS : S.card = m) :
    ∃ c : Fin (T.choose m), ∀ i : Fin T, selectionMatrix m T i c = if i ∈ S then 1 else 0 :=
  ⟨selectionSubsetEquiv m T ⟨S, hS⟩, fun i ↦ by simp [selectionMatrix_apply]⟩

/-- Explicit equivalence between nonempty subsets of `Fin T` and `Fin (2 ^ T - 1)`. -/
noncomputable def nonemptySubsetEquiv (T : ℕ) :
    {S : Finset (Fin T) // S.Nonempty} ≃ Fin (2 ^ T - 1) :=
  Fintype.equivFinOfCardEq <| by
    have hfilter : Finset.univ.filter (fun S : Finset (Fin T) ↦ S.Nonempty) =
        (Finset.univ : Finset (Fin T)).powerset.erase ∅ := by
      ext S; simp [Finset.nonempty_iff_ne_empty]
    have hmem : (∅ : Finset (Fin T)) ∈ (Finset.univ : Finset (Fin T)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Fintype.card_subtype, hfilter, Finset.card_erase_of_mem hmem, Finset.card_powerset,
      Finset.card_fin]

/-- Binary all-nonempty-selection matrix `M_𝒯 ∈ {0, 1}^{T × (2^T - 1)}` concatenating all
nonempty subset indicators over `Fin T`. -/
noncomputable def allSelectionMatrix (T : ℕ) : Matrix (Fin T) (Fin (2 ^ T - 1)) ℝ :=
  Matrix.of fun i k ↦ if i ∈ ((nonemptySubsetEquiv T).symm k).1 then 1 else 0

lemma allSelectionMatrix_def (T : ℕ) : allSelectionMatrix T =
    Matrix.of fun i k ↦ if i ∈ ((nonemptySubsetEquiv T).symm k).1 then 1 else 0 := rfl

@[simp, grind =] lemma allSelectionMatrix_apply (T : ℕ) (i : Fin T) (k : Fin (2 ^ T - 1)) :
    allSelectionMatrix T i k = if i ∈ ((nonemptySubsetEquiv T).symm k).1 then 1 else 0 := rfl

/-- Every entry of `allSelectionMatrix T` is either `0` or `1`. -/
theorem allSelectionMatrix_eq_zero_or_one (T : ℕ) (i : Fin T) (k : Fin (2 ^ T - 1)) :
    allSelectionMatrix T i k = 0 ∨ allSelectionMatrix T i k = 1 := by
  rw [allSelectionMatrix_apply]; split_ifs <;> simp

/-- Every entry of `allSelectionMatrix T` is nonnegative. -/
theorem allSelectionMatrix_nonneg (T : ℕ) (i : Fin T) (k : Fin (2 ^ T - 1)) :
    0 ≤ allSelectionMatrix T i k := by
  rcases allSelectionMatrix_eq_zero_or_one T i k with h | h
  · rw [h]
  · rw [h]; norm_num

/-- Every entry of `allSelectionMatrix T` is at most `1`. -/
theorem allSelectionMatrix_le_one (T : ℕ) (i : Fin T) (k : Fin (2 ^ T - 1)) :
    allSelectionMatrix T i k ≤ 1 := by
  rcases allSelectionMatrix_eq_zero_or_one T i k with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Every column of `allSelectionMatrix T` has at least one entry equal to `1`. -/
theorem allSelectionMatrix_col_nonempty (T : ℕ) (k : Fin (2 ^ T - 1)) :
    ∃ i : Fin T, allSelectionMatrix T i k = 1 := by
  obtain ⟨i, hi⟩ := ((nonemptySubsetEquiv T).symm k).2
  exact ⟨i, by simp [allSelectionMatrix_apply, hi]⟩

/-- Distinct column indices of `allSelectionMatrix T` have distinct columns. -/
theorem allSelectionMatrix_col_inj (T : ℕ) :
    Function.Injective fun k (i : Fin T) ↦ allSelectionMatrix T i k := by
  intro k₁ k₂ hcol; apply (nonemptySubsetEquiv T).symm.injective; ext i
  have hi := congrFun hcol i; simp only [allSelectionMatrix_apply] at hi
  by_cases h1 : i ∈ ((nonemptySubsetEquiv T).symm k₁).1 <;>
    by_cases h2 : i ∈ ((nonemptySubsetEquiv T).symm k₂).1 <;> simp [h1, h2] at hi ⊢

/-- Every nonempty subset `S ⊆ Fin T` appears as a column of `allSelectionMatrix`. -/
theorem exists_col_allSelectionMatrix_of_nonempty {T : ℕ} {S : Finset (Fin T)} (hS : S.Nonempty) :
    ∃ k : Fin (2 ^ T - 1), ∀ i : Fin T, allSelectionMatrix T i k = if i ∈ S then 1 else 0 :=
  ⟨nonemptySubsetEquiv T ⟨S, hS⟩, fun i ↦ by simp [allSelectionMatrix_apply]⟩

/-- For `m > 0`, every column of `selectionMatrix m T` appears as a column of
`allSelectionMatrix T`. -/
theorem exists_col_allSelectionMatrix_of_selectionMatrix {m T : ℕ} (hm : 0 < m)
    (c : Fin (T.choose m)) :
    ∃ k : Fin (2 ^ T - 1), ∀ i : Fin T, allSelectionMatrix T i k = selectionMatrix m T i c := by
  have hne : ((selectionSubsetEquiv m T).symm c).1.Nonempty :=
    Finset.card_pos.mp (by rw [((selectionSubsetEquiv m T).symm c).2]; exact hm)
  obtain ⟨k, hk⟩ := exists_col_allSelectionMatrix_of_nonempty hne
  exact ⟨k, fun i ↦ by rw [hk i, selectionMatrix_apply]⟩

namespace ChargingNetwork

variable {N T : ℕ}

/-- Demand-rate matrix `V ∈ ℝ^{N × (2^T - 1)}` repeating the column vector `e_i / Δ_T`. -/
noncomputable def demandRateMatrix (net : ChargingNetwork N T) :
    Matrix (Fin N) (Fin (2 ^ T - 1)) ℝ :=
  Matrix.of fun i _ ↦ net.demandMatrix i 2 / net.deltaT

lemma demandRateMatrix_def (net : ChargingNetwork N T) :
    net.demandRateMatrix = Matrix.of fun i _ ↦ net.demandMatrix i 2 / net.deltaT := rfl

@[simp, grind =] lemma demandRateMatrix_apply (net : ChargingNetwork N T) (i : Fin N)
    (k : Fin (2 ^ T - 1)) : net.demandRateMatrix i k = net.demandMatrix i 2 / net.deltaT := rfl

/-- Every entry of `ChargingNetwork.demandRateMatrix` is nonnegative. -/
theorem demandRateMatrix_nonneg (net : ChargingNetwork N T) (i : Fin N) (k : Fin (2 ^ T - 1)) :
    0 ≤ net.demandRateMatrix i k := div_nonneg (net.demandMatrix_nonneg i 2) net.deltaT_pos.le

/-- Right-hand side matrix `W₃ = min(E * M_𝒯 * r_max, V) ∈ ℝ^{N × (2^T - 1)}`. -/
noncomputable def allSelectionRhs (net : ChargingNetwork N T) :
    Matrix (Fin N) (Fin (2 ^ T - 1)) ℝ := Matrix.of fun i k ↦
  min ((net.presenceMatrix * allSelectionMatrix T) i k * net.rMax) (net.demandRateMatrix i k)

lemma allSelectionRhs_def (net : ChargingNetwork N T) : net.allSelectionRhs = Matrix.of fun i k ↦
    min ((net.presenceMatrix * allSelectionMatrix T) i k * net.rMax) (net.demandRateMatrix i k) :=
  rfl

@[simp, grind =] lemma allSelectionRhs_apply (net : ChargingNetwork N T) (i : Fin N)
    (k : Fin (2 ^ T - 1)) : net.allSelectionRhs i k =
      min ((net.presenceMatrix * allSelectionMatrix T) i k * net.rMax)
        (net.demandRateMatrix i k) := rfl

/-- Every entry of `ChargingNetwork.allSelectionRhs` is nonnegative. -/
theorem allSelectionRhs_nonneg (net : ChargingNetwork N T) (i : Fin N) (k : Fin (2 ^ T - 1)) :
    0 ≤ net.allSelectionRhs i k := by
  rw [allSelectionRhs_apply]
  refine le_min (mul_nonneg ?_ net.rMax_nonneg) (net.demandRateMatrix_nonneg i k)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (net.presenceMatrix_nonneg i j) (allSelectionMatrix_nonneg T j k)

/-- Practical reduced constraint matrix `M̃ = [I_T | Eᵀ | 1_{T × 1}] ∈ ℝ^{T × (T + N + 1)}`. -/
noncomputable def tildeSelectionMatrix (net : ChargingNetwork N T) :
    Matrix (Fin T) (Fin (T + N + 1)) ℝ :=
  Matrix.of fun j c ↦
    if hc1 : c.1 < T then if j = ⟨c.1, hc1⟩ then 1 else 0
    else if hc2 : c.1 < T + N then net.presenceMatrix ⟨c.1 - T, by omega⟩ j else 1

lemma tildeSelectionMatrix_def (net : ChargingNetwork N T) :
    net.tildeSelectionMatrix = Matrix.of fun j c ↦
      if hc1 : c.1 < T then if j = ⟨c.1, hc1⟩ then 1 else 0
      else if hc2 : c.1 < T + N then net.presenceMatrix ⟨c.1 - T, by omega⟩ j else 1 := rfl

@[simp] lemma tildeSelectionMatrix_apply_left (net : ChargingNetwork N T) (j : Fin T)
    {c : Fin (T + N + 1)} (hc : c.1 < T) :
    net.tildeSelectionMatrix j c = if j = ⟨c.1, hc⟩ then 1 else 0 := by
  simp [tildeSelectionMatrix, hc]

@[simp] lemma tildeSelectionMatrix_apply_mid (net : ChargingNetwork N T) (j : Fin T)
    {c : Fin (T + N + 1)} (hc1 : ¬ c.1 < T) (hc2 : c.1 < T + N) :
    net.tildeSelectionMatrix j c = net.presenceMatrix ⟨c.1 - T, by omega⟩ j := by
  simp [tildeSelectionMatrix, hc1, hc2]

@[simp] lemma tildeSelectionMatrix_apply_right (net : ChargingNetwork N T) (j : Fin T)
    {c : Fin (T + N + 1)} (hc : ¬ c.1 < T + N) : net.tildeSelectionMatrix j c = 1 := by
  have hc1 : ¬ c.1 < T := by omega
  simp [tildeSelectionMatrix, hc1, hc]

/-- Every entry of `ChargingNetwork.tildeSelectionMatrix` is either `0` or `1`. -/
theorem tildeSelectionMatrix_eq_zero_or_one (net : ChargingNetwork N T) (j : Fin T)
    (c : Fin (T + N + 1)) :
    net.tildeSelectionMatrix j c = 0 ∨ net.tildeSelectionMatrix j c = 1 := by
  by_cases hc1 : c.1 < T
  · rw [tildeSelectionMatrix_apply_left net j hc1]; split_ifs <;> simp
  · by_cases hc2 : c.1 < T + N
    · rw [tildeSelectionMatrix_apply_mid net j hc1 hc2]
      exact net.presenceMatrix_eq_zero_or_one ⟨c.1 - T, by omega⟩ j
    · rw [tildeSelectionMatrix_apply_right net j hc2]; exact Or.inr rfl

/-- Every entry of `ChargingNetwork.tildeSelectionMatrix` is nonnegative. -/
theorem tildeSelectionMatrix_nonneg (net : ChargingNetwork N T) (j : Fin T)
    (c : Fin (T + N + 1)) : 0 ≤ net.tildeSelectionMatrix j c := by
  rcases net.tildeSelectionMatrix_eq_zero_or_one j c with h | h
  · rw [h]
  · rw [h]; norm_num

/-- Every entry of `ChargingNetwork.tildeSelectionMatrix` is at most `1`. -/
theorem tildeSelectionMatrix_le_one (net : ChargingNetwork N T) (j : Fin T)
    (c : Fin (T + N + 1)) : net.tildeSelectionMatrix j c ≤ 1 := by
  rcases net.tildeSelectionMatrix_eq_zero_or_one j c with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Reduced right-hand side matrix `W₂ = min(E * M̃ * r_max, e_i / Δ_T)` corresponding to `M̃`. -/
noncomputable def tildeRelaxationRhs (net : ChargingNetwork N T) :
    Matrix (Fin N) (Fin (T + N + 1)) ℝ := Matrix.of fun i c ↦
  min ((net.presenceMatrix * net.tildeSelectionMatrix) i c * net.rMax)
    (net.demandMatrix i 2 / net.deltaT)

lemma tildeRelaxationRhs_def (net : ChargingNetwork N T) :
    net.tildeRelaxationRhs = Matrix.of fun i c ↦
      min ((net.presenceMatrix * net.tildeSelectionMatrix) i c * net.rMax)
        (net.demandMatrix i 2 / net.deltaT) := rfl

@[simp, grind =] lemma tildeRelaxationRhs_apply (net : ChargingNetwork N T) (i : Fin N)
    (c : Fin (T + N + 1)) : net.tildeRelaxationRhs i c =
      min ((net.presenceMatrix * net.tildeSelectionMatrix) i c * net.rMax)
        (net.demandMatrix i 2 / net.deltaT) := rfl

/-- Every entry of `ChargingNetwork.tildeRelaxationRhs` is nonnegative. -/
theorem tildeRelaxationRhs_nonneg (net : ChargingNetwork N T) (i : Fin N)
    (c : Fin (T + N + 1)) : 0 ≤ net.tildeRelaxationRhs i c := by
  rw [tildeRelaxationRhs_apply]
  refine le_min (mul_nonneg ?_ net.rMax_nonneg)
    (div_nonneg (net.demandMatrix_nonneg i 2) net.deltaT_pos.le)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (net.presenceMatrix_nonneg i j) (net.tildeSelectionMatrix_nonneg j c)

private lemma tildeCol_zero_or_in_allSelection (net : ChargingNetwork N T) (c : Fin (T + N + 1)) :
    (∀ j : Fin T, net.tildeSelectionMatrix j c = 0) ∨ ∃ k : Fin (2 ^ T - 1),
      (∀ j : Fin T, net.tildeSelectionMatrix j c = allSelectionMatrix T j k) ∧
      (∀ i : Fin N, net.tildeRelaxationRhs i c = net.allSelectionRhs i k) := by
  have hmatch : ∀ k : Fin (2 ^ T - 1),
      (∀ j : Fin T, net.tildeSelectionMatrix j c = allSelectionMatrix T j k) →
      ∀ i : Fin N, net.tildeRelaxationRhs i c = net.allSelectionRhs i k := fun k hk i ↦ by
    simp only [tildeRelaxationRhs_apply, allSelectionRhs_apply, demandRateMatrix_apply,
      Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hk j]]
  by_cases hc1 : c.1 < T
  · obtain ⟨k, hk⟩ :=
      exists_col_allSelectionMatrix_of_nonempty (Finset.singleton_nonempty ⟨c.1, hc1⟩)
    have hcol : ∀ j, net.tildeSelectionMatrix j c = allSelectionMatrix T j k := fun j ↦ by
      rw [tildeSelectionMatrix_apply_left net j hc1, hk j]; simp
    exact Or.inr ⟨k, hcol, hmatch k hcol⟩
  · by_cases hc2 : c.1 < T + N
    · let i₀ : Fin N := ⟨c.1 - T, by omega⟩
      by_cases hE : ∃ j : Fin T, net.presenceMatrix i₀ j = 1
      · obtain ⟨j₀, hj₀⟩ := hE
        let S : Finset (Fin T) := Finset.univ.filter fun j ↦ net.presenceMatrix i₀ j = 1
        have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
        obtain ⟨k, hk⟩ := exists_col_allSelectionMatrix_of_nonempty hS
        have hcol : ∀ j, net.tildeSelectionMatrix j c = allSelectionMatrix T j k := fun j ↦ by
          rw [tildeSelectionMatrix_apply_mid net j hc1 hc2, hk j]
          rcases net.presenceMatrix_eq_zero_or_one i₀ j with h | h
          · have hjS : j ∉ S := fun hj ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj; linarith
            simp only [hjS, ↓reduceIte]; exact h
          · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            simp only [hjS, ↓reduceIte]; exact h
        exact Or.inr ⟨k, hcol, hmatch k hcol⟩
      · exact Or.inl fun j ↦ by
          rw [tildeSelectionMatrix_apply_mid net j hc1 hc2]
          rcases net.presenceMatrix_eq_zero_or_one i₀ j with h | h
          · exact h
          · exact False.elim (hE ⟨j, h⟩)
    · by_cases hT : 0 < T
      · obtain ⟨k, hk⟩ := exists_col_allSelectionMatrix_of_nonempty
          ⟨⟨0, hT⟩, (Finset.mem_univ _ : (⟨0, hT⟩ : Fin T) ∈ Finset.univ)⟩
        have hcol : ∀ j, net.tildeSelectionMatrix j c = allSelectionMatrix T j k := fun j ↦ by
          rw [tildeSelectionMatrix_apply_right net j hc2, hk j]; simp
        exact Or.inr ⟨k, hcol, hmatch k hcol⟩
      · exact Or.inl fun j ↦ False.elim (hT (lt_of_le_of_lt (Nat.zero_le j.1) j.2))

/-- When `T > 0` and every EV is present at least once (`∀ i, ∃ j, E i j = 1`), every column
of `M̃` appears in `M_𝒯` and the corresponding column of `W₂` equals that of `W₃`. -/
theorem exists_col_allSelectionMatrix_of_tildeSelectionMatrix [NeZero T]
    (net : ChargingNetwork N T) (hE : ∀ i : Fin N, ∃ j : Fin T, net.presenceMatrix i j = 1)
    (c : Fin (T + N + 1)) : ∃ k : Fin (2 ^ T - 1),
      (∀ j : Fin T, net.tildeSelectionMatrix j c = allSelectionMatrix T j k) ∧
      (∀ i : Fin N, net.tildeRelaxationRhs i c = net.allSelectionRhs i k) := by
  rcases tildeCol_zero_or_in_allSelection net c with hzero | hmatch
  · exfalso
    by_cases hc1 : c.1 < T
    · have h1 := hzero ⟨c.1, hc1⟩; rw [tildeSelectionMatrix_apply_left net _ hc1] at h1; simp at h1
    · by_cases hc2 : c.1 < T + N
      · obtain ⟨j₀, hj₀⟩ := hE ⟨c.1 - T, by omega⟩
        have h1 := hzero j₀; rw [tildeSelectionMatrix_apply_mid net j₀ hc1 hc2, hj₀] at h1
        exact one_ne_zero h1
      · have h1 := hzero ⟨0, NeZero.pos T⟩; rw [tildeSelectionMatrix_apply_right net _ hc2] at h1
        exact one_ne_zero h1
  · exact hmatch

/-- Image of the primal feasible set `net.feasiblePairs` under `(X, A) ↦ (X, X * A)`. -/
def pxaImageSet (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  {p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ |
    ∃ A : Matrix (Fin N) (Fin T) ℝ, (p.1, A) ∈ net.feasiblePairs ∧ p.2 = p.1 * A}

lemma pxaImageSet_def (net : ChargingNetwork N T) : net.pxaImageSet =
    {p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ |
      ∃ A : Matrix (Fin N) (Fin T) ℝ, (p.1, A) ∈ net.feasiblePairs ∧ p.2 = p.1 * A} := rfl

@[simp, grind =] lemma mem_pxaImageSet_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) : p ∈ net.pxaImageSet ↔
      ∃ A : Matrix (Fin N) (Fin T) ℝ, (p.1, A) ∈ net.feasiblePairs ∧ p.2 = p.1 * A := .rfl

/-- All-subset MISOCP relaxation feasible set `𝒫₃` generated by `(M_𝒯, W₃)`. -/
noncomputable def pxaRelaxationP3 (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  net.pxaFeasiblePairs (allSelectionMatrix T) net.allSelectionRhs

lemma pxaRelaxationP3_def (net : ChargingNetwork N T) :
    net.pxaRelaxationP3 = net.pxaFeasiblePairs (allSelectionMatrix T) net.allSelectionRhs := rfl

@[simp, grind =] lemma mem_pxaRelaxationP3_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) : p ∈ net.pxaRelaxationP3 ↔
      p ∈ net.pxaFeasiblePairs (allSelectionMatrix T) net.allSelectionRhs := .rfl

/-- Reduced MISOCP relaxation feasible set `𝒫₂` generated by `(M̃, W₂)`. -/
noncomputable def pxaRelaxationP2 (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  net.pxaFeasiblePairs net.tildeSelectionMatrix net.tildeRelaxationRhs

lemma pxaRelaxationP2_def (net : ChargingNetwork N T) :
    net.pxaRelaxationP2 = net.pxaFeasiblePairs net.tildeSelectionMatrix net.tildeRelaxationRhs :=
  rfl

@[simp, grind =] lemma mem_pxaRelaxationP2_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) : p ∈ net.pxaRelaxationP2 ↔
      p ∈ net.pxaFeasiblePairs net.tildeSelectionMatrix net.tildeRelaxationRhs := .rfl

/-- Charger-rate MISOCP relaxation feasible set `𝒫₁` generated by `(I_T, r_max • E)`. -/
noncomputable def pxaRelaxationP1 (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  net.pxaFeasiblePairs (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix)

lemma pxaRelaxationP1_def (net : ChargingNetwork N T) : net.pxaRelaxationP1 =
    net.pxaFeasiblePairs (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix) := rfl

@[simp, grind =] lemma mem_pxaRelaxationP1_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) : p ∈ net.pxaRelaxationP1 ↔
      p ∈ net.pxaFeasiblePairs (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix) :=
  .rfl

private lemma mul_le_rhs_of_mem_feasiblePairs (net : ChargingNetwork N T) {K : ℕ}
    (M : Matrix (Fin T) (Fin K) ℝ) (hM0 : ∀ j k, 0 ≤ M j k) (hM1 : ∀ j k, M j k ≤ 1)
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (hp : (X, A) ∈ net.feasiblePairs) (m : Fin 3) (k : Fin K) : ((X * A) * M) m k ≤
      (X * Matrix.of fun i c ↦
        min ((net.presenceMatrix * M) i c * net.rMax) (net.demandMatrix i 2 / net.deltaT)) m k := by
  rw [mem_feasiblePairs_iff] at hp; rcases hp with ⟨hX, ⟨hcr, hcd⟩, _⟩
  rw [mem_chargerConstraint_iff] at hcr; rw [mem_demandConstraint_iff] at hcd
  have hbound : ∀ i : Fin N, ∑ j : Fin T, A i j * M j k ≤
      min ((net.presenceMatrix * M) i k * net.rMax) (net.demandMatrix i 2 / net.deltaT) :=
    fun i ↦ le_min
      ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcr i j).2 (hM0 j k)).trans_eq
        (by rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring))
      ((Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (hM1 j k) (hcd.1 i j)).trans_eq (mul_one _)).trans
        ((le_div_iff₀ net.deltaT_pos).mpr (hcd.2 i)))
  calc ((X * A) * M) m k
      = ∑ i : Fin N, X m i * ∑ j : Fin T, A i j * M j k := by
        simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : Fin N, X m i *
          min ((net.presenceMatrix * M) i k * net.rMax) (net.demandMatrix i 2 / net.deltaT) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hbound i) ((mem_phaseSelectionSet_iff X).mp hX |>.nonneg m i)
    _ = (X * Matrix.of fun i c ↦ min ((net.presenceMatrix * M) i c * net.rMax)
          (net.demandMatrix i 2 / net.deltaT)) m k := by
      simp only [Matrix.mul_apply, Matrix.of_apply]

/-- Every primal feasible pair `(X, A)` maps to `(X, X * A) ∈ net.pxaRelaxationP3`. -/
theorem mul_mem_pxaRelaxationP3_of_mem_feasiblePairs (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (hp : (X, A) ∈ net.feasiblePairs) : (X, X * A) ∈ net.pxaRelaxationP3 := by
  have hP := net.mul_mem_pxaNetworkConstraint_of_mem_networkConstraint
    ((mem_feasiblePairs_iff net (X, A)).mp hp).2.2
  refine ⟨((mem_feasiblePairs_iff net (X, A)).mp hp).1, hP, fun m k ↦ ?_⟩
  simpa [allSelectionRhs_def, demandRateMatrix_def] using
    net.mul_le_rhs_of_mem_feasiblePairs (allSelectionMatrix T)
      (allSelectionMatrix_nonneg T) (allSelectionMatrix_le_one T) hp m k

/-- Inclusion `pxaImageSet ⊆ pxaRelaxationP3`. -/
theorem pxaImageSet_subset_pxaRelaxationP3 (net : ChargingNetwork N T) :
    net.pxaImageSet ⊆ net.pxaRelaxationP3 := by
  rintro ⟨X, P⟩ ⟨A, hp, hP⟩; dsimp only at hp hP; rw [hP]
  exact net.mul_mem_pxaRelaxationP3_of_mem_feasiblePairs hp

/-- The optimal value of the all-subset MISOCP relaxation `P₃` is at most `net.optVal`. -/
theorem pxaOptVal_P3_le_optVal (net : ChargingNetwork N T) :
    net.pxaOptVal (allSelectionMatrix T) net.allSelectionRhs ≤ net.optVal := by
  obtain ⟨⟨X, A⟩, hopt⟩ := net.optimalPairs_nonempty
  rw [net.optVal_eq_chargingObj_of_mem_optimalPairs hopt]
  have hX : IsPhaseSelection X := (mem_phaseSelectionSet_iff X).mp hopt.1.1
  rw [← aggPhaseObj_mul hX A]
  exact net.pxaOptVal_le_aggPhaseObj_of_mem
    (net.mul_mem_pxaRelaxationP3_of_mem_feasiblePairs hopt.1)

private lemma pxaFeasiblePairs_subset_P1_of_basis (net : ChargingNetwork N T) {K : ℕ}
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    (hbasis : ∀ j : Fin T, ∃ c : Fin K,
      (∀ j' : Fin T, M j' c = if j' = j then 1 else 0) ∧
      ∀ i : Fin N, W i c ≤ net.rMax * net.presenceMatrix i j) :
    net.pxaFeasiblePairs M W ⊆ net.pxaRelaxationP1 := by
  rintro ⟨X, P⟩ ⟨hX, hP, hPM⟩; refine ⟨hX, hP, fun m j ↦ ?_⟩
  obtain ⟨c, hcol, hrhs⟩ := hbasis j
  have hleft : (P * (1 : Matrix (Fin T) (Fin T) ℝ)) m j = (P * M) m c := by
    rw [Matrix.mul_one, Matrix.mul_apply]; simp_rw [hcol]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hright : (X * W) m c ≤ (X * (net.rMax • net.presenceMatrix)) m j := by
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrhs i)
      ((mem_phaseSelectionSet_iff X).mp hX |>.nonneg m i)
  exact hleft ▸ (hPM m c).trans hright

/-- Inclusion `pxaRelaxationP3 ⊆ pxaRelaxationP1`. -/
theorem pxaRelaxationP3_subset_pxaRelaxationP1 (net : ChargingNetwork N T) :
    net.pxaRelaxationP3 ⊆ net.pxaRelaxationP1 := by
  refine net.pxaFeasiblePairs_subset_P1_of_basis fun j ↦ ?_
  obtain ⟨k, hk⟩ := exists_col_allSelectionMatrix_of_nonempty (Finset.singleton_nonempty j)
  refine ⟨k, fun j' ↦ by simpa using hk j', fun i ↦ ?_⟩
  rw [allSelectionRhs_apply]
  refine (min_le_left _ _).trans_eq ?_
  rw [Matrix.mul_apply]; simp_rw [hk]
  simp only [Finset.mem_singleton, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Inclusion `pxaRelaxationP2 ⊆ pxaRelaxationP1`. -/
theorem pxaRelaxationP2_subset_pxaRelaxationP1 (net : ChargingNetwork N T) :
    net.pxaRelaxationP2 ⊆ net.pxaRelaxationP1 := by
  refine net.pxaFeasiblePairs_subset_P1_of_basis fun j ↦ ?_
  let c : Fin (T + N + 1) := ⟨j.1, by omega⟩
  have hcol : ∀ j' : Fin T, net.tildeSelectionMatrix j' c = if j' = j then 1 else 0 :=
    fun j' ↦ by rw [tildeSelectionMatrix_apply_left net j' j.2]
  refine ⟨c, hcol, fun i ↦ ?_⟩
  rw [tildeRelaxationRhs_apply]
  refine (min_le_left _ _).trans_eq ?_
  rw [Matrix.mul_apply]; simp_rw [hcol]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Inclusion `pxaRelaxationP3 ⊆ pxaRelaxationP2`. -/
theorem pxaRelaxationP3_subset_pxaRelaxationP2 (net : ChargingNetwork N T) :
    net.pxaRelaxationP3 ⊆ net.pxaRelaxationP2 := by
  rintro ⟨X, P⟩ ⟨hX, hP, hPM⟩; refine ⟨hX, hP, fun m c ↦ ?_⟩
  rcases tildeCol_zero_or_in_allSelection net c with hzero | ⟨k, hcol, hrhs⟩
  · have hleft : (P * net.tildeSelectionMatrix) m c = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, mul_zero]
    rw [hleft, Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((mem_phaseSelectionSet_iff X).mp hX |>.nonneg m i)
        (net.tildeRelaxationRhs_nonneg i c)
  · have hleft : (P * net.tildeSelectionMatrix) m c = (P * allSelectionMatrix T) m k := by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
    have hright : (X * net.tildeRelaxationRhs) m c = (X * net.allSelectionRhs) m k := by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hrhs i]
    rw [hleft, hright]; exact hPM m k

/-- Inclusion `pxaImageSet ⊆ pxaRelaxationP2`. -/
theorem pxaImageSet_subset_pxaRelaxationP2 (net : ChargingNetwork N T) :
    net.pxaImageSet ⊆ net.pxaRelaxationP2 :=
  net.pxaImageSet_subset_pxaRelaxationP3.trans net.pxaRelaxationP3_subset_pxaRelaxationP2

private lemma pxaOptVal_le_of_subset (net : ChargingNetwork N T) {K₁ K₂ : ℕ}
    {M₁ : Matrix (Fin T) (Fin K₁) ℝ} {W₁ : Matrix (Fin N) (Fin K₁) ℝ}
    {M₂ : Matrix (Fin T) (Fin K₂) ℝ} {W₂ : Matrix (Fin N) (Fin K₂) ℝ}
    (hW₂ : ∀ i k, 0 ≤ W₂ i k)
    (hsub : net.pxaFeasiblePairs M₂ W₂ ⊆ net.pxaFeasiblePairs M₁ W₁) :
    net.pxaOptVal M₁ W₁ ≤ net.pxaOptVal M₂ W₂ := by
  obtain ⟨p, hp⟩ := net.pxaOptimalPairs_nonempty M₂ hW₂
  rw [net.pxaOptVal_eq_aggPhaseObj_of_mem_pxaOptimalPairs hp]
  exact net.pxaOptVal_le_aggPhaseObj_of_mem (hsub hp.1)

/-- Optimal value inequality `p₂*(𝒫₁) ≤ p₂*(𝒫₃)`. -/
theorem pxaOptVal_P1_le_P3 (net : ChargingNetwork N T) :
    net.pxaOptVal (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix) ≤
      net.pxaOptVal (allSelectionMatrix T) net.allSelectionRhs :=
  net.pxaOptVal_le_of_subset net.allSelectionRhs_nonneg net.pxaRelaxationP3_subset_pxaRelaxationP1

/-- Optimal value inequality `p₂*(𝒫₁) ≤ p₂*(𝒫₂)`. -/
theorem pxaOptVal_P1_le_P2 (net : ChargingNetwork N T) :
    net.pxaOptVal (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix) ≤
      net.pxaOptVal net.tildeSelectionMatrix net.tildeRelaxationRhs :=
  net.pxaOptVal_le_of_subset net.tildeRelaxationRhs_nonneg
    net.pxaRelaxationP2_subset_pxaRelaxationP1

/-- Optimal value inequality `p₂*(𝒫₂) ≤ p₂*(𝒫₃)`. -/
theorem pxaOptVal_P2_le_P3 (net : ChargingNetwork N T) :
    net.pxaOptVal net.tildeSelectionMatrix net.tildeRelaxationRhs ≤
      net.pxaOptVal (allSelectionMatrix T) net.allSelectionRhs :=
  net.pxaOptVal_le_of_subset net.allSelectionRhs_nonneg net.pxaRelaxationP3_subset_pxaRelaxationP2

end ChargingNetwork

/-! ### Concrete Caltech ACN sample instantiation -/

private lemma caltech_presence_at {i : Fin 5} {j : Fin 3} {a d : ℝ}
    (ha : caltechSampleNetwork.demandMatrix i 0 = a)
    (hd : caltechSampleNetwork.demandMatrix i 1 = d)
    (h0 : a ≤ (j : ℕ) + 1) (h1 : ((j : ℕ) + 1 : ℝ) ≤ a + d) :
    caltechSampleNetwork.presenceMatrix i j = 1 := by
  simp only [ChargingNetwork.presenceMatrix_apply, ha, hd, h0, h1, and_self, ↓reduceIte]

/-- Every EV in `caltechSampleNetwork` is present during at least one time step. -/
theorem caltechSampleNetwork_presenceMatrix_exists_one :
    ∀ i : Fin 5, ∃ j : Fin 3, caltechSampleNetwork.presenceMatrix i j = 1 := by
  intro i; fin_cases i
  · exact ⟨0, caltech_presence_at (a := 1) (d := 2) rfl rfl (by norm_num) (by norm_num)⟩
  · exact ⟨0, caltech_presence_at (a := 1) (d := 3) rfl rfl (by norm_num) (by norm_num)⟩
  · exact ⟨1, caltech_presence_at (a := 2) (d := 2) rfl rfl (by norm_num) (by norm_num)⟩
  · exact ⟨0, caltech_presence_at (a := 1) (d := 1) rfl rfl (by norm_num) (by norm_num)⟩
  · exact ⟨1, caltech_presence_at (a := 2) (d := 1) rfl rfl (by norm_num) (by norm_num)⟩

/-- `caltechSampleNetwork` admits an optimal pair for the all-subset MISOCP relaxation. -/
theorem caltechSampleNetwork_pxaOptimalPairs_nonempty :
    (caltechSampleNetwork.pxaOptimalPairs
      (allSelectionMatrix 3) caltechSampleNetwork.allSelectionRhs).Nonempty :=
  caltechSampleNetwork.pxaOptimalPairs_nonempty (allSelectionMatrix 3)
    caltechSampleNetwork.allSelectionRhs_nonneg

/-- `caltechSampleNetwork` has strictly negative optimal value in the all-subset MISOCP
relaxation. -/
theorem caltechSampleNetwork_pxaOptVal_lt_zero :
    caltechSampleNetwork.pxaOptVal (allSelectionMatrix 3)
      caltechSampleNetwork.allSelectionRhs < 0 :=
  lt_of_le_of_lt caltechSampleNetwork.pxaOptVal_P3_le_optVal caltechSampleNetwork_optVal_lt_zero

/-- `caltechSampleNetwork` admits a two-step PXA outcome for the all-subset MISOCP relaxation. -/
theorem caltechSampleNetwork_exists_isPXAOutcome :
    ∃ X A, caltechSampleNetwork.IsPXAOutcome
      (allSelectionMatrix 3) caltechSampleNetwork.allSelectionRhs X A :=
  caltechSampleNetwork.exists_isPXAOutcome (allSelectionMatrix 3)
    caltechSampleNetwork.allSelectionRhs_nonneg

end Papers.arxiv_2205_10499
