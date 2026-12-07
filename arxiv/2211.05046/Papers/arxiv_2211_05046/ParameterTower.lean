module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v3), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import «Papers».arxiv_2211_05046.CantorDimension

/-!
# Coherent Parameter Tower, Small Shear Estimates, and Shell Escape

This module formalizes Section 3.4 (Proposition 3.3 `\label{epsss}`, Equations (3.9)–(3.10)
`\label{eps}`, `\label{forprop}`, Remark 3.1) and the finite-shear shell-escape estimate underlying
Equation (4.5) (`\label{proper}`) of `arXiv:2211.05046v3`.

Specifically, we provide:
1. Finite iterated holomorphic shear compositions `Papers.arxiv_2211_05046.iterShearRange`
   representing $f_n \circ \cdots \circ f_j$ on $\mathbb{C}^2$.
2. The coherent parameter-tower predicate `Papers.arxiv_2211_05046.IsOrevkovTower` bundling the
   interleaved choice order $a_1, \varepsilon_1, R_1, \delta_1, a_2, \varepsilon_2, R_2, \delta_2,
   \dots$ together with `IsGenericPrefix`, `HasPoleDiskDecomp`, `HasPairOfPantsStep`, compact
   embedding stability radii $\delta_n$, and smallness of shears (Eq. 3.9).
3. Existence of a coherent tower (`Papers.arxiv_2211_05046.exists_orevkovTower`) and
   Proposition 3.3 (`Papers.arxiv_2211_05046.exists_parameters_prop_epsss`).
4. Inductive shear-composition displacement bounds (Eq. 3.10,
   `Papers.arxiv_2211_05046.IsOrevkovTower.norm_iterShearRange_sub_self_lt`) and shell-escape
   lower bounds on $K_n \setminus K_{n-1}$
   (`Papers.arxiv_2211_05046.IsOrevkovTower.tail_shell_lower_bound`).

## Main declarations

* `Papers.arxiv_2211_05046.iterShearRange`,
  `Papers.arxiv_2211_05046.gammaAffineHol_eq_iterShearRange`.
* `Papers.arxiv_2211_05046.IsOrevkovTower`, `Papers.arxiv_2211_05046.exists_orevkovTower`,
  `Papers.arxiv_2211_05046.exists_parameters_prop_epsss`.
* `Papers.arxiv_2211_05046.IsOrevkovTower.mem_openThickening_and_norm_iterShearRange_sub_self_le`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.norm_iterShearRange_sub_self_lt`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.tail_shell_lower_bound`.

## Source correspondence

* Section 3.4, Proposition 3.3 (`\label{epsss}`), Eq. (3.9) (`\label{eps}`), Remark 3.1
  (`main.tex` lines 412–469): `IsOrevkovTower`, `exists_orevkovTower`,
  `exists_parameters_prop_epsss`.
* Section 3.4, Eq. (3.10) (`\label{forprop}`, lines 426–447): `iterShearRange`,
  `IsOrevkovTower.mem_openThickening_and_norm_iterShearRange_sub_self_le`,
  `IsOrevkovTower.norm_iterShearRange_sub_self_lt`.
* Section 4.2, Eq. (4.5) (`\label{proper}`, lines 557–584):
  `IsOrevkovTower.gammaAffineHol_notMem_bidiskB_sub_two`,
  `IsOrevkovTower.tail_shell_lower_bound`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Manifold OnePoint

namespace Papers.arxiv_2211_05046

/-! ### 1. Finite iterated holomorphic shear ranges `f_n ∘ ... ∘ f_j` -/

/-- Finite iterated holomorphic shear composition $f_n \circ \cdots \circ f_j$ on
`EuclideanSpace ℂ (Fin 2)` (acting as the identity for indices `n < j`). -/
noncomputable def iterShearRange (ε : ℕ → ℝ) (a : ℕ → ℂ) (j : ℕ) :
    ℕ → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)
  | 0 => id
  | n + 1 => fun v ↦
      if j ≤ n + 1 then shearHol ε a (n + 1) (iterShearRange ε a j n v) else v

/-- Definitional unfolding of `iterShearRange`. -/
theorem iterShearRange_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (j n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    iterShearRange ε a j n v = match n with
      | 0 => v
      | m + 1 => if j ≤ m + 1 then shearHol ε a (m + 1) (iterShearRange ε a j m v) else v := by
  cases n <;> rfl

@[simp, grind =]
theorem iterShearRange_zero (ε : ℕ → ℝ) (a : ℕ → ℂ) (j : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    iterShearRange ε a j 0 v = v :=
  rfl

/-- For `n < j`, `iterShearRange ε a j n` acts as the identity. -/
theorem iterShearRange_of_lt (ε : ℕ → ℝ) (a : ℕ → ℂ) {j n : ℕ} (h : n < j)
    (v : EuclideanSpace ℂ (Fin 2)) :
    iterShearRange ε a j n v = v := by
  cases n with
  | zero => rfl
  | succ m => simp [iterShearRange, Nat.not_le.mpr h]

/-- Step-`(n + 1)` recurrence `f_{n+1}(iterShearRange ε a j n v)` whenever `j ≤ n + 1`. -/
theorem iterShearRange_succ_of_le (ε : ℕ → ℝ) (a : ℕ → ℂ) {j n : ℕ} (h : j ≤ n + 1)
    (v : EuclideanSpace ℂ (Fin 2)) :
    iterShearRange ε a j (n + 1) v = shearHol ε a (n + 1) (iterShearRange ε a j n v) := by
  simp [iterShearRange, h]

/-- Factoring `gammaAffineHol ε a n z` (`k ≤ n`) through `gammaAffineHol ε a k z` and
`iterShearRange ε a (k + 1) n`. -/
theorem gammaAffineHol_eq_iterShearRange (ε : ℕ → ℝ) (a : ℕ → ℂ) {k n : ℕ} (hkn : k ≤ n)
    (z : ℂ) :
    gammaAffineHol ε a n z = iterShearRange ε a (k + 1) n (gammaAffineHol ε a k z) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    rfl
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hkn with hkm | rfl
    · rw [gammaAffineHol_succ, ih hkm,
        iterShearRange_succ_of_le ε a (Nat.succ_le_succ hkm)]
    · rw [iterShearRange_of_lt ε a (Nat.lt_succ_self (m + 1))]

/-! ### 2. Coherent parameter-tower predicate `IsOrevkovTower` -/

/-- Coherent parameter tower `(ε, a, R, δ)` satisfying every inductive constraint in Sections 2.3
and 3.1–3.4 of `arXiv:2211.05046v3`. -/
def IsOrevkovTower (ε : ℕ → ℝ) (a : ℕ → ℂ) (R δ : ℕ → ℝ) : Prop :=
  R 0 = 0 ∧
  δ 0 = 1 / 4 ∧
  (∀ n : ℕ, R n + 1 ≤ R (n + 1)) ∧
  (∀ n : ℕ, 0 < δ n ∧ δ (n + 1) < δ n) ∧
  (∀ n : ℕ, Real.sqrt 2 * R n + 1 / 2 < ‖a (n + 1)‖) ∧
  (∀ N : ℕ, IsGenericPrefix N ε a) ∧
  (∀ (n : ℕ) (hn1 : 1 ≤ n),
    ∀ hgen : IsGenericPrefix n ε a, HasPoleDiskDecomp hgen hn1 le_rfl R) ∧
  (∀ (n : ℕ) (hn1 : 1 ≤ n),
    ∀ hgen : IsGenericPrefix (n + 1) ε a, HasPairOfPantsStep hgen hn1 le_rfl R) ∧
  (∀ n : ℕ, 1 ≤ n →
    ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
      DifferentiableOn ℂ h (interior (OnePoint.some ⁻¹' compactK ε a R n)) →
      (∀ z ∈ interior (OnePoint.some ⁻¹' compactK ε a R n),
        ‖h z - gammaAffineHol ε a n z‖ ≤ δ n) →
      (∀ z ∈ OnePoint.some ⁻¹' compactK ε a R (n - 1), deriv h z ≠ 0) ∧
      Set.InjOn h (OnePoint.some ⁻¹' compactK ε a R (n - 1)) ∧
      Topology.IsEmbedding ((OnePoint.some ⁻¹' compactK ε a R (n - 1)).domRestrict h)) ∧
  (∀ j n : ℕ, j < n → ∀ v ∈ closure (openThickening (bidiskB R j) (1 / 2)),
    v ∉ shearPolarSet a n ∧ ‖shearHol ε a n v - v‖ < δ j / (2 : ℝ) ^ (j + n))

/-- Definitional unfolding of `IsOrevkovTower`. -/
theorem isOrevkovTower_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (R δ : ℕ → ℝ) :
    IsOrevkovTower ε a R δ ↔
      R 0 = 0 ∧
      δ 0 = 1 / 4 ∧
      (∀ n : ℕ, R n + 1 ≤ R (n + 1)) ∧
      (∀ n : ℕ, 0 < δ n ∧ δ (n + 1) < δ n) ∧
      (∀ n : ℕ, Real.sqrt 2 * R n + 1 / 2 < ‖a (n + 1)‖) ∧
      (∀ N : ℕ, IsGenericPrefix N ε a) ∧
      (∀ (n : ℕ) (hn1 : 1 ≤ n),
        ∀ hgen : IsGenericPrefix n ε a, HasPoleDiskDecomp hgen hn1 le_rfl R) ∧
      (∀ (n : ℕ) (hn1 : 1 ≤ n),
        ∀ hgen : IsGenericPrefix (n + 1) ε a, HasPairOfPantsStep hgen hn1 le_rfl R) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
          DifferentiableOn ℂ h (interior (OnePoint.some ⁻¹' compactK ε a R n)) →
          (∀ z ∈ interior (OnePoint.some ⁻¹' compactK ε a R n),
            ‖h z - gammaAffineHol ε a n z‖ ≤ δ n) →
          (∀ z ∈ OnePoint.some ⁻¹' compactK ε a R (n - 1), deriv h z ≠ 0) ∧
          Set.InjOn h (OnePoint.some ⁻¹' compactK ε a R (n - 1)) ∧
          Topology.IsEmbedding ((OnePoint.some ⁻¹' compactK ε a R (n - 1)).domRestrict h)) ∧
      (∀ j n : ℕ, j < n → ∀ v ∈ closure (openThickening (bidiskB R j) (1 / 2)),
        v ∉ shearPolarSet a n ∧ ‖shearHol ε a n v - v‖ < δ j / (2 : ℝ) ^ (j + n)) :=
  Iff.rfl

namespace IsOrevkovTower

variable {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}

/-- Prefix genericity extracted from `IsOrevkovTower`. -/
theorem generic (hT : IsOrevkovTower ε a R δ) (N : ℕ) : IsGenericPrefix N ε a :=
  hT.2.2.2.2.2.1 N

/-- Step-`n` pole-disk decomposition extracted from `IsOrevkovTower`. -/
theorem poleDiskDecomp (hT : IsOrevkovTower ε a R δ) {n : ℕ} (hn1 : 1 ≤ n) :
    HasPoleDiskDecomp (hT.generic n) hn1 le_rfl R :=
  hT.2.2.2.2.2.2.1 n hn1 (hT.generic n)

/-- Step-`(n → n + 1)` pair-of-pants monotonicity extracted from `IsOrevkovTower`. -/
theorem pairOfPants (hT : IsOrevkovTower ε a R δ) {n : ℕ} (hn1 : 1 ≤ n) :
    HasPairOfPantsStep (hT.generic (n + 1)) hn1 le_rfl R :=
  hT.2.2.2.2.2.2.2.1 n hn1 (hT.generic (n + 1))

/-- Lower bound `(n : ℝ) ≤ R n` for all `n : ℕ`. -/
theorem nat_cast_le_R (hT : IsOrevkovTower ε a R δ) (n : ℕ) : (n : ℝ) ≤ R n := by
  induction n with
  | zero => simp [hT.1]
  | succ m ih =>
    push_cast
    linarith [hT.2.2.1 m]

/-- Nonnegativity `0 ≤ R n` for all `n : ℕ`. -/
theorem R_nonneg (hT : IsOrevkovTower ε a R δ) (n : ℕ) : 0 ≤ R n :=
  (Nat.cast_nonneg n).trans (hT.nat_cast_le_R n)

/-- Monotonicity `j ≤ k → R j ≤ R k`. -/
theorem R_mono (hT : IsOrevkovTower ε a R δ) : Monotone R :=
  monotone_nat_of_le_succ fun n ↦ by linarith [hT.2.2.1 n]

/-- Divergence `R n → +∞` as `n → ∞`. -/
theorem tendsto_R_atTop (hT : IsOrevkovTower ε a R δ) : Tendsto R atTop atTop :=
  tendsto_atTop_mono hT.nat_cast_le_R tendsto_natCast_atTop_atTop

/-- Stepwise gap `R j + 1 ≤ R k` whenever `j < k`. -/
theorem R_add_one_le_of_lt (hT : IsOrevkovTower ε a R δ) {j k : ℕ} (hjk : j < k) :
    R j + 1 ≤ R k := by
  have hle : j + 1 ≤ k := hjk
  linarith [hT.2.2.1 j, hT.R_mono hle]

/-- Antitonicity `j ≤ k → δ k ≤ δ j`. -/
theorem delta_anti (hT : IsOrevkovTower ε a R δ) : Antitone δ :=
  antitone_nat_of_succ_le fun n ↦ (hT.2.2.2.1 n).2.le

/-- Positivity `0 < δ n` for all `n : ℕ`. -/
theorem delta_pos (hT : IsOrevkovTower ε a R δ) (n : ℕ) : 0 < δ n :=
  (hT.2.2.2.1 n).1

/-- Upper bound `δ n ≤ 1 / 4` for all `n : ℕ`. -/
theorem delta_le_quarter (hT : IsOrevkovTower ε a R δ) (n : ℕ) : δ n ≤ 1 / 4 := by
  calc
    δ n ≤ δ 0 := hT.delta_anti (Nat.zero_le n)
    _ = 1 / 4 := hT.2.1

end IsOrevkovTower

/-! ### 3. Inductive construction of a coherent tower (`Proposition 3.3` & `Remark 3.1`) -/

private lemma compact_preimage_some_of_notMem_infty {K : Set (OnePoint ℂ)}
    (hK : IsCompact K) (hinf : (∞ : OnePoint ℂ) ∉ K) :
    IsCompact (OnePoint.some ⁻¹' K) := by
  rw [OnePoint.isOpenEmbedding_coe.toIsEmbedding.isCompact_iff]
  have himg : OnePoint.some '' (OnePoint.some ⁻¹' K) = K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hinf (h ▸ hz))
      exact ⟨w, hz, rfl⟩
  rwa [himg]

private lemma exists_stability_delta_for_compactK {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N)
    (hsub_K : compactK ε a R (n - 1) ⊆ interior (compactK ε a R n))
    {δ_bound : ℝ} (hδ_bound : 0 < δ_bound) :
    ∃ δ_next : ℝ, 0 < δ_next ∧ δ_next < δ_bound ∧
      ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
        DifferentiableOn ℂ h (interior (OnePoint.some ⁻¹' compactK ε a R n)) →
        (∀ z ∈ interior (OnePoint.some ⁻¹' compactK ε a R n),
          ‖h z - gammaAffineHol ε a n z‖ ≤ δ_next) →
        (∀ z ∈ OnePoint.some ⁻¹' compactK ε a R (n - 1), deriv h z ≠ 0) ∧
        Set.InjOn h (OnePoint.some ⁻¹' compactK ε a R (n - 1)) ∧
        Topology.IsEmbedding ((OnePoint.some ⁻¹' compactK ε a R (n - 1)).domRestrict h) := by
  have hK_prev : IsCompact (OnePoint.some ⁻¹' compactK ε a R (n - 1)) :=
    compact_preimage_some_of_notMem_infty (isCompact_compactK hgen (by omega) R)
      (infty_notMem_compactK ε a R (n - 1))
  have hsub : OnePoint.some ⁻¹' compactK ε a R (n - 1) ⊆
      interior (OnePoint.some ⁻¹' compactK ε a R n) :=
    (Set.preimage_mono hsub_K).trans (preimage_interior_subset_interior_preimage
      OnePoint.continuous_coe)
  have hint_sub : interior (OnePoint.some ⁻¹' compactK ε a R n) ⊆
      affineDomain (gammaRegularOpens hgen hn) :=
    interior_subset.trans (Set.preimage_mono (compactK_subset_gammaRegular hgen hn R))
  have hprev_sub : OnePoint.some ⁻¹' compactK ε a R (n - 1) ⊆
      affineDomain (gammaRegularOpens hgen hn) :=
    hsub.trans hint_sub
  exact exists_embedding_stability_delta hK_prev hsub
    ((differentiableOn_gammaAffineHol hgen hn).mono hint_sub)
    ((injOn_gammaAffineHol hgen hn).mono hprev_sub)
    (fun z hz ↦ deriv_gammaAffineHol_ne_zero hgen hn z (hprev_sub hz)) hδ_bound

private def ValidTowerPrefix (N : ℕ) (ε : ℕ → ℝ) (a : ℕ → ℂ) (R δ : ℕ → ℝ) : Prop :=
  1 ≤ N ∧
  R 0 = 0 ∧
  δ 0 = 1 / 4 ∧
  (∀ n < N, R n + 1 ≤ R (n + 1)) ∧
  (∀ n ≤ N, 0 < δ n) ∧
  (∀ n < N, δ (n + 1) < δ n) ∧
  (∀ n < N, Real.sqrt 2 * R n + 1 / 2 < ‖a (n + 1)‖) ∧
  IsGenericPrefix N ε a ∧
  (∀ (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ N),
    ∀ hgen : IsGenericPrefix N ε a, HasPoleDiskDecomp hgen hn1 hn R) ∧
  (∀ (n : ℕ) (hn1 : 1 ≤ n) (hn : n + 1 ≤ N),
    ∀ hgen : IsGenericPrefix N ε a, HasPairOfPantsStep hgen hn1 hn R) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ N →
    ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
      DifferentiableOn ℂ h (interior (OnePoint.some ⁻¹' compactK ε a R n)) →
      (∀ z ∈ interior (OnePoint.some ⁻¹' compactK ε a R n),
        ‖h z - gammaAffineHol ε a n z‖ ≤ δ n) →
      (∀ z ∈ OnePoint.some ⁻¹' compactK ε a R (n - 1), deriv h z ≠ 0) ∧
      Set.InjOn h (OnePoint.some ⁻¹' compactK ε a R (n - 1)) ∧
      Topology.IsEmbedding ((OnePoint.some ⁻¹' compactK ε a R (n - 1)).domRestrict h)) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ N →
    ∀ v ∈ closure (openThickening (bidiskB R (n - 1)) (1 / 2)),
      v ∉ shearPolarSet a n ∧ ‖shearHol ε a n v - v‖ < δ (n - 1) / (2 : ℝ) ^ (2 * (n - 1) + 1))

private lemma exists_validTowerPrefix_one :
    ∃ q : (ℕ → ℝ) × (ℕ → ℂ) × (ℕ → ℝ) × (ℕ → ℝ), ValidTowerPrefix 1 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let R₀ : ℕ → ℝ := fun _ ↦ 0
  let δ₀ : ℕ → ℝ := fun _ ↦ 1 / 4
  let a : ℕ → ℂ := fun _ ↦ (1 : ℂ)
  let ε₁ : ℝ := 1 / 32
  let ε : ℕ → ℝ := fun _ ↦ ε₁
  have hε₁_pos : 0 < ε₁ := by norm_num [ε₁]
  have hgen₁ : IsGenericPrefix 1 ε a := isGenericPrefix_one hε₁_pos
  obtain ⟨R_thresh, haR, hD_thresh⟩ := exists_radius_hasPoleDiskDecomp hgen₁ le_rfl le_rfl
  let R : ℕ → ℝ := Function.update R₀ 1 (max R_thresh 1)
  have hR0 : R 0 = 0 := by simp [R, R₀]
  have hR1 : R 1 = max R_thresh 1 := by simp [R]
  have hD₁ : HasPoleDiskDecomp hgen₁ le_rfl le_rfl R :=
    hD_thresh R (by rw [hR1]; exact le_max_left _ _)
  have hsub₁ : compactK ε a R 0 ⊆ interior (compactK ε a R 1) := by
    rw [compactK_zero]
    exact Set.empty_subset _
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hstab₁⟩ :=
    exists_stability_delta_for_compactK hgen₁ le_rfl le_rfl hsub₁ (by norm_num : (0 : ℝ) < 1 / 4)
  let δ : ℕ → ℝ := Function.update δ₀ 1 δ₁
  have hδ0 : δ 0 = 1 / 4 := by simp [δ, δ₀]
  have hδ1 : δ 1 = δ₁ := by simp [δ]
  have hV : ValidTowerPrefix 1 ε a R δ := by
    refine ⟨le_rfl, hR0, hδ0, ?_, ?_, ?_, ?_, hgen₁, ?_, ?_, ?_, ?_⟩
    · intro n hn
      obtain rfl : n = 0 := by omega
      rw [hR0, hR1]
      linarith [le_max_right R_thresh 1]
    · intro n hn
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · rw [hδ0]; norm_num
      · rw [hδ1]; exact hδ₁_pos
    · intro n hn
      obtain rfl : n = 0 := by omega
      rwa [hδ0, hδ1]
    · intro n hn
      obtain rfl : n = 0 := by omega
      rw [hR0]
      norm_num [a]
    · intro n hn1 hn hgen
      obtain rfl : n = 1 := by omega
      exact (hasPoleDiskDecomp_congr_prefix hgen₁ hgen le_rfl le_rfl hn
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rfl).mp hD₁
    · intro n _ hn
      omega
    · intro n hn1 hn
      obtain rfl : n = 1 := by omega
      simpa [hδ1] using hstab₁
    · intro n hn1 hn v hv
      obtain rfl : n = 1 := by omega
      have hv' : v ∈ closure (openThickening (bidiskB R 0) (1 / 2)) := hv
      have ha_gt : R 0 + 1 / 2 < ‖a 1‖ := by rw [hR0]; norm_num [a]
      obtain ⟨hnot_pol, hnorm_le⟩ :=
        norm_shearHol_sub_self_le_of_mem_closure_openThickening_bidiskB ε ha_gt hv'
      refine ⟨hnot_pol, hnorm_le.trans_lt ?_⟩
      change |ε 1| / (‖a 1‖ - (R 0 + 1 / 2)) < δ 0 / (2 : ℝ) ^ (2 * 0 + 1)
      rw [hR0, hδ0]
      norm_num [a, ε, ε₁]
  exact ⟨(ε, a, R, δ), hV⟩

private lemma validTowerPrefix_succ {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}
    (hV : ValidTowerPrefix N ε a R δ) :
    ∃ a_next : ℂ, ∃ ε_next R_next δ_next : ℝ,
      ValidTowerPrefix (N + 1) (Function.update ε (N + 1) ε_next)
        (Function.update a (N + 1) a_next) (Function.update R (N + 1) R_next)
        (Function.update δ (N + 1) δ_next) := by
  obtain ⟨hN1, hR0, hδ0, hR_step, hδ_pos, hδ_dec, ha_gt, hgenN, hD_all, hP_all, hstab_all,
    hshr_all⟩ := hV
  have hR_nonneg : ∀ k ≤ N, 0 ≤ R k := by
    intro k hk
    induction k with
    | zero => exact hR0.symm.le
    | succ m ih =>
      have hm := ih (by omega)
      linarith [hR_step m (by omega)]
  obtain ⟨B, hB⟩ := finite_bad_next_param hN1 hgenN
  let c₀ : ℂ := ((Real.sqrt 2 * R N + 2 : ℝ) : ℂ)
  obtain ⟨a_next, ha_close, ha_notB⟩ :=
    ComplexRatMap.exists_norm_sub_lt_and_notMem c₀ (by norm_num : (0 : ℝ) < 1 / 2) B
  have hc₀_nonneg : 0 ≤ Real.sqrt 2 * R N + 2 := by
    have := hR_nonneg N le_rfl
    positivity
  have hc₀_norm : ‖c₀‖ = Real.sqrt 2 * R N + 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₀_nonneg]
  have ha_sqrt_gt : Real.sqrt 2 * R N + 1 / 2 < ‖a_next‖ := by
    have htri : ‖c₀‖ - ‖a_next‖ ≤ ‖c₀ - a_next‖ := norm_sub_norm_le c₀ a_next
    rw [norm_sub_rev] at htri
    linarith
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ha_R_half : R N + 1 / 2 < ‖a_next‖ := by
    have hmul : 1 * R N ≤ Real.sqrt 2 * R N := mul_le_mul_of_nonneg_right h1_le_sqrt2
      (hR_nonneg N le_rfl)
    linarith
  have ha_R_lt : R N < ‖a_next‖ := by linarith
  have hδN_pos : 0 < δ N := hδ_pos N le_rfl
  let ε_next : ℝ := (‖a_next‖ - (R N + 1 / 2)) * (δ N / (2 : ℝ) ^ (2 * N + 1)) / 2
  have hε_next_pos : 0 < ε_next := by
    have hsub_pos : 0 < ‖a_next‖ - (R N + 1 / 2) := sub_pos.mpr ha_R_half
    positivity
  let ε' := Function.update ε (N + 1) ε_next
  let a' := Function.update a (N + 1) a_next
  have hε'_eq : ∀ j, 1 ≤ j → j ≤ N → ε' j = ε j := fun j _ hj ↦
    Function.update_of_ne (by omega) _ _
  have ha'_eq : ∀ j, 1 ≤ j → j ≤ N → a' j = a j := fun j _ hj ↦
    Function.update_of_ne (by omega) _ _
  have hgen_next : IsGenericPrefix (N + 1) ε' a' := hB a_next ha_notB ε_next hε_next_pos
  have hDN' : HasPoleDiskDecomp hgen_next hN1 (Nat.le_succ N) R :=
    (hasPoleDiskDecomp_congr_prefix hgenN hgen_next hN1 le_rfl (Nat.le_succ N)
      (fun j hj1 hj ↦ (hε'_eq j hj1 hj).symm)
      (fun j hj1 hj ↦ (ha'_eq j hj1 hj).symm) rfl).mp (hD_all N hN1 le_rfl hgenN)
  have ha'_next_gt : R N < ‖a' (N + 1)‖ := by simpa [a'] using ha_R_lt
  obtain ⟨R_next, hR_next_lb, hmono_next⟩ :=
    exists_radius_prop_monotone hgen_next hN1 le_rfl hDN' ha'_next_gt
  let R' := Function.update R (N + 1) R_next
  have hR'_N : R' N = R N := Function.update_of_ne (by omega) _ _
  have hR'_succ : R' (N + 1) = R_next := Function.update_self _ _ _
  obtain ⟨hD_succ, hP_succ⟩ := hmono_next R' hR'_N hR'_succ.ge
  have hK_sub_succ : compactK ε' a' R' N ⊆ interior (compactK ε' a' R' (N + 1)) :=
    ((hasPairOfPantsStep_def hgen_next hN1 le_rfl R').mp hP_succ).2.2.1.subset
  obtain ⟨δ_next, hδ_next_pos, hδ_next_lt, hstab_succ⟩ :=
    exists_stability_delta_for_compactK hgen_next (by omega : 1 ≤ N + 1) le_rfl hK_sub_succ hδN_pos
  let δ' := Function.update δ (N + 1) δ_next
  have hR'_le : ∀ j ≤ N, R' j = R j := fun j hj ↦ Function.update_of_ne (by omega) _ _
  have hδ'_le : ∀ j ≤ N, δ' j = δ j := fun j hj ↦ Function.update_of_ne (by omega) _ _
  have hε'_le : ∀ j ≤ N, ε' j = ε j := fun j hj ↦ Function.update_of_ne (by omega) _ _
  have ha'_le : ∀ j ≤ N, a' j = a j := fun j hj ↦ Function.update_of_ne (by omega) _ _
  refine ⟨a_next, ε_next, R_next, δ_next, ?_⟩
  change ValidTowerPrefix (N + 1) ε' a' R' δ'
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, hgen_next, ?_, ?_, ?_, ?_⟩
  · simpa [R'] using hR0
  · simpa [δ'] using hδ0
  · intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | hn_eq
    · rw [hR'_le n (by omega), hR'_le (n + 1) (by omega)]
      exact hR_step n hlt
    · rw [hn_eq, hR'_N, hR'_succ]
      exact (le_max_left (R N + 1) _).trans hR_next_lb
  · intro n hn
    rcases Nat.le_succ_iff.mp hn with hle | hn_eq
    · rw [hδ'_le n hle]
      exact hδ_pos n hle
    · obtain rfl : n = N + 1 := hn_eq
      simpa [δ'] using hδ_next_pos
  · intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | hn_eq
    · rw [hδ'_le n (by omega), hδ'_le (n + 1) (by omega)]
      exact hδ_dec n hlt
    · rw [hn_eq, hδ'_le N le_rfl]
      simpa [δ'] using hδ_next_lt
  · intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | hn_eq
    · rw [hR'_le n (by omega), ha'_le (n + 1) (by omega)]
      exact ha_gt n hlt
    · rw [hn_eq, hR'_N]
      simpa [a'] using ha_sqrt_gt
  · intro n hn1 hn hgen'
    rcases Nat.le_succ_iff.mp hn with hle | hn_eq
    · exact (hasPoleDiskDecomp_congr_prefix hgenN hgen' hn1 hle hn
        (fun j hj1 hj ↦ (hε'_le j (hj.trans hle)).symm)
        (fun j hj1 hj ↦ (ha'_le j (hj.trans hle)).symm)
        (hR'_le n hle).symm).mp (hD_all n hn1 hle hgenN)
    · obtain rfl : n = N + 1 := hn_eq
      exact (hasPoleDiskDecomp_congr_prefix hgen_next hgen' hn1 le_rfl hn
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rfl).mp hD_succ
  · intro n hn1 hn hgen'
    rcases Nat.le_succ_iff.mp hn with hle | h_eq
    · exact (hasPairOfPantsStep_congr_prefix hgenN hgen' hn1 hle hn
        (fun j hj1 hj ↦ (hε'_le j (hj.trans hle)).symm)
        (fun j hj1 hj ↦ (ha'_le j (hj.trans hle)).symm)
        (hR'_le n (by omega)).symm (hR'_le (n + 1) hle).symm).mp (hP_all n hn1 hle hgenN)
    · obtain rfl : n = N := Nat.succ.inj h_eq
      exact (hasPairOfPantsStep_congr_prefix hgen_next hgen' hn1 le_rfl hn
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rfl rfl).mp hP_succ
  · intro n hn1 hn h hdiff hbound
    rcases Nat.le_succ_iff.mp hn with hle | hn_eq
    · have hK_eq : compactK ε' a' R' n = compactK ε a R n :=
        compactK_congr_prefix (fun j hj1 hj ↦ hε'_eq j hj1 (hj.trans hle))
          (fun j hj1 hj ↦ ha'_eq j hj1 (hj.trans hle)) (hR'_le n hle)
      have hK_prev_eq : compactK ε' a' R' (n - 1) = compactK ε a R (n - 1) :=
        compactK_congr_prefix (fun j hj1 hj ↦ hε'_eq j hj1 (by omega))
          (fun j hj1 hj ↦ ha'_eq j hj1 (by omega)) (hR'_le (n - 1) (by omega))
      have hgam_eq : gammaAffineHol ε' a' n = gammaAffineHol ε a n := funext fun z ↦
        gammaAffineHol_congr_prefix (fun j hj1 hj ↦ hε'_eq j hj1 (hj.trans hle))
          (fun j hj1 hj ↦ ha'_eq j hj1 (hj.trans hle)) z
      rw [hK_eq] at hdiff hbound
      rw [hgam_eq, hδ'_le n hle] at hbound
      rw [hK_prev_eq]
      exact hstab_all n hn1 hle h hdiff hbound
    · obtain rfl : n = N + 1 := hn_eq
      have hδ'_succ : δ' (N + 1) = δ_next := Function.update_self _ _ _
      rw [hδ'_succ] at hbound
      exact hstab_succ h hdiff hbound
  · intro n hn1 hn v hv
    rcases Nat.le_succ_iff.mp hn with hle | hn_eq
    · have hRn1 : R' (n - 1) = R (n - 1) := hR'_le (n - 1) (by omega)
      have hdn1 : δ' (n - 1) = δ (n - 1) := hδ'_le (n - 1) (by omega)
      have hεn : ε' n = ε n := hε'_le n hle
      have han : a' n = a n := ha'_le n hle
      have hv' : v ∈ closure (openThickening (bidiskB R (n - 1)) (1 / 2)) := by
        simpa [bidiskB_def, hRn1] using hv
      obtain ⟨hnot_pol, hnorm_lt⟩ := hshr_all n hn1 hle v hv'
      refine ⟨?_, ?_⟩
      · simpa [shearPolarSet_def, han] using hnot_pol
      · rwa [shearHol_congr_step hεn han v, hdn1]
    · obtain rfl : n = N + 1 := hn_eq
      have hv' : v ∈ closure (openThickening (bidiskB R N) (1 / 2)) := by
        simpa [bidiskB_def, hR'_N] using hv
      have ha_gt' : R N + 1 / 2 < ‖a' (N + 1)‖ := by simpa [a'] using ha_R_half
      obtain ⟨hnot_pol, hnorm_le⟩ :=
        norm_shearHol_sub_self_le_of_mem_closure_openThickening_bidiskB ε' ha_gt' hv'
      refine ⟨hnot_pol, hnorm_le.trans_lt ?_⟩
      have hε_abs : |ε' (N + 1)| = ε_next := by
        simpa [ε'] using abs_of_pos hε_next_pos
      have ha_eq' : a' (N + 1) = a_next := Function.update_self _ _ _
      rw [show (N + 1) - 1 = N by omega, hε_abs, ha_eq', hδ'_le N le_rfl]
      have hden : 0 < ‖a_next‖ - (R N + 1 / 2) := sub_pos.mpr ha_R_half
      have heq : ε_next / (‖a_next‖ - (R N + 1 / 2)) = (δ N / (2 : ℝ) ^ (2 * N + 1)) / 2 := by
        dsimp only [ε_next]
        field_simp [hden.ne']
        exact div_self (by linarith)
      rw [heq]
      exact half_lt_self (div_pos hδN_pos (by positivity))

/-- **Existence of a coherent Orevkov–Di Salvo parameter tower** (Section 3.4, Remark 3.1,
Proposition 3.3 `\label{epsss}`): there exist sequences `ε, a, R, δ` satisfying `IsOrevkovTower`. -/
theorem exists_orevkovTower :
    ∃ (ε : ℕ → ℝ) (a : ℕ → ℂ) (R δ : ℕ → ℝ), IsOrevkovTower ε a R δ := by
  classical
  let State (N : ℕ) :=
    { q : (ℕ → ℝ) × (ℕ → ℂ) × (ℕ → ℝ) × (ℕ → ℝ) //
      ValidTowerPrefix (N + 1) q.1 q.2.1 q.2.2.1 q.2.2.2 }
  let base : State 0 :=
    ⟨Classical.choose exists_validTowerPrefix_one,
      Classical.choose_spec exists_validTowerPrefix_one⟩
  let step : ∀ N : ℕ, State N → State (N + 1) := fun N s ↦
    let hex := validTowerPrefix_succ s.2
    let a_next := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let ε_next := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let R_next := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let δ_next := Classical.choose h3
    ⟨(Function.update s.1.1 (N + 2) ε_next,
      Function.update s.1.2.1 (N + 2) a_next,
      Function.update s.1.2.2.1 (N + 2) R_next,
      Function.update s.1.2.2.2 (N + 2) δ_next),
      Classical.choose_spec h3⟩
  let seq : ∀ N : ℕ, State N := fun N ↦ Nat.rec base step N
  have hagree_succ : ∀ N : ℕ, ∀ j ≤ N + 1,
      (seq (N + 1)).1.1 j = (seq N).1.1 j ∧
      (seq (N + 1)).1.2.1 j = (seq N).1.2.1 j ∧
      (seq (N + 1)).1.2.2.1 j = (seq N).1.2.2.1 j ∧
      (seq (N + 1)).1.2.2.2 j = (seq N).1.2.2.2 j := fun N j hj ↦ by
    have hne : j ≠ N + 2 := by omega
    refine ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _,
      Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
  have hagree_le : ∀ {k m : ℕ}, k ≤ m → ∀ j ≤ k + 1,
      (seq m).1.1 j = (seq k).1.1 j ∧
      (seq m).1.2.1 j = (seq k).1.2.1 j ∧
      (seq m).1.2.2.1 j = (seq k).1.2.2.1 j ∧
      (seq m).1.2.2.2 j = (seq k).1.2.2.2 j := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | @step m hkm ih =>
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hagree_succ m j (hj.trans (Nat.add_le_add_right hkm 1))
      obtain ⟨i1, i2, i3, i4⟩ := ih j hj
      exact ⟨h1.trans i1, h2.trans i2, h3.trans i3, h4.trans i4⟩
  let ε : ℕ → ℝ := fun n ↦ (seq n).1.1 n
  let a : ℕ → ℂ := fun n ↦ (seq n).1.2.1 n
  let R : ℕ → ℝ := fun n ↦ (seq n).1.2.2.1 n
  let δ : ℕ → ℝ := fun n ↦ (seq n).1.2.2.2 n
  have hdiag : ∀ M : ℕ, ∀ j ≤ M,
      ε j = (seq M).1.1 j ∧
      a j = (seq M).1.2.1 j ∧
      R j = (seq M).1.2.2.1 j ∧
      δ j = (seq M).1.2.2.2 j := by
    intro M j hj
    obtain ⟨h1, h2, h3, h4⟩ := hagree_le hj j (Nat.le_succ j)
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  obtain ⟨_, hR0, hδ0, _, _, _, _, _, _, _, _, _⟩ := (seq 0).2
  have hR_step : ∀ n : ℕ, R n + 1 ≤ R (n + 1) := by
    intro n
    obtain ⟨_, _, _, hR_s, _, _, _, _, _, _, _, _⟩ := (seq (n + 1)).2
    have hRn : R n = (seq (n + 1)).1.2.2.1 n := (hdiag (n + 1) n (Nat.le_succ n)).2.2.1
    have hRn1 : R (n + 1) = (seq (n + 1)).1.2.2.1 (n + 1) :=
      (hdiag (n + 1) (n + 1) le_rfl).2.2.1
    rw [hRn, hRn1]
    exact hR_s n (by omega)
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun n ↦ by linarith [hR_step n]
  have hδ_step : ∀ n : ℕ, 0 < δ n ∧ δ (n + 1) < δ n := by
    intro n
    obtain ⟨_, _, _, _, hδ_p, hδ_d, _, _, _, _, _, _⟩ := (seq (n + 1)).2
    have hdn : δ n = (seq (n + 1)).1.2.2.2 n := (hdiag (n + 1) n (Nat.le_succ n)).2.2.2
    have hdn1 : δ (n + 1) = (seq (n + 1)).1.2.2.2 (n + 1) :=
      (hdiag (n + 1) (n + 1) le_rfl).2.2.2
    rw [hdn, hdn1]
    exact ⟨hδ_p n (by omega), hδ_d n (by omega)⟩
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun n ↦ (hδ_step n).2.le
  have ha_gt : ∀ n : ℕ, Real.sqrt 2 * R n + 1 / 2 < ‖a (n + 1)‖ := by
    intro n
    obtain ⟨_, _, _, _, _, _, ha_s, _, _, _, _, _⟩ := (seq (n + 1)).2
    have hRn : R n = (seq (n + 1)).1.2.2.1 n := (hdiag (n + 1) n (Nat.le_succ n)).2.2.1
    have han1 : a (n + 1) = (seq (n + 1)).1.2.1 (n + 1) := (hdiag (n + 1) (n + 1) le_rfl).2.1
    rw [hRn, han1]
    exact ha_s n (by omega)
  have hgen : ∀ N : ℕ, IsGenericPrefix N ε a := by
    intro N
    obtain ⟨_, _, _, _, _, _, _, hgen_s, _, _, _, _⟩ := (seq N).2
    exact isGenericPrefix_congr (fun j _ hj ↦ (hdiag N j hj).1.symm)
      (fun j _ hj ↦ (hdiag N j hj).2.1.symm) (isGenericPrefix_of_le (Nat.le_succ N) hgen_s)
  have hD : ∀ (n : ℕ) (hn1 : 1 ≤ n),
      ∀ hgen_n : IsGenericPrefix n ε a, HasPoleDiskDecomp hgen_n hn1 le_rfl R := by
    intro n hn1 hgen_n
    obtain ⟨_, _, _, _, _, _, _, hgen_s, hD_s, _, _, _⟩ := (seq n).2
    exact (hasPoleDiskDecomp_congr_prefix hgen_s hgen_n hn1 (Nat.le_succ n) le_rfl
      (fun j _ hj ↦ (hdiag n j hj).1.symm)
      (fun j _ hj ↦ (hdiag n j hj).2.1.symm) (hdiag n n le_rfl).2.2.1.symm).mp
      (hD_s n hn1 (Nat.le_succ n) hgen_s)
  have hP : ∀ (n : ℕ) (hn1 : 1 ≤ n),
      ∀ hgen_n1 : IsGenericPrefix (n + 1) ε a, HasPairOfPantsStep hgen_n1 hn1 le_rfl R := by
    intro n hn1 hgen_n1
    obtain ⟨_, _, _, _, _, _, _, hgen_s, _, hP_s, _, _⟩ := (seq (n + 1)).2
    exact (hasPairOfPantsStep_congr_prefix hgen_s hgen_n1 hn1 (Nat.le_succ (n + 1)) le_rfl
      (fun j _ hj ↦ (hdiag (n + 1) j hj).1.symm)
      (fun j _ hj ↦ (hdiag (n + 1) j hj).2.1.symm)
      (hdiag (n + 1) n (Nat.le_succ n)).2.2.1.symm
      (hdiag (n + 1) (n + 1) le_rfl).2.2.1.symm).mp
      (hP_s n hn1 (Nat.le_succ (n + 1)) hgen_s)
  have hstab : ∀ n : ℕ, 1 ≤ n →
      ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
        DifferentiableOn ℂ h (interior (OnePoint.some ⁻¹' compactK ε a R n)) →
        (∀ z ∈ interior (OnePoint.some ⁻¹' compactK ε a R n),
          ‖h z - gammaAffineHol ε a n z‖ ≤ δ n) →
        (∀ z ∈ OnePoint.some ⁻¹' compactK ε a R (n - 1), deriv h z ≠ 0) ∧
        Set.InjOn h (OnePoint.some ⁻¹' compactK ε a R (n - 1)) ∧
        Topology.IsEmbedding ((OnePoint.some ⁻¹' compactK ε a R (n - 1)).domRestrict h) := by
    intro n hn1 h hdiff hbound
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstab_s, _⟩ := (seq n).2
    have hKn : compactK (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2.1 n = compactK ε a R n :=
      compactK_congr_prefix (fun j _ hj ↦ (hdiag n j hj).1.symm)
        (fun j _ hj ↦ (hdiag n j hj).2.1.symm) (hdiag n n le_rfl).2.2.1.symm
    have hKprev :
        compactK (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2.1 (n - 1) = compactK ε a R (n - 1) :=
      compactK_congr_prefix (fun j _ hj ↦ (hdiag n j (by omega)).1.symm)
        (fun j _ hj ↦ (hdiag n j (by omega)).2.1.symm) (hdiag n (n - 1) (by omega)).2.2.1.symm
    have hgam : gammaAffineHol (seq n).1.1 (seq n).1.2.1 n = gammaAffineHol ε a n :=
      funext fun z ↦ gammaAffineHol_congr_prefix (fun j _ hj ↦ (hdiag n j hj).1.symm)
        (fun j _ hj ↦ (hdiag n j hj).2.1.symm) z
    rw [← hKn] at hdiff hbound
    rw [← hgam, (hdiag n n le_rfl).2.2.2] at hbound
    rw [← hKprev]
    exact hstab_s n hn1 (Nat.le_succ n) h hdiff hbound
  have hshr : ∀ j n : ℕ, j < n → ∀ v ∈ closure (openThickening (bidiskB R j) (1 / 2)),
      v ∉ shearPolarSet a n ∧ ‖shearHol ε a n v - v‖ < δ j / (2 : ℝ) ^ (j + n) := by
    intro j n hjn v hv
    have hn1 : 1 ≤ n := by omega
    have hj_le : j ≤ n - 1 := Nat.le_sub_one_of_lt hjn
    have hv_n1 : v ∈ closure (openThickening (bidiskB R (n - 1)) (1 / 2)) := by
      refine closure_mono (fun u hu ↦ ?_) hv
      obtain ⟨w, hw, hdw⟩ := mem_openThickening_iff_exists_dist_lt.mp hu
      exact mem_openThickening_iff_exists_dist_lt.mpr ⟨w, bidiskB_mono (hR_mono hj_le) hw, hdw⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hshr_s⟩ := (seq n).2
    have hdiag_n := hdiag n n le_rfl
    have hdiag_n1 := hdiag n (n - 1) (by omega)
    have hv_seq : v ∈ closure (openThickening (bidiskB (seq n).1.2.2.1 (n - 1)) (1 / 2)) := by
      simpa [bidiskB_def, hdiag_n1.2.2.1] using hv_n1
    obtain ⟨hnot_pol, hnorm_lt⟩ := hshr_s n hn1 (Nat.le_succ n) v hv_seq
    have hnot_pol' : v ∉ shearPolarSet a n := by
      simpa [shearPolarSet_def, hdiag_n.2.1] using hnot_pol
    have hnorm_lt' : ‖shearHol ε a n v - v‖ < δ (n - 1) / (2 : ℝ) ^ (2 * (n - 1) + 1) := by
      rw [shearHol_congr_step hdiag_n.1 hdiag_n.2.1 v, hdiag_n1.2.2.2]
      exact hnorm_lt
    refine ⟨hnot_pol', hnorm_lt'.trans_le ?_⟩
    have hpow_le : (2 : ℝ) ^ (j + n) ≤ (2 : ℝ) ^ (2 * (n - 1) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_le_div₀ (hδ_step j).1.le (hδ_anti hj_le) (by positivity) hpow_le
  exact ⟨ε, a, R, δ, hR0, hδ0, hR_step, hδ_step, ha_gt, hgen, hD, hP, hstab, hshr⟩

/-- **Proposition 3.3 (`\label{epsss}` and Eq. 3.9 `\label{eps}`):** there exist parameter
sequences `(ε, a, R)` (with stability radii `δ`) satisfying `IsOrevkovTower` and hence
`‖f_n - id‖_{\overline{B_j(1/2)}} < δ_j / 2^{j+n}` for all `0 ≤ j < n`. -/
theorem exists_parameters_prop_epsss :
    ∃ (ε : ℕ → ℝ) (a : ℕ → ℂ) (R δ : ℕ → ℝ),
      IsOrevkovTower ε a R δ ∧
      (∀ j n : ℕ, j < n → ∀ v ∈ closure (openThickening (bidiskB R j) (1 / 2)),
        v ∉ shearPolarSet a n ∧ ‖shearHol ε a n v - v‖ < δ j / (2 : ℝ) ^ (j + n)) := by
  obtain ⟨ε, a, R, δ, hT⟩ := exists_orevkovTower
  exact ⟨ε, a, R, δ, hT, hT.2.2.2.2.2.2.2.2.2⟩

/-! ### 4. Equation (3.10) (`\label{forprop}`) and shell-escape lower bounds (`\label{proper}`) -/

private lemma sum_half_pow_Ico_add_last (a t : ℕ) :
    ∑ i ∈ Finset.Ico a (a + (t + 1)), (1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ (a + t) =
      2 * (1 / 2 : ℝ) ^ a := by
  induction t with
  | zero => simp; ring
  | succ s ih =>
    rw [show a + (s + 1 + 1) = (a + (s + 1)) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have hpow : (1 / 2 : ℝ) ^ (a + (s + 1)) + (1 / 2 : ℝ) ^ (a + (s + 1)) =
        (1 / 2 : ℝ) ^ (a + s) := by
      rw [show a + (s + 1) = (a + s) + 1 by omega, pow_succ]
      ring
    linarith

private lemma sum_half_pow_Ico_lt (a k : ℕ) :
    ∑ i ∈ Finset.Ico a (a + k), (1 / 2 : ℝ) ^ i < 2 * (1 / 2 : ℝ) ^ a := by
  cases k with
  | zero =>
    rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    positivity
  | succ t =>
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + t) := by positivity
    linarith [sum_half_pow_Ico_add_last a t]

namespace IsOrevkovTower

variable {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}

/-- Partial-sum bound for `∑ i ∈ Finset.Ico (k + 1) (n + 1), δ k / 2 ^ (k + i)`. -/
theorem sum_delta_div_pow_lt (hT : IsOrevkovTower ε a R δ) (k n : ℕ) :
    ∑ i ∈ Finset.Ico (k + 1) (n + 1), δ k / (2 : ℝ) ^ (k + i) <
      δ k / (2 : ℝ) ^ (2 * k) := by
  by_cases hkn : k + 1 ≤ n + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
    have hsum_eq : ∑ i ∈ Finset.Ico (k + 1) (n + 1), δ k / (2 : ℝ) ^ (k + i) =
        (δ k / (2 : ℝ) ^ k) * ∑ i ∈ Finset.Ico (k + 1) ((k + 1) + d), (1 / 2 : ℝ) ^ i := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_div_pow, pow_add]
      ring
    rw [hsum_eq]
    have hlt := sum_half_pow_Ico_lt (k + 1) d
    have hpos : 0 < δ k / (2 : ℝ) ^ k := div_pos (hT.delta_pos k) (by positivity)
    calc
      (δ k / (2 : ℝ) ^ k) * ∑ i ∈ Finset.Ico (k + 1) ((k + 1) + d), (1 / 2 : ℝ) ^ i
          < (δ k / (2 : ℝ) ^ k) * (2 * (1 / 2 : ℝ) ^ (k + 1)) :=
        mul_lt_mul_of_pos_left hlt hpos
      _ = δ k / (2 : ℝ) ^ (2 * k) := by
        rw [one_div_pow, pow_succ, show 2 * k = k + k by omega, pow_add]
        ring
  · have h_empty : Finset.Ico (k + 1) (n + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [h_empty, Finset.sum_empty]
    exact div_pos (hT.delta_pos k) (by positivity)

/-- Quantitative inductive step bound for `iterShearRange ε a j n v` on `bidiskB R (j - 1)`
(`1 ≤ j`): `iterShearRange ε a j n v ∈ openThickening (bidiskB R (j - 1)) (1 / 2)` and
`‖iterShearRange ε a j n v - v‖ ≤ ∑ i ∈ Finset.Ico j (n + 1), δ (j - 1) / 2 ^ ((j - 1) + i)`. -/
theorem mem_openThickening_and_norm_iterShearRange_sub_self_le
    (hT : IsOrevkovTower ε a R δ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∈ bidiskB R (j - 1)) :
    iterShearRange ε a j n v ∈ openThickening (bidiskB R (j - 1)) (1 / 2) ∧
      ‖iterShearRange ε a j n v - v‖ ≤
        ∑ i ∈ Finset.Ico j (n + 1), δ (j - 1) / (2 : ℝ) ^ ((j - 1) + i) := by
  induction n with
  | zero =>
    have hv_thick : v ∈ openThickening (bidiskB R (j - 1)) (1 / 2) :=
      mem_openThickening_iff_exists_dist_lt.mpr ⟨v, hv, by norm_num⟩
    have h_emp : Finset.Ico j 1 = ∅ := Finset.Ico_eq_empty_of_le hj
    refine ⟨hv_thick, ?_⟩
    rw [h_emp, Finset.sum_empty, iterShearRange_zero, sub_self, norm_zero]
  | succ m ih =>
    obtain ⟨ih_mem, ih_norm⟩ := ih
    rcases lt_or_ge (m + 1) j with hlt | hle
    · rw [iterShearRange_of_lt ε a hlt]
      have hv_thick : v ∈ openThickening (bidiskB R (j - 1)) (1 / 2) :=
        mem_openThickening_iff_exists_dist_lt.mpr ⟨v, hv, by norm_num⟩
      have h_emp : Finset.Ico j (m + 1 + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      refine ⟨hv_thick, ?_⟩
      rw [h_emp, Finset.sum_empty, sub_self, norm_zero]
    · have hrec : iterShearRange ε a j (m + 1) v =
          shearHol ε a (m + 1) (iterShearRange ε a j m v) :=
        iterShearRange_succ_of_le ε a hle v
      have hj_lt : j - 1 < m + 1 := by omega
      have hstep := (hT.2.2.2.2.2.2.2.2.2 (j - 1) (m + 1) hj_lt _ (subset_closure ih_mem)).2
      have htri : ‖iterShearRange ε a j (m + 1) v - v‖ ≤
          ‖shearHol ε a (m + 1) (iterShearRange ε a j m v) - iterShearRange ε a j m v‖ +
            ‖iterShearRange ε a j m v - v‖ := by
        rw [hrec]
        simpa [dist_eq_norm] using
          dist_triangle (shearHol ε a (m + 1) (iterShearRange ε a j m v))
            (iterShearRange ε a j m v) v
      have hsum_top :
          ∑ i ∈ Finset.Ico j (m + 1 + 1), δ (j - 1) / (2 : ℝ) ^ ((j - 1) + i) =
            (∑ i ∈ Finset.Ico j (m + 1), δ (j - 1) / (2 : ℝ) ^ ((j - 1) + i)) +
              δ (j - 1) / (2 : ℝ) ^ ((j - 1) + (m + 1)) :=
        Finset.sum_Ico_succ_top (f := fun i : ℕ ↦ δ (j - 1) / (2 : ℝ) ^ ((j - 1) + i)) hle
      have hnorm_le : ‖iterShearRange ε a j (m + 1) v - v‖ ≤
          ∑ i ∈ Finset.Ico j (m + 1 + 1), δ (j - 1) / (2 : ℝ) ^ ((j - 1) + i) := by
        linarith
      have hsum_lt : ∑ i ∈ Finset.Ico j (m + 1 + 1), δ (j - 1) / (2 : ℝ) ^ ((j - 1) + i) <
          1 / 4 := by
        have hIco_eq : Finset.Ico j (m + 1 + 1) = Finset.Ico ((j - 1) + 1) (m + 1 + 1) := by
          rw [Nat.sub_add_cancel hj]
        rw [hIco_eq]
        have hlt := hT.sum_delta_div_pow_lt (j - 1) (m + 1)
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j - 1)) := one_le_pow₀ (by norm_num)
        have hdiv_le : δ (j - 1) / (2 : ℝ) ^ (2 * (j - 1)) ≤ δ (j - 1) :=
          div_le_self (hT.delta_pos (j - 1)).le hpow_ge
        exact hlt.trans_le (hdiv_le.trans (hT.delta_le_quarter (j - 1)))
      have hmem_open : iterShearRange ε a j (m + 1) v ∈
          openThickening (bidiskB R (j - 1)) (1 / 2) :=
        mem_openThickening_iff_exists_dist_lt.mpr
          ⟨v, hv, by rw [dist_eq_norm]; exact hnorm_le.trans_lt (by linarith)⟩
      exact ⟨hmem_open, hnorm_le⟩

/-- **Equation (3.10) (`\label{forprop}`):** for `1 ≤ j` and any `n : ℕ` (including `j ≤ n`) and
`v ∈ bidiskB R (j - 1)`,
`‖iterShearRange ε a j n v - v‖ < δ (j - 1) / 2 ^ (2 * (j - 1)) ≤ 1 / 4 < 1 / 2`. -/
theorem norm_iterShearRange_sub_self_lt (hT : IsOrevkovTower ε a R δ) {j : ℕ} (hj : 1 ≤ j)
    (n : ℕ) {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∈ bidiskB R (j - 1)) :
    ‖iterShearRange ε a j n v - v‖ < δ (j - 1) / (2 : ℝ) ^ (2 * (j - 1)) ∧
      ‖iterShearRange ε a j n v - v‖ < 1 / 4 ∧
      ‖iterShearRange ε a j n v - v‖ < 1 / 2 := by
  have hle := (hT.mem_openThickening_and_norm_iterShearRange_sub_self_le hj n hv).2
  have hIco_eq : Finset.Ico j (n + 1) = Finset.Ico ((j - 1) + 1) (n + 1) := by
    rw [Nat.sub_add_cancel hj]
  rw [hIco_eq] at hle
  have hlt := hle.trans_lt (hT.sum_delta_div_pow_lt (j - 1) n)
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j - 1)) := one_le_pow₀ (by norm_num)
  have hlt_quarter : ‖iterShearRange ε a j n v - v‖ < 1 / 4 :=
    hlt.trans_le ((div_le_self (hT.delta_pos (j - 1)).le hpow_ge).trans (hT.delta_le_quarter _))
  exact ⟨hlt, hlt_quarter, by linarith⟩

/-- Coordinatewise `1 / 4`-bound for `iterShearRange ε a j n v - v` on `bidiskB R (j - 1)`. -/
theorem norm_coord_iterShearRange_sub_self_lt (hT : IsOrevkovTower ε a R δ) {j : ℕ} (hj : 1 ≤ j)
    (n : ℕ) {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∈ bidiskB R (j - 1)) (i : Fin 2) :
    ‖(iterShearRange ε a j n v) i - v i‖ < 1 / 4 :=
  (norm_coord_le (iterShearRange ε a j n v - v) i).trans_lt
    (hT.norm_iterShearRange_sub_self_lt hj n hv).2.1

/-- Inverse-shear shell step (`B_n \ f_n(B_{n-1}) ⊆ B_n \ B_{n-2}`, `main.tex` line 578): if
`n ≥ 2` and `z : ℂ` satisfies `(z : OnePoint ℂ) ∈ compactK ε a R n` and
`(z : OnePoint ℂ) ∉ compactK ε a R (n - 1)`, then `gammaAffineHol ε a n z ∉ bidiskB R (n - 2)`. -/
theorem gammaAffineHol_notMem_bidiskB_sub_two (hT : IsOrevkovTower ε a R δ) {n : ℕ}
    (hn2 : 2 ≤ n) {z : ℂ} (hz_in : (z : OnePoint ℂ) ∈ compactK ε a R n)
    (hz_out : (z : OnePoint ℂ) ∉ compactK ε a R (n - 1)) :
    gammaAffineHol ε a n z ∉ bidiskB R (n - 2) := by
  intro hv_mem
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hz_reg_n : (z : OnePoint ℂ) ∈ gammaRegularOpens (hT.generic n) le_rfl :=
    compactK_subset_gammaRegular (hT.generic n) le_rfl R hz_in
  have hz_reg_prev : (z : OnePoint ℂ) ∈ gammaRegularOpens (hT.generic (n - 1)) le_rfl := by
    change gammaMap ε a (n - 1) (z : OnePoint ℂ) ≠ ∞
    intro hinf
    apply hz_reg_n
    change gammaMap ε a n (z : OnePoint ℂ) = ∞
    have hga : gammaMap ε a n (z : OnePoint ℂ) =
        gammaMap ε a ((n - 1) + 1) (z : OnePoint ℂ) := by
      congr 1; omega
    rw [hga, gammaMap_succ, hinf, shearExt_infty]
  have hprev_eq : gammaAffineHol ε a (n - 1) z =
      shearHol (fun k ↦ -ε k) a n (gammaAffineHol ε a n z) := by
    have hga_n : gammaAffineHol ε a n z =
        shearHol ε a ((n - 1) + 1) (gammaAffineHol ε a (n - 1) z) := by
      have heq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [heq, gammaAffineHol_succ]
    have hsh_n : ∀ v, shearHol (fun k ↦ -ε k) a n v =
        shearHol (fun k ↦ -ε k) a ((n - 1) + 1) v := fun v ↦ by
      congr 2; omega
    rw [hsh_n, hga_n, shearHol_neg_comp_apply]
  have hv_B_prev : gammaAffineHol ε a n z ∈ bidiskB R (n - 1) :=
    bidiskB_mono (hT.R_mono (by omega : n - 2 ≤ n - 1)) hv_mem
  have hv_thick : gammaAffineHol ε a n z ∈
      closure (openThickening (bidiskB R (n - 1)) (1 / 2)) :=
    subset_closure (mem_openThickening_iff_exists_dist_lt.mpr
      ⟨gammaAffineHol ε a n z, hv_B_prev, by norm_num⟩)
  have hstep_lt : ‖shearHol ε a n (gammaAffineHol ε a n z) - gammaAffineHol ε a n z‖ <
      δ (n - 1) / (2 : ℝ) ^ ((n - 1) + n) :=
    (hT.2.2.2.2.2.2.2.2.2 (n - 1) n (by omega) _ hv_thick).2
  have hinv_eq : ‖shearHol (fun k ↦ -ε k) a n (gammaAffineHol ε a n z) -
      gammaAffineHol ε a n z‖ =
      ‖shearHol ε a n (gammaAffineHol ε a n z) - gammaAffineHol ε a n z‖ := by
    rw [norm_shearHol_sub_self, norm_shearHol_sub_self, abs_neg]
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((n - 1) + n) := one_le_pow₀ (by norm_num)
  have hinv_lt : ‖gammaAffineHol ε a (n - 1) z - gammaAffineHol ε a n z‖ < 1 / 4 := by
    rw [hprev_eq, hinv_eq]
    exact hstep_lt.trans_le
      ((div_le_self (hT.delta_pos (n - 1)).le hpow_ge).trans (hT.delta_le_quarter (n - 1)))
  have hRgap : R (n - 2) + 1 ≤ R (n - 1) := by
    have h := hT.2.2.1 (n - 2)
    rwa [show n - 2 + 1 = n - 1 by omega] at h
  have hu_mem : gammaAffineHol ε a (n - 1) z ∈ bidiskB R (n - 1) := by
    rw [mem_bidiskB_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ‖(gammaAffineHol ε a (n - 1) z) 0‖ ≤
          ‖(gammaAffineHol ε a (n - 1) z - gammaAffineHol ε a n z) 0‖ +
            ‖(gammaAffineHol ε a n z) 0‖ := by
        simpa using norm_add_le
          ((gammaAffineHol ε a (n - 1) z - gammaAffineHol ε a n z) 0)
          ((gammaAffineHol ε a n z) 0)
      have h2 := (norm_coord_le _ 0).trans_lt hinv_lt
      have h3 := (mem_bidiskB_iff.mp hv_mem).1
      linarith [hRgap]
    · have h1 : ‖(gammaAffineHol ε a (n - 1) z) 1‖ ≤
          ‖(gammaAffineHol ε a (n - 1) z - gammaAffineHol ε a n z) 1‖ +
            ‖(gammaAffineHol ε a n z) 1‖ := by
        simpa using norm_add_le
          ((gammaAffineHol ε a (n - 1) z - gammaAffineHol ε a n z) 1)
          ((gammaAffineHol ε a n z) 1)
      have h2 := (norm_coord_le _ 1).trans_lt hinv_lt
      have h3 := (mem_bidiskB_iff.mp hv_mem).2
      linarith [hRgap]
  apply hz_out
  rw [compactK_eq_preimage_bidisk hnm1, Set.mem_preimage]
  rw [gammaMap_coe_eq_gammaAffineHol (hT.generic (n - 1)) le_rfl hz_reg_prev]
  exact ⟨gammaAffineHol ε a (n - 1) z, hu_mem, rfl⟩

/-- **Tail shell lower bound (Equation 4.5 `\label{proper}`):** for `n ≥ 3`, every `j : ℕ`, and
`z : ℂ` with `(z : OnePoint ℂ) ∈ compactK ε a R n \ compactK ε a R (n - 1)`,
`R (n - 3) + 3 / 4 < ‖gammaAffineHol ε a (n + j) z‖`. -/
theorem tail_shell_lower_bound (hT : IsOrevkovTower ε a R δ) {n : ℕ} (hn3 : 3 ≤ n)
    (j : ℕ) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ compactK ε a R n \ compactK ε a R (n - 1)) :
    R (n - 3) + 3 / 4 < ‖gammaAffineHol ε a (n + j) z‖ := by
  have hn1 : 1 ≤ n := by omega
  have hz_reg : (z : OnePoint ℂ) ∈ gammaRegularOpens (hT.generic n) le_rfl :=
    compactK_subset_gammaRegular (hT.generic n) le_rfl R hz.1
  have hz_mem_Bn : gammaAffineHol ε a n z ∈ bidiskB R n := by
    have hK_pre : (z : OnePoint ℂ) ∈ gammaMap ε a n ⁻¹'
        (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n) := by
      rw [← compactK_eq_preimage_bidisk hn1]
      exact hz.1
    rw [Set.mem_preimage, gammaMap_coe_eq_gammaAffineHol (hT.generic n) le_rfl hz_reg,
      (OnePoint.coe_injective).mem_set_image] at hK_pre
    exact hK_pre
  have hnot_sub2 := hT.gammaAffineHol_notMem_bidiskB_sub_two (by omega : 2 ≤ n) hz.1 hz.2
  rw [mem_bidiskB_iff, not_and_or, not_le, not_le] at hnot_sub2
  have htail_eq : gammaAffineHol ε a (n + j) z =
      iterShearRange ε a (n + 1) (n + j) (gammaAffineHol ε a n z) :=
    gammaAffineHol_eq_iterShearRange ε a (Nat.le_add_right n j) z
  have hdiff0 := hT.norm_coord_iterShearRange_sub_self_lt (by omega : 1 ≤ n + 1) (n + j)
    hz_mem_Bn 0
  have hdiff1 := hT.norm_coord_iterShearRange_sub_self_lt (by omega : 1 ≤ n + 1) (n + j)
    hz_mem_Bn 1
  have hR_gap : R (n - 3) + 1 ≤ R (n - 2) := by
    have h := hT.2.2.1 (n - 3)
    rwa [show n - 3 + 1 = n - 2 by omega] at h
  rcases hnot_sub2 with h0 | h1
  · have htri : ‖(gammaAffineHol ε a n z) 0‖ ≤
        ‖(gammaAffineHol ε a (n + j) z) 0 - (gammaAffineHol ε a n z) 0‖ +
          ‖(gammaAffineHol ε a (n + j) z) 0‖ := by
      simpa [norm_sub_rev] using norm_add_le
        ((gammaAffineHol ε a n z) 0 - (gammaAffineHol ε a (n + j) z) 0)
        ((gammaAffineHol ε a (n + j) z) 0)
    rw [htail_eq] at htri ⊢
    have hcoord_lt : R (n - 3) + 3 / 4 <
        ‖(iterShearRange ε a (n + 1) (n + j) (gammaAffineHol ε a n z)) 0‖ := by linarith
    exact hcoord_lt.trans_le (norm_coord_le _ 0)
  · have htri : ‖(gammaAffineHol ε a n z) 1‖ ≤
        ‖(gammaAffineHol ε a (n + j) z) 1 - (gammaAffineHol ε a n z) 1‖ +
          ‖(gammaAffineHol ε a (n + j) z) 1‖ := by
      simpa [norm_sub_rev] using norm_add_le
        ((gammaAffineHol ε a n z) 1 - (gammaAffineHol ε a (n + j) z) 1)
        ((gammaAffineHol ε a (n + j) z) 1)
    rw [htail_eq] at htri ⊢
    have hcoord_lt : R (n - 3) + 3 / 4 <
        ‖(iterShearRange ε a (n + 1) (n + j) (gammaAffineHol ε a n z)) 1‖ := by linarith
    exact hcoord_lt.trans_le (norm_coord_le _ 1)

end IsOrevkovTower

end Papers.arxiv_2211_05046
