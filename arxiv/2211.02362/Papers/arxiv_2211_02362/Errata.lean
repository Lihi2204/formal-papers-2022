module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02362.CornerLocalization
public import Papers.arxiv_2211_02362.TopologicalIndex

/-!
# Source Discrepancy Counterexamples

Provides compiling counterexamples on genuine carriers for the six mathematical discrepancies
identified in `1Manuscript.tex` (`arXiv:2211.02362v1`) and
recorded in `Papers/arxiv-2211.02362/README.md`.

## Main declarations

- `erratum_extra_chiral_generator`: `i Γ₇ Γ₁` is a nonzero traceless Hermitian `8 × 8` matrix
  anticommuting with `Γ₇` outside the `26`-dimensional span of `{Γ_A, Γ_{ABC}}` (`eqs. (63)-(hk)`).
- `erratum_degree_three_reality_labels`: `Υ₁₂₃` is entrywise real (`M^* = M`, not pseudo-real)
  and `Λ₁₂₃` is entrywise pseudo-real (`M^* = -M`, not real) (`Section 3.1, L537-540`).
- `sourceCornerWave`, `erratum_corner_state_normalization`: using `1 / √(8 |mₓ m_y m_z|)` instead
  of `√(8 |mₓ m_y m_z|)` at `m = (1, 1, 1)` yields `L²` norm squared `1 / 64 ≠ 1`
  (`L1123, eq. (rl)`).
- `wrongSignDiracOp`, `erratum_covariant_derivative_sign`: `∂_i - φ_i` fails to annihilate
  `evanescentWave` at `g = (1, 1, 1)`, whereas `∂_i + φ_i` annihilates it identically
  (`eq. (3d), L1076`).
- `erratum_linearized_mass_sign`: using `g_{l, n_l} = 1 - (-1)^{n_l} Δ_l` from `L841` instead of
  `(-1)^{n_l} Δ_l - 1` mismatches `unitSshHam` at the Dirac point `k_* = 0` (`L841`).
- `erratum_inversion_operator_sign`: `i M_z M_y M_x = -i Λ₁ Λ₂ Λ₃ ≠ i Λ₁ Λ₂ Λ₃` (`L798-800`).
- `unitBoxIndicator`, `erratum_delta_limit_direction`: sending `m_i → 0` (`(n + 1)⁻¹ • m₀`) drives
  the localized `L²` density integral against `1_{[0,1]³}` to `0 ≠ 1`, whereas `m_i → ∞`
  (`(n + 1) • m₀`) gives the weak `δ₃(r - r₀)` limit (`L1192-1196`).

## Source correspondence

- `1Manuscript.tex`: `eqs. (63)-(hk)` (`L263-275`),
  `Section 3.1` (`L537-540`), `Section 3.3.2` (`L798-800`), `Section 4.1` (`L841`), and
  `Section 4.2` (`L1076, L1123, eq. (rl), L1192-1196`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex MeasureTheory Set Filter
open scoped Kronecker Topology

section ErrataCounterexamples

private lemma orderedGammaProd_toggle' {a : Fin 6} {L : List (Fin 6)}
    (hsort : L.Pairwise (· < ·)) :
    ∃ (c : ℂ) (L' : List (Fin 6)), L'.Pairwise (· < ·) ∧
      (∀ x : Fin 6, x ∈ L' ↔ (x ∈ L ↔ x ≠ a)) ∧
      gamma a * orderedGammaProd L = c • orderedGammaProd L' := by
  induction L with
  | nil =>
    refine ⟨1, [a], by simp, fun x ↦ by simp [eq_comm], by simp⟩
  | cons b L ih =>
    rw [List.pairwise_cons] at hsort
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨1, a :: b :: L, List.pairwise_cons.mpr
        ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hab) (fun h ↦ hab.trans (hsort.1 y h)),
        List.pairwise_cons.mpr hsort⟩, fun x ↦ ?_, by simp⟩
      simp only [List.mem_cons]
      have haL : a ∉ L := fun hx ↦ (hab.trans (hsort.1 a hx)).false
      by_cases hxa : x = a
      · subst hxa; simp [hab.ne, haL]
      · by_cases hxb : x = b <;> simp [hxa, hxb, hab.ne']
    · refine ⟨1, L, hsort.2, fun x ↦ ?_, by
        simp [orderedGammaProd_cons, ← mul_assoc]⟩
      simp only [List.mem_cons]
      by_cases hxa : x = a
      · subst hxa
        have hnot : x ∉ L := fun hx ↦ (hsort.1 x hx).false
        simp [hnot]
      · simp [hxa]
    · obtain ⟨c, L', hsort', hmem', heq⟩ := ih hsort.2
      refine ⟨-c, b :: L', List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hsort'⟩,
        fun x ↦ ?_, ?_⟩
      · have hy' := (hmem' y).mp hy
        rcases eq_or_ne y a with rfl | hya
        · exact hba
        · exact hsort.1 y (hy'.mpr hya)
      · rw [List.mem_cons, hmem']
        by_cases hxb : x = b
        · subst hxb; simp [hba.ne]
        · by_cases hxa : x = a
          · subst hxa; simp [hba.ne']
          · simp [hxb, hxa]
      · simp only [orderedGammaProd_cons]
        rw [← mul_assoc, gamma_mul_anticomm hba.ne', neg_mul, mul_assoc, heq, mul_smul_comm,
          neg_smul]

private lemma finset_sort_eq_of_pairwise (S : Finset (Fin 6)) (L : List (Fin 6))
    (hsort : L.Pairwise (· < ·)) (hmem : ∀ x : Fin 6, x ∈ S ↔ x ∈ L) :
    S.sort (· ≤ ·) = L := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (S.pairwise_sort (· ≤ ·)) (hsort.imp le_of_lt) ?_
  rw [List.perm_ext_iff_of_nodup (S.sort_nodup _) (hsort.imp ne_of_lt)]
  intro x
  rw [Finset.mem_sort, hmem]

private lemma exists_genBasisMat_of_list (L : List (Fin 6)) :
    ∃ (c : ℂ) (S : Finset (Fin 6)),
      orderedGammaProd L = c • genBasisMat S ∧ S.card ≤ L.length := by
  induction L with
  | nil =>
    refine ⟨1, ∅, ?_, le_rfl⟩
    simp [genBasisMat_def]
  | cons a L ih =>
    obtain ⟨c₁, S₁, heq₁, hcard₁⟩ := ih
    have hsort₁ : (S₁.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((S₁.pairwise_sort (· ≤ ·)).and (S₁.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    obtain ⟨c₂, L', hsort', hmem', heq₂⟩ := orderedGammaProd_toggle' (a := a) hsort₁
    set S' : Finset (Fin 6) := L'.toFinset
    have hS'sort : S'.sort (· ≤ ·) = L' :=
      finset_sort_eq_of_pairwise S' L' hsort' fun x ↦ List.mem_toFinset
    have hS'sub : S' ⊆ insert a S₁ := by
      intro x hx
      have hx' := (hmem' x).mp (List.mem_toFinset.mp hx)
      rw [Finset.mem_insert]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (Finset.mem_sort (r := (· ≤ ·)) |>.mp (hx'.mpr hxa))
    have hcard' : S'.card ≤ (a :: L).length := by
      calc S'.card ≤ (insert a S₁).card := Finset.card_le_card hS'sub
        _ ≤ S₁.card + 1 := Finset.card_insert_le _ _
        _ ≤ L.length + 1 := Nat.add_le_add_right hcard₁ 1
    have hI_ne : (I : ℂ) ^ (S'.card * (S'.card - 1) / 2) ≠ 0 := pow_ne_zero _ I_ne_zero
    refine ⟨c₁ * ((I : ℂ) ^ (S₁.card * (S₁.card - 1) / 2)) * c₂ *
        ((I : ℂ) ^ (S'.card * (S'.card - 1) / 2))⁻¹, S', ?_, hcard'⟩
    calc orderedGammaProd (a :: L)
        = gamma a * (c₁ • genBasisMat S₁) := by rw [orderedGammaProd_cons, heq₁]
      _ = (c₁ * (I : ℂ) ^ (S₁.card * (S₁.card - 1) / 2)) •
            (gamma a * orderedGammaProd (S₁.sort (· ≤ ·))) := by
          rw [genBasisMat_def, mul_smul_comm, mul_smul_comm, smul_smul]
      _ = (c₁ * (I : ℂ) ^ (S₁.card * (S₁.card - 1) / 2) * c₂) • orderedGammaProd L' := by
          rw [heq₂, smul_smul]
      _ = (c₁ * (I : ℂ) ^ (S₁.card * (S₁.card - 1) / 2) * c₂ *
            ((I : ℂ) ^ (S'.card * (S'.card - 1) / 2))⁻¹) • genBasisMat S' := by
          rw [genBasisMat_def, hS'sort, smul_smul, mul_assoc _ _ ((I : ℂ) ^ _),
            inv_mul_cancel₀ hI_ne, mul_one]

private lemma upsilon_eq_gamma (i : Fin 3) : ∃ A : Fin 6, upsilon i = gamma A := by
  fin_cases i
  · exact ⟨0, upsilon_zero⟩
  · exact ⟨2, upsilon_one⟩
  · exact ⟨4, upsilon_two⟩

private lemma lambda_eq_gamma (a : Fin 3) : ∃ A : Fin 6, lambda a = gamma A := by
  fin_cases a
  · exact ⟨1, lambda_zero⟩
  · exact ⟨3, lambda_one⟩
  · exact ⟨5, lambda_two⟩

/-- **Discrepancy 1 (`eqs. (63)-(hk)`, `L263-275`)**: The `8 × 8` matrix `i Γ₇ Γ₁` is nonzero,
Hermitian, traceless, and anticommutes with `Γ₇`, yet cannot be expressed as a linear
combination `chiralHam26 f g f' g' f123 g123` of the `26` generators `{Γ_A, Γ_{ABC}}`. -/
theorem erratum_extra_chiral_generator :
    I • (gamma7 * gamma 0) ≠ 0 ∧ (I • (gamma7 * gamma 0)).IsHermitian ∧
    (I • (gamma7 * gamma 0)).trace = 0 ∧
    gamma7 * (I • (gamma7 * gamma 0)) = -(I • (gamma7 * gamma 0) * gamma7) ∧
    ∀ (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ) (f123 g123 : ℝ),
      chiralHam26 f g f' g' f123 g123 ≠ I • (gamma7 * gamma 0) := by
  let M : Matrix SpinorIdx SpinorIdx ℂ := I • (gamma7 * gamma 0)
  change M ≠ 0 ∧ M.IsHermitian ∧ M.trace = 0 ∧ gamma7 * M = -(M * gamma7) ∧
    ∀ (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ) (f123 g123 : ℝ),
      chiralHam26 f g f' g' f123 g123 ≠ M
  have hg7 : gamma7 = (-I) • (gamma 0 * gamma 1 * gamma 2 * gamma 3 * gamma 4 * gamma 5) := by
    rw [gamma7_eq_prod_chiralOp, chiralOp_zero, chiralOp_one, chiralOp_two]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [show (I : ℂ) * (I * I) = -I by
      calc (I : ℂ) * (I * I) = I * (-1) := by rw [I_mul_I]
        _ = -I := by ring]
  have hM_eq : M = genBasisMat {1, 2, 3, 4, 5} := by
    have hsort : ({1, 2, 3, 4, 5} : Finset (Fin 6)).sort (· ≤ ·) = [1, 2, 3, 4, 5] :=
      finset_sort_eq_of_pairwise {1, 2, 3, 4, 5} [1, 2, 3, 4, 5] (by decide)
        (fun x ↦ by fin_cases x <;> decide)
    have hcard : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
    have hIpow : (I : ℂ) ^ (5 * (5 - 1) / 2) = -1 := by
      rw [show 5 * (5 - 1) / 2 = 2 * 5 by decide, pow_mul, I_sq]
      norm_num
    rw [genBasisMat_def, hsort, hcard, hIpow, neg_one_smul]
    simp only [M, hg7, orderedGammaProd_cons, orderedGammaProd_nil, mul_one]
    have h1 : (I : ℂ) * (-I) = 1 := by
      calc (I : ℂ) * (-I) = -(I * I) := by ring
        _ = 1 := by rw [I_mul_I]; ring
    rw [smul_mul_assoc, smul_smul, h1, one_smul]
    have hstep : ∀ A B : Matrix SpinorIdx SpinorIdx ℂ, ∀ j : Fin 6, j ≠ 0 →
        (A * gamma j) * (gamma 0 * B) = -(A * (gamma 0 * (gamma j * B))) := fun A B j hj ↦ by
      rw [mul_assoc A, ← mul_assoc (gamma j), gamma_mul_anticomm hj, neg_mul, mul_neg,
        mul_assoc (gamma 0)]
    rw [← mul_one (gamma 0), hstep _ _ 5 (by decide), hstep _ _ 4 (by decide),
      hstep _ _ 3 (by decide), hstep _ _ 2 (by decide), hstep _ _ 1 (by decide)]
    simp only [neg_neg, mul_one]
    rw [← mul_assoc (gamma 0), gamma_mul_self, one_mul]
  have hne0 : M ≠ 0 := by
    intro h0
    have hsq := congrArg (fun X ↦ X * X) h0
    rw [hM_eq, genBasisMat_mul_self, zero_mul] at hsq
    exact one_ne_zero hsq
  have hherm : M.IsHermitian := by
    rw [hM_eq]; exact isHermitian_genBasisMat {1, 2, 3, 4, 5}
  have hanti : gamma7 * M = -(M * gamma7) := by
    have h5 : Odd ({1, 2, 3, 4, 5} : Finset (Fin 6)).card := by decide
    rw [hM_eq, gamma7_mul_genBasisMat, h5.neg_one_pow, neg_one_smul]
  have htr : M.trace = 0 := trace_eq_zero_of_gamma7_anticomm hanti
  refine ⟨hne0, hherm, htr, hanti, fun f g f' g' f123 g123 hEq ↦ ?_⟩
  have hlist_orth : ∀ L : List (Fin 6), L.length ≤ 3 →
      (orderedGammaProd L * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro L hlen
    obtain ⟨c, S, heq, hcard⟩ := exists_genBasisMat_of_list L
    have hne : S ≠ {1, 2, 3, 4, 5} := by
      intro hS
      subst hS
      norm_num at hcard hlen
      omega
    rw [heq, smul_mul_assoc, trace_smul, smul_eq_mul, trace_genBasisMat_mul,
      ite_eq_right (fun h ↦ absurd h hne), mul_zero]
  have h1_orth : ∀ A : Fin 6, (gamma A * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro A
    have h1 : gamma A = orderedGammaProd [A] := by simp
    rw [h1]; exact hlist_orth [A] (by simp)
  have h3_orth : ∀ A B C : Fin 6,
      (gamma A * (gamma B * gamma C) * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro A B C
    have h3 : gamma A * (gamma B * gamma C) = orderedGammaProd [A, B, C] := by simp
    rw [h3]; exact hlist_orth [A, B, C] (by simp)
  have hups_orth : ∀ i : Fin 3, (upsilon i * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro i; obtain ⟨A, hA⟩ := upsilon_eq_gamma i; rw [hA]; exact h1_orth A
  have hlam_orth : ∀ a : Fin 3, (lambda a * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro a; obtain ⟨A, hA⟩ := lambda_eq_gamma a; rw [hA]; exact h1_orth A
  have hupslam_orth : ∀ i a b : Fin 3,
      (upsilon i * (lambda a * lambda b) * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro i a b
    obtain ⟨A, hA⟩ := upsilon_eq_gamma i
    obtain ⟨B, hB⟩ := lambda_eq_gamma a
    obtain ⟨C, hC⟩ := lambda_eq_gamma b
    rw [hA, hB, hC]; exact h3_orth A B C
  have hlamups_orth : ∀ a i j : Fin 3,
      (lambda a * (upsilon i * upsilon j) * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    intro a i j
    obtain ⟨A, hA⟩ := lambda_eq_gamma a
    obtain ⟨B, hB⟩ := upsilon_eq_gamma i
    obtain ⟨C, hC⟩ := upsilon_eq_gamma j
    rw [hA, hB, hC]; exact h3_orth A B C
  have hu123_orth :
      (upsilon 0 * upsilon 1 * upsilon 2 * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    rw [upsilon_zero, upsilon_one, upsilon_two, mul_assoc (gamma 0)]
    exact h3_orth 0 2 4
  have hl123_orth :
      (lambda 0 * lambda 1 * lambda 2 * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    rw [lambda_zero, lambda_one, lambda_two, mul_assoc (gamma 1)]
    exact h3_orth 1 3 5
  have htr26 : (chiralHam26 f g f' g' f123 g123 * genBasisMat {1, 2, 3, 4, 5}).trace = 0 := by
    rw [chiralHam26_def, upsilon123_def, lambda123_def]
    simp only [upsilonProd2_def, lambdaProd2_def,
      add_mul, trace_add, Finset.sum_mul, trace_sum, smul_mul_assoc, mul_smul_comm,
      trace_smul, smul_eq_mul, apply_ite (fun X ↦ X * genBasisMat {1, 2, 3, 4, 5}),
      apply_ite Matrix.trace, zero_mul, trace_zero, hups_orth, hlam_orth, hupslam_orth,
      hlamups_orth, hu123_orth, hl123_orth, mul_zero, ite_self, Finset.sum_const_zero, add_zero]
  have hM_tr : (M * genBasisMat {1, 2, 3, 4, 5}).trace = 8 := by
    rw [hM_eq, genBasisMat_mul_self, trace_one, card_spinorIdx]
    norm_num
  have hcontra := congrArg (fun X ↦ (X * genBasisMat {1, 2, 3, 4, 5}).trace) hEq
  rw [htr26, hM_tr] at hcontra
  norm_num at hcontra

/-- **Discrepancy 2 (`Section 3.1, L537-540`)**: Under entrywise complex conjugation `matConj`,
`Υ₁₂₃` is real (`matConj Υ₁₂₃ = Υ₁₂₃ ≠ -Υ₁₂₃`) whereas `Λ₁₂₃` is pseudo-real
(`matConj Λ₁₂₃ = -Λ₁₂₃ ≠ Λ₁₂₃`), opposite to the reality labels stated in Section 3.1. -/
theorem erratum_degree_three_reality_labels :
    matConj upsilon123 = upsilon123 ∧ matConj upsilon123 ≠ -upsilon123 ∧
    matConj lambda123 = -lambda123 ∧ matConj lambda123 ≠ lambda123 := by
  have hu_ne : upsilon123 ≠ 0 := by
    intro h0
    have hsq := congrArg (fun X ↦ X * X) h0
    rw [upsilon123_eq_pauli, ← mul_kronecker_mul, ← mul_kronecker_mul,
      pauliMat_mul_self, pauliMat_mul_self, one_kronecker_one,
      one_kronecker_one, zero_mul] at hsq
    exact one_ne_zero hsq
  have hl_ne : lambda123 ≠ 0 := by
    intro h0
    have hsq := congrArg (fun X ↦ X * X) h0
    rw [lambda123_eq_pauli, ← mul_kronecker_mul, ← mul_kronecker_mul,
      pauliMat_mul_self, pauliMat_mul_self, pauliMat_mul_self, one_kronecker_one,
      one_kronecker_one, zero_mul] at hsq
    exact one_ne_zero hsq
  refine ⟨matConj_upsilon123, fun h ↦ hu_ne ?_, matConj_lambda123, fun h ↦ hl_ne ?_⟩
  · rw [matConj_upsilon123, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
    exact smul_right_injective (Matrix SpinorIdx SpinorIdx ℂ) (by norm_num : (2 : ℂ) ≠ 0)
      (h.trans (smul_zero _).symm)
  · rw [matConj_lambda123, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h
    exact smul_right_injective (Matrix SpinorIdx SpinorIdx ℂ) (by norm_num : (2 : ℂ) ≠ 0)
      (h.trans (smul_zero _).symm)

/-- Corner wave with the source prefactor `1 / √(8 |mₓ m_y m_z|)` (`L1123`). -/
noncomputable def sourceCornerWave (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec)
    (r : Fin 3 → ℝ) : SpinorVec :=
  ((1 / Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℝ) : ℂ) • evanescentWave m r₀ Ω r

/-- Definitional unfolding of `sourceCornerWave`. -/
theorem sourceCornerWave_def (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    sourceCornerWave m r₀ Ω r =
      ((1 / Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℝ) : ℂ) • evanescentWave m r₀ Ω r := by rfl

/-- **Discrepancy 3 (`L1123, eq. (rl)`)**: With `m = (1, 1, 1)` and unit spinor `Ω = omegaR 3`,
scaling `evanescentWave` by the source prefactor `1 / √(8 |mₓ m_y m_z|) = 1 / √8` yields
total octant `L²` norm squared `1 / 64 ≠ 1`, whereas `normalizedCornerState` with prefactor
`√(8 |mₓ m_y m_z|) = √8` has exact `L²` norm squared `1`. -/
theorem erratum_corner_state_normalization :
    (∫ r in spatialOctant (fun _ ↦ 1) 0,
      ‖(WithLp.toLp 2 (sourceCornerWave (fun _ ↦ 1) 0 (omegaR 3) r) : SpinorSpace)‖ ^ 2) ≠ 1 ∧
    (∫ r in spatialOctant (fun _ ↦ 1) 0,
      ‖(WithLp.toLp 2 (sourceCornerWave (fun _ ↦ 1) 0 (omegaR 3) r) : SpinorSpace)‖ ^ 2) = 1 / 64 ∧
    (∫ r in spatialOctant (fun _ ↦ 1) 0,
      ‖(WithLp.toLp 2 (normalizedCornerState (fun _ ↦ 1) 0 (omegaR 3) r) : SpinorSpace)‖ ^ 2) =
        1 := by
  have hsign1 : (fun i : Fin 3 ↦ Real.sign ((fun _ : Fin 3 ↦ (1 : ℝ)) i)) = (fun _ ↦ 1) := by
    ext i; simp
  have h64 : (∫ r in spatialOctant (fun _ ↦ 1) 0,
      ‖(WithLp.toLp 2 (sourceCornerWave (fun _ ↦ 1) 0 (omegaR 3) r) : SpinorSpace)‖ ^ 2) =
      1 / 64 := by
    have hnorm : ∀ r : Fin 3 → ℝ,
        ‖(WithLp.toLp 2 (sourceCornerWave (fun _ ↦ 1) 0 (omegaR 3) r) : SpinorSpace)‖ ^ 2 =
          (1 / 8 : ℝ) *
            ‖(WithLp.toLp 2 (evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r) : SpinorSpace)‖ ^ 2 := by
      intro r
      have hm1 : 8 * |((1 : ℝ) * 1 * 1)| = 8 := by norm_num
      simp only [sourceCornerWave_def, hm1, spinorSpace_norm_sq_eq, dotProduct, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      calc (((1 / Real.sqrt 8 : ℝ) : ℂ) *
              starRingEnd ℂ (evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r α) *
              (((1 / Real.sqrt 8 : ℝ) : ℂ) *
                evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r α)).re
          = ((((1 / Real.sqrt 8) * (1 / Real.sqrt 8) : ℝ) : ℂ) *
              (starRingEnd ℂ (evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r α) *
                evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r α)).re := by
            rw [Complex.ofReal_mul]; ring_nf
        _ = (1 / 8 : ℝ) *
              (starRingEnd ℂ (evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r α) *
                evanescentWave (fun _ ↦ 1) 0 (omegaR 3) r α).re := by
            rw [hsq, Complex.re_ofReal_mul]
    simp_rw [hnorm]
    have hev := integral_evanescentWave_norm_sq (m := fun _ ↦ 1) (r₀ := 0)
      (fun _ ↦ one_ne_zero) (omegaR 3)
    rw [hsign1, dotProduct_star_omegaR] at hev
    rw [integral_const_mul, hev]
    norm_num
  have hnorm1 := integral_normalizedCornerState_norm_sq (m := fun _ ↦ 1) (r₀ := 0)
    (by norm_num) (dotProduct_star_omegaR 3)
  rw [hsign1] at hnorm1
  exact ⟨by rw [h64]; norm_num, h64, hnorm1⟩

/-- Minus-sign variant `-i ∑_i Υ_i (∂_i - g_i C_i)` of `realSpaceDiracOp` from `eq. (3d)`. -/
noncomputable def wrongSignDiracOp (g : Fin 3 → ℝ) (ψ : (Fin 3 → ℝ) → SpinorVec)
    (r : Fin 3 → ℝ) : SpinorVec :=
  (-I) • ∑ i : Fin 3,
    upsilon i *ᵥ (deriv (fun t ↦ ψ (Function.update r i t)) (r i) -
      (g i : ℂ) • (chiralOp i *ᵥ ψ r))

/-- Definitional unfolding of `wrongSignDiracOp`. -/
theorem wrongSignDiracOp_def (g : Fin 3 → ℝ) (ψ : (Fin 3 → ℝ) → SpinorVec)
    (r : Fin 3 → ℝ) :
    wrongSignDiracOp g ψ r =
      (-I) • ∑ i : Fin 3,
        upsilon i *ᵥ (deriv (fun t ↦ ψ (Function.update r i t)) (r i) -
          (g i : ℂ) • (chiralOp i *ᵥ ψ r)) := by rfl

/-- **Discrepancy 4a (`eq. (3d), L1076`)**: At `g = (1, 1, 1)` and `Ω = omegaR 3` (`θ = (1, 1, 1)`),
the minus-sign operator `-i ∑_i Υ_i (∂_i - g_i C_i)` does NOT annihilate `evanescentWave g 0 Ω`,
whereas `realSpaceDiracOp g` (`-i ∑_i Υ_i (∂_i + g_i C_i)`) annihilates it everywhere on `ℝ³`. -/
theorem erratum_covariant_derivative_sign :
    ¬ (∀ r : Fin 3 → ℝ,
      wrongSignDiracOp (fun _ ↦ 1) (evanescentWave (fun _ ↦ 1) 0 (omegaR 3)) r = 0) ∧
    ∀ r : Fin 3 → ℝ,
      realSpaceDiracOp (fun _ ↦ 1) (evanescentWave (fun _ ↦ 1) 0 (omegaR 3)) r = 0 := by
  let g : Fin 3 → ℝ := fun _ ↦ 1
  let ψ : (Fin 3 → ℝ) → SpinorVec := evanescentWave g 0 (omegaR 3)
  change ¬ (∀ r : Fin 3 → ℝ, wrongSignDiracOp g ψ r = 0) ∧
    ∀ r : Fin 3 → ℝ, realSpaceDiracOp g ψ r = 0
  have hθ : ∀ i : Fin 3, chiralOp i *ᵥ omegaR 3 = (1 : ℂ) • omegaR 3 := by
    intro i
    have hi := chiralOp_mulVec_omegaR 3 i
    have h1 : rightHandedTheta 3 i = 1 := by
      rw [rightHandedTheta_three]
      fin_cases i <;> simp
    rw [h1, Complex.ofReal_one] at hi
    exact hi
  refine ⟨fun hall ↦ ?_, fun r ↦
    realSpaceDiracOp_evanescentWave_eq_zero g (fun _ ↦ 1) 0 (omegaR 3) (by ext i; simp [g]) hθ r⟩
  have h0 := hall 0
  have hψ0 : ψ 0 = omegaR 3 := by simp [ψ, evanescentWave_def]
  have hterm : ∀ i : Fin 3,
      deriv (fun t ↦ ψ (Function.update 0 i t)) ((0 : Fin 3 → ℝ) i) -
        (g i : ℂ) • (chiralOp i *ᵥ ψ 0) = (-2 : ℂ) • omegaR 3 := by
    intro i
    have hd : deriv (fun t ↦ ψ (Function.update 0 i t)) ((0 : Fin 3 → ℝ) i) =
        (-1 : ℂ) • omegaR 3 := by
      have h1 := (hasDerivAt_evanescentWave_coord g 0 (omegaR 3) 0 i).deriv
      change deriv (fun t ↦ ψ (Function.update 0 i t)) ((0 : Fin 3 → ℝ) i) =
        ((-g i : ℝ) : ℂ) • ψ 0 at h1
      rw [h1, hψ0]
      simp [g]
    have hch : (g i : ℂ) • (chiralOp i *ᵥ ψ 0) = (1 : ℂ) • omegaR 3 := by
      simp [g, hψ0, hθ i]
    rw [hd, hch, ← sub_smul]
    norm_num
  have hsum : wrongSignDiracOp g ψ 0 = (2 * I) • ∑ i : Fin 3, upsilon i *ᵥ omegaR 3 := by
    simp only [wrongSignDiracOp_def, hterm, mulVec_smul, ← Finset.smul_sum, smul_smul]
    congr 1; ring
  rw [hsum] at h0
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [smul_eq_zero] at h0
  have hsum0 : (∑ i : Fin 3, upsilon i *ᵥ omegaR 3) = 0 := h0.resolve_left h2I
  have hsq : ((∑ i : Fin 3, upsilon i) * (∑ j : Fin 3, upsilon j)) *ᵥ omegaR 3 = 0 := by
    rw [← mulVec_mulVec, sum_mulVec Finset.univ upsilon (omegaR 3), hsum0, mulVec_zero]
  have h3 : ((∑ i : Fin 3, upsilon i) * (∑ j : Fin 3, upsilon j)) = (3 : ℂ) • 1 := by
    have h01 : upsilon 0 * upsilon 1 = -(upsilon 1 * upsilon 0) :=
      eq_neg_of_add_eq_zero_left (by simpa using upsilon_clifford 0 1)
    have h02 : upsilon 0 * upsilon 2 = -(upsilon 2 * upsilon 0) :=
      eq_neg_of_add_eq_zero_left (by simpa using upsilon_clifford 0 2)
    have h12 : upsilon 1 * upsilon 2 = -(upsilon 2 * upsilon 1) :=
      eq_neg_of_add_eq_zero_left (by simpa using upsilon_clifford 1 2)
    simp only [Fin.sum_univ_three, add_mul, mul_add, upsilon_mul_self, h01, h02, h12]
    calc 1 + upsilon 1 * upsilon 0 + upsilon 2 * upsilon 0 +
          (-(upsilon 1 * upsilon 0) + 1 + upsilon 2 * upsilon 1) +
          (-(upsilon 2 * upsilon 0) + -(upsilon 2 * upsilon 1) + 1)
        = (1 + 1 + 1 : Matrix SpinorIdx SpinorIdx ℂ) := by abel
      _ = (3 : ℂ) • 1 := by
          rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [h3, smul_mulVec, one_mulVec, smul_eq_zero] at hsq
  have hΩ0 : omegaR 3 = 0 := hsq.resolve_left (by norm_num : (3 : ℂ) ≠ 0)
  have hdot := dotProduct_star_omegaR 3
  rw [hΩ0, dotProduct_zero] at hdot
  exact zero_ne_one hdot

/-- **Discrepancy 4b (`Section 4.1, L841`)**: At `Δ = 0` and Dirac point `n = (0, 0, 0)`,
inserting the source sign `g_{l, n_l} = 1 - (-1)^{n_l} Δ_l` into `diracHamAtDiracPoint` disagrees
with `unitSshHam 0 0` (yielding opposite mass sign `+∑ Λ_l` instead of `-∑ Λ_l`). -/
theorem erratum_linearized_mass_sign :
    diracHamAtDiracPoint 0 (fun _ _ ↦ 1) 0 ≠ unitSshHam 0 (diracPoint 0) ∧
    diracHamAtDiracPoint 0 (fun _ _ ↦ -1) 0 = unitSshHam 0 (diracPoint 0) := by
  let Δ : Fin 3 → ℝ := fun _ ↦ 0
  let n : Fin 3 → Fin 2 := fun _ ↦ 0
  let gSource : Fin 3 → Fin 2 → ℝ := fun l m ↦ 1 - (-1 : ℝ) ^ m.1 * Δ l
  have hgs : gSource = fun _ _ ↦ 1 := by ext l m; simp [gSource, Δ]
  have hgm : (fun (l : Fin 3) (m : Fin 2) ↦ (-1 : ℝ) ^ m.1 * Δ l - 1) = fun _ _ ↦ (-1 : ℝ) := by
    ext l m; simp [Δ]
  change diracHamAtDiracPoint n (fun _ _ ↦ 1) 0 ≠ unitSshHam Δ (diracPoint n) ∧
    diracHamAtDiracPoint n (fun _ _ ↦ -1) 0 = unitSshHam Δ (diracPoint n)
  rw [← hgs, ← hgm]
  have hcorr : diracHamAtDiracPoint n (fun l m ↦ (-1 : ℝ) ^ m.1 * Δ l - 1) 0 =
      unitSshHam Δ (diracPoint n) := by
    have h1 := unitSshHam_firstOrder_eq_diracHamAtDiracPoint Δ n 0
    rw [← h1, unitSshHam_eq]
    simp [n, diracPoint_apply]
  have hsrc : diracHamAtDiracPoint n gSource 0 = ∑ l : Fin 3, lambda l := by
    rw [diracHamAtDiracPoint_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [n, gSource, Δ, lambda_eq_neg_I_mul_upsilon_mul_chiralOp]
  have hssh : unitSshHam Δ (diracPoint n) = -(∑ l : Fin 3, lambda l) := by
    rw [unitSshHam_eq]
    simp [Δ, n, diracPoint_apply, Finset.sum_neg_distrib]
  refine ⟨fun heq ↦ ?_, hcorr⟩
  rw [hsrc, hssh, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at heq
  have hsum0 : (∑ l : Fin 3, lambda l) = 0 :=
    smul_right_injective (Matrix SpinorIdx SpinorIdx ℂ) (by norm_num : (2 : ℂ) ≠ 0)
      (heq.trans (smul_zero _).symm)
  have hsq : (∑ l : Fin 3, lambda l) * (∑ l : Fin 3, lambda l) = 0 := by simp [hsum0]
  have h3 : (∑ l : Fin 3, lambda l) * (∑ l : Fin 3, lambda l) = (3 : ℂ) • 1 := by
    have h01 : lambda 0 * lambda 1 = -(lambda 1 * lambda 0) :=
      eq_neg_of_add_eq_zero_left (by simpa using lambda_clifford 0 1)
    have h02 : lambda 0 * lambda 2 = -(lambda 2 * lambda 0) :=
      eq_neg_of_add_eq_zero_left (by simpa using lambda_clifford 0 2)
    have h12 : lambda 1 * lambda 2 = -(lambda 2 * lambda 1) :=
      eq_neg_of_add_eq_zero_left (by simpa using lambda_clifford 1 2)
    simp only [Fin.sum_univ_three, add_mul, mul_add, lambda_mul_self, h01, h02, h12]
    calc 1 + lambda 1 * lambda 0 + lambda 2 * lambda 0 +
          (-(lambda 1 * lambda 0) + 1 + lambda 2 * lambda 1) +
          (-(lambda 2 * lambda 0) + -(lambda 2 * lambda 1) + 1)
        = (1 + 1 + 1 : Matrix SpinorIdx SpinorIdx ℂ) := by abel
      _ = (3 : ℂ) • 1 := by
          rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [h3, smul_eq_zero] at hsq
  rcases hsq with h30 | h10
  · norm_num at h30
  · exact one_ne_zero h10

/-- **Discrepancy 5 (`Section 3.3.2, L798-800`)**: The spatial inversion operator
`I = i M_z M_y M_x` equals `-i Λ₁ Λ₂ Λ₃` (`(-I) • (lambda 0 * lambda 1 * lambda 2)`), which
differs in sign from `+i Λ₁ Λ₂ Λ₃`. -/
theorem erratum_inversion_operator_sign :
    inversionOp = (-I) • (lambda 0 * lambda 1 * lambda 2) ∧
    inversionOp ≠ I • (lambda 0 * lambda 1 * lambda 2) := by
  refine ⟨inversionOp_eq_neg_I_mul_lambda, fun h ↦ ?_⟩
  rw [inversionOp_eq_neg_I_mul_lambda] at h
  have hdiff : ((2 * I) : ℂ) • (lambda 0 * lambda 1 * lambda 2) = 0 := by
    calc ((2 * I) : ℂ) • (lambda 0 * lambda 1 * lambda 2)
        = I • (lambda 0 * lambda 1 * lambda 2) - (-I) • (lambda 0 * lambda 1 * lambda 2) := by
          rw [← sub_smul]; congr 1; ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [smul_eq_zero] at hdiff
  have hprod0 : lambda 0 * lambda 1 * lambda 2 = 0 := hdiff.resolve_left h2I
  have h123 : lambda123 = 0 := by simp [lambda123_def, hprod0]
  have hne := erratum_degree_three_reality_labels.2.2.2
  rw [h123] at hne
  exact hne (by ext i j; simp [matConj_apply])

/-- Indicator function of the unit cube `[0, 1]³ ⊆ ℝ³`. -/
noncomputable def unitBoxIndicator (r : Fin 3 → ℝ) : ℝ :=
  (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) r

/-- Definitional unfolding of `unitBoxIndicator`. -/
theorem unitBoxIndicator_def :
    unitBoxIndicator = (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) := by
  rfl

/-- **Discrepancy 6 (`Section 4.2.2, L1192-1196`)**: Sending `m_i → 0` (`(n + 1)⁻¹ • m₀` as
`n → ∞`) delocalizes `normalizedCornerState` rather than concentrating at `δ₃(r - r₀)`: for
`m₀ = (1, 1, 1)`, `r₀ = 0`, `Ω = omegaR 3`, and `φ = 1_{[0,1]³}` (`φ r₀ = 1`), the `L²` density
integral converges to `0 ≠ (star Ω ⬝ᵥ Ω).re * φ r₀ = 1`, whereas `m_i → ∞` (`(n + 1) • m₀`)
gives the weak `δ₃(r - r₀)` limit proved in `tendsto_integral_normalizedCornerState_mul`. -/
theorem erratum_delta_limit_direction :
    ¬ Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun _ ↦ 1) 0,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • fun _ ↦ 1) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * unitBoxIndicator r)
      atTop (nhds ((star (omegaR 3) ⬝ᵥ omegaR 3).re * unitBoxIndicator 0)) ∧
    (star (omegaR 3) ⬝ᵥ omegaR 3).re * unitBoxIndicator 0 = 1 ∧
    Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun _ ↦ 1) 0,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • fun _ ↦ 1) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * unitBoxIndicator r)
      atTop (nhds 0) := by
  let m₀ : Fin 3 → ℝ := fun _ ↦ 1
  let φ : (Fin 3 → ℝ) → ℝ := unitBoxIndicator
  have hsign1 : (fun i : Fin 3 ↦ Real.sign (m₀ i)) = (fun _ ↦ 1) := by ext i; simp [m₀]
  change ¬ Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun _ ↦ 1) 0,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r)
      atTop (nhds ((star (omegaR 3) ⬝ᵥ omegaR 3).re * φ 0)) ∧
    (star (omegaR 3) ⬝ᵥ omegaR 3).re * φ 0 = 1 ∧
    Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun _ ↦ 1) 0,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r)
      atTop (nhds 0)
  simp_rw [← hsign1]
  let box : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hval : (star (omegaR 3) ⬝ᵥ omegaR 3).re * φ 0 = 1 := by
    simp [φ, unitBoxIndicator_def, dotProduct_star_omegaR, Pi.le_def]
  let O := spatialOctant (fun i ↦ Real.sign (m₀ i)) 0
  have hO_meas : MeasurableSet O := measurableSet_spatialOctant _ _
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox_vol : volume box = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  have hφ_int : Integrable φ volume := by
    rw [show φ = box.indicator (fun _ ↦ (1 : ℝ)) from unitBoxIndicator_def,
      integrable_indicator_iff hbox_meas, integrableOn_const_iff]
    exact Or.inr (by rw [hbox_vol]; exact ENNReal.one_lt_top)
  have hbound : ∀ n : ℕ,
      (0 : ℝ) ≤ ∫ r in O,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r ∧
      (∫ r in O,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r) ≤ 8 / (n + 1 : ℝ) ^ 3 := by
    intro n
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hcoeff : 8 * |((n + 1 : ℝ)⁻¹ * m₀ 0) * ((n + 1 : ℝ)⁻¹ * m₀ 1) *
        ((n + 1 : ℝ)⁻¹ * m₀ 2)| = 8 / (n + 1 : ℝ) ^ 3 := by
      rw [show ((n + 1 : ℝ)⁻¹ * m₀ 0) * ((n + 1 : ℝ)⁻¹ * m₀ 1) * ((n + 1 : ℝ)⁻¹ * m₀ 2) =
          ((n + 1 : ℝ)⁻¹) ^ 3 by simp only [m₀, mul_one]; ring, abs_of_pos (by positivity)]
      field_simp
    have hpt : ∀ r ∈ O,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r ≤ (8 / (n + 1 : ℝ) ^ 3) * φ r := by
      intro r hr
      rw [norm_sq_normalizedCornerState, norm_sq_evanescentWave, dotProduct_star_omegaR,
        Complex.one_re, mul_one]
      simp only [Pi.smul_apply, smul_eq_mul, hcoeff]
      have hexp_le :
          Real.exp (-2 * ∑ i : Fin 3, ((n + 1 : ℝ)⁻¹ * m₀ i) * (r i - (0 : Fin 3 → ℝ) i)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hsum_nonneg :
            0 ≤ ∑ i : Fin 3, ((n + 1 : ℝ)⁻¹ * m₀ i) * (r i - (0 : Fin 3 → ℝ) i) := by
          refine Finset.sum_nonneg fun i _ ↦ ?_
          have hri := (mem_spatialOctant_iff _ _ _).mp hr i
          simp only [m₀, Pi.zero_apply, Real.sign_one, one_mul, sub_zero] at hri ⊢
          exact mul_nonneg (by positivity) hri.le
        linarith
      have hφ_nonneg : 0 ≤ φ r := by
        rw [show φ = box.indicator (fun _ ↦ (1 : ℝ)) from unitBoxIndicator_def]
        exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
      have hmul : (8 / (n + 1 : ℝ) ^ 3) *
          Real.exp (-2 * ∑ i : Fin 3, ((n + 1 : ℝ)⁻¹ * m₀ i) * (r i - (0 : Fin 3 → ℝ) i)) ≤
          8 / (n + 1 : ℝ) ^ 3 :=
        mul_le_of_le_one_right (by positivity) hexp_le
      exact mul_le_mul_of_nonneg_right hmul hφ_nonneg
    have h0 : ∀ r : Fin 3 → ℝ,
        0 ≤ ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r := fun r ↦ by
      refine mul_nonneg (sq_nonneg _) ?_
      rw [show φ = box.indicator (fun _ ↦ (1 : ℝ)) from unitBoxIndicator_def]
      exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    refine ⟨setIntegral_nonneg hO_meas fun r _ ↦ h0 r, ?_⟩
    have hint_rhs : IntegrableOn (fun r ↦ (8 / (n + 1 : ℝ) ^ 3) * φ r) O :=
      (hφ_int.const_mul _).integrableOn
    have hint_lhs : IntegrableOn (fun r ↦
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r) O := by
      refine hint_rhs.mono' ?_ (ae_restrict_of_forall_mem hO_meas fun r hr ↦ ?_)
      · simp_rw [norm_sq_normalizedCornerState, norm_sq_evanescentWave]
        exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
          hφ_int.aestronglyMeasurable.restrict
      · rw [Real.norm_of_nonneg (h0 r)]
        exact hpt r hr
    have h1 : (∫ r in O,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r) ≤ ∫ r in O, (8 / (n + 1 : ℝ) ^ 3) * φ r :=
      setIntegral_mono_on hint_lhs hint_rhs hO_meas hpt
    have h2 : (∫ r in O, (8 / (n + 1 : ℝ) ^ 3) * φ r) = (8 / (n + 1 : ℝ) ^ 3) * ∫ r in O, φ r :=
      integral_const_mul _ _
    have h3 : (∫ r in O, φ r) ≤ 1 := by
      have hle_univ : (∫ r in O, φ r) ≤ ∫ r, φ r := by
        refine setIntegral_le_integral hφ_int (ae_of_all _ fun r ↦ ?_)
        rw [show φ = box.indicator (fun _ ↦ (1 : ℝ)) from unitBoxIndicator_def]
        exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
      have huniv : (∫ r, φ r) = 1 := by
        rw [show φ = box.indicator (fun _ ↦ (1 : ℝ)) from unitBoxIndicator_def,
          integral_indicator hbox_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, hbox_vol]
        simp
      linarith
    exact h1.trans (h2.symm ▸ mul_le_of_le_one_right (by positivity) h3)
  have htend : Tendsto (fun n : ℕ ↦ 8 / (n + 1 : ℝ) ^ 3) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 3) atTop (nhds (0 ^ 3)) :=
      hinv.pow 3
    simpa [div_eq_mul_inv, inv_pow] using hpow.const_mul (8 : ℝ)
  have htend0 : Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun i ↦ Real.sign (m₀ i)) 0,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ)⁻¹ • m₀) 0 (omegaR 3) r) :
          SpinorSpace)‖ ^ 2 * φ r)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)
  exact ⟨fun h1 ↦ zero_ne_one (tendsto_nhds_unique htend0 (hval ▸ h1)), hval, htend0⟩

end ErrataCounterexamples

end Papers.arxiv_2211_02362
