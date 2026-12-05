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

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2211_02362.SpinorEigenstates

/-!
# The 63 Clifford Generators of su(8)

Formalizes the 64-element Hermitian Clifford basis (`1` plus the 63 traceless Hermitian
generators `T_ν` of `eq. (63)`), trace orthogonality, `ℝ`- and `ℂ`-linear independence, and
the exact `31` commuting vs `32` anticommuting split under `Γ₇` from Section 2.1 of
L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological matter and fractional chiral
states* (`arXiv:2211.02362v1`).

## Main declarations

- `orderedGammaProd`, `genBasisMat`: the 64 Clifford basis matrices (`1` plus the 63 traceless
  Hermitian generators `T_ν` of `(63)`).
- `trace_genBasisMat_mul`, `linearIndependent_genBasisMat`, `linearIndependent_complex_genBasisMat`:
  trace orthogonality and linear independence of `{genBasisMat S}`.
- `eq_sum_genBasisMat_of_isHermitian`, `eq_sum_nonempty_genBasisMat_of_isHermitian_of_trace_zero`:
  unique real Clifford expansions (`64` and `63` real degrees of freedom).
- `card_commuting_and_anticommuting_generators`, `card_genBasisMat_by_size`:
  `6 + 15 + 20 + 15 + 6 + 1 = 63` degree breakdown and the exact `31` commuting vs `32`
  anticommuting split of all `63` generators.

## Source correspondence

- `1Manuscript.tex`: Section 2.1 `eqs. (63), (hk)`, lines 206–220.

## Formalization notes

See `Papers/arxiv-2211.02362/README.md` (`## Formalization Notes`)
for the omitted `6` anticommuting Hermitian generators `i Γ₇ Γ_A` (`32` vs `26` chiral parameters).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex

section CliffordBasis63

/-- Ordered matrix product `Γ_{A₁} ⋯ Γ_{A_k}` for a list `L : List (Fin 6)`. -/
def orderedGammaProd (L : List (Fin 6)) : Matrix SpinorIdx SpinorIdx ℂ :=
  (L.map gamma).prod

@[simp]
theorem orderedGammaProd_nil : orderedGammaProd [] = 1 := by rfl

@[simp]
theorem orderedGammaProd_cons (a : Fin 6) (L : List (Fin 6)) :
    orderedGammaProd (a :: L) = gamma a * orderedGammaProd L := by rfl

/-- Unnormalized product commutes/anticommutes with `gamma7` by `(-1) ^ L.length`. -/
theorem gamma7_mul_orderedGammaProd (L : List (Fin 6)) :
    gamma7 * orderedGammaProd L = ((-1 : ℂ) ^ L.length) • (orderedGammaProd L * gamma7) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [orderedGammaProd_cons, List.length_cons, pow_succ]
    calc gamma7 * (gamma a * orderedGammaProd L)
        = (gamma7 * gamma a) * orderedGammaProd L := by rw [mul_assoc]
      _ = (-(gamma a * gamma7)) * orderedGammaProd L := by rw [gamma7_mul_gamma]
      _ = -(gamma a * (gamma7 * orderedGammaProd L)) := by simp [mul_assoc]
      _ = -(gamma a * (((-1 : ℂ) ^ L.length) • (orderedGammaProd L * gamma7))) := by rw [ih]
      _ = (((-1 : ℂ) ^ L.length * -1) • (gamma a * orderedGammaProd L * gamma7)) := by
        simp [neg_smul, mul_assoc]

/-- Hermitian normalized Clifford basis element associated with a subset `S ⊆ Fin 6`:
`I ^ (k*(k-1)/2) • Γ_{A₁} ⋯ Γ_{A_k}` where `k = S.card`. -/
noncomputable def genBasisMat (S : Finset (Fin 6)) : Matrix SpinorIdx SpinorIdx ℂ :=
  (I ^ (S.card * (S.card - 1) / 2)) • orderedGammaProd (S.sort (· ≤ ·))

/-- Definitional unfolding of `genBasisMat`. -/
theorem genBasisMat_def (S : Finset (Fin 6)) :
    genBasisMat S = (I ^ (S.card * (S.card - 1) / 2)) • orderedGammaProd (S.sort (· ≤ ·)) := by rfl

/-- Commutation with `Γ_a` for `a ∉ L`. -/
private lemma gamma_mul_orderedGammaProd_of_not_mem (a : Fin 6) {L : List (Fin 6)}
    (ha : a ∉ L) :
    gamma a * orderedGammaProd L = ((-1 : ℂ) ^ L.length) • (orderedGammaProd L * gamma a) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.Mem.head L)
    have haL : a ∉ L := fun h ↦ ha (List.Mem.tail b h)
    simp only [orderedGammaProd_cons, List.length_cons, pow_succ]
    calc gamma a * (gamma b * orderedGammaProd L)
        = (gamma a * gamma b) * orderedGammaProd L := by rw [mul_assoc]
      _ = (-(gamma b * gamma a)) * orderedGammaProd L := by rw [gamma_mul_anticomm hab]
      _ = -(gamma b * (gamma a * orderedGammaProd L)) := by simp [mul_assoc]
      _ = -(gamma b * (((-1 : ℂ) ^ L.length) • (orderedGammaProd L * gamma a))) := by
        rw [ih haL]
      _ = ((-1 : ℂ) ^ L.length * -1) • (gamma b * orderedGammaProd L * gamma a) := by
        simp [neg_smul, mul_assoc]

/-- Squaring and conjugate-transposing `orderedGammaProd` for duplicate-free lists. -/
private lemma orderedGammaProd_mul_self_and_conj {L : List (Fin 6)} (hL : L.Nodup) :
    orderedGammaProd L * orderedGammaProd L =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • 1 ∧
    (orderedGammaProd L)ᴴ =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • orderedGammaProd L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hsq, hconj⟩ := ih hL.2
    have hcomm := gamma_mul_orderedGammaProd_of_not_mem a hL.1
    have hcomm' : orderedGammaProd L * gamma a =
        ((-1 : ℂ) ^ L.length) • (gamma a * orderedGammaProd L) := by
      rw [hcomm, smul_smul, ← pow_add, ← two_mul,
        Even.neg_one_pow (even_two_mul _), one_smul]
    have hpow : (L.length + 1) * L.length / 2 = L.length * (L.length - 1) / 2 + L.length := by
      cases L.length with
      | zero => simp
      | succ m =>
        have hring : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, hring, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]
    refine ⟨?_, ?_⟩
    · simp only [orderedGammaProd_cons, List.length_cons, Nat.add_sub_cancel]
      calc (gamma a * orderedGammaProd L) * (gamma a * orderedGammaProd L)
          = gamma a * (orderedGammaProd L * gamma a) * orderedGammaProd L := by simp [mul_assoc]
        _ = gamma a * (((-1 : ℂ) ^ L.length) • (gamma a * orderedGammaProd L)) *
              orderedGammaProd L := by rw [hcomm']
        _ = ((-1 : ℂ) ^ L.length) • (gamma a * (gamma a * orderedGammaProd L) *
              orderedGammaProd L) := by rw [mul_smul_comm, smul_mul_assoc]
        _ = ((-1 : ℂ) ^ L.length) • ((gamma a * gamma a) *
              (orderedGammaProd L * orderedGammaProd L)) := by simp only [mul_assoc]
        _ = ((-1 : ℂ) ^ L.length) •
              (((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • 1) := by
            rw [gamma_mul_self, one_mul, hsq]
        _ = ((-1 : ℂ) ^ ((L.length + 1) * L.length / 2)) • 1 := by
            rw [smul_smul, ← pow_add, add_comm, hpow]
    · simp only [orderedGammaProd_cons, List.length_cons, Nat.add_sub_cancel,
        conjTranspose_mul, conjTranspose_gamma, hconj, smul_mul_assoc, hcomm']
      rw [smul_smul, ← pow_add, hpow]

/-- Every `genBasisMat S` is Hermitian. -/
theorem isHermitian_genBasisMat (S : Finset (Fin 6)) : (genBasisMat S).IsHermitian := by
  unfold genBasisMat
  rw [IsHermitian, conjTranspose_smul]
  have hconj := (orderedGammaProd_mul_self_and_conj (S.sort_nodup (· ≤ ·))).2
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rw [hconj, hlen, smul_smul, RCLike.star_def, map_pow, conj_I]
  congr 1
  rw [← mul_pow, show (-I : ℂ) * (-1) = I by ring]

/-- Every `genBasisMat S` squares to `1`. -/
@[simp]
theorem genBasisMat_mul_self (S : Finset (Fin 6)) : genBasisMat S * genBasisMat S = 1 := by
  unfold genBasisMat
  have hsq := (orderedGammaProd_mul_self_and_conj (S.sort_nodup (· ≤ ·))).1
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rw [smul_mul_smul_comm, hsq, hlen, smul_smul, ← pow_add, ← two_mul, pow_mul, I_sq,
    ← mul_pow, show (-1 : ℂ) * (-1) = 1 by ring, one_pow, one_smul]

/-- Trace of `genBasisMat S`: `8` if `S = ∅`, and `0` for all `63` nonempty subsets `S`. -/
@[simp]
theorem trace_genBasisMat (S : Finset (Fin 6)) :
    (genBasisMat S).trace = if S = ∅ then 8 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [genBasisMat, trace_one]
  · simp only [hS, ↓reduceIte]
    unfold genBasisMat
    rw [trace_smul, smul_eq_mul]
    suffices h : (orderedGammaProd (S.sort (· ≤ ·))).trace = 0 by rw [h, mul_zero]
    set L := S.sort (· ≤ ·)
    have hLne : L ≠ [] := by
      intro hem
      apply hS
      rw [← Finset.card_eq_zero, ← Finset.length_sort (r := (· ≤ ·))]
      simp [L, hem]
    have htrace_neg : ∀ U : Matrix SpinorIdx SpinorIdx ℂ,
        U * U = 1 → U * orderedGammaProd L = -(orderedGammaProd L * U) →
        (orderedGammaProd L).trace = 0 := by
      intro U hU2 hanti
      have htr : (orderedGammaProd L).trace = -(orderedGammaProd L).trace := by
        calc (orderedGammaProd L).trace
            = ((orderedGammaProd L * U) * U).trace := by rw [mul_assoc, hU2, mul_one]
          _ = (-(U * orderedGammaProd L) * U).trace := by rw [hanti, neg_neg]
          _ = -((U * orderedGammaProd L) * U).trace := by simp [neg_mul]
          _ = -(U * (U * orderedGammaProd L)).trace := by
              rw [trace_mul_comm (U * orderedGammaProd L) U]
          _ = -(orderedGammaProd L).trace := by rw [← mul_assoc, hU2, one_mul]
      have h2 : (2 : ℂ) * (orderedGammaProd L).trace = 0 := by linear_combination htr
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rcases Nat.even_or_odd L.length with hev | hod
    · obtain ⟨a, L', hL'⟩ := List.exists_cons_of_ne_nil hLne
      have hnodup : (a :: L').Nodup := hL' ▸ S.sort_nodup (· ≤ ·)
      rw [List.nodup_cons] at hnodup
      have hLlen : L'.length + 1 = L.length := by rw [← List.length_cons, ← hL']
      have hodd' : Odd L'.length := by
        rcases hev with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ m => exact ⟨m, by omega⟩
      have hanti : gamma a * orderedGammaProd L = -(orderedGammaProd L * gamma a) := by
        have h' : orderedGammaProd L' * gamma a = -(gamma a * orderedGammaProd L') := by
          rw [gamma_mul_orderedGammaProd_of_not_mem a hnodup.1, hodd'.neg_one_pow, neg_one_smul]
          simp
        rw [hL']
        calc gamma a * orderedGammaProd (a :: L')
            = (gamma a * gamma a) * orderedGammaProd L' := by
                rw [orderedGammaProd_cons, mul_assoc]
          _ = orderedGammaProd L' := by rw [gamma_mul_self, one_mul]
          _ = orderedGammaProd L' * (gamma a * gamma a) := by rw [gamma_mul_self, mul_one]
          _ = (orderedGammaProd L' * gamma a) * gamma a := by rw [mul_assoc]
          _ = (-(gamma a * orderedGammaProd L')) * gamma a := by rw [h']
          _ = -(orderedGammaProd (a :: L') * gamma a) := by
                rw [orderedGammaProd_cons, neg_mul]
      exact htrace_neg (gamma a) (gamma_mul_self a) hanti
    · have hanti : gamma7 * orderedGammaProd L = -(orderedGammaProd L * gamma7) := by
        rw [gamma7_mul_orderedGammaProd, hod.neg_one_pow, neg_one_smul]
      exact htrace_neg gamma7 gamma7_mul_self hanti

private lemma orderedGammaProd_toggle {a : Fin 6} {L : List (Fin 6)}
    (hsort : L.Pairwise (· < ·)) :
    ∃ (c : ℂ) (L' : List (Fin 6)), c ^ 2 = 1 ∧ L'.Pairwise (· < ·) ∧
      (∀ x : Fin 6, x ∈ L' ↔ (x ∈ L ↔ x ≠ a)) ∧
      gamma a * orderedGammaProd L = c • orderedGammaProd L' := by
  induction L with
  | nil =>
    refine ⟨1, [a], by norm_num, by simp, fun x ↦ by simp [eq_comm], by simp⟩
  | cons b L ih =>
    rw [List.pairwise_cons] at hsort
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨1, a :: b :: L, by norm_num, List.pairwise_cons.mpr
        ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hab) (fun h ↦ hab.trans (hsort.1 y h)),
        List.pairwise_cons.mpr hsort⟩, fun x ↦ ?_, by simp⟩
      simp only [List.mem_cons]
      have haL : a ∉ L := fun hx ↦ (hab.trans (hsort.1 a hx)).false
      by_cases hxa : x = a
      · subst hxa; simp [hab.ne, haL]
      · by_cases hxb : x = b <;> simp [hxa, hxb, hab.ne']
    · refine ⟨1, L, by norm_num, hsort.2, fun x ↦ ?_, by
        simp [orderedGammaProd_cons, ← mul_assoc]⟩
      simp only [List.mem_cons]
      by_cases hxa : x = a
      · subst hxa
        have hnot : x ∉ L := fun hx ↦ (hsort.1 x hx).false
        simp [hnot]
      · simp [hxa]
    · obtain ⟨c, L', hc2, hsort', hmem', heq⟩ := ih hsort.2
      refine ⟨-c, b :: L', by simpa using hc2, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hsort'⟩,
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

/-- Trace orthogonality: `tr(T_S T_T) = 8 δ_{S, T}` for all `S, T ⊆ Fin 6`. -/
theorem trace_genBasisMat_mul (S T : Finset (Fin 6)) :
    (genBasisMat S * genBasisMat T).trace = if S = T then 8 else 0 := by
  by_cases hST : S = T
  · subst hST; simp [trace_one]
  · simp only [hST, ↓reduceIte]
    unfold genBasisMat
    simp only [smul_mul_smul_comm, trace_smul, smul_eq_mul]
    suffices h : (orderedGammaProd (S.sort (· ≤ ·)) *
        orderedGammaProd (T.sort (· ≤ ·))).trace = 0 by rw [h, mul_zero]
    have aux : ∀ (L₁ L₂ : List (Fin 6)), L₁.Nodup → L₂.Pairwise (· < ·) →
        ∃ (c : ℂ) (L₃ : List (Fin 6)), L₃.Pairwise (· < ·) ∧
          (∀ x : Fin 6, x ∈ L₃ ↔ Xor (x ∈ L₁) (x ∈ L₂)) ∧
          orderedGammaProd L₁ * orderedGammaProd L₂ = c • orderedGammaProd L₃ := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ _ h2
        exact ⟨1, L₂, h2, fun x ↦ by simp [Xor], by simp⟩
      | cons a L₁ ih =>
        intro L₂ h1 h2
        rw [List.nodup_cons] at h1
        obtain ⟨c₁, L', hsort', hmem', heq'⟩ := ih L₂ h1.2 h2
        obtain ⟨c₂, L₃, _hc₂, hsort₃, hmem₃, heq₃⟩ := @orderedGammaProd_toggle a L' hsort'
        refine ⟨c₁ * c₂, L₃, hsort₃, fun x ↦ ?_, ?_⟩
        · rw [hmem₃, hmem']
          by_cases hxa : x = a
          · subst hxa; simp [h1.1, Xor]
          · simp [hxa, Xor]
        · simp only [orderedGammaProd_cons, mul_assoc, heq', mul_smul_comm, heq₃, smul_smul,
            mul_comm c₁ c₂]
    have hsortS : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
    have hsortT : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((T.pairwise_sort (· ≤ ·)).and (T.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    obtain ⟨c, L₃, hsort₃, hmem₃, heq⟩ := aux _ _ hsortS hsortT
    rw [heq, trace_smul, smul_eq_mul]
    have hL₃ne : L₃ ≠ [] := by
      intro hem
      apply hST
      ext x
      have hx := hmem₃ x
      rw [hem] at hx
      simp only [List.not_mem_nil, false_iff, Finset.mem_sort] at hx
      by_cases hxs : x ∈ S <;> by_cases hxt : x ∈ T <;> simp_all [Xor]
    set S₃ : Finset (Fin 6) := L₃.toFinset
    have hS₃eq : S₃.sort (· ≤ ·) = L₃ := by
      refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
        (S₃.pairwise_sort (· ≤ ·)) (hsort₃.imp le_of_lt) ?_
      rw [List.perm_ext_iff_of_nodup (S₃.sort_nodup _) (hsort₃.imp ne_of_lt)]
      intro x; simp [S₃]
    have hS₃ne : S₃ ≠ ∅ := by
      intro h0
      apply hL₃ne
      have : ∀ x, x ∉ L₃ := fun x hx ↦ by
        have : x ∈ S₃ := List.mem_toFinset.mpr hx
        simp [h0] at this
      exact List.eq_nil_iff_forall_not_mem.mpr this
    have htr := trace_genBasisMat S₃
    simp only [hS₃ne, ↓reduceIte, genBasisMat, hS₃eq, trace_smul, smul_eq_mul] at htr
    have hcne : (I ^ (S₃.card * (S₃.card - 1) / 2)) ≠ 0 := pow_ne_zero _ I_ne_zero
    have htr0 : (orderedGammaProd L₃).trace = 0 := (mul_eq_zero.mp htr).resolve_left hcne
    rw [htr0, mul_zero]

/-- All `64` Clifford basis matrices `{genBasisMat S}` are `ℝ`-linearly independent. -/
theorem linearIndependent_genBasisMat :
    LinearIndependent ℝ (fun S : Finset (Fin 6) ↦ genBasisMat S) := by
  rw [linearIndependent_iff']
  intro s g hsum S hS
  have htr : (genBasisMat S * (∑ T ∈ s, g T • genBasisMat T)).trace =
      (genBasisMat S * 0).trace := by
    rw [hsum]
  simp only [mul_zero, trace_zero, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul,
    Complex.real_smul, trace_genBasisMat_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, hS, ↓reduceIte] at htr
  have h8 : ((g S * 8 : ℝ) : ℂ) = 0 := by simpa [Complex.ofReal_mul] using htr
  have h8r : g S * 8 = 0 := Complex.ofReal_eq_zero.mp h8
  linarith

/-- All `64` Clifford basis matrices `{genBasisMat S}` are `ℂ`-linearly independent. -/
theorem linearIndependent_complex_genBasisMat :
    LinearIndependent ℂ (fun S : Finset (Fin 6) ↦ genBasisMat S) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum S
  have htr : (genBasisMat S * (∑ T, g T • genBasisMat T)).trace = 0 := by
    rw [hsum, mul_zero, trace_zero]
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    trace_genBasisMat_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at htr
  exact (mul_eq_zero.mp htr).resolve_right (by norm_num)

/-- Parity characterization of `Γ₇` commutation with `genBasisMat S`. -/
theorem gamma7_mul_genBasisMat (S : Finset (Fin 6)) :
    gamma7 * genBasisMat S = ((-1 : ℂ) ^ S.card) • (genBasisMat S * gamma7) := by
  unfold genBasisMat
  rw [mul_smul_comm, smul_mul_assoc, gamma7_mul_orderedGammaProd,
    Finset.length_sort, smul_comm]

/-- Singleton basis matrix `genBasisMat {A}` equals `Γ_A`. -/
@[simp]
theorem genBasisMat_singleton (A : Fin 6) : genBasisMat {A} = gamma A := by
  simp [genBasisMat_def]

/-- Full-subset basis matrix `genBasisMat Finset.univ` equals `Γ₇`. -/
@[simp]
theorem genBasisMat_univ : genBasisMat Finset.univ = gamma7 := by
  have hsort : (Finset.univ : Finset (Fin 6)).sort (· ≤ ·) = [0, 1, 2, 3, 4, 5] :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
      (Finset.pairwise_sort _ _) (by decide)
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr
        fun x ↦ by rw [Finset.mem_sort]; fin_cases x <;> decide)
  have hpow : (I : ℂ) ^ (6 * (6 - 1) / 2) = -I := by
    rw [show 6 * (6 - 1) / 2 = 2 * 7 + 1 by decide, pow_add, pow_mul, I_sq, pow_one]
    norm_num
  rw [genBasisMat_def, Finset.card_univ, Fintype.card_fin, hpow, hsort, gamma7_eq_prod_chiralOp,
    chiralOp_zero, chiralOp_one, chiralOp_two]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, orderedGammaProd_cons,
    orderedGammaProd_nil, mul_one, mul_assoc]
  rw [show (I : ℂ) * (I * I) = -I by calc (I : ℂ) * (I * I) = I * (-1) := by rw [I_mul_I]
    _ = -I := by ring]

/-- Counting the `31` commuting (`Even S.card`) and `32` anticommuting (`Odd S.card`)
traceless Hermitian generators of `su(8)` (correcting eq. `(63)`). -/
theorem card_commuting_and_anticommuting_generators :
    (Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.Nonempty ∧ Even S.card)).card = 31 ∧
    (Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.Nonempty ∧ Odd S.card)).card = 32 := by
  decide

/-- Exact cardinality breakdown `6 + 15 + 20 + 15 + 6 + 1 = 63` of `genBasisMat` by Clifford
degree (`eq. (63)`). -/
theorem card_genBasisMat_by_size :
    ((Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 1)).image genBasisMat).card = 6 ∧
    ((Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 2)).image genBasisMat).card = 15 ∧
    ((Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 3)).image genBasisMat).card = 20 ∧
    ((Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 4)).image genBasisMat).card = 15 ∧
    ((Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 5)).image genBasisMat).card = 6 ∧
    ((Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 6)).image genBasisMat).card = 1 := by
  have hinj : Function.Injective genBasisMat := linearIndependent_genBasisMat.injective
  simp only [Finset.card_image_of_injective _ hinj]
  decide

/-- Any matrix anticommuting with `Γ₇` has trace zero. -/
theorem trace_eq_zero_of_gamma7_anticomm {M : Matrix SpinorIdx SpinorIdx ℂ}
    (hanti : gamma7 * M = -(M * gamma7)) : M.trace = 0 := by
  have hmg : M * gamma7 = -(gamma7 * M) := by rw [hanti, neg_neg]
  have htr : M.trace = -M.trace := by
    calc M.trace
        = ((M * gamma7) * gamma7).trace := by rw [mul_assoc, gamma7_mul_self, mul_one]
      _ = (-(gamma7 * M) * gamma7).trace := by rw [hmg]
      _ = -((gamma7 * M) * gamma7).trace := by simp [neg_mul]
      _ = -(gamma7 * (gamma7 * M)).trace := by rw [trace_mul_comm (gamma7 * M) gamma7]
      _ = -M.trace := by rw [← mul_assoc, gamma7_mul_self, one_mul]
  have h2 : (2 : ℂ) * M.trace = 0 := by linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sort_pair {x y : Fin 6} (hxy : x < y) :
    ({x, y} : Finset (Fin 6)).sort (· ≤ ·) = [x, y] := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (Finset.pairwise_sort _ _) (by simp [hxy.le]) ?_
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by simp [hxy.ne])]
  intro w; simp

/-- Degree-2 basis matrix `genBasisMat {x, y}` (`x < y`) equals `i Γ_x Γ_y`. -/
theorem genBasisMat_pair_of_lt {x y : Fin 6} (hxy : x < y) :
    genBasisMat ({x, y} : Finset (Fin 6)) = I • (gamma x * gamma y) := by
  rw [genBasisMat_def, Finset.card_pair hxy.ne, sort_pair hxy]
  have hpow : (I : ℂ) ^ (2 * (2 - 1) / 2) = I := by norm_num
  rw [hpow]
  simp only [orderedGammaProd_cons, orderedGammaProd_nil, mul_one]

private lemma sort_triple {x y z : Fin 6} (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Finset (Fin 6)).sort (· ≤ ·) = [x, y, z] := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (Finset.pairwise_sort _ _) (by simp [hxy.le, hyz.le, (hxy.trans hyz).le]) ?_
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
    (by simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne])]
  intro w; simp

private lemma card_triple' {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin 6)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]

/-- Degree-3 basis matrix `genBasisMat {x, y, z}` (`x < y < z`) equals `-i Γ_x Γ_y Γ_z`. -/
theorem genBasisMat_triple_of_lt {x y z : Fin 6} (hxy : x < y) (hyz : y < z) :
    genBasisMat ({x, y, z} : Finset (Fin 6)) = (-I) • (gamma x * gamma y * gamma z) := by
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    card_triple' hxy.ne (hxy.trans hyz).ne hyz.ne
  rw [genBasisMat_def, hcard, sort_triple hxy hyz]
  have hpow : (I : ℂ) ^ (3 * (3 - 1) / 2) = -I := by
    calc (I : ℂ) ^ (3 * (3 - 1) / 2) = I ^ 3 := rfl
      _ = I ^ 2 * I := by ring
      _ = -I := by rw [I_sq]; ring
  rw [hpow]
  simp only [orderedGammaProd_cons, orderedGammaProd_nil, mul_one, mul_assoc]

/-- Every `8 × 8` Hermitian matrix expands uniquely as an `ℝ`-linear combination of the `64`
Clifford basis matrices (`64` real degrees of freedom). -/
theorem eq_sum_genBasisMat_of_isHermitian {H : Matrix SpinorIdx SpinorIdx ℂ}
    (hH : H.IsHermitian) :
    ∃! c : Finset (Fin 6) → ℝ, H = ∑ S : Finset (Fin 6), (c S : ℂ) • genBasisMat S := by
  let b : Module.Basis (Finset (Fin 6)) ℂ (Matrix SpinorIdx SpinorIdx ℂ) :=
    Module.Basis.mk linearIndependent_complex_genBasisMat
      (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card linearIndependent_complex_genBasisMat,
          Module.finrank_matrix, Fintype.card_finset, card_spinorIdx]
        norm_num)).ge
  let z : Finset (Fin 6) → ℂ := fun S ↦ b.repr H S
  have hH_eq : H = ∑ S : Finset (Fin 6), z S • genBasisMat S := by
    simpa [b, z] using (b.sum_repr H).symm
  have hz : ∀ S : Finset (Fin 6), z S = (genBasisMat S * H).trace / 8 := fun S ↦ by
    have htr := congrArg (fun M ↦ (genBasisMat S * M).trace) hH_eq
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
      trace_genBasisMat_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at htr
    rw [htr]; ring
  have hz_real : ∀ S : Finset (Fin 6), (z S).im = 0 := fun S ↦ by
    have hconj : star (genBasisMat S * H).trace = (genBasisMat S * H).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hH.eq, (isHermitian_genBasisMat S).eq,
        trace_mul_comm]
    have him : (genBasisMat S * H).trace.im = 0 := Complex.conj_eq_iff_im.mp hconj
    simp [hz S, him]
  let c : Finset (Fin 6) → ℝ := fun S ↦ (z S).re
  have hH_c : H = ∑ S : Finset (Fin 6), (c S : ℂ) • genBasisMat S := by
    rw [hH_eq]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    exact Complex.ext rfl (hz_real S)
  refine ⟨c, hH_c, fun c' hc' ↦ ?_⟩
  ext S
  have htr1 : (c' S : ℂ) * 8 = (genBasisMat S * H).trace := by
    have htr := congrArg (fun M ↦ (genBasisMat S * M).trace) hc'
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
      trace_genBasisMat_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at htr
    exact htr.symm
  have htr2 : (c S : ℂ) * 8 = (genBasisMat S * H).trace := by
    have htr := congrArg (fun M ↦ (genBasisMat S * M).trace) hH_c
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
      trace_genBasisMat_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at htr
    exact htr.symm
  have heq : ((c' S : ℂ) - (c S : ℂ)) * 8 = 0 := by
    rw [sub_mul, htr1, htr2, sub_self]
  have heq0 : (c' S : ℂ) = (c S : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by norm_num))
  exact Complex.ofReal_inj.mp heq0

/-- Every traceless `8 × 8` Hermitian matrix expands uniquely as an `ℝ`-linear combination of
the `63` nonempty Clifford basis matrices (`63` real degrees of freedom). -/
theorem eq_sum_nonempty_genBasisMat_of_isHermitian_of_trace_zero
    {H : Matrix SpinorIdx SpinorIdx ℂ} (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃! c : Finset (Fin 6) → ℝ,
      c ∅ = 0 ∧ H = ∑ S : Finset (Fin 6), (c S : ℂ) • genBasisMat S := by
  obtain ⟨c, hc, huniq⟩ := eq_sum_genBasisMat_of_isHermitian hH
  have hc0 : c ∅ = 0 := by
    have htr' := congrArg Matrix.trace hc
    simp only [htr, trace_sum, trace_smul, smul_eq_mul, trace_genBasisMat, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr'
    have h0 : (c ∅ : ℂ) = 0 := (mul_eq_zero.mp htr'.symm).resolve_right (by norm_num)
    exact Complex.ofReal_eq_zero.mp h0
  exact ⟨c, ⟨hc0, hc⟩, fun c' ⟨_, hc'⟩ ↦ huniq c' hc'⟩

end CliffordBasis63

end Papers.arxiv_2211_02362
