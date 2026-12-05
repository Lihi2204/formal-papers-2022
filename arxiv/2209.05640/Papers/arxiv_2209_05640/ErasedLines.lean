module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxu Hou, Mario Blaum, "On MDS Condition
   and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
   Codes", arXiv:2209.05640 (v1), https://arxiv.org/abs/2209.05640. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2209_05640.ErasedLinesBasic
public import Papers.arxiv_2209_05640.RecoverableCriteria

/-!
# Recovery of Erased Lines for Any Slope in GEBR and GBR Codes

Formalizes Theorems 7 and 8 and Example 4 from Section IV.B (`\label{sec:erased}`, lines 895–1298)
of Hanxu Hou and Mario Blaum (*"On MDS Condition and Erased Lines Recovery of Generalized
Expanded-Blaum-Roth Codes and Generalized Blaum-Roth Codes"*, `arXiv:2209.05640v1`):
- Canonical Theorem 7 constructions (`erasedGroupSet`, `canonicalTheta`, `canonicalGoodOffset`,
  `canonicalSlopeWeight`, `isUnit_neg_sub_of_prime_pow`, `canonicalSlopeWeight_eqn`),
- **Theorem 7**: `canonicalGEBRRecoveryMatrix`,
  `gebr_erased_lines_unique_recovery`, `thm_reco_tau1`, distinct-group recovery,
- **Example 4**: `example4RecoveryMatrix`, `example4ErasedLines`,
  `example4_matrix_congruent_gebrLineRecoveryMatrix`, `example4_crt_degree_lt_six`,
  `example4_canonical_recovery`, `example4_canonical_recovery_charTwo`, `example4_unique_recovery`,
  `example4_nonvacuous`,
- **Theorem 8**: `canonicalGBRRecoveryMatrix`,
  `gbr_erased_lines_unique_recovery`, `thm_reco_tau2`, `thm_reco_tau2_nonvacuous`,
- **Explicit CRT tail decoding & reconstruction**: `crtTailDecodePoly`, `decodeLinePolysFromRHS`,
  `reconstructGEBRErasedLinePolys`, `gebr_erased_lines_reconstruct`, `thm_reco_tau1_decode`,
  `reconstructColumnsFromSlopeLines`, `reconstructGBRErasedLinePolys`,
  `gbr_erased_lines_reconstruct`, `thm_reco_tau2_decode`.
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

/-! ## Section IV.B.5: Canonical Theorem 7 Constructions -/

/-- The finite set $\Theta \subseteq \{0, 1, \ldots, \tau - 1\}$ of groups modulo $\tau$
containing at least one erased line among $e_0, \ldots, e_{t-1}$ (lines 1062–1064). -/
def erasedGroupSet (p τ t : ℕ) (e : Fin t → ZMod (p * τ)) : Finset ℕ :=
  Finset.univ.image fun h : Fin t ↦ (e h).val % τ

theorem erasedGroupSet_def (p τ t : ℕ) (e : Fin t → ZMod (p * τ)) :
    erasedGroupSet p τ t e = Finset.univ.image fun h : Fin t ↦ (e h).val % τ := by rfl

@[simp]
theorem mem_erasedGroupSet {p τ t : ℕ} {e : Fin t → ZMod (p * τ)} {μ : ℕ} :
    μ ∈ erasedGroupSet p τ t e ↔ ∃ h : Fin t, (e h).val % τ = μ := by simp [erasedGroupSet]

/-- The number of active erased groups satisfies $\eta = |\Theta| \le \tau$ (for $\tau > 0$)
and $\eta \le t$. -/
theorem card_erasedGroupSet_le {p τ t : ℕ} (hτ : 0 < τ) (e : Fin t → ZMod (p * τ)) :
    (erasedGroupSet p τ t e).card ≤ τ ∧ (erasedGroupSet p τ t e).card ≤ t := by
  refine ⟨(Finset.card_le_card fun μ hμ ↦ ?_).trans_eq (Finset.card_range τ),
    by rw [erasedGroupSet_def]; exact Finset.card_image_le.trans_eq (by simp)⟩
  rcases mem_erasedGroupSet.mp hμ with ⟨h, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hτ)

/-- Canonical increasing enumeration $\theta_0 < \theta_1 < \cdots < \theta_{\eta - 1}$ of
$\Theta = \mathrm{erasedGroupSet}(p, \tau, t, e)$ (lines 1064–1067). -/
def canonicalTheta (p τ t : ℕ) (e : Fin t → ZMod (p * τ)) :
    Fin (erasedGroupSet p τ t e).card → ℕ :=
  fun g ↦ (erasedGroupSet p τ t e).orderEmbOfFin rfl g

theorem canonicalTheta_def (p τ t : ℕ) (e : Fin t → ZMod (p * τ)) :
    canonicalTheta p τ t e = fun g ↦ (erasedGroupSet p τ t e).orderEmbOfFin rfl g := by rfl

@[simp]
theorem canonicalTheta_apply (p τ t : ℕ) (e : Fin t → ZMod (p * τ))
    (g : Fin (erasedGroupSet p τ t e).card) :
    canonicalTheta p τ t e g = (erasedGroupSet p τ t e).orderEmbOfFin rfl g := by rfl

theorem canonicalTheta_mem {p τ t : ℕ} (e : Fin t → ZMod (p * τ))
    (g : Fin (erasedGroupSet p τ t e).card) :
    canonicalTheta p τ t e g ∈ erasedGroupSet p τ t e :=
  Finset.orderEmbOfFin_mem (erasedGroupSet p τ t e) rfl g

theorem canonicalTheta_lt_tau {p τ t : ℕ} (hτ : 0 < τ) (e : Fin t → ZMod (p * τ))
    (g : Fin (erasedGroupSet p τ t e).card) : canonicalTheta p τ t e g < τ := by
  rcases mem_erasedGroupSet.mp (canonicalTheta_mem e g) with ⟨h, hh⟩
  rw [← hh]; exact Nat.mod_lt _ hτ

/-- Canonical increasing enumeration of the good parity-row offsets
$\ell \in \bar{\mathcal{I}} \subseteq \{0, 1, \ldots, r - 1\}$ with $p \nmid (i - \ell)$. -/
def canonicalGoodOffset (p r : ℕ) (i : ℤ) : Fin (slopeGoodOffsets p r i).card → ℕ :=
  fun s ↦ (slopeGoodOffsets p r i).orderEmbOfFin rfl s

theorem canonicalGoodOffset_def (p r : ℕ) (i : ℤ) :
    canonicalGoodOffset p r i = fun s ↦ (slopeGoodOffsets p r i).orderEmbOfFin rfl s := by rfl

@[simp]
theorem canonicalGoodOffset_apply (p r : ℕ) (i : ℤ) (s : Fin (slopeGoodOffsets p r i).card) :
    canonicalGoodOffset p r i s = (slopeGoodOffsets p r i).orderEmbOfFin rfl s := by rfl

theorem canonicalGoodOffset_mem (p r : ℕ) (i : ℤ) (s : Fin (slopeGoodOffsets p r i).card) :
    canonicalGoodOffset p r i s ∈ slopeGoodOffsets p r i :=
  Finset.orderEmbOfFin_mem (slopeGoodOffsets p r i) rfl s

theorem canonicalGoodOffset_lt_r {p r : ℕ} {i : ℤ} (s : Fin (slopeGoodOffsets p r i).card) :
    canonicalGoodOffset p r i s < r :=
  (mem_slopeGoodOffsets.mp (canonicalGoodOffset_mem p r i s)).1

theorem canonicalGoodOffset_not_dvd {p r : ℕ} {i : ℤ} (s : Fin (slopeGoodOffsets p r i).card) :
    ¬ ((p : ℤ) ∣ i - (canonicalGoodOffset p r i s : ℤ)) :=
  (mem_slopeGoodOffsets.mp (canonicalGoodOffset_mem p r i s)).2

/-- Canonical modular weight $w_s = (-(i - \ell_s))^{-1} \bmod p\tau$ for the $s$-th good offset
$\ell_s = \mathrm{canonicalGoodOffset}(p, r, i.\mathrm{val}, s)$ (Theorem 7, lines 1129–1198). -/
def canonicalSlopeWeight (p τ r : ℕ) (i : ZMod (p * τ))
    (s : Fin (slopeGoodOffsets p r i.val).card) : ZMod (p * τ) :=
  (-(i - (canonicalGoodOffset p r i.val s : ZMod (p * τ))))⁻¹

theorem canonicalSlopeWeight_def (p τ r : ℕ) (i : ZMod (p * τ)) :
    canonicalSlopeWeight p τ r i =
      fun s ↦ (-(i - (canonicalGoodOffset p r i.val s : ZMod (p * τ))))⁻¹ := by rfl

@[simp]
theorem canonicalSlopeWeight_apply (p τ r : ℕ) (i : ZMod (p * τ))
    (s : Fin (slopeGoodOffsets p r i.val).card) :
    canonicalSlopeWeight p τ r i s =
      (-(i - (canonicalGoodOffset p r i.val s : ZMod (p * τ))))⁻¹ := by rfl

/-- For prime $p$ and $\tau = p^\nu$, if $p \nmid (i - \ell)$, then $-(i - \ell)$ is a unit in
$\mathbb{Z}_{p\tau}$ (Section IV.B, lines 1165 and 1194–1195). -/
theorem isUnit_neg_sub_of_prime_pow {p ν τ : ℕ} (hp : p.Prime) (hτ : τ = p ^ ν)
    (i : ZMod (p * τ)) {ℓ : ℕ} (hndvd : ¬ ((p : ℤ) ∣ (i.val : ℤ) - (ℓ : ℤ))) :
    IsUnit (-(i - (ℓ : ZMod (p * τ)))) := by
  have : NeZero (p * τ) := ⟨mul_ne_zero hp.ne_zero (hτ ▸ pow_ne_zero ν hp.ne_zero)⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set a : ZMod (p * τ) := -(i - (ℓ : ZMod (p * τ)))
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  have hcop : Nat.Coprime a.val (p ^ (ν + 1)) := by
    refine Nat.Coprime.pow_right (ν + 1) ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hp_dvd
    let φ : ZMod (p * τ) →+* ZMod p := ZMod.castHom (dvd_mul_right p τ) (ZMod p)
    have hφ0 : φ a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]; exact hp_dvd
    have hi : φ i = (i.val : ZMod p) := by rw [← map_natCast φ i.val, ZMod.natCast_zmod_val]
    have hφ_sub : φ a = -(((i.val : ℤ) - (ℓ : ℤ) : ℤ) : ZMod p) := by
      dsimp [a]; rw [map_neg, map_sub, hi, map_natCast]; push_cast; rfl
    rw [hφ_sub, neg_eq_zero] at hφ0; exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hφ0)
  rwa [pow_succ', ← hτ] at hcop

/-- For prime $p$ and $\tau = p^\nu$, every canonical slope weight satisfies Equation (17):
$(i - \ell_s) w_s + 1 = 0$ in $\mathbb{Z}_{p\tau}$. -/
theorem canonicalSlopeWeight_eqn {p ν τ r : ℕ} (hp : p.Prime) (hτ : τ = p ^ ν)
    (i : ZMod (p * τ)) (s : Fin (slopeGoodOffsets p r i.val).card) :
    (i - (canonicalGoodOffset p r i.val s : ZMod (p * τ))) *
      canonicalSlopeWeight p τ r i s + 1 = 0 := by
  have : NeZero (p * τ) := ⟨mul_ne_zero hp.ne_zero (hτ ▸ pow_ne_zero ν hp.ne_zero)⟩
  rw [canonicalSlopeWeight_apply]
  exact mul_neg_inv_add_one_eq_zero
    (ZMod.inv_mul_of_unit _ (isUnit_neg_sub_of_prime_pow hp hτ i (canonicalGoodOffset_not_dvd s)))

/-- Canonical $t \times t$ GEBR line-recovery matrix $\mathbf{G}_{t \times t}$ constructed from
`erasedGroupSet`, `canonicalTheta`, and `canonicalSlopeWeight` for
$t = \eta + |\bar{\mathcal{I}}|$ (Theorem 7, Eq. (14) `\label{eq:thm-rec}`). -/
noncomputable def canonicalGEBRRecoveryMatrix (F : Type*) [Semiring F] {p τ r t : ℕ}
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ))
    (ht : t = (erasedGroupSet p τ t e).card + (slopeGoodOffsets p r i.val).card) :
    Matrix (Fin ((erasedGroupSet p τ t e).card + (slopeGoodOffsets p r i.val).card))
      (Fin ((erasedGroupSet p τ t e).card + (slopeGoodOffsets p r i.val).card)) F[X] :=
  gebrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm) (canonicalTheta p τ t e)
    (canonicalSlopeWeight p τ r i)

theorem canonicalGEBRRecoveryMatrix_def (F : Type*) [Semiring F] {p τ r t : ℕ}
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ))
    (ht : t = (erasedGroupSet p τ t e).card + (slopeGoodOffsets p r i.val).card) :
    canonicalGEBRRecoveryMatrix F i e ht =
      gebrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm) (canonicalTheta p τ t e)
        (canonicalSlopeWeight p τ r i) := by rfl

/-- **Theorem 7 (`\label{thm:reco-tau1}`, Section IV.B, lines 1119–1266)**:
When $k + r \le (p - 1)\tau$ and $\mathbf{G}_{t \times t}$ (`gebrLineRecoveryMatrix`)
is invertible modulo $\Phi_{p,\tau}(x)$, any $t = \eta + m$ erased lines $e_1, \ldots, e_t$
of slope $i$ in $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ are uniquely recoverable from the
remaining lines. -/
theorem gebr_erased_lines_unique_recovery [CommRing F] [CharP F 2]
    {p τ k r η m : ℕ} (hp : 0 < p) (hτ : 0 < τ) [NeZero (p * τ)]
    (hkr : k + r ≤ (p - 1) * τ) {g : F[X]} {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGEBRCodeword p τ k r g s₁) (hs₂ : IsGEBRCodeword p τ k r g s₂)
    (i : ZMod (p * τ)) (e : Fin (η + m) → ZMod (p * τ)) (he : Function.Injective e)
    (θ : Fin η → ℕ) (hθ : ∀ g_idx : Fin η, θ g_idx < τ)
    (u_row : Fin m → Fin r) (w : Fin m → ZMod (p * τ))
    (hw : ∀ s : Fin m, (i - (u_row s : ZMod (p * τ))) * w s + 1 = 0)
    (hcop : IsCoprime (gebrLineRecoveryMatrix F e θ w).det (geomSumPoly F p τ))
    (hagree : ∀ ℓ : ZMod (p * τ), (∀ h : Fin (η + m), ℓ ≠ e h) →
      slopeLinePoly p τ k r s₁ i ℓ = slopeLinePoly p τ k r s₂ i ℓ) :
    (∀ h : Fin (η + m),
      slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h)) ∧ s₁ = s₂ := by
  let diff : ZMod (p * τ) → F[X] := fun ℓ ↦ slopeLinePoly p τ k r (s₁ - s₂) i ℓ
  have hdiff_out : ∀ ℓ, (∀ h, ℓ ≠ e h) → diff ℓ = 0 := fun ℓ hℓ ↦ by
    simp only [diff, slopeLinePoly_sub, hagree ℓ hℓ, sub_self]
  have hhs : IsGEBRCodeword p τ k r g (s₁ - s₂) := hs₁.sub hs₂
  have hdvd_row : ∀ a : Fin (η + m),
      geomSumPoly F p τ ∣ (gebrLineRecoveryMatrix F e θ w).mulVec (fun h ↦ diff (e h)) a := by
    intro a; refine Fin.addCases (fun g_idx ↦ ?_) (fun s_idx ↦ ?_) a
    · have hrow : (gebrLineRecoveryMatrix F e θ w).mulVec (fun h ↦ diff (e h))
          (Fin.castAdd m g_idx) = ∑ ℓ : ZMod (p * τ) with ℓ.val % τ = θ g_idx, diff ℓ := by
        simp only [Matrix.mulVec, dotProduct, gebrLineRecoveryMatrix_castAdd]
        rw [sum_erased_eq_sum_univ_of_eq_outside e he
          (fun ℓ ↦ (if ℓ.val % τ = θ g_idx then (1 : F[X]) else 0) * diff ℓ)
          (fun ℓ hℓ ↦ by rw [hdiff_out ℓ hℓ, mul_zero]), Finset.sum_filter]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp
      rw [hrow, sum_slopeLinePoly_filter_mod_eq_zero hp (hθ g_idx)
        (isGEBRCodeword_iff.mp hhs).1 i]
      exact dvd_zero _
    · have hrow : (gebrLineRecoveryMatrix F e θ w).mulVec (fun h ↦ diff (e h))
          (Fin.natAdd η s_idx) = ∑ ℓ : ZMod (p * τ), X ^ (ℓ * w s_idx).val * diff ℓ := by
        simp only [Matrix.mulVec, dotProduct, gebrLineRecoveryMatrix_natAdd]
        exact sum_erased_eq_sum_univ_of_eq_outside e he
          (fun ℓ ↦ (X : F[X]) ^ (ℓ * w s_idx).val * diff ℓ)
          (fun ℓ hℓ ↦ by rw [hdiff_out ℓ hℓ, mul_zero])
      rw [hrow]; exact dvd_trans
        ⟨1 + X ^ τ, by rw [mul_comm (geomSumPoly F p τ), one_add_X_pow_mul_geomSumPoly]⟩
        (gebr_shifted_sum_slopeLinePoly_dvd hhs (u_row s_idx) i (w s_idx) (hw s_idx))
  have herased : ∀ h : Fin (η + m),
      slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h) := fun h ↦ by
    have h0 := eq_zero_of_geomSumPoly_dvd_of_degree_lt hp hτ
      (dvd_of_isCoprime_det_of_dvd_mulVec hcop hdvd_row h)
      (degree_slopeLinePoly_lt_pred_mul hkr (s₁ - s₂) i (e h))
    simp only [diff, slopeLinePoly_sub, sub_eq_zero] at h0; exact h0
  refine ⟨herased, eq_of_forall_slopeLinePoly_eq i
    (fun j ↦ (memColumnPolyCode_iff.mp ((isGEBRCodeword_iff.mp hs₁).1 j)).1)
    (fun j ↦ (memColumnPolyCode_iff.mp ((isGEBRCodeword_iff.mp hs₂).1 j)).1) fun ℓ ↦ ?_⟩
  by_cases hex : ∃ h, ℓ = e h <;>
    [exact hex.elim fun h hh ↦ hh ▸ herased h; exact hagree ℓ (not_exists.mp hex)]

/-- **Canonical Theorem 7 (`\label{thm:reco-tau1}`, Section IV.B, lines 1119–1266)**:
For prime $p$, $\tau = p^\nu$, $k + r \le (p - 1)\tau$, if `canonicalGEBRRecoveryMatrix F i e ht`
is invertible mod $\Phi_{p,\tau}(x)$, any $t$ erased slope-$i$ lines are uniquely recoverable. -/
theorem thm_reco_tau1 [CommRing F] [CharP F 2]
    {p ν τ k r t : ℕ} (hp : p.Prime) (hτ : τ = p ^ ν)
    (hkr : k + r ≤ (p - 1) * τ) {g : F[X]} {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGEBRCodeword p τ k r g s₁) (hs₂ : IsGEBRCodeword p τ k r g s₂)
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (he : Function.Injective e)
    (ht : t = (erasedGroupSet p τ t e).card + (slopeGoodOffsets p r i.val).card)
    (hcop : IsCoprime (canonicalGEBRRecoveryMatrix F i e ht).det (geomSumPoly F p τ))
    (hagree : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      slopeLinePoly p τ k r s₁ i ℓ = slopeLinePoly p τ k r s₂ i ℓ) :
    (∀ h : Fin t, slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h)) ∧
      s₁ = s₂ := by
  have : NeZero (p * τ) := ⟨mul_ne_zero hp.ne_zero (hτ ▸ pow_ne_zero ν hp.ne_zero)⟩
  have hτ_pos : 0 < τ := hτ ▸ pow_pos hp.pos ν
  rw [canonicalGEBRRecoveryMatrix_def] at hcop
  have hrec := gebr_erased_lines_unique_recovery hp.pos hτ_pos hkr hs₁ hs₂ i
    (e ∘ Fin.cast ht.symm) (he.comp (Fin.cast_injective ht.symm))
    (canonicalTheta p τ t e) (canonicalTheta_lt_tau hτ_pos e)
    (fun s ↦ ⟨canonicalGoodOffset p r i.val s, canonicalGoodOffset_lt_r s⟩)
    (canonicalSlopeWeight p τ r i) (canonicalSlopeWeight_eqn hp hτ i) hcop
    fun ℓ hℓ ↦ hagree ℓ fun h ↦ by simpa [Function.comp_apply] using hℓ (Fin.cast ht h)
  exact ⟨fun h ↦ by simpa [Function.comp_apply] using hrec.1 (Fin.cast ht h), hrec.2⟩

/-- If $t$ erased lines lie in pairwise distinct groups modulo $\tau > 0$, then $t \le \tau$
(Section IV.B, line 1113). -/
theorem le_tau_of_distinct_groups {p τ t : ℕ} (hτ : 0 < τ) (e : Fin t → ZMod (p * τ))
    (hdistinct : ∀ h₁ h₂ : Fin t, h₁ ≠ h₂ → (e h₁).val % τ ≠ (e h₂).val % τ) : t ≤ τ := by
  have hinj : Function.Injective (fun h : Fin t ↦ (⟨(e h).val % τ, Nat.mod_lt _ hτ⟩ : Fin τ)) :=
    fun h₁ h₂ heq ↦ by_contra fun hne ↦ hdistinct h₁ h₂ hne (congr_arg Fin.val heq)
  simpa using Fintype.card_le_of_injective _ hinj

/-- The number of active groups satisfies $\eta = t$ iff the $t$ erased lines lie in pairwise
distinct residue classes modulo $\tau$. -/
theorem erasedGroupSet_card_eq_iff_distinct_groups {p τ t : ℕ} (e : Fin t → ZMod (p * τ)) :
    (erasedGroupSet p τ t e).card = t ↔
      ∀ h₁ h₂ : Fin t, h₁ ≠ h₂ → (e h₁).val % τ ≠ (e h₂).val % τ := by
  conv_lhs => rhs; rw [show t = (Finset.univ : Finset (Fin t)).card by simp]
  rw [erasedGroupSet_def, Finset.card_image_iff]
  exact ⟨fun hinj h₁ h₂ hne hval ↦ hne (hinj (Finset.mem_univ h₁) (Finset.mem_univ h₂) hval),
    fun hd h₁ _ h₂ _ hval ↦ by_contra fun hne ↦ hd h₁ h₂ hne hval⟩

/-- **One-by-one recovery when all erased lines lie in distinct groups** (Section IV.B,
lines 1113–1115): when $\eta = t$ (hence $t \le \tau$), every erased line polynomial and column
polynomial is uniquely recovered from the non-erased lines. -/
theorem gebr_erased_lines_unique_recovery_distinct_groups [CommRing F] [CharP F 2]
    {p τ k r t : ℕ} (hp : 0 < p) (hτ : 0 < τ) {g : F[X]} {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGEBRCodeword p τ k r g s₁) (hs₂ : IsGEBRCodeword p τ k r g s₂)
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ))
    (hdistinct : ∀ h₁ h₂ : Fin t, h₁ ≠ h₂ → (e h₁).val % τ ≠ (e h₂).val % τ)
    (hagree : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      slopeLinePoly p τ k r s₁ i ℓ = slopeLinePoly p τ k r s₂ i ℓ) :
    (∀ h : Fin t, slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h)) ∧
      s₁ = s₂ := by
  have : NeZero (p * τ) := ⟨(Nat.mul_pos hp hτ).ne'⟩
  have herased : ∀ h : Fin t,
      slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h) := fun h ↦ by
    rw [unique_slopeLinePoly_of_distinct_groups hp hτ (isGEBRCodeword_iff.mp hs₁).1 i e
        hdistinct h,
      unique_slopeLinePoly_of_distinct_groups hp hτ (isGEBRCodeword_iff.mp hs₂).1 i e
        hdistinct h]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ hagree ℓ (Finset.mem_filter.mp hℓ).2.2
  refine ⟨herased, eq_of_forall_slopeLinePoly_eq i
    (fun j ↦ (memColumnPolyCode_iff.mp ((isGEBRCodeword_iff.mp hs₁).1 j)).1)
    (fun j ↦ (memColumnPolyCode_iff.mp ((isGEBRCodeword_iff.mp hs₂).1 j)).1) fun ℓ ↦ ?_⟩
  by_cases hex : ∃ h, ℓ = e h <;>
    [exact hex.elim fun h hh ↦ hh ▸ herased h; exact hagree ℓ (not_exists.mp hex)]

/-! ## Section IV.B.5: Example 4 -/

/-- The $4 \times 4$ recovery matrix from Example 4 (`\label{exm:sploe}`, lines 1012–1016) for
$\textsf{GEBR}(3, 3, 4, 2, 2, 1)$ with erased lines $(0, 1, 3, 4)$ of slope $i = 2$. -/
noncomputable def example4RecoveryMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2)[X] :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, X ^ 4, X ^ 8],
    ![1, 0, X ^ 12, X ^ 24], ![0, 1, X ^ 16, X ^ 32]]

theorem example4RecoveryMatrix_def :
    example4RecoveryMatrix = Matrix.of ![![1, 0, 1, 1], ![0, 1, X ^ 4, X ^ 8],
      ![1, 0, X ^ 12, X ^ 24], ![0, 1, X ^ 16, X ^ 32]] := by rfl

/-- The four erased lines $(0, 1, 3, 4)$ of slope $i = 2$ in Example 4. -/
def example4ErasedLines : Fin 4 → ZMod (3 * 3) := ![0, 1, 3, 4]

theorem example4ErasedLines_def : example4ErasedLines = ![0, 1, 3, 4] := by rfl

private theorem two_eq_zero_poly_erased : (2 : (ZMod 2)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 2)[X]) 2

/-- Example 4 (`\label{exm:sploe}`, lines 1024–1025): `example4RecoveryMatrix.det` is congruent to
$x + x^2 + x^5 + x^7$ modulo $1 + x^9$ over $\mathbb{F}_2$. -/
theorem example4_det_mod_one_add_X_pow_nine :
    1 + (X : (ZMod 2)[X]) ^ 9 ∣
      example4RecoveryMatrix.det + (X + X ^ 2 + X ^ 5 + X ^ 7) := by
  refine ⟨X - X ^ 2 - X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14 -
    X ^ 17 + X ^ 19 - X ^ 22 - X ^ 23 + X ^ 26 + X ^ 31 - X ^ 35, ?_⟩
  rw [example4RecoveryMatrix_def]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.succAbove]
  rw [show (X : (ZMod 2)[X]) ^ 12 * X ^ 32 + -(X ^ 24 * X ^ 16) + X ^ 4 * X ^ 24 +
        -(X ^ 8 * X ^ 12) + (-X ^ 32 + X ^ 8) + (-X ^ 4 + X ^ 16) + (X + X ^ 2 + X ^ 5 + X ^ 7) =
        (1 + X ^ 9) * (X - X ^ 2 - X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 + X ^ 13 +
          X ^ 14 - X ^ 17 + X ^ 19 - X ^ 22 - X ^ 23 + X ^ 26 + X ^ 31 - X ^ 35) +
        2 * (X ^ 2 + X ^ 5 - X ^ 20 - X ^ 40 + X ^ 44) by ring,
    two_eq_zero_poly_erased, zero_mul, add_zero]

/-- Example 4 (`\label{exm:sploe}`, lines 1024–1026): $x + x^2 + x^5 + x^7$ is invertible over
$\mathbb{F}_2[x]/(1 + x^3 + x^6)$ with inverse $x + x^2 + x^3 + x^4 + x^5$. -/
theorem example4_det_isCoprime_geomSumPoly :
    IsCoprime (X + X ^ 2 + X ^ 5 + X ^ 7 : (ZMod 2)[X]) (geomSumPoly (ZMod 2) 3 3) := by
  refine ⟨X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5, 1 + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6, ?_⟩
  rw [geomSumPoly_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, zero_mul, pow_zero]
  rw [show (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : (ZMod 2)[X]) * (X + X ^ 2 + X ^ 5 + X ^ 7) +
        (1 + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6) * (1 + X ^ (1 * 3) + X ^ (2 * 3)) =
        1 + 2 * (X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + X ^ 7 + 2 * X ^ 8 +
          2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12) by ring,
    two_eq_zero_poly_erased, zero_mul, add_zero]

private theorem dvd_pow_sub_nine (a k : ℕ) :
    1 + (X : (ZMod 2)[X]) ^ 9 ∣ X ^ (a + 9 * k) - X ^ a := by
  rw [pow_add, pow_mul, CharTwo.sub_eq_add]
  have hfact : (X : (ZMod 2)[X]) ^ a * (X ^ 9) ^ k + X ^ a = X ^ a * ((X ^ 9) ^ k - 1) := by
    rw [CharTwo.sub_eq_add]; ring
  rw [hfact, show (1 + (X : (ZMod 2)[X]) ^ 9) = X ^ 9 - 1 by rw [CharTwo.sub_eq_add, add_comm]]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ k) _

/-- Congruence between `example4RecoveryMatrixᵀ` and `gebrLineRecoveryMatrix` in Example 4
(`\label{exm:sploe}`, lines 1012–1026). -/
theorem example4_matrix_congruent_gebrLineRecoveryMatrix :
    let e4 : Fin 4 → ZMod (3 * 3) := ![0, 1, 3, 4]
    let θ4 : Fin 2 → ℕ := ![0, 1]
    let w4 : Fin 2 → ZMod (3 * 3) := ![4, 8]
    (∀ r c : Fin 4,
      1 + (X : (ZMod 2)[X]) ^ 9 ∣
        example4RecoveryMatrixᵀ r c - gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4 r c) ∧
      (1 + (X : (ZMod 2)[X]) ^ 9 ∣
        example4RecoveryMatrix.det - (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det) ∧
      IsCoprime (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det (geomSumPoly (ZMod 2) 3 3) := by
  intro e4 θ4 w4
  have hentries : ∀ r c : Fin 4, 1 + (X : (ZMod 2)[X]) ^ 9 ∣
      example4RecoveryMatrixᵀ r c - gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4 r c := by
    intro r c; rw [Matrix.transpose_apply, example4RecoveryMatrix_def, Matrix.of_apply]
    refine Fin.addCases (m := 2) (n := 2) (fun r0 ↦ ?_) (fun r1 ↦ ?_) r
    · rw [gebrLineRecoveryMatrix_castAdd]
      fin_cases r0 <;> fin_cases c <;> split_ifs with h <;>
        first | (simp; done) | (exfalso; dsimp [e4, θ4] at h; revert h; decide)
    · rw [gebrLineRecoveryMatrix_natAdd]; fin_cases r1 <;> fin_cases c <;> dsimp [e4, w4]
      · rw [zero_mul, ZMod.val_zero, pow_zero, sub_self]; exact dvd_zero _
      · rw [show (1 * 4 : ZMod (3 * 3)).val = 4 by decide, sub_self]; exact dvd_zero _
      · rw [show (3 * 4 : ZMod (3 * 3)).val = 3 by decide]; exact dvd_pow_sub_nine 3 1
      · rw [show (4 * 4 : ZMod (3 * 3)).val = 7 by decide]; exact dvd_pow_sub_nine 7 1
      · rw [zero_mul, ZMod.val_zero, pow_zero, sub_self]; exact dvd_zero _
      · rw [show (1 * 8 : ZMod (3 * 3)).val = 8 by decide, sub_self]; exact dvd_zero _
      · rw [show (3 * 8 : ZMod (3 * 3)).val = 6 by decide]; exact dvd_pow_sub_nine 6 2
      · rw [show (4 * 8 : ZMod (3 * 3)).val = 5 by decide]; exact dvd_pow_sub_nine 5 3
  have hdet_dvd : 1 + (X : (ZMod 2)[X]) ^ 9 ∣
      example4RecoveryMatrix.det - (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det := by
    have hmap : (toPolyQuot (1 + (X : (ZMod 2)[X]) ^ 9)).mapMatrix example4RecoveryMatrixᵀ =
        (toPolyQuot (1 + (X : (ZMod 2)[X]) ^ 9)).mapMatrix
          (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4) := by
      ext r c; exact toPolyQuot_eq_iff.mpr (hentries r c)
    rw [← toPolyQuot_eq_iff, ← Matrix.det_transpose example4RecoveryMatrix,
      RingHom.map_det, RingHom.map_det, hmap]
  have hgeom9 : geomSumPoly (ZMod 2) 3 3 ∣ 1 + (X : (ZMod 2)[X]) ^ 9 :=
    ⟨1 + X ^ 3, by rw [mul_comm (geomSumPoly (ZMod 2) 3 3), one_add_X_pow_mul_geomSumPoly]⟩
  have hdiff_mod : geomSumPoly (ZMod 2) 3 3 ∣
      (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det + (X + X ^ 2 + X ^ 5 + X ^ 7) := by
    rw [show (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det + (X + X ^ 2 + X ^ 5 + X ^ 7) =
        (example4RecoveryMatrix.det + (X + X ^ 2 + X ^ 5 + X ^ 7)) -
          (example4RecoveryMatrix.det - (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det) by ring]
    exact dvd_sub (dvd_trans hgeom9 example4_det_mod_one_add_X_pow_nine)
      (dvd_trans hgeom9 hdet_dvd)
  rcases hdiff_mod with ⟨q, hq⟩; rcases example4_det_isCoprime_geomSumPoly with ⟨u, v, huv⟩
  refine ⟨hentries, hdet_dvd, ⟨-u, v + u * q, ?_⟩⟩; rw [eq_sub_of_add_eq hq]
  calc -u * (geomSumPoly (ZMod 2) 3 3 * q - (X + X ^ 2 + X ^ 5 + X ^ 7)) +
        (v + u * q) * geomSumPoly (ZMod 2) 3 3
      = u * (X + X ^ 2 + X ^ 5 + X ^ 7) + v * geomSumPoly (ZMod 2) 3 3 := by ring
    _ = 1 := huv

/-- Explicit Chinese Remainder reconstruction identity in Example 4 (`\label{exm:sploe}`,
lines 1038–1050): for any $R(x) = \sum_{\ell=0}^8 a_\ell x^\ell$ of degree $< 9$ over
$\mathbb{F}_2$, $\bar{s}'_i(x) = a_6 + a_7 x + a_8 x^2$ cancels coefficients of degree $\ge 6$ in
$P(x) = \bar{s}'_i(x)(1 + x^3 + x^6) + R(x)$. -/
theorem example4_crt_degree_lt_six {R : (ZMod 2)[X]} (hR : R.degree < (9 : WithBot ℕ)) :
    let s' : (ZMod 2)[X] := C (R.coeff 6) + C (R.coeff 7) * X + C (R.coeff 8) * X ^ 2
    let P : (ZMod 2)[X] := s' * (1 + X ^ 3 + X ^ 6) + R
    P = (∑ ℓ ∈ Finset.range 3, C (R.coeff ℓ + R.coeff (6 + ℓ)) * X ^ ℓ) +
        ∑ ℓ ∈ Finset.Ico 3 6, C (R.coeff ℓ + R.coeff (3 + ℓ)) * X ^ ℓ ∧
      P.degree < (6 : WithBot ℕ) ∧ (1 + X ^ 3 + X ^ 6 ∣ P - R) ∧
      (1 + X ^ 3 ∣ R → 1 + X ^ 3 ∣ P - s') := by
  intro s' P
  have hR_nat : R.natDegree < 9 := by
    rcases eq_or_ne R 0 with rfl | h0 <;>
      [simp; exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hR]
  have hR_sum : R = ∑ ℓ ∈ Finset.range 9, C (R.coeff ℓ) * X ^ ℓ := by
    conv_lhs => rw [as_sum_range' R 9 hR_nat]
    exact Finset.sum_congr rfl fun ℓ _ ↦ C_mul_X_pow_eq_monomial.symm
  have hP_eq : P = (∑ ℓ ∈ Finset.range 3, C (R.coeff ℓ + R.coeff (6 + ℓ)) * X ^ ℓ) +
      ∑ ℓ ∈ Finset.Ico 3 6, C (R.coeff ℓ + R.coeff (3 + ℓ)) * X ^ ℓ := by
    rw [show P = (∑ ℓ ∈ Finset.range 3, C (R.coeff ℓ + R.coeff (6 + ℓ)) * X ^ ℓ) +
          (∑ ℓ ∈ Finset.Ico 3 6, C (R.coeff ℓ + R.coeff (3 + ℓ)) * X ^ ℓ) +
        2 * (C (R.coeff 6) * X ^ 6 + C (R.coeff 7) * X ^ 7 + C (R.coeff 8) * X ^ 8) by
      dsimp [P]; conv_lhs => rw [hR_sum]
      rw [show Finset.Ico 3 6 = {3, 4, 5} by decide]
      simp [s', Finset.sum_range_succ, map_add]; ring,
      two_eq_zero_poly_erased, zero_mul, add_zero]
  have hterm : ∀ (c : ZMod 2) {ℓ : ℕ}, ℓ < 6 → (C c * X ^ ℓ).degree < (6 : WithBot ℕ) :=
    fun c ℓ hℓ ↦ lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast hℓ)
  have hP_deg : P.degree < (6 : WithBot ℕ) := by
    rw [hP_eq]; refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe 6)).mpr
        fun ℓ hℓ ↦ hterm _ (lt_trans (Finset.mem_range.mp hℓ) (by decide)))
    · exact lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe 6)).mpr
        fun ℓ hℓ ↦ hterm _ (Finset.mem_Ico.mp hℓ).2)
  refine ⟨hP_eq, hP_deg, ⟨s', by dsimp [P]; ring⟩, fun hR3 ↦ ?_⟩
  rw [show P - s' = s' * (X ^ 3 + X ^ 6) + R by dsimp [P]; ring]
  exact dvd_add ⟨s' * X ^ 3, by ring⟩ hR3

private theorem det_eq_of_fin_cast {R : Type*} [CommRing R] {m n : ℕ} (h : m = n)
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hab : ∀ i j : Fin m, A i j = B (Fin.cast h i) (Fin.cast h j)) : A.det = B.det := by
  subst h; congr 1; ext i j; exact hab i j

private theorem orderEmbOfFin_two_eq {s : Finset ℕ} (hs : s = {0, 1})
    (hcard : s.card = 2) (g : Fin s.card) :
    s.orderEmbOfFin rfl g = (![0, 1] : Fin 2 → ℕ) (Fin.cast hcard g) := by
  let g0 : Fin s.card := ⟨0, by omega⟩; let g1 : Fin s.card := ⟨1, by omega⟩
  have hmem (x : Fin s.card) : s.orderEmbOfFin rfl x = 0 ∨ s.orderEmbOfFin rfl x = 1 :=
    (Finset.mem_insert.mp (hs ▸ Finset.orderEmbOfFin_mem s rfl x)).imp id Finset.mem_singleton.mp
  have hlt : s.orderEmbOfFin rfl g0 < s.orderEmbOfFin rfl g1 :=
    (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide))
  rcases hmem g0 with h0 | h0 <;> rcases hmem g1 with h1 | h1 <;> try omega
  rcases (show g.val = 0 ∨ g.val = 1 by omega) with hv | hv
  · rw [show Fin.cast hcard g = 0 from Fin.ext hv, show g = g0 from Fin.ext hv, h0]; rfl
  · rw [show Fin.cast hcard g = 1 from Fin.ext hv, show g = g1 from Fin.ext hv, h1]; rfl

private theorem zmod_inv_eq_of_mul_eq_one {n : ℕ} {a b : ZMod n} (h : a * b = 1) :
    a⁻¹ = b := by
  have hu : IsUnit a := ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩
  rw [← one_mul b, ← ZMod.inv_mul_of_unit a hu, mul_assoc, h, mul_one]

theorem example4_erasedGroupSet_card : (erasedGroupSet 3 3 4 example4ErasedLines).card = 2 := by
  rw [show erasedGroupSet 3 3 4 example4ErasedLines = {0, 1} by
    rw [erasedGroupSet_def, example4ErasedLines_def]; decide]; decide

theorem example4_slopeGoodOffsets_card :
    (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card = 2 := by
  rw [show slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val = {0, 1} by
    rw [slopeGoodOffsets_def]; decide]; decide

private theorem example4_canonicalSlopeWeight_eq
    (s : Fin (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card) :
    canonicalSlopeWeight 3 3 2 (2 : ZMod (3 * 3)) s =
      (![4, 8] : Fin 2 → ZMod (3 * 3)) (Fin.cast example4_slopeGoodOffsets_card s) := by
  have hs_eq : slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val = {0, 1} := by
    rw [slopeGoodOffsets_def]; decide
  rw [canonicalSlopeWeight_apply, canonicalGoodOffset_apply,
    orderEmbOfFin_two_eq hs_eq example4_slopeGoodOffsets_card s]
  generalize Fin.cast example4_slopeGoodOffsets_card s = s'
  fin_cases s' <;> exact zmod_inv_eq_of_mul_eq_one (by decide)

/-- Verification that `canonicalGEBRRecoveryMatrix` for Example 4 has
determinant coprime to $\Phi_{3,3}(x) = 1 + x^3 + x^6$. -/
theorem example4_canonical_det_isCoprime
    (ht : 4 = (erasedGroupSet 3 3 4 example4ErasedLines).card +
      (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card) :
    IsCoprime (canonicalGEBRRecoveryMatrix (ZMod 2) (2 : ZMod (3 * 3))
      example4ErasedLines ht).det (geomSumPoly (ZMod 2) 3 3) := by
  let e4 : Fin 4 → ZMod (3 * 3) := ![0, 1, 3, 4]
  let θ4 : Fin 2 → ℕ := ![0, 1]; let w4 : Fin 2 → ZMod (3 * 3) := ![4, 8]
  have hη := example4_erasedGroupSet_card; have hm := example4_slopeGoodOffsets_card
  have hdim : (erasedGroupSet 3 3 4 example4ErasedLines).card +
      (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card = 2 + 2 := by rw [hη, hm]
  have hθ_eq : erasedGroupSet 3 3 4 example4ErasedLines = {0, 1} := by
    rw [erasedGroupSet_def, example4ErasedLines_def]; decide
  have hdet_eq :
      (canonicalGEBRRecoveryMatrix (ZMod 2) (2 : ZMod (3 * 3)) example4ErasedLines ht).det =
        (gebrLineRecoveryMatrix (ZMod 2) e4 θ4 w4).det := by
    refine det_eq_of_fin_cast hdim fun a b ↦ ?_; rw [canonicalGEBRRecoveryMatrix_def]
    have hb : (example4ErasedLines ∘ Fin.cast ht.symm) b = e4 (Fin.cast hdim b) :=
      (congrFun example4ErasedLines_def (Fin.cast ht.symm b)).trans (congrArg e4 (Fin.ext rfl))
    refine Fin.addCases (fun g ↦ ?_) (fun s ↦ ?_) a
    · rw [show Fin.cast hdim (Fin.castAdd _ g) = Fin.castAdd 2 (Fin.cast hη g) from Fin.ext rfl,
        gebrLineRecoveryMatrix_castAdd, gebrLineRecoveryMatrix_castAdd, hb,
        canonicalTheta_apply, orderEmbOfFin_two_eq hθ_eq hη g]
    · rw [show Fin.cast hdim (Fin.natAdd _ s) = Fin.natAdd 2 (Fin.cast hm s) from
          Fin.ext (by simp [hη, add_comm]),
        gebrLineRecoveryMatrix_natAdd, gebrLineRecoveryMatrix_natAdd, hb,
        example4_canonicalSlopeWeight_eq s]
  rw [hdet_eq]; exact example4_matrix_congruent_gebrLineRecoveryMatrix.2.2

/-- Direct verification of Example 4 (`\label{exm:sploe}`, lines 900–1052) via `thm_reco_tau1`. -/
theorem example4_canonical_recovery {s₁ s₂ : Fin 6 → (ZMod 2)[X]}
    (hs₁ : IsGEBRCodeword 3 3 4 2 1 s₁) (hs₂ : IsGEBRCodeword 3 3 4 2 1 s₂)
    (hagree : ∀ ℓ : ZMod (3 * 3), (∀ h : Fin 4, ℓ ≠ example4ErasedLines h) →
      slopeLinePoly 3 3 4 2 s₁ 2 ℓ = slopeLinePoly 3 3 4 2 s₂ 2 ℓ) :
    (∀ h : Fin 4, slopeLinePoly 3 3 4 2 s₁ 2 (example4ErasedLines h) =
        slopeLinePoly 3 3 4 2 s₂ 2 (example4ErasedLines h)) ∧ s₁ = s₂ := by
  have ht : 4 = (erasedGroupSet 3 3 4 example4ErasedLines).card +
      (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card := by
    rw [example4_erasedGroupSet_card, example4_slopeGoodOffsets_card]
  exact thm_reco_tau1 (p := 3) (ν := 1) (τ := 3) (k := 4) (r := 2) (t := 4)
    (by decide) rfl (by decide) hs₁ hs₂ 2 example4ErasedLines
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide) ht
    (example4_canonical_det_isCoprime ht) hagree

/-- Unique recovery of the four erased lines $\{0, 1, 3, 4\}$ of slope $i = 2$ in Example 4. -/
theorem example4_unique_recovery {s₁ s₂ : Fin 6 → (ZMod 2)[X]}
    (hs₁ : IsGEBRCodeword 3 3 4 2 1 s₁) (hs₂ : IsGEBRCodeword 3 3 4 2 1 s₂)
    (hagree : ∀ ℓ : ZMod (3 * 3), (∀ h : Fin 4, ℓ ≠ example4ErasedLines h) →
      slopeLinePoly 3 3 4 2 s₁ 2 ℓ = slopeLinePoly 3 3 4 2 s₂ 2 ℓ) :
    (∀ h : Fin 4, slopeLinePoly 3 3 4 2 s₁ 2 (example4ErasedLines h) =
        slopeLinePoly 3 3 4 2 s₂ 2 (example4ErasedLines h)) ∧ s₁ = s₂ :=
  example4_canonical_recovery hs₁ hs₂ hagree

private theorem zmod2_deg_add_lt {p q : (ZMod 2)[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) (hq : q.degree < (n : WithBot ℕ)) :
    (p + q).degree < (n : WithBot ℕ) := lt_of_le_of_lt (degree_add_le p q) (max_lt hp hq)

private theorem zmod2_deg_X_pow_lt {d n : ℕ} (h : d < n) :
    ((X : (ZMod 2)[X]) ^ d).degree < (n : WithBot ℕ) := by
  rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr h

theorem example4_nonvacuous :
    (erasedGroupSet 3 3 4 example4ErasedLines).card = 2 ∧
      (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card = 2 ∧
      Function.Injective example4ErasedLines ∧
      ∃ s : Fin 6 → (ZMod 2)[X], IsGEBRCodeword 3 3 4 2 1 s ∧ s ≠ 0 := by
  refine ⟨example4_erasedGroupSet_card, example4_slopeGoodOffsets_card,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide,
    ![0, X + X ^ 4, 1 + X + X ^ 3 + X ^ 4, 1 + X ^ 3, 0, 0], ?_, fun hs ↦ ?_⟩
  · rw [isGEBRCodeword_iff]
    have h1 : (1 : (ZMod 2)[X]).degree < ((3 * 3 : ℕ) : WithBot ℕ) := by rw [degree_one]; decide
    have hX : (X : (ZMod 2)[X]).degree < ((3 * 3 : ℕ) : WithBot ℕ) := by rw [degree_X]; decide
    refine ⟨fun j ↦ (memColumnPolyCode_iff).mpr ⟨?_, ?_⟩, fun u ↦ ?_⟩
    · fin_cases j <;> dsimp only <;> first
        | exact WithBot.bot_lt_coe _
        | exact zmod2_deg_add_lt hX (zmod2_deg_X_pow_lt (by decide))
        | exact zmod2_deg_add_lt (zmod2_deg_add_lt (zmod2_deg_add_lt h1 hX)
            (zmod2_deg_X_pow_lt (by decide))) (zmod2_deg_X_pow_lt (by decide))
        | exact zmod2_deg_add_lt h1 (zmod2_deg_X_pow_lt (by decide))
    · fin_cases j <;> dsimp only <;>
        [exact dvd_zero _; exact ⟨X, by simp; ring⟩; exact ⟨1 + X, by simp; ring⟩;
          exact ⟨1, by simp⟩; exact dvd_zero _; exact dvd_zero _]
    · fin_cases u <;> refine ⟨0, ?_⟩
      · rw [show (∑ j : Fin 6, (X : (ZMod 2)[X]) ^ (0 * (j : ℕ)) *
            ![0, X + X ^ 4, 1 + X + X ^ 3 + X ^ 4, 1 + X ^ 3, 0, 0] j) =
            2 * (1 + X + X ^ 3 + X ^ 4) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
            Matrix.cons_val_succ]; ring, two_eq_zero_poly_erased, zero_mul, mul_zero]
      · rw [show (∑ j : Fin 6, (X : (ZMod 2)[X]) ^ (1 * (j : ℕ)) *
            ![0, X + X ^ 4, 1 + X + X ^ 3 + X ^ 4, 1 + X ^ 3, 0, 0] j) =
            2 * (X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Matrix.cons_val_zero,
            Matrix.cons_val_succ, Fin.coe_ofNat_eq_mod]; ring,
          two_eq_zero_poly_erased, zero_mul, mul_zero]
  · have h3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) (congrFun hs 3); simp at h3

/-! ## Section IV.B.6: Theorem 8 -/

/-- Canonical $t \times t$ GBR line-recovery matrix constructed from `canonicalSlopeWeight` for
$t = |\bar{\mathcal{I}}|$ (Theorem 8, lines 1285–1293). -/
noncomputable def canonicalGBRRecoveryMatrix (F : Type*) [Semiring F] {p τ r t : ℕ}
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (ht : t = (slopeGoodOffsets p r i.val).card) :
    Matrix (Fin (slopeGoodOffsets p r i.val).card) (Fin (slopeGoodOffsets p r i.val).card) F[X] :=
  gbrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm) (canonicalSlopeWeight p τ r i)

theorem canonicalGBRRecoveryMatrix_def (F : Type*) [Semiring F] {p τ r t : ℕ}
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (ht : t = (slopeGoodOffsets p r i.val).card) :
    canonicalGBRRecoveryMatrix F i e ht =
      gbrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm) (canonicalSlopeWeight p τ r i) := by rfl

@[simp]
theorem canonicalGBRRecoveryMatrix_apply (F : Type*) [Semiring F] {p τ r t : ℕ}
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (ht : t = (slopeGoodOffsets p r i.val).card)
    (s h : Fin (slopeGoodOffsets p r i.val).card) :
    canonicalGBRRecoveryMatrix F i e ht s h =
      (X : F[X]) ^ (e (Fin.cast ht.symm h) * canonicalSlopeWeight p τ r i s).val := by
  rw [canonicalGBRRecoveryMatrix_def, gbrLineRecoveryMatrix_apply, Function.comp_apply]

/-- **Theorem 8 (`\label{thm:reco-tau2}`, Section IV.B, lines 1281–1298)**:
When $k + r \le (p - 1)\tau$ and `gbrLineRecoveryMatrix F e w` is invertible modulo
$\Phi_{p,\tau}(x)$, any $t$ erased lines $e_1, \ldots, e_t$ of slope $i$ in
$\textsf{GBR}(p, \tau, k, r, q, 1)$ are uniquely recoverable from the remaining lines. -/
theorem gbr_erased_lines_unique_recovery [CommRing F] [CharP F 2]
    {p τ k r t : ℕ} (hp : 0 < p) (hτ : 0 < τ) [NeZero (p * τ)]
    (hkr : k + r ≤ (p - 1) * τ) {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGBRCodeword k r (geomSumPoly F p τ) s₁)
    (hs₂ : IsGBRCodeword k r (geomSumPoly F p τ) s₂)
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (he : Function.Injective e)
    (u_row : Fin t → Fin r) (w : Fin t → ZMod (p * τ))
    (hw : ∀ s : Fin t, (i - (u_row s : ZMod (p * τ))) * w s + 1 = 0)
    (hcop : IsCoprime (gbrLineRecoveryMatrix F e w).det (geomSumPoly F p τ))
    (hagree : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      slopeLinePoly p τ k r s₁ i ℓ = slopeLinePoly p τ k r s₂ i ℓ) :
    (∀ h : Fin t,
      slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h)) ∧ s₁ = s₂ := by
  let diff : ZMod (p * τ) → F[X] := fun ℓ ↦ slopeLinePoly p τ k r (s₁ - s₂) i ℓ
  have hdiff_out : ∀ ℓ, (∀ h, ℓ ≠ e h) → diff ℓ = 0 := fun ℓ hℓ ↦ by
    simp only [diff, slopeLinePoly_sub, hagree ℓ hℓ, sub_self]
  have hhs : IsGBRCodeword k r (geomSumPoly F p τ) (s₁ - s₂) := hs₁.sub hs₂
  have hdvd_row : ∀ s : Fin t,
      geomSumPoly F p τ ∣ (gbrLineRecoveryMatrix F e w).mulVec (fun h ↦ diff (e h)) s := by
    intro s
    have hrow : (gbrLineRecoveryMatrix F e w).mulVec (fun h ↦ diff (e h)) s =
        ∑ ℓ : ZMod (p * τ), X ^ (ℓ * w s).val * diff ℓ := by
      simp only [Matrix.mulVec, dotProduct, gbrLineRecoveryMatrix_apply]
      exact sum_erased_eq_sum_univ_of_eq_outside e he
        (fun ℓ ↦ (X : F[X]) ^ (ℓ * w s).val * diff ℓ)
        (fun ℓ hℓ ↦ by rw [hdiff_out ℓ hℓ, mul_zero])
    rw [hrow]; exact gbr_shifted_sum_slopeLinePoly_dvd hτ hhs (u_row s) i (w s) (hw s)
  have herased : ∀ h : Fin t,
      slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h) := fun h ↦ by
    have h0 := eq_zero_of_geomSumPoly_dvd_of_degree_lt hp hτ
      (dvd_of_isCoprime_det_of_dvd_mulVec hcop hdvd_row h)
      (degree_slopeLinePoly_lt_pred_mul hkr (s₁ - s₂) i (e h))
    simp only [diff, slopeLinePoly_sub, sub_eq_zero] at h0; exact h0
  have hdeg_lt : ∀ s : Fin (k + r) → F[X], IsGBRCodeword k r (geomSumPoly F p τ) s →
      ∀ j : Fin (k + r), (s j).degree < ((p * τ : ℕ) : WithBot ℕ) := fun s hs j ↦
    lt_of_lt_of_le ((isGBRCodeword_iff.mp hs).1 j)
      (WithBot.coe_le_coe.mpr (le_trans (natDegree_geomSumPoly_le p τ)
        (Nat.mul_le_mul_right τ (Nat.sub_le p 1))))
  refine ⟨herased, eq_of_forall_slopeLinePoly_eq i (hdeg_lt s₁ hs₁) (hdeg_lt s₂ hs₂) fun ℓ ↦ ?_⟩
  by_cases hex : ∃ h, ℓ = e h <;>
    [exact hex.elim fun h hh ↦ hh ▸ herased h; exact hagree ℓ (not_exists.mp hex)]

/-- **Canonical Theorem 8 (`\label{thm:reco-tau2}`, Section IV.B, lines 1281–1298)**:
For prime $p$, $\tau = p^\nu$, and $k + r \le (p - 1)\tau$, if
`canonicalGBRRecoveryMatrix F i e ht` is invertible modulo $\Phi_{p,\tau}(x)$, then any $t$
erased lines of slope $i$ in $\textsf{GBR}(p, \tau, k, r, q, 1)$ are uniquely recoverable. -/
theorem thm_reco_tau2 [CommRing F] [CharP F 2]
    {p ν τ k r t : ℕ} (hp : p.Prime) (hτ : τ = p ^ ν)
    (hkr : k + r ≤ (p - 1) * τ) {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGBRCodeword k r (geomSumPoly F p τ) s₁)
    (hs₂ : IsGBRCodeword k r (geomSumPoly F p τ) s₂)
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (he : Function.Injective e)
    (ht : t = (slopeGoodOffsets p r i.val).card)
    (hcop : IsCoprime (canonicalGBRRecoveryMatrix F i e ht).det (geomSumPoly F p τ))
    (hagree : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      slopeLinePoly p τ k r s₁ i ℓ = slopeLinePoly p τ k r s₂ i ℓ) :
    (∀ h : Fin t, slopeLinePoly p τ k r s₁ i (e h) = slopeLinePoly p τ k r s₂ i (e h)) ∧
      s₁ = s₂ := by
  have : NeZero (p * τ) := ⟨mul_ne_zero hp.ne_zero (hτ ▸ pow_ne_zero ν hp.ne_zero)⟩
  have hτ_pos : 0 < τ := hτ ▸ pow_pos hp.pos ν
  rw [canonicalGBRRecoveryMatrix_def] at hcop
  have hrec := gbr_erased_lines_unique_recovery hp.pos hτ_pos hkr hs₁ hs₂ i
    (e ∘ Fin.cast ht.symm) (he.comp (Fin.cast_injective ht.symm))
    (fun s ↦ ⟨canonicalGoodOffset p r i.val s, canonicalGoodOffset_lt_r s⟩)
    (canonicalSlopeWeight p τ r i) (canonicalSlopeWeight_eqn hp hτ i) hcop
    fun ℓ hℓ ↦ hagree ℓ fun h ↦ by simpa [Function.comp_apply] using hℓ (Fin.cast ht h)
  exact ⟨fun h ↦ by simpa [Function.comp_apply] using hrec.1 (Fin.cast ht h), hrec.2⟩

/-- Concrete non-vacuity witness for `thm_reco_tau2` ($p = 3, \tau = 3, k = 4, r = 2, i = 2$,
$e = (0, 1)$). -/
theorem thm_reco_tau2_nonvacuous :
    let e : Fin 2 → ZMod (3 * 3) := ![0, 1]
    ∃ ht : 2 = (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card,
      Nat.Prime 3 ∧ (3 : ℕ) = 3 ^ 1 ∧ 4 + 2 ≤ (3 - 1) * 3 ∧ Function.Injective e ∧
        IsCoprime (canonicalGBRRecoveryMatrix (ZMod 2) (2 : ZMod (3 * 3)) e ht).det
          (geomSumPoly (ZMod 2) 3 3) ∧
        ∃ s : Fin 6 → (ZMod 2)[X], IsGBRCodeword 4 2 (geomSumPoly (ZMod 2) 3 3) s ∧ s ≠ 0 := by
  intro e; have ht := example4_slopeGoodOffsets_card.symm
  refine ⟨ht, by decide, rfl, by decide,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide,
    ?_, ![0, X, 1 + X, 1, 0, 0], ?_, fun hs ↦ ?_⟩
  · have hdet : (canonicalGBRRecoveryMatrix (ZMod 2) (2 : ZMod (3 * 3)) e ht).det =
        (X : (ZMod 2)[X]) ^ 8 - X ^ 4 := by
      let M : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] := Matrix.of ![![1, X ^ 4], ![1, X ^ 8]]
      have hM : (canonicalGBRRecoveryMatrix (ZMod 2) (2 : ZMod (3 * 3)) e ht).det = M.det := by
        refine det_eq_of_fin_cast example4_slopeGoodOffsets_card fun s h ↦ ?_
        rw [canonicalGBRRecoveryMatrix_apply, example4_canonicalSlopeWeight_eq s,
          show e (Fin.cast ht.symm h) = e (Fin.cast example4_slopeGoodOffsets_card h) from
            congrArg e (Fin.ext rfl)]
        generalize Fin.cast example4_slopeGoodOffsets_card s = s'
        generalize Fin.cast example4_slopeGoodOffsets_card h = h'
        fin_cases s' <;> fin_cases h' <;> dsimp [M, e] <;>
          first | (rw [zero_mul, ZMod.val_zero, pow_zero]) | rfl
      rw [hM, Matrix.det_fin_two_of]; ring
    rw [hdet]; refine ⟨X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5, 1 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7, ?_⟩
    rw [geomSumPoly_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, zero_mul, pow_zero]
    rw [show (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : (ZMod 2)[X]) * (X ^ 8 - X ^ 4) +
        (1 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7) * (1 + X ^ (1 * 3) + X ^ (2 * 3)) =
        1 + 2 * (X ^ 3 + X ^ 6 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13) by ring,
      two_eq_zero_poly_erased, zero_mul, add_zero]
  · rw [isGBRCodeword_iff]
    have hnat : (geomSumPoly (ZMod 2) 3 3).natDegree = 6 := by
      have hdeg : ((1 : (ZMod 2)[X]) + X ^ 3).degree < ((X : (ZMod 2)[X]) ^ 6).degree := by
        rw [degree_X_pow]
        exact zmod2_deg_add_lt (by rw [degree_one]; decide) (zmod2_deg_X_pow_lt (by decide))
      rw [geomSumPoly_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, zero_mul, pow_zero]
      rw [show (1 : (ZMod 2)[X]) + X ^ (1 * 3) + X ^ (2 * 3) = X ^ 6 + (1 + X ^ 3) by ring,
        natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
    have h1 : (1 : (ZMod 2)[X]).degree < (6 : WithBot ℕ) := by rw [degree_one]; decide
    have hX : (X : (ZMod 2)[X]).degree < (6 : WithBot ℕ) := by rw [degree_X]; decide
    refine ⟨fun j ↦ ?_, fun u ↦ ?_⟩
    · rw [hnat]; fin_cases j <;> dsimp only <;> first
        | exact WithBot.bot_lt_coe _ | exact hX | exact zmod2_deg_add_lt h1 hX | exact h1
    · fin_cases u <;> refine ⟨0, ?_⟩
      · rw [show (∑ j : Fin 6, (X : (ZMod 2)[X]) ^ (0 * (j : ℕ)) *
            ![0, X, 1 + X, 1, 0, 0] j) = 2 * (1 + X) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
            Matrix.cons_val_succ]; ring,
          two_eq_zero_poly_erased, zero_mul, mul_zero]
      · rw [show (∑ j : Fin 6, (X : (ZMod 2)[X]) ^ (1 * (j : ℕ)) *
            ![0, X, 1 + X, 1, 0, 0] j) = 2 * (X ^ 2 + X ^ 3) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Matrix.cons_val_zero,
            Matrix.cons_val_succ, Fin.coe_ofNat_eq_mod]; ring,
          two_eq_zero_poly_erased, zero_mul, mul_zero]
  · have h3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) (congrFun hs 3); simp at h3

/-! ## Section IV.B.7: Explicit CRT Tail Decoder and Line/Column Reconstruction -/

private theorem finset_sum_coeff_erased [Semiring F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- Explicit Chinese Remainder top-tail decoder (`main.tex:1038-1050`, `1259-1263`):
given a representative $R(x) \in F[x]$ of degree $< p\tau$ congruent modulo $\Phi_{p,\tau}(x)$ to a
polynomial $f(x)$ whose last $\tau$ coefficients (degrees $\ge (p - 1)\tau$) vanish,
`crtTailDecodePoly p τ R` subtracts
$(\sum_{\mu=0}^{\tau-1} R_{(p-1)\tau+\mu} x^\mu)\Phi_{p,\tau}(x)$
(added in characteristic $2$) to recover $f(x)$ explicitly. -/
noncomputable def crtTailDecodePoly [Semiring F] (p τ : ℕ) (R : F[X]) : F[X] :=
  (∑ μ ∈ Finset.range τ, C (R.coeff ((p - 1) * τ + μ)) * X ^ μ) * geomSumPoly F p τ + R

theorem crtTailDecodePoly_def [Semiring F] (p τ : ℕ) (R : F[X]) :
    crtTailDecodePoly p τ R =
      (∑ μ ∈ Finset.range τ, C (R.coeff ((p - 1) * τ + μ)) * X ^ μ) *
        geomSumPoly F p τ + R := by
  rfl

/-- Correctness of `crtTailDecodePoly` over any characteristic-$2$ commutative ring:
if $0 < p$, $0 < \tau$, $\deg(R) < p\tau$, $\deg(f) < (p - 1)\tau$, and $\Phi_{p,\tau}(x) \mid
R(x) - f(x)$, then `crtTailDecodePoly p τ R = f`. -/
theorem crtTailDecodePoly_eq_of_degree_lt [CommRing F] [CharP F 2] {p τ : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) {R f : F[X]}
    (hR : R.degree < ((p * τ : ℕ) : WithBot ℕ))
    (hf : f.degree < (((p - 1) * τ : ℕ) : WithBot ℕ))
    (hdvd : geomSumPoly F p τ ∣ R - f) :
    crtTailDecodePoly p τ R = f := by
  rcases hdvd with ⟨q, hq⟩
  rw [mul_comm] at hq
  have hle : (((p - 1) * τ : ℕ) : WithBot ℕ) ≤ ((p * τ : ℕ) : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right τ (Nat.sub_le p 1))
  have hsub_deg : (q * geomSumPoly F p τ).degree < ((p * τ : ℕ) : WithBot ℕ) := by
    rw [← hq]
    exact lt_of_le_of_lt (degree_sub_le R f) (max_lt hR (lt_of_lt_of_le hf hle))
  have hq_deg : q.degree < ((τ : ℕ) : WithBot ℕ) :=
    degree_lt_tau_of_mul_geomSumPoly_degree_lt hp hτ hsub_deg
  have hq_eq : q = ∑ μ ∈ Finset.range τ, C (R.coeff ((p - 1) * τ + μ)) * X ^ μ := by
    ext m
    rw [finset_sum_coeff_erased]
    by_cases hm : m < τ
    · rw [Finset.sum_eq_single m]
      · simp only [coeff_C_mul_X_pow, ↓reduceIte]
        have hcm := coeff_mul_geomSumPoly_of_degree_lt (Nat.sub_lt hp Nat.one_pos) hm hq_deg
        have hf0 : f.coeff ((p - 1) * τ + m) = 0 :=
          coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)))
        rw [← hq, coeff_sub, hf0, sub_zero] at hcm
        exact hcm.symm
      · intro μ _ hne
        rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ False.elim (hne.symm h)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hm))
    · have hq0 : q.coeff m = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq_deg (WithBot.coe_le_coe.mpr (not_lt.mp hm)))
      have hrhs0 :
          (∑ μ ∈ Finset.range τ, (C (R.coeff ((p - 1) * τ + μ)) * X ^ μ).coeff m) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        have hμ_lt : μ < τ := Finset.mem_range.mp hμ
        rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : m ≠ μ) h)]
      rw [hq0, hrhs0]
  rw [crtTailDecodePoly_def, ← hq_eq, ← hq, CharTwo.sub_eq_add, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]

/-- Explicit solver for a linear system $M u \equiv \mathrm{rhs} \pmod{\Phi_{p,\tau}(x)}$ with
unknowns $u_h$ satisfying $\deg(u_h) < (p - 1)\tau$, using the Bézout inverse of $\det(M)$ modulo
$\Phi_{p,\tau}(x)$, cyclic reduction modulo $1 + x^{p\tau}$, and `crtTailDecodePoly`
(Theorems 5, 7, 8 and Lemma 6, `main.tex:802-832`, `1027-1051`, `1259-1263`). -/
noncomputable def decodeLinePolysFromRHS [CommRing F] {p τ t : ℕ} [NeZero (p * τ)]
    (M : Matrix (Fin t) (Fin t) F[X]) (rhs : Fin t → F[X])
    (hcop : IsCoprime M.det (geomSumPoly F p τ)) : Fin t → F[X] :=
  fun h ↦ crtTailDecodePoly p τ (cyclicRepr (p * τ) (hcop.choose * (M.adjugate.mulVec rhs h)))

/-- Correctness of `decodeLinePolysFromRHS`: if $\deg(u_h) < (p - 1)\tau$ and
$\Phi_{p,\tau}(x) \mid (M u - \mathrm{rhs})_a$ for every row $a$, then
`decodeLinePolysFromRHS M rhs hcop h = u h` for all $h$. -/
theorem decodeLinePolysFromRHS_eq [CommRing F] [CharP F 2] {p τ t : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) [NeZero (p * τ)]
    {M : Matrix (Fin t) (Fin t) F[X]} {rhs u : Fin t → F[X]}
    (hcop : IsCoprime M.det (geomSumPoly F p τ))
    (hu_deg : ∀ h : Fin t, (u h).degree < (((p - 1) * τ : ℕ) : WithBot ℕ))
    (hsys : ∀ a : Fin t, geomSumPoly F p τ ∣ M.mulVec u a - rhs a) (h : Fin t) :
    decodeLinePolysFromRHS M rhs hcop h = u h := by
  let c₁ : F[X] := hcop.choose
  let c₂ : F[X] := hcop.choose_spec.choose
  have hbez : c₁ * M.det + c₂ * geomSumPoly F p τ = 1 := hcop.choose_spec.choose_spec
  let raw : F[X] := c₁ * (M.adjugate.mulVec rhs h)
  let R : F[X] := cyclicRepr (p * τ) raw
  have hR_deg : R.degree < ((p * τ : ℕ) : WithBot ℕ) := degree_cyclicRepr_lt (p * τ) raw
  have hdvd_R : geomSumPoly F p τ ∣ R - raw := by
    have hm_dvd : geomSumPoly F p τ ∣ 1 + (X : F[X]) ^ (p * τ) :=
      ⟨1 + X ^ τ, by rw [mul_comm (geomSumPoly F p τ), one_add_X_pow_mul_geomSumPoly]⟩
    have hsum := dvd_trans hm_dvd (one_add_X_pow_dvd_add_cyclicRepr' (p * τ) raw)
    rwa [← CharTwo.sub_eq_add, CharTwo.sub_eq_add raw R, add_comm raw R,
      ← CharTwo.sub_eq_add R raw] at hsum
  have hadj_u : M.adjugate.mulVec (M.mulVec u) h = M.det * u h := by
    have h1 := congrFun (Matrix.mulVec_mulVec u M.adjugate M) h
    rw [h1, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hdvd_diff : geomSumPoly F p τ ∣ M.det * u h - M.adjugate.mulVec rhs h := by
    have hvec : M.det * u h - M.adjugate.mulVec rhs h =
        ∑ a : Fin t, M.adjugate h a * (M.mulVec u a - rhs a) := by
      rw [← hadj_u]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hvec]
    exact Finset.dvd_sum fun a _ ↦ dvd_mul_of_dvd_right (hsys a) _
  have hdvd_c₁ : geomSumPoly F p τ ∣ c₁ * M.det * u h - raw := by
    have heq : c₁ * M.det * u h - raw = c₁ * (M.det * u h - M.adjugate.mulVec rhs h) := by
      dsimp [raw]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right hdvd_diff c₁
  have hdvd_u_det : geomSumPoly F p τ ∣ u h - c₁ * M.det * u h := by
    refine ⟨c₂ * u h, ?_⟩
    calc u h - c₁ * M.det * u h = (1 - c₁ * M.det) * u h := by ring
      _ = (c₂ * geomSumPoly F p τ) * u h := by
          rw [show 1 - c₁ * M.det = c₂ * geomSumPoly F p τ from
            (eq_sub_of_add_eq' hbez).symm]
      _ = geomSumPoly F p τ * (c₂ * u h) := by ring
  have hdvd_u : geomSumPoly F p τ ∣ u h - raw := by
    have heq : u h - raw = (u h - c₁ * M.det * u h) + (c₁ * M.det * u h - raw) := by ring
    rw [heq]
    exact dvd_add hdvd_u_det hdvd_c₁
  have hdvd : geomSumPoly F p τ ∣ R - u h := by
    have heq : R - u h = (R - raw) - (u h - raw) := by ring
    rw [heq]
    exact dvd_sub hdvd_R hdvd_u
  exact crtTailDecodePoly_eq_of_degree_lt hp hτ hR_deg (hu_deg h) hdvd

/-- Explicit right-hand side vector computed solely from non-erased slope-$i$ line polynomials
`known` for the GEBR recovery system of Theorem 7. -/
noncomputable def gebrErasedLinesRHS [Semiring F] {p τ η m : ℕ} [NeZero (p * τ)]
    (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ) (w : Fin m → ZMod (p * τ))
    (known : ZMod (p * τ) → F[X]) : Fin (η + m) → F[X] :=
  Fin.addCases
    (fun g_idx ↦
      ∑ ℓ : ZMod (p * τ) with ℓ.val % τ = θ g_idx ∧ ∀ h : Fin (η + m), ℓ ≠ e h, known ℓ)
    (fun s_idx ↦
      ∑ ℓ : ZMod (p * τ) with ∀ h : Fin (η + m), ℓ ≠ e h, X ^ (ℓ * w s_idx).val * known ℓ)

/-- Explicit erased-line polynomial decoder for GEBR codes (Theorem 7). -/
noncomputable def reconstructGEBRErasedLinePolys (F : Type*) [CommRing F] {p τ η m : ℕ}
    [NeZero (p * τ)] (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ)
    (w : Fin m → ZMod (p * τ)) (known : ZMod (p * τ) → F[X])
    (hcop : IsCoprime (gebrLineRecoveryMatrix F e θ w).det (geomSumPoly F p τ)) :
    Fin (η + m) → F[X] :=
  decodeLinePolysFromRHS (gebrLineRecoveryMatrix F e θ w)
    (gebrErasedLinesRHS e θ w known) hcop

/-- **Explicit recovery theorem for GEBR codes (Theorem 7)**:
Given only the surviving line polynomials `known` (agreeing with `slopeLinePoly p τ k r s i` away
from $e_0, \ldots, e_{t-1}$), `reconstructGEBRErasedLinePolys` explicitly reconstructs every erased
line polynomial `slopeLinePoly p τ k r s i (e h)`. -/
theorem gebr_erased_lines_reconstruct [CommRing F] [CharP F 2]
    {p τ k r η m : ℕ} (hp : 0 < p) (hτ : 0 < τ) [NeZero (p * τ)]
    (hkr : k + r ≤ (p - 1) * τ) {g : F[X]} {s : Fin (k + r) → F[X]}
    (hs : IsGEBRCodeword p τ k r g s) (i : ZMod (p * τ))
    (e : Fin (η + m) → ZMod (p * τ)) (he : Function.Injective e)
    (θ : Fin η → ℕ) (hθ : ∀ g_idx : Fin η, θ g_idx < τ)
    (u_row : Fin m → Fin r) (w : Fin m → ZMod (p * τ))
    (hw : ∀ s_idx : Fin m, (i - (u_row s_idx : ZMod (p * τ))) * w s_idx + 1 = 0)
    (hcop : IsCoprime (gebrLineRecoveryMatrix F e θ w).det (geomSumPoly F p τ))
    (known : ZMod (p * τ) → F[X])
    (hknown : ∀ ℓ : ZMod (p * τ), (∀ h : Fin (η + m), ℓ ≠ e h) →
      known ℓ = slopeLinePoly p τ k r s i ℓ) (h : Fin (η + m)) :
    reconstructGEBRErasedLinePolys F e θ w known hcop h = slopeLinePoly p τ k r s i (e h) := by
  classical
  let u : Fin (η + m) → F[X] := fun h' ↦ slopeLinePoly p τ k r s i (e h')
  refine decodeLinePolysFromRHS_eq hp hτ hcop
    (fun h' ↦ degree_slopeLinePoly_lt_pred_mul hkr s i (e h')) (fun a ↦ ?_) h
  refine Fin.addCases (fun g_idx ↦ ?_) (fun s_idx ↦ ?_) a
  · let erasedFilter : Finset (ZMod (p * τ)) :=
      Finset.univ.filter fun ℓ : ZMod (p * τ) ↦ ℓ.val % τ = θ g_idx ∧ ∃ h', ℓ = e h'
    let nonErasedFilter : Finset (ZMod (p * τ)) :=
      Finset.univ.filter fun ℓ : ZMod (p * τ) ↦ ℓ.val % τ = θ g_idx ∧ ∀ h', ℓ ≠ e h'
    have hpart :
        Finset.univ.filter (fun ℓ : ZMod (p * τ) ↦ ℓ.val % τ = θ g_idx) =
          erasedFilter ∪ nonErasedFilter := by
      ext ℓ
      simp only [erasedFilter, nonErasedFilter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hex : ∃ h', ℓ = e h'
      · exact ⟨fun hmod ↦ Or.inl ⟨hmod, hex⟩, fun h_or ↦ h_or.elim And.left And.left⟩
      · exact ⟨fun hmod ↦ Or.inr ⟨hmod, not_exists.mp hex⟩,
          fun h_or ↦ h_or.elim And.left And.left⟩
    have hdisj : Disjoint erasedFilter nonErasedFilter := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      rcases (Finset.mem_filter.mp h1).2.2 with ⟨h', rfl⟩
      exact (Finset.mem_filter.mp h2).2.2 h' rfl
    have htop_row : (gebrLineRecoveryMatrix F e θ w).mulVec u (Fin.castAdd m g_idx) =
        ∑ ℓ ∈ erasedFilter, slopeLinePoly p τ k r s i ℓ := by
      simp only [Matrix.mulVec, dotProduct, gebrLineRecoveryMatrix_castAdd]
      have hbij :
          (∑ h' : Fin (η + m), (if (e h').val % τ = θ g_idx then (1 : F[X]) else 0) * u h') =
            ∑ h' ∈ Finset.univ.filter (fun h' : Fin (η + m) ↦ (e h').val % τ = θ g_idx),
              slopeLinePoly p τ k r s i (e h') := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun h' _ ↦ ?_
        split_ifs <;> simp [u]
      rw [hbij]
      refine Finset.sum_bij (fun h' _ ↦ e h') ?_ (fun _ _ _ _ heq ↦ he heq) ?_ (fun _ _ ↦ rfl)
      · intro h' hh'
        rw [Finset.mem_filter] at hh' ⊢
        exact ⟨Finset.mem_univ _, hh'.2, ⟨h', rfl⟩⟩
      · intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        rcases hℓ.2.2 with ⟨h', rfl⟩
        exact ⟨h', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ.2.1⟩, rfl⟩
    have hsum_all := sum_slopeLinePoly_filter_mod_eq_zero hp (hθ g_idx)
      (isGEBRCodeword_iff.mp hs).1 i
    rw [hpart, Finset.sum_union hdisj] at hsum_all
    have hrhs_eq : gebrErasedLinesRHS e θ w known (Fin.castAdd m g_idx) =
        ∑ ℓ ∈ nonErasedFilter, slopeLinePoly p τ k r s i ℓ := by
      rw [gebrErasedLinesRHS, Fin.addCases_left]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ hknown ℓ (Finset.mem_filter.mp hℓ).2.2
    rw [htop_row, hrhs_eq, CharTwo.sub_eq_add, hsum_all]
    exact dvd_zero _
  · let erasedFilter : Finset (ZMod (p * τ)) :=
      Finset.univ.filter fun ℓ : ZMod (p * τ) ↦ ∃ h', ℓ = e h'
    let nonErasedFilter : Finset (ZMod (p * τ)) :=
      Finset.univ.filter fun ℓ : ZMod (p * τ) ↦ ∀ h', ℓ ≠ e h'
    have hpart : (Finset.univ : Finset (ZMod (p * τ))) = erasedFilter ∪ nonErasedFilter := by
      ext ℓ
      simp only [erasedFilter, nonErasedFilter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]
      by_cases hex : ∃ h', ℓ = e h'
      · exact Or.inl hex
      · exact Or.inr (not_exists.mp hex)
    have hdisj : Disjoint erasedFilter nonErasedFilter := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨h', rfl⟩
      exact (Finset.mem_filter.mp h2).2 h' rfl
    have hbot_row : (gebrLineRecoveryMatrix F e θ w).mulVec u (Fin.natAdd η s_idx) =
        ∑ ℓ ∈ erasedFilter, X ^ (ℓ * w s_idx).val * slopeLinePoly p τ k r s i ℓ := by
      simp only [Matrix.mulVec, dotProduct, gebrLineRecoveryMatrix_natAdd]
      refine Finset.sum_bij (fun h' _ ↦ e h') ?_ (fun _ _ _ _ heq ↦ he heq) ?_ (fun _ _ ↦ rfl)
      · intro h' _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h', rfl⟩⟩
      · intro ℓ hℓ
        rcases (Finset.mem_filter.mp hℓ).2 with ⟨h', rfl⟩
        exact ⟨h', Finset.mem_univ _, rfl⟩
    have hrhs_eq : gebrErasedLinesRHS e θ w known (Fin.natAdd η s_idx) =
        ∑ ℓ ∈ nonErasedFilter, X ^ (ℓ * w s_idx).val * slopeLinePoly p τ k r s i ℓ := by
      rw [gebrErasedLinesRHS, Fin.addCases_right]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hknown ℓ (Finset.mem_filter.mp hℓ).2]
    rw [hbot_row, hrhs_eq, CharTwo.sub_eq_add, ← Finset.sum_union hdisj, ← hpart]
    exact dvd_trans
      ⟨1 + X ^ τ, by rw [mul_comm (geomSumPoly F p τ), one_add_X_pow_mul_geomSumPoly]⟩
      (gebr_shifted_sum_slopeLinePoly_dvd hs (u_row s_idx) i (w s_idx) (hw s_idx))

/-- Explicit column-polynomial reconstruction from full slope-$i$ line polynomials
(Section IV.B, lines 940–942 and 1146–1151). -/
noncomputable def reconstructColumnsFromSlopeLines [Semiring F] (p τ k r : ℕ)
    (i : ZMod (p * τ)) (lines : ZMod (p * τ) → F[X]) : Fin (k + r) → F[X] :=
  fun j ↦ ∑ m ∈ Finset.range (p * τ),
    C ((lines ((m : ZMod (p * τ)) + i * (j : ZMod (p * τ)))).coeff (j : ℕ)) * X ^ m

theorem reconstructColumnsFromSlopeLines_eq [Semiring F] {p τ k r : ℕ}
    {s : Fin (k + r) → F[X]} (i : ZMod (p * τ))
    (hs : ∀ j : Fin (k + r), (s j).degree < ((p * τ : ℕ) : WithBot ℕ))
    {lines : ZMod (p * τ) → F[X]}
    (hlines : ∀ ℓ : ZMod (p * τ), lines ℓ = slopeLinePoly p τ k r s i ℓ) :
    reconstructColumnsFromSlopeLines p τ k r i lines = s := by
  ext j m
  rw [reconstructColumnsFromSlopeLines, finset_sum_coeff_erased]
  by_cases hm : m < p * τ
  · rw [Finset.sum_eq_single m]
    · simp only [coeff_C_mul_X_pow, ↓reduceIte]
      rw [hlines, coeff_slopeLinePoly, add_sub_cancel_right, ZMod.val_natCast_of_lt hm]
    · intro d _ hne
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ False.elim (hne.symm h)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hm))
  · have hs0 : (s j).coeff m = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hs j) (WithBot.coe_le_coe.mpr (not_lt.mp hm)))
    have hlhs0 :
        (∑ d ∈ Finset.range (p * τ),
          (C ((lines ((d : ZMod (p * τ)) + i * (j : ZMod (p * τ)))).coeff (j : ℕ)) *
            X ^ d).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd_lt : d < p * τ := Finset.mem_range.mp hd
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : m ≠ d) h)]
    rw [hs0, hlhs0]

/-- Explicit right-hand side vector computed solely from non-erased slope-$i$ line polynomials
`known` for the GBR recovery system of Theorem 8. -/
noncomputable def gbrErasedLinesRHS [Semiring F] {p τ t : ℕ} [NeZero (p * τ)]
    (e w : Fin t → ZMod (p * τ)) (known : ZMod (p * τ) → F[X]) : Fin t → F[X] :=
  fun s_idx ↦
    ∑ ℓ : ZMod (p * τ) with ∀ h : Fin t, ℓ ≠ e h, X ^ (ℓ * w s_idx).val * known ℓ

/-- Explicit erased-line polynomial decoder for GBR codes (Theorem 8). -/
noncomputable def reconstructGBRErasedLinePolys (F : Type*) [CommRing F] {p τ t : ℕ}
    [NeZero (p * τ)] (e w : Fin t → ZMod (p * τ)) (known : ZMod (p * τ) → F[X])
    (hcop : IsCoprime (gbrLineRecoveryMatrix F e w).det (geomSumPoly F p τ)) :
    Fin t → F[X] :=
  decodeLinePolysFromRHS (gbrLineRecoveryMatrix F e w) (gbrErasedLinesRHS e w known) hcop

/-- **Explicit recovery theorem for GBR codes (Theorem 8)**:
Given only the surviving line polynomials `known` (agreeing with `slopeLinePoly p τ k r s i` away
from $e_0, \ldots, e_{t-1}$), `reconstructGBRErasedLinePolys` explicitly reconstructs every erased
line polynomial `slopeLinePoly p τ k r s i (e h)`. -/
theorem gbr_erased_lines_reconstruct [CommRing F] [CharP F 2]
    {p τ k r t : ℕ} (hp : 0 < p) (hτ : 0 < τ) [NeZero (p * τ)]
    (hkr : k + r ≤ (p - 1) * τ) {s : Fin (k + r) → F[X]}
    (hs : IsGBRCodeword k r (geomSumPoly F p τ) s) (i : ZMod (p * τ))
    (e : Fin t → ZMod (p * τ)) (he : Function.Injective e)
    (u_row : Fin t → Fin r) (w : Fin t → ZMod (p * τ))
    (hw : ∀ s_idx : Fin t, (i - (u_row s_idx : ZMod (p * τ))) * w s_idx + 1 = 0)
    (hcop : IsCoprime (gbrLineRecoveryMatrix F e w).det (geomSumPoly F p τ))
    (known : ZMod (p * τ) → F[X])
    (hknown : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      known ℓ = slopeLinePoly p τ k r s i ℓ) (h : Fin t) :
    reconstructGBRErasedLinePolys F e w known hcop h = slopeLinePoly p τ k r s i (e h) := by
  classical
  let u : Fin t → F[X] := fun h' ↦ slopeLinePoly p τ k r s i (e h')
  refine decodeLinePolysFromRHS_eq hp hτ hcop
    (fun h' ↦ degree_slopeLinePoly_lt_pred_mul hkr s i (e h')) (fun s_idx ↦ ?_) h
  let erasedFilter : Finset (ZMod (p * τ)) :=
    Finset.univ.filter fun ℓ : ZMod (p * τ) ↦ ∃ h', ℓ = e h'
  let nonErasedFilter : Finset (ZMod (p * τ)) :=
    Finset.univ.filter fun ℓ : ZMod (p * τ) ↦ ∀ h', ℓ ≠ e h'
  have hpart : (Finset.univ : Finset (ZMod (p * τ))) = erasedFilter ∪ nonErasedFilter := by
    ext ℓ
    simp only [erasedFilter, nonErasedFilter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, true_iff]
    by_cases hex : ∃ h', ℓ = e h'
    · exact Or.inl hex
    · exact Or.inr (not_exists.mp hex)
  have hdisj : Disjoint erasedFilter nonErasedFilter := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨h', rfl⟩
    exact (Finset.mem_filter.mp h2).2 h' rfl
  have hrow : (gbrLineRecoveryMatrix F e w).mulVec u s_idx =
      ∑ ℓ ∈ erasedFilter, X ^ (ℓ * w s_idx).val * slopeLinePoly p τ k r s i ℓ := by
    simp only [Matrix.mulVec, dotProduct, gbrLineRecoveryMatrix_apply]
    refine Finset.sum_bij (fun h' _ ↦ e h') ?_ (fun _ _ _ _ heq ↦ he heq) ?_ (fun _ _ ↦ rfl)
    · intro h' _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h', rfl⟩⟩
    · intro ℓ hℓ
      rcases (Finset.mem_filter.mp hℓ).2 with ⟨h', rfl⟩
      exact ⟨h', Finset.mem_univ _, rfl⟩
  have hrhs_eq : gbrErasedLinesRHS e w known s_idx =
      ∑ ℓ ∈ nonErasedFilter, X ^ (ℓ * w s_idx).val * slopeLinePoly p τ k r s i ℓ := by
    dsimp [gbrErasedLinesRHS, nonErasedFilter]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hknown ℓ (Finset.mem_filter.mp hℓ).2]
  rw [hrow, hrhs_eq, CharTwo.sub_eq_add, ← Finset.sum_union hdisj, ← hpart]
  exact gbr_shifted_sum_slopeLinePoly_dvd hτ hs (u_row s_idx) i (w s_idx) (hw s_idx)

/-- **Constructive canonical Theorem 7**:
Given invertibility of `canonicalGEBRRecoveryMatrix F i e ht` in the quotient ring
$F[x]/(\Phi_{p,\tau}(x))$ (`IsUnit ((toPolyQuot (geomSumPoly F p τ)).mapMatrix ...)`),
`reconstructGEBRErasedLinePolys` explicitly recovers every erased slope-$i$ line polynomial and
`reconstructColumnsFromSlopeLines` reconstructs the full GEBR codeword `s` from `known`. -/
theorem thm_reco_tau1_decode [CommRing F] [CharP F 2]
    {p ν τ k r t : ℕ} [NeZero (p * τ)] (hp : p.Prime) (hτ : τ = p ^ ν)
    (hkr : k + r ≤ (p - 1) * τ) {g : F[X]} {s : Fin (k + r) → F[X]}
    (hs : IsGEBRCodeword p τ k r g s)
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (he : Function.Injective e)
    (ht : t = (erasedGroupSet p τ t e).card + (slopeGoodOffsets p r i.val).card)
    (hunit : IsUnit ((toPolyQuot (geomSumPoly F p τ)).mapMatrix
      (canonicalGEBRRecoveryMatrix F i e ht)))
    (known : ZMod (p * τ) → F[X])
    (hknown : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      known ℓ = slopeLinePoly p τ k r s i ℓ) :
    let hcop : IsCoprime
        (gebrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm)
          (canonicalTheta p τ t e) (canonicalSlopeWeight p τ r i)).det
        (geomSumPoly F p τ) := by
      simpa only [canonicalGEBRRecoveryMatrix_def] using
        isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det.mp hunit
    let erasedRec : Fin t → F[X] := fun h ↦
      reconstructGEBRErasedLinePolys F (e ∘ Fin.cast ht.symm)
        (canonicalTheta p τ t e) (canonicalSlopeWeight p τ r i) known hcop (Fin.cast ht h)
    let fullLines : ZMod (p * τ) → F[X] :=
      fun ℓ ↦ if hex : ∃ h : Fin t, ℓ = e h then erasedRec hex.choose else known ℓ
    (∀ h : Fin t, erasedRec h = slopeLinePoly p τ k r s i (e h)) ∧
      reconstructColumnsFromSlopeLines p τ k r i fullLines = s := by
  dsimp only
  have hcop : IsCoprime
      (gebrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm)
        (canonicalTheta p τ t e) (canonicalSlopeWeight p τ r i)).det
      (geomSumPoly F p τ) := by
    simpa only [canonicalGEBRRecoveryMatrix_def] using
      isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det.mp hunit
  have hτ_pos : 0 < τ := hτ ▸ pow_pos hp.pos ν
  have herased : ∀ h : Fin t,
      reconstructGEBRErasedLinePolys F (e ∘ Fin.cast ht.symm)
        (canonicalTheta p τ t e) (canonicalSlopeWeight p τ r i) known hcop (Fin.cast ht h) =
        slopeLinePoly p τ k r s i (e h) := fun h ↦ by
    have hrec := gebr_erased_lines_reconstruct hp.pos hτ_pos hkr hs i
      (e ∘ Fin.cast ht.symm) (he.comp (Fin.cast_injective ht.symm))
      (canonicalTheta p τ t e) (canonicalTheta_lt_tau hτ_pos e)
      (fun s_idx ↦ ⟨canonicalGoodOffset p r i.val s_idx, canonicalGoodOffset_lt_r s_idx⟩)
      (canonicalSlopeWeight p τ r i) (canonicalSlopeWeight_eqn hp hτ i) hcop known
      (fun ℓ hℓ ↦ hknown ℓ fun h' ↦ by simpa [Function.comp_apply] using hℓ (Fin.cast ht h'))
      (Fin.cast ht h)
    simpa [Function.comp_apply] using hrec
  refine ⟨herased, reconstructColumnsFromSlopeLines_eq i (fun j ↦ (hs.mem_col j).degree_lt)
    fun ℓ ↦ ?_⟩
  split_ifs with hex
  · rw [herased hex.choose, ← hex.choose_spec]
  · exact hknown ℓ (not_exists.mp hex)

/-- **Constructive canonical Theorem 8**:
Given invertibility of `canonicalGBRRecoveryMatrix F i e ht` in the quotient ring
$F[x]/(\Phi_{p,\tau}(x))$ (`IsUnit ((toPolyQuot (geomSumPoly F p τ)).mapMatrix ...)`),
`reconstructGBRErasedLinePolys` explicitly recovers every erased slope-$i$ line polynomial and
`reconstructColumnsFromSlopeLines` reconstructs the full GBR codeword `s` from `known`. -/
theorem thm_reco_tau2_decode [CommRing F] [CharP F 2]
    {p ν τ k r t : ℕ} [NeZero (p * τ)] (hp : p.Prime) (hτ : τ = p ^ ν)
    (hkr : k + r ≤ (p - 1) * τ) {s : Fin (k + r) → F[X]}
    (hs : IsGBRCodeword k r (geomSumPoly F p τ) s)
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ)) (he : Function.Injective e)
    (ht : t = (slopeGoodOffsets p r i.val).card)
    (hunit : IsUnit ((toPolyQuot (geomSumPoly F p τ)).mapMatrix
      (canonicalGBRRecoveryMatrix F i e ht)))
    (known : ZMod (p * τ) → F[X])
    (hknown : ∀ ℓ : ZMod (p * τ), (∀ h : Fin t, ℓ ≠ e h) →
      known ℓ = slopeLinePoly p τ k r s i ℓ) :
    let hcop : IsCoprime
        (gbrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm)
          (canonicalSlopeWeight p τ r i)).det
        (geomSumPoly F p τ) := by
      simpa only [canonicalGBRRecoveryMatrix_def] using
        isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det.mp hunit
    let erasedRec : Fin t → F[X] := fun h ↦
      reconstructGBRErasedLinePolys F (e ∘ Fin.cast ht.symm)
        (canonicalSlopeWeight p τ r i) known hcop (Fin.cast ht h)
    let fullLines : ZMod (p * τ) → F[X] :=
      fun ℓ ↦ if hex : ∃ h : Fin t, ℓ = e h then erasedRec hex.choose else known ℓ
    (∀ h : Fin t, erasedRec h = slopeLinePoly p τ k r s i (e h)) ∧
      reconstructColumnsFromSlopeLines p τ k r i fullLines = s := by
  dsimp only
  have hcop : IsCoprime
      (gbrLineRecoveryMatrix F (e ∘ Fin.cast ht.symm)
        (canonicalSlopeWeight p τ r i)).det
      (geomSumPoly F p τ) := by
    simpa only [canonicalGBRRecoveryMatrix_def] using
      isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det.mp hunit
  have hτ_pos : 0 < τ := hτ ▸ pow_pos hp.pos ν
  have herased : ∀ h : Fin t,
      reconstructGBRErasedLinePolys F (e ∘ Fin.cast ht.symm)
        (canonicalSlopeWeight p τ r i) known hcop (Fin.cast ht h) =
        slopeLinePoly p τ k r s i (e h) := fun h ↦ by
    have hrec := gbr_erased_lines_reconstruct hp.pos hτ_pos hkr hs i
      (e ∘ Fin.cast ht.symm) (he.comp (Fin.cast_injective ht.symm))
      (fun s_idx ↦ ⟨canonicalGoodOffset p r i.val s_idx, canonicalGoodOffset_lt_r s_idx⟩)
      (canonicalSlopeWeight p τ r i) (canonicalSlopeWeight_eqn hp hτ i) hcop known
      (fun ℓ hℓ ↦ hknown ℓ fun h' ↦ by simpa [Function.comp_apply] using hℓ (Fin.cast ht h'))
      (Fin.cast ht h)
    simpa [Function.comp_apply] using hrec
  have hdeg_lt : ∀ j : Fin (k + r), (s j).degree < ((p * τ : ℕ) : WithBot ℕ) := fun j ↦
    lt_of_lt_of_le ((isGBRCodeword_iff.mp hs).1 j)
      (WithBot.coe_le_coe.mpr (le_trans (natDegree_geomSumPoly_le p τ)
        (Nat.mul_le_mul_right τ (Nat.sub_le p 1))))
  refine ⟨herased, reconstructColumnsFromSlopeLines_eq i hdeg_lt fun ℓ ↦ ?_⟩
  split_ifs with hex
  · rw [herased hex.choose, ← hex.choose_spec]
  · exact hknown ℓ (not_exists.mp hex)

/-- Arbitrary characteristic-$2$ ring version of Example 4 (`\label{exm:sploe}`, `main.tex:902`,
for any $q = 2^d$): over any `[CommRing F] [CharP F 2]`, the four erased lines $\{0, 1, 3, 4\}$
of slope $i = 2$ in $\textsf{GEBR}(3, 3, 4, 2, q, 1)$ are uniquely recoverable. -/
theorem example4_canonical_recovery_charTwo [CommRing F] [CharP F 2]
    {s₁ s₂ : Fin 6 → F[X]}
    (hs₁ : IsGEBRCodeword 3 3 4 2 1 s₁) (hs₂ : IsGEBRCodeword 3 3 4 2 1 s₂)
    (hagree : ∀ ℓ : ZMod (3 * 3), (∀ h : Fin 4, ℓ ≠ example4ErasedLines h) →
      slopeLinePoly 3 3 4 2 s₁ 2 ℓ = slopeLinePoly 3 3 4 2 s₂ 2 ℓ) :
    (∀ h : Fin 4, slopeLinePoly 3 3 4 2 s₁ 2 (example4ErasedLines h) =
        slopeLinePoly 3 3 4 2 s₂ 2 (example4ErasedLines h)) ∧ s₁ = s₂ := by
  have htwo : (2 : F[X]) = 0 := CharP.cast_eq_zero (F[X]) 2
  let M : Matrix (Fin 4) (Fin 4) F[X] :=
    Matrix.of ![![1, 0, 1, 1], ![0, 1, X ^ 4, X ^ 8],
      ![1, 0, X ^ 12, X ^ 24], ![0, 1, X ^ 16, X ^ 32]]
  let e4 : Fin 4 → ZMod (3 * 3) := ![0, 1, 3, 4]
  let θ4 : Fin 2 → ℕ := ![0, 1]
  let w4 : Fin 2 → ZMod (3 * 3) := ![4, 8]
  have hm_det :
      1 + (X : F[X]) ^ 9 ∣ M.det + (X + X ^ 2 + X ^ 5 + X ^ 7) := by
    refine ⟨X - X ^ 2 - X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14 -
      X ^ 17 + X ^ 19 - X ^ 22 - X ^ 23 + X ^ 26 + X ^ 31 - X ^ 35, ?_⟩
    dsimp [M]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    norm_num [Fin.succAbove]
    rw [show (X : F[X]) ^ 12 * X ^ 32 + -(X ^ 24 * X ^ 16) + X ^ 4 * X ^ 24 +
          -(X ^ 8 * X ^ 12) + (-X ^ 32 + X ^ 8) + (-X ^ 4 + X ^ 16) + (X + X ^ 2 + X ^ 5 + X ^ 7) =
          (1 + X ^ 9) * (X - X ^ 2 - X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 + X ^ 13 +
            X ^ 14 - X ^ 17 + X ^ 19 - X ^ 22 - X ^ 23 + X ^ 26 + X ^ 31 - X ^ 35) +
          2 * (X ^ 2 + X ^ 5 - X ^ 20 - X ^ 40 + X ^ 44) by ring,
      htwo, zero_mul, add_zero]
  have hcop_poly : IsCoprime (X + X ^ 2 + X ^ 5 + X ^ 7 : F[X]) (geomSumPoly F 3 3) := by
    refine ⟨X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5, 1 + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6, ?_⟩
    rw [geomSumPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul,
      pow_zero]
    rw [show (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : F[X]) * (X + X ^ 2 + X ^ 5 + X ^ 7) +
          (1 + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6) * (1 + X ^ (1 * 3) + X ^ (2 * 3)) =
          1 + 2 * (X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + X ^ 7 + 2 * X ^ 8 +
            2 * X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12) by ring,
      htwo, zero_mul, add_zero]
  have hentries : ∀ r c : Fin 4, 1 + (X : F[X]) ^ 9 ∣
      Mᵀ r c - gebrLineRecoveryMatrix F e4 θ4 w4 r c := by
    intro r c
    rw [Matrix.transpose_apply]
    dsimp [M]
    refine Fin.addCases (m := 2) (n := 2) (fun r0 ↦ ?_) (fun r1 ↦ ?_) r
    · rw [gebrLineRecoveryMatrix_castAdd]
      fin_cases r0 <;> fin_cases c <;> split_ifs with h <;>
        first | (simp; done) | (exfalso; dsimp [e4, θ4] at h; revert h; decide)
    · rw [gebrLineRecoveryMatrix_natAdd]
      have hdvd9 : ∀ a k : ℕ, 1 + (X : F[X]) ^ 9 ∣ X ^ (a + 9 * k) - X ^ a := fun a k ↦ by
        rw [pow_add, pow_mul, CharTwo.sub_eq_add]
        have hfact : (X : F[X]) ^ a * (X ^ 9) ^ k + X ^ a = X ^ a * ((X ^ 9) ^ k - 1) := by
          rw [CharTwo.sub_eq_add]; ring
        rw [hfact, show (1 + (X : F[X]) ^ 9) = X ^ 9 - 1 by rw [CharTwo.sub_eq_add, add_comm]]
        exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ k) _
      fin_cases r1 <;> fin_cases c <;> dsimp [e4, w4]
      · rw [zero_mul, ZMod.val_zero, pow_zero, sub_self]; exact dvd_zero _
      · rw [show (1 * 4 : ZMod (3 * 3)).val = 4 by decide, sub_self]; exact dvd_zero _
      · rw [show (3 * 4 : ZMod (3 * 3)).val = 3 by decide]; exact hdvd9 3 1
      · rw [show (4 * 4 : ZMod (3 * 3)).val = 7 by decide]; exact hdvd9 7 1
      · rw [zero_mul, ZMod.val_zero, pow_zero, sub_self]; exact dvd_zero _
      · rw [show (1 * 8 : ZMod (3 * 3)).val = 8 by decide, sub_self]; exact dvd_zero _
      · rw [show (3 * 8 : ZMod (3 * 3)).val = 6 by decide]; exact hdvd9 6 2
      · rw [show (4 * 8 : ZMod (3 * 3)).val = 5 by decide]; exact hdvd9 5 3
  have hdet_dvd : 1 + (X : F[X]) ^ 9 ∣
      M.det - (gebrLineRecoveryMatrix F e4 θ4 w4).det := by
    have hmap : (toPolyQuot (1 + (X : F[X]) ^ 9)).mapMatrix Mᵀ =
        (toPolyQuot (1 + (X : F[X]) ^ 9)).mapMatrix
          (gebrLineRecoveryMatrix F e4 θ4 w4) := by
      ext r c; exact toPolyQuot_eq_iff.mpr (hentries r c)
    rw [← toPolyQuot_eq_iff, ← Matrix.det_transpose M,
      RingHom.map_det, RingHom.map_det, hmap]
  have hgeom9 : geomSumPoly F 3 3 ∣ 1 + (X : F[X]) ^ 9 :=
    ⟨1 + X ^ 3, by rw [mul_comm (geomSumPoly F 3 3), one_add_X_pow_mul_geomSumPoly]⟩
  have hdiff_mod : geomSumPoly F 3 3 ∣
      (gebrLineRecoveryMatrix F e4 θ4 w4).det + (X + X ^ 2 + X ^ 5 + X ^ 7) := by
    rw [show (gebrLineRecoveryMatrix F e4 θ4 w4).det + (X + X ^ 2 + X ^ 5 + X ^ 7) =
        (M.det + (X + X ^ 2 + X ^ 5 + X ^ 7)) -
          (M.det - (gebrLineRecoveryMatrix F e4 θ4 w4).det) by ring]
    exact dvd_sub (dvd_trans hgeom9 hm_det) (dvd_trans hgeom9 hdet_dvd)
  have hcop_gebr : IsCoprime (gebrLineRecoveryMatrix F e4 θ4 w4).det (geomSumPoly F 3 3) := by
    rcases hdiff_mod with ⟨q, hq⟩
    rcases hcop_poly with ⟨u, v, huv⟩
    refine ⟨-u, v + u * q, ?_⟩
    rw [eq_sub_of_add_eq hq]
    calc -u * (geomSumPoly F 3 3 * q - (X + X ^ 2 + X ^ 5 + X ^ 7)) +
          (v + u * q) * geomSumPoly F 3 3
        = u * (X + X ^ 2 + X ^ 5 + X ^ 7) + v * geomSumPoly F 3 3 := by ring
      _ = 1 := huv
  have ht : 4 = (erasedGroupSet 3 3 4 example4ErasedLines).card +
      (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card := by
    rw [example4_erasedGroupSet_card, example4_slopeGoodOffsets_card]
  have hη := example4_erasedGroupSet_card
  have hm := example4_slopeGoodOffsets_card
  have hdim : (erasedGroupSet 3 3 4 example4ErasedLines).card +
      (slopeGoodOffsets 3 2 (2 : ZMod (3 * 3)).val).card = 2 + 2 := by rw [hη, hm]
  have hθ_eq : erasedGroupSet 3 3 4 example4ErasedLines = {0, 1} := by
    rw [erasedGroupSet_def, example4ErasedLines_def]; decide
  have hdet_eq :
      (canonicalGEBRRecoveryMatrix F (2 : ZMod (3 * 3)) example4ErasedLines ht).det =
        (gebrLineRecoveryMatrix F e4 θ4 w4).det := by
    refine det_eq_of_fin_cast hdim fun a b ↦ ?_
    rw [canonicalGEBRRecoveryMatrix_def]
    have hb : (example4ErasedLines ∘ Fin.cast ht.symm) b = e4 (Fin.cast hdim b) :=
      (congrFun example4ErasedLines_def (Fin.cast ht.symm b)).trans (congrArg e4 (Fin.ext rfl))
    refine Fin.addCases (fun g ↦ ?_) (fun s ↦ ?_) a
    · rw [show Fin.cast hdim (Fin.castAdd _ g) = Fin.castAdd 2 (Fin.cast hη g) from Fin.ext rfl,
        gebrLineRecoveryMatrix_castAdd, gebrLineRecoveryMatrix_castAdd, hb,
        canonicalTheta_apply, orderEmbOfFin_two_eq hθ_eq hη g]
    · rw [show Fin.cast hdim (Fin.natAdd _ s) = Fin.natAdd 2 (Fin.cast hm s) from
          Fin.ext (by simp [hη, add_comm]),
        gebrLineRecoveryMatrix_natAdd, gebrLineRecoveryMatrix_natAdd, hb,
        example4_canonicalSlopeWeight_eq s]
  rw [← hdet_eq] at hcop_gebr
  exact thm_reco_tau1 (p := 3) (ν := 1) (τ := 3) (k := 4) (r := 2) (t := 4)
    (by decide) rfl (by decide) hs₁ hs₂ 2 example4ErasedLines
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide) ht
    hcop_gebr hagree

end Papers.arxiv_2209_05640

end
