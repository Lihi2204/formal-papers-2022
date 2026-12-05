module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10275.Converse

import Papers.arxiv_2209_10275.AchievableRegion
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Application to Privacy Amplification for Bounded-Storage Eavesdropper

Formalization of Section VI of Takeuchi–Watanabe (`arXiv:2209.10275`),
relating privacy amplification against a bounded-storage eavesdropper to the WAK strong converse
exponent.

## Main declarations

- `Papers.arxiv_2209_10275.IsUniversal2Hash`: two-universal hash family condition.
- `Papers.arxiv_2209_10275.paJointKSF`, `Papers.arxiv_2209_10275.paIdealKSF`,
  `Papers.arxiv_2209_10275.paSecurityDist`: joint distribution $P_{K_n S_n F}$, ideal uniform
  distribution $P_{\mathrm{unif}} \times P_{S_n} \times P_F$, and total variation security
  criterion $\Delta = d_{\mathrm{var}}(P_{K_n S_n F}, P_{\mathrm{unif}} \times P_{S_n} \times P_F)$.
- `Papers.arxiv_2209_10275.pa_leftover_hash_bound`: Lemma 10 (Eq. (58), Renner's
  smooth-min-entropy leftover hash bound).
- `Papers.arxiv_2209_10275.pa_exponential_security_bound`: Theorem 11 (Eq. (59),
  exponential security bound
  $\Delta \le 2^{-n F(R_1', R_2 \mid P_{XY})} + \frac{1}{2}\sqrt{2^{-n\delta}}$).
- `Papers.arxiv_2209_10275.wakStrongConverseExp_pos_iff_not_mem_wakAchievableRegion`: positivity
  equivalence $F(R_1, R_2 \mid P_{XY}) > 0 \iff (R_1, R_2) \notin \mathcal{R}_{\mathrm{WAK}}$.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section VI):
  - `main.tex:990`: `paSecurityDist`.
  - Lemma 10 (Eq. (58), `main.tex:998–1008`): `pa_leftover_hash_bound` (reading the bit threshold
    $\log_2(1/P_{X^n|S_n}(x^n|s)) \ge \tau$ and conditional probability $P_{X^n|S_n}(X^n|S_n)$
    intended by `main.tex:1001, 1005`).
  - Theorem 11 (Eq. (59), `main.tex:325–327, 1055–1062`): `pa_exponential_security_bound`,
    `wakStrongConverseExp_pos_iff_not_mem_wakAchievableRegion` (generalizes `0 < δ` to all
    `δ : ℝ` and derives `0 ≤ R₁, 0 ≤ R₂` from `1 ≤ Mᵢ ≤ 2^(n Rᵢ)`, matching the positive margin
    $\delta > 0$ intended by `main.tex:1056`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Privacy amplification definitions and 2-universal hashing -/

section PADefs

/-- A random hash function `F : ℱ → (α → Fin M₁)` distributed according to `PF : PMF ℱ` is
two-universal if for all distinct `x₁ ≠ x₂`, `Pr_F[F(x₁) = F(x₂)] ≤ 1 / M₁`. -/
def IsUniversal2Hash {α ℱ : Type*} [Fintype ℱ] {M₁ : ℕ}
    (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    (∑ f : ℱ, if F f x₁ = F f x₂ then (PF f).toReal else 0) ≤ 1 / (M₁ : ℝ)

/-- Conditional probability $P_{X \mid S}(x \mid s) = P_{XS}(x, s) / P_S(s)$ (with convention `0`
when $P_S(s) = 0$). -/
def condProbToReal {α β : Type*} (PXS : PMF (α × β)) (x : α) (s : β) : ℝ :=
  if (PXS.map Prod.snd s).toReal = 0 then 0 else
    (PXS (x, s)).toReal / (PXS.map Prod.snd s).toReal

/-- Conditional probability `condProbToReal` is nonnegative. -/
lemma condProbToReal_nonneg {α β : Type*}
    (PXS : PMF (α × β)) (x : α) (s : β) : 0 ≤ condProbToReal PXS x s := by
  dsimp only [condProbToReal]
  split_ifs <;> positivity

/-- Marginal times conditional probability recovers the joint probability mass. -/
lemma condProbToReal_mul_marg {α β : Type*}
    (PXS : PMF (α × β)) (x : α) (s : β) :
    (PXS.map Prod.snd s).toReal * condProbToReal PXS x s = (PXS (x, s)).toReal := by
  dsimp only [condProbToReal]
  by_cases hs : (PXS.map Prod.snd s).toReal = 0
  · have hxs0 : (PXS (x, s)).toReal = 0 := by
      have hle_enn : PXS (x, s) ≤ PXS.map Prod.snd s := by
        rw [PMF.map_apply]
        exact le_trans (by simp) (le_tsum _ (x, s))
      have hle : (PXS (x, s)).toReal ≤ (PXS.map Prod.snd s).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
      linarith [ENNReal.toReal_nonneg (a := PXS (x, s))]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, mul_zero, hxs0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, mul_div_cancel₀ _ hs]

/-- Joint distribution $P_{K S F}(k, s, f) = P_F(f) \sum_{x : F(f)(x) = k} P_{X S}(x, s)$ of the
distilled key, eavesdropper storage, and hash seed. -/
def paJointKSF {α β ℱ : Type*} {M₁ : ℕ}
    (PXS : PMF (α × β)) (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ) :
    PMF (Fin M₁ × β × ℱ) :=
  (PXS.bind fun xs ↦ PF.map fun f ↦ (F f xs.1, xs.2, f))

/-- Pointwise evaluation formula for `paJointKSF`. -/
lemma paJointKSF_apply_toReal {α β ℱ : Type*} [Fintype α] [Finite β] [Finite ℱ] {M₁ : ℕ}
    (PXS : PMF (α × β)) (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ)
    (k : Fin M₁) (s : β) (f : ℱ) :
    (paJointKSF PXS F PF (k, s, f)).toReal =
      (PF f).toReal * ∑ x : α, if F f x = k then (PXS (x, s)).toReal else 0 := by
  classical
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite ℱ
  dsimp only [paJointKSF]
  have hmap : ∀ xs : α × β,
      ((PF.map fun f' ↦ (F f' xs.1, xs.2, f')) (k, s, f)).toReal =
        if F f xs.1 = k ∧ xs.2 = s then (PF f).toReal else 0 := fun xs ↦ by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hcond : F f xs.1 = k ∧ xs.2 = s
    · simp only [hcond, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single f]
      · simp [hcond.1]
      · intro f' _ hf'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 hf'.symm]
      · intro h0; exact absurd (Finset.mem_univ f) h0
    · simp only [hcond, ↓reduceIte]
      rw [Finset.sum_eq_zero fun f' _ ↦ ?_, ENNReal.toReal_zero]
      by_cases hf' : f' = f
      · subst hf'; simp [Prod.mk.injEq]; tauto
      · simp [Prod.mk.injEq, Ne.symm hf']
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, hmap, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · by_cases hfk : F f x = k
    · simp [hfk, mul_comm]
    · simp [hfk]
  · intro s' _ hs'
    split_ifs with h
    · exact absurd h.2 hs'
    · ring
  · intro h0; exact absurd (Finset.mem_univ s) h0

/-- Ideal independent uniform-key distribution $P_{\mathrm{unif}} \times P_S \times P_F$. -/
def paIdealKSF {α β ℱ : Type*} {M₁ : ℕ} (hM₁ : 1 ≤ M₁)
    (PXS : PMF (α × β)) (PF : PMF ℱ) :
    PMF (Fin M₁ × β × ℱ) :=
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  (PMF.uniformFintype (Fin M₁)).bind fun k ↦
    (PXS.map Prod.snd).bind fun s ↦
      PF.map fun f ↦ (k, s, f)

/-- Pointwise evaluation formula for `paIdealKSF`. -/
lemma paIdealKSF_apply_toReal {α β ℱ : Type*} {M₁ : ℕ}
    (hM₁ : 1 ≤ M₁) (PXS : PMF (α × β)) (PF : PMF ℱ) (k : Fin M₁) (s : β) (f : ℱ) :
    (paIdealKSF hM₁ PXS PF (k, s, f)).toReal =
      (1 / (M₁ : ℝ)) * (PXS.map Prod.snd s).toReal * (PF f).toReal := by
  classical
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  dsimp only [paIdealKSF]
  rw [PMF.bind_apply, tsum_eq_single k]
  · rw [PMF.bind_apply, tsum_eq_single s]
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, PMF.uniformFintype_apply,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
        PMF.map_apply (f := fun f' ↦ (k, s, f')), tsum_eq_single f]
      · simp only [↓reduceIte]; ring
      · intro f' hf'; simp [hf'.symm]
    · intro s' hs'
      have hzero : ((PF.map fun f' ↦ (k, s', f')) (k, s, f)) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro f'; simp [hs'.symm]
      rw [hzero, mul_zero]
  · intro k' hk'
    have hzero :
        (((PXS.map Prod.snd).bind fun s' ↦ PF.map fun f' ↦ (k', s', f')) (k, s, f)) = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro s'
      have hzero' : ((PF.map fun f' ↦ (k', s', f')) (k, s, f)) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro f'; simp [hk'.symm]
      rw [hzero', mul_zero]
    rw [hzero, mul_zero]

/-- Privacy amplification security criterion
$\Delta = d_{\mathrm{var}}(P_{K_n S_n F}, P_{\mathrm{unif}} \times P_{S_n} \times P_F)$
(`main.tex:990`). -/
def paSecurityDist {α β ℱ : Type*} [Fintype β] [Fintype ℱ] {M₁ : ℕ} (hM₁ : 1 ≤ M₁)
    (PXS : PMF (α × β)) (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ) : ℝ :=
  totalVarDist (paJointKSF PXS F PF) (paIdealKSF hM₁ PXS PF)

end PADefs

/-! ### Lemma 10: Leftover hash bound via truncated conditional min-entropy -/

section LeftoverHash

private lemma pa_l2_collision_bound {α ℱ : Type*} [Fintype α] [Fintype ℱ] {M₁ : ℕ}
    (hM₁ : 1 ≤ M₁) (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ)
    (huniv : IsUniversal2Hash F PF) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ f : ℱ, (PF f).toReal *
      ∑ k : Fin M₁, ((∑ x : α, if F f x = k then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)) ^ 2 ≤
      ∑ x : α, (w x) ^ 2 := by
  classical
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := hM₁_pos.ne'
  have hinner : ∀ f : ℱ,
      (∑ k : Fin M₁, ((∑ x : α, if F f x = k then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)) ^ 2) =
      (∑ k : Fin M₁, (∑ x : α, if F f x = k then w x else 0) ^ 2) -
        (∑ x : α, w x) ^ 2 / (M₁ : ℝ) := fun f ↦ by
    have hsum_k : (∑ k : Fin M₁, ∑ x : α, if F f x = k then w x else 0) = ∑ x : α, w x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (F f x)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM₁_ne]
    ring
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PF.sum_toReal_eq_one, one_mul]
  have hsq_expand : (∑ f : ℱ, (PF f).toReal *
      ∑ k : Fin M₁, (∑ x : α, if F f x = k then w x else 0) ^ 2) =
      ∑ x₁ : α, ∑ x₂ : α, w x₁ * w x₂ *
        (∑ f : ℱ, if F f x₁ = F f x₂ then (PF f).toReal else 0) := by
    have hfk_sq : ∀ f : ℱ,
        (∑ k : Fin M₁, (∑ x : α, if F f x = k then w x else 0) ^ 2) =
        ∑ x₁ : α, ∑ x₂ : α, if F f x₁ = F f x₂ then w x₁ * w x₂ else 0 := fun f ↦ by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_eq_single (F f x₁)]
      · by_cases h12 : F f x₁ = F f x₂
        · simp [h12]
        · simp [h12, Ne.symm h12]
      · intro k _ hk
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfk_sq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> ring
  have hsum_sq : (∑ x : α, w x) ^ 2 / (M₁ : ℝ) =
      ∑ x₁ : α, ∑ x₂ : α, w x₁ * w x₂ * (1 / (M₁ : ℝ)) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    ring
  rw [hsq_expand, hsum_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hdiag : (∑ x₂ : α, (w x₁ * w x₂ * (∑ f : ℱ, if F f x₁ = F f x₂ then (PF f).toReal else 0) -
      w x₁ * w x₂ * (1 / (M₁ : ℝ)))) ≤
      w x₁ * w x₁ * ((∑ f : ℱ, if F f x₁ = F f x₁ then (PF f).toReal else 0) - 1 / (M₁ : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁)]
    have hrest : (∑ x₂ ∈ Finset.univ.erase x₁,
        (w x₁ * w x₂ * (∑ f : ℱ, if F f x₁ = F f x₂ then (PF f).toReal else 0) -
          w x₁ * w x₂ * (1 / (M₁ : ℝ)))) ≤ 0 := by
      refine Finset.sum_nonpos fun x₂ hx₂ ↦ ?_
      have hu := huniv x₁ x₂ (Finset.mem_erase.mp hx₂).1.symm
      have hw_nonneg : 0 ≤ w x₁ * w x₂ := mul_nonneg (hw x₁) (hw x₂)
      nlinarith
    linarith
  have hdiag_le : w x₁ * w x₁ *
      ((∑ f : ℱ, if F f x₁ = F f x₁ then (PF f).toReal else 0) - 1 / (M₁ : ℝ)) ≤ (w x₁) ^ 2 := by
    simp only [↓reduceIte, PF.sum_toReal_eq_one, ← sq]
    nlinarith [sq_nonneg (w x₁), div_nonneg zero_le_one hM₁_pos.le]
  exact hdiag.trans hdiag_le

private lemma pa_l1_fiber_bound {α ℱ : Type*} [Fintype α] [Fintype ℱ] {M₁ : ℕ}
    (hM₁ : 1 ≤ M₁) (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ)
    (huniv : IsUniversal2Hash F PF) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
      |(∑ x : α, if F f x = k then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)| ≤
      Real.sqrt ((M₁ : ℝ) * ∑ x : α, (w x) ^ 2) := by
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
      |(∑ x : α, if F f x = k then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  let S := (Finset.univ : Finset (ℱ × Fin M₁))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p : ℱ × Fin M₁ ↦ Real.sqrt (PF p.1).toReal)
    (fun p : ℱ × Fin M₁ ↦ Real.sqrt (PF p.1).toReal *
      |(∑ x : α, if F p.1 x = p.2 then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)|)
  have h_lhs : (∑ p ∈ S, Real.sqrt (PF p.1).toReal *
      (Real.sqrt (PF p.1).toReal *
        |(∑ x : α, if F p.1 x = p.2 then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)|)) =
      ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
        |(∑ x : α, if F f x = k then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h_wsum : (∑ p ∈ S, (Real.sqrt (PF p.1).toReal) ^ 2) = (M₁ : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, PF.sum_toReal_eq_one, mul_one]
  have h_vsum : (∑ p ∈ S, (Real.sqrt (PF p.1).toReal *
      |(∑ x : α, if F p.1 x = p.2 then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)|) ^ 2) =
      ∑ f : ℱ, (PF f).toReal *
        ∑ k : Fin M₁,
          ((∑ x : α, if F f x = k then w x else 0) - (∑ x : α, w x) / (M₁ : ℝ)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
  rw [h_lhs, h_wsum, h_vsum] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (pa_l2_collision_bound hM₁ F PF huniv w hw) hM₁_pos.le)

/-- Lemma 10 (Eq. (58), `main.tex:1005`): for any source-eavesdropper distribution
`PXS`, threshold `τ : ℝ`, and two-universal hash family `(F, PF)` into `Fin M₁` with
`(M₁ : ℝ) ≤ 2 ^ (n * R₁)`,
$$\Delta \le \Pr\left(\log_2 \frac{1}{P_{X^n \mid S_n}(X^n \mid S_n)} < \tau\right) +
\frac{1}{2}\sqrt{2^{-\tau + n R_1}}.$$ -/
theorem pa_leftover_hash_bound {α β ℱ : Type*} [Fintype α] [Fintype β] [Fintype ℱ]
    {n M₁ : ℕ} (hM₁ : 1 ≤ M₁) {R₁ τ : ℝ} (hM₁_rate : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁))
    (PXS : PMF (α × β)) (F : ℱ → (α → Fin M₁)) (PF : PMF ℱ)
    (huniv : IsUniversal2Hash F PF) :
    paSecurityDist hM₁ PXS F PF ≤
      (∑ p ∈ Finset.univ.filter (fun p : α × β ↦
          PXS p ≠ 0 ∧ -Real.logb 2 (condProbToReal PXS p.1 p.2) < τ), (PXS p).toReal) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) := by
  classical
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  let good : α × β → Prop := fun p ↦ PXS p = 0 ∨ τ ≤ -Real.logb 2 (condProbToReal PXS p.1 p.2)
  let w : α → β → ℝ := fun x s ↦ if good (x, s) then (PXS (x, s)).toReal else 0
  let r : α → β → ℝ := fun x s ↦ if good (x, s) then 0 else (PXS (x, s)).toReal
  have hsplit_p : ∀ x s, (PXS (x, s)).toReal = w x s + r x s := fun x s ↦ by
    dsimp only [w, r]; split_ifs <;> ring
  have hw_nonneg : ∀ x s, 0 ≤ w x s := fun x s ↦ by
    dsimp only [w]; split_ifs <;> positivity
  have hr_nonneg : ∀ x s, 0 ≤ r x s := fun x s ↦ by
    dsimp only [r]; split_ifs <;> positivity
  have hr_sum : (∑ s : β, ∑ x : α, r x s) =
      ∑ p ∈ Finset.univ.filter (fun p : α × β ↦
        PXS p ≠ 0 ∧ -Real.logb 2 (condProbToReal PXS p.1 p.2) < τ), (PXS p).toReal := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [r, good]
    by_cases hp : PXS p = 0
    · simp [hp]
    · by_cases hlt : -Real.logb 2 (condProbToReal PXS p.1 p.2) < τ
      · simp [hp, hlt]
      · simp [hp, hlt]
  have hmarg_split : ∀ s : β,
      (PXS.map Prod.snd s).toReal = (∑ x : α, w x s) + (∑ x : α, r x s) := fun s ↦ by
    rw [← Finset.sum_add_distrib]
    simp_rw [← hsplit_p]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> [exact PXS.apply_ne_top _; exact ENNReal.zero_ne_top]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'; simp [hs'.symm]
    · intro h; exact absurd (Finset.mem_univ s) h
  have h2delta : 2 * paSecurityDist hM₁ PXS F PF ≤
      2 * (∑ s : β, ∑ x : α, r x s) +
        ∑ s : β, ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
          |(∑ x : α, if F f x = k then w x s else 0) - (∑ x : α, w x s) / (M₁ : ℝ)| := by
    rw [paSecurityDist, totalVarDist_def, pmfL1Dist_def, ← mul_assoc,
      mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_mul, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, paJointKSF_apply_toReal, paIdealKSF_apply_toReal]
    have h_term : ∀ (k : Fin M₁) (s : β) (f : ℱ),
        |(PF f).toReal * (∑ x : α, if F f x = k then (PXS (x, s)).toReal else 0) -
          1 / (M₁ : ℝ) * (PXS.map Prod.snd s).toReal * (PF f).toReal| ≤
        (PF f).toReal * (∑ x : α, if F f x = k then r x s else 0) +
          (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s) +
          (PF f).toReal * |(∑ x : α, if F f x = k then w x s else 0) -
            (∑ x : α, w x s) / (M₁ : ℝ)| := fun k s f ↦ by
      have hid : (PF f).toReal * (∑ x : α, if F f x = k then (PXS (x, s)).toReal else 0) -
          1 / (M₁ : ℝ) * (PXS.map Prod.snd s).toReal * (PF f).toReal =
          ((PF f).toReal * (∑ x : α, if F f x = k then r x s else 0) -
            (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s)) +
          (PF f).toReal * ((∑ x : α, if F f x = k then w x s else 0) -
            (∑ x : α, w x s) / (M₁ : ℝ)) := by
        have hsum_wr : (∑ x : α, if F f x = k then (PXS (x, s)).toReal else 0) =
            (∑ x : α, if F f x = k then w x s else 0) +
              (∑ x : α, if F f x = k then r x s else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp [hsplit_p]
        rw [hsum_wr, hmarg_split s]
        ring
      rw [hid]
      calc
        |((PF f).toReal * (∑ x : α, if F f x = k then r x s else 0) -
            (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s)) +
          (PF f).toReal * ((∑ x : α, if F f x = k then w x s else 0) -
            (∑ x : α, w x s) / (M₁ : ℝ))|
          ≤ |(PF f).toReal * (∑ x : α, if F f x = k then r x s else 0) -
              (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s)| +
            |(PF f).toReal * ((∑ x : α, if F f x = k then w x s else 0) -
              (∑ x : α, w x s) / (M₁ : ℝ))| := abs_add_le _ _
        _ ≤ (PF f).toReal * (∑ x : α, if F f x = k then r x s else 0) +
              (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s) +
              (PF f).toReal * |(∑ x : α, if F f x = k then w x s else 0) -
                (∑ x : α, w x s) / (M₁ : ℝ)| := by
            have ha : 0 ≤ (PF f).toReal * (∑ x : α, if F f x = k then r x s else 0) :=
              mul_nonneg ENNReal.toReal_nonneg
                (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hr_nonneg _ _; exact le_rfl])
            have hb : 0 ≤ (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s) :=
              mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
                (Finset.sum_nonneg fun _ _ ↦ hr_nonneg _ _)
            have h1 := abs_sub
              ((PF f).toReal * (∑ x : α, if F f x = k then r x s else 0))
              ((1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s))
            rw [abs_of_nonneg ha, abs_of_nonneg hb] at h1
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            linarith
    have hsum_bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M₁))) fun k _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset β)) fun s _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset ℱ)) fun f _ ↦ h_term k s f
    have hr_part1 : (∑ k : Fin M₁, ∑ s : β, ∑ f : ℱ,
        (PF f).toReal * (∑ x : α, if F f x = k then r x s else 0)) =
        ∑ s : β, ∑ x : α, r x s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      have hkf : ∀ f : ℱ,
          (∑ k : Fin M₁, (PF f).toReal * (∑ x : α, if F f x = k then r x s else 0)) =
            (PF f).toReal * (∑ x : α, r x s) := fun f ↦ by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (F f x)]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hkf]
      rw [← Finset.sum_mul, PF.sum_toReal_eq_one, one_mul]
    have hr_part2 : (∑ k : Fin M₁, ∑ s : β, ∑ f : ℱ,
        (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s)) =
        ∑ s : β, ∑ x : α, r x s := by
      have hf_sum : ∀ s : β,
          (∑ f : ℱ, (1 / (M₁ : ℝ)) * (PF f).toReal * (∑ x : α, r x s)) =
            (1 / (M₁ : ℝ)) * (∑ x : α, r x s) := fun s ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, PF.sum_toReal_eq_one, mul_one]
      simp_rw [hf_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM₁_pos.ne']
    have hw_part : (∑ k : Fin M₁, ∑ s : β, ∑ f : ℱ,
        (PF f).toReal * |(∑ x : α, if F f x = k then w x s else 0) -
          (∑ x : α, w x s) / (M₁ : ℝ)|) =
        ∑ s : β, ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
          |(∑ x : α, if F f x = k then w x s else 0) - (∑ x : α, w x s) / (M₁ : ℝ)| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    simp_rw [Finset.sum_add_distrib] at hsum_bound
    linarith [hsum_bound, hr_part1, hr_part2, hw_part]
  have hw_s_bound : ∀ s : β,
      Real.sqrt ((M₁ : ℝ) * ∑ x : α, (w x s) ^ 2) ≤
        (PXS.map Prod.snd s).toReal * Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) := fun s ↦ by
    have hw_point : ∀ x : α, w x s ≤ (PXS.map Prod.snd s).toReal * (2 : ℝ) ^ (-τ) := fun x ↦ by
      dsimp only [w, good]
      split_ifs with hg
      · rcases hg with hp0 | htau
        · simp only [hp0, ENNReal.toReal_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg zero_le_two _)
        · have hcond : condProbToReal PXS x s ≤ (2 : ℝ) ^ (-τ) := by
            by_cases hc0 : condProbToReal PXS x s = 0
            · rw [hc0]; positivity
            · have hc_pos : 0 < condProbToReal PXS x s :=
                lt_of_le_of_ne (condProbToReal_nonneg PXS x s) (Ne.symm hc0)
              have hlog : Real.logb 2 (condProbToReal PXS x s) ≤ -τ := by linarith
              calc
                condProbToReal PXS x s = (2 : ℝ) ^ Real.logb 2 (condProbToReal PXS x s) :=
                  (Real.rpow_logb zero_lt_two one_lt_two.ne' hc_pos).symm
                _ ≤ (2 : ℝ) ^ (-τ) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
          rw [← condProbToReal_mul_marg]
          exact mul_le_mul_of_nonneg_left hcond ENNReal.toReal_nonneg
      · positivity
    have hsq_sum : (M₁ : ℝ) * ∑ x : α, (w x s) ^ 2 ≤
        ((PXS.map Prod.snd s).toReal) ^ 2 * (2 : ℝ) ^ (-τ + (n : ℝ) * R₁) := by
      have h1 : ∑ x : α, (w x s) ^ 2 ≤
          ((PXS.map Prod.snd s).toReal * (2 : ℝ) ^ (-τ)) * ∑ x : α, w x s := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hw_point x) (hw_nonneg x s)
      have h2 : ∑ x : α, w x s ≤ (PXS.map Prod.snd s).toReal := by
        linarith [hmarg_split s, Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ hr_nonneg x s]
      have h3 : (M₁ : ℝ) * ∑ x : α, (w x s) ^ 2 ≤
          ((PXS.map Prod.snd s).toReal) ^ 2 * ((2 : ℝ) ^ (-τ) * (M₁ : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hM₁_pos.le
        linarith [show (M₁ : ℝ) * (((PXS.map Prod.snd s).toReal * (2 : ℝ) ^ (-τ)) *
            (PXS.map Prod.snd s).toReal) =
          ((PXS.map Prod.snd s).toReal) ^ 2 * ((2 : ℝ) ^ (-τ) * (M₁ : ℝ)) by ring]
      have h4 : (2 : ℝ) ^ (-τ) * (M₁ : ℝ) ≤ (2 : ℝ) ^ (-τ + (n : ℝ) * R₁) := by
        rw [Real.rpow_add zero_lt_two]
        exact mul_le_mul_of_nonneg_left hM₁_rate (by positivity)
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    calc
      Real.sqrt ((M₁ : ℝ) * ∑ x : α, (w x s) ^ 2)
        ≤ Real.sqrt (((PXS.map Prod.snd s).toReal) ^ 2 * (2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) :=
            Real.sqrt_le_sqrt hsq_sum
      _ = (PXS.map Prod.snd s).toReal * Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ENNReal.toReal_nonneg]
  have hw_tot : (∑ s : β, ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
      |(∑ x : α, if F f x = k then w x s else 0) - (∑ x : α, w x s) / (M₁ : ℝ)|) ≤
      Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) := by
    calc
      (∑ s : β, ∑ f : ℱ, ∑ k : Fin M₁, (PF f).toReal *
          |(∑ x : α, if F f x = k then w x s else 0) - (∑ x : α, w x s) / (M₁ : ℝ)|)
        ≤ ∑ s : β, Real.sqrt ((M₁ : ℝ) * ∑ x : α, (w x s) ^ 2) :=
            Finset.sum_le_sum fun s _ ↦
              pa_l1_fiber_bound hM₁ F PF huniv (fun x ↦ w x s) (hw_nonneg · s)
      _ ≤ ∑ s : β, (PXS.map Prod.snd s).toReal * Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) :=
            Finset.sum_le_sum fun s _ ↦ hw_s_bound s
      _ = Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) := by
            rw [← Finset.sum_mul, (PXS.map Prod.snd).sum_toReal_eq_one, one_mul]
  linarith [h2delta, hr_sum, hw_tot]

end LeftoverHash

/-! ### Theorem 11: Exponential security bound for bounded-storage eavesdropper -/

section ExponentialSecurity

/-- Theorem 11 (Eq. (59), `main.tex:1058`): for i.i.d. source-eavesdropper pairs
`(X^n, Y^n) ~ P^n`, bounded storage encoder `g_n : Y^n → Fin M₂` with `(M₂ : ℝ) ≤ 2^(n * R₂)`,
and two-universal hash family `(F, PF)` into `Fin M₁` with `(M₁ : ℝ) ≤ 2^(n * R₁)`, setting
`R₁' = R₁ + δ` gives (generalizing `0 < δ`, with `0 ≤ R₁, 0 ≤ R₂` implied by `1 ≤ Mᵢ ≤ 2^(n Rᵢ)`)
$$\Delta \le 2^{-n F(R_1', R_2 \mid P_{XY})} + \frac{1}{2}\sqrt{2^{-n\delta}}.$$ -/
theorem pa_exponential_security_bound {X Y ℱ : Type*} [Fintype X] [Fintype Y] [Fintype ℱ]
    {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {R₁ R₂ δ : ℝ}
    (hM₁_rate : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁))
    (hM₂_rate : (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂))
    (P : PMF (X × Y)) (g_n : (Fin n → Y) → Fin M₂)
    (F : ℱ → ((Fin n → X) → Fin M₁)) (PF : PMF ℱ) (huniv : IsUniversal2Hash F PF) :
    let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
      { toFun := fun z i ↦ (z.1 i, z.2 i)
        invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let Pn : PMF ((Fin n → X) × (Fin n → Y)) := (PMF.pi (fun _ : Fin n ↦ P)).map e.symm
    let PXS : PMF ((Fin n → X) × Fin M₂) := Pn.map fun z ↦ (z.1, g_n z.2)
    paSecurityDist hM₁ PXS F PF ≤
      (2 : ℝ) ^ (-(n : ℝ) * wakStrongConverseExp (R₁ + δ) R₂ P) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-(n : ℝ) * δ)) := by
  classical
  intro e Pn PXS
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let R₁' := R₁ + δ
  let τ := (n : ℝ) * R₁'
  have hlem := pa_leftover_hash_bound (n := n) (τ := τ) hM₁ hM₁_rate PXS F PF huniv
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (-τ + (n : ℝ) * R₁)) ≤
      Real.sqrt ((2 : ℝ) ^ (-(n : ℝ) * δ)) := by
    refine Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    dsimp only [τ, R₁']; linarith
  let E : Finset ((Fin n → X) × (Fin n → Y)) :=
    Finset.univ.filter fun z : (Fin n → X) × (Fin n → Y) ↦
      PXS (z.1, g_n z.2) ≠ 0 ∧ -Real.logb 2 (condProbToReal PXS z.1 (g_n z.2)) < τ
  have htail_eq :
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → X) × Fin M₂ ↦
          PXS p ≠ 0 ∧ -Real.logb 2 (condProbToReal PXS p.1 p.2) < τ), (PXS p).toReal) =
        ∑ z ∈ E, (Pn z).toReal := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hPXS_apply : ∀ p : (Fin n → X) × Fin M₂,
        (PXS p).toReal = ∑ z : (Fin n → X) × (Fin n → Y),
          if p = (z.1, g_n z.2) then (Pn z).toReal else 0 := fun p ↦ by
      dsimp only [PXS]
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ by
          split_ifs <;> [exact Pn.apply_ne_top _; exact ENNReal.zero_ne_top])]
      simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h : p = (z.1, g_n z.2) <;> simp [h]
    simp_rw [hPXS_apply]
    trans (∑ p : (Fin n → X) × Fin M₂, ∑ z : (Fin n → X) × (Fin n → Y),
        if (PXS p ≠ 0 ∧ -Real.logb 2 (condProbToReal PXS p.1 p.2) < τ) ∧ p = (z.1, g_n z.2)
        then (Pn z).toReal else 0)
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with hp
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with h1 <;> simp_all
      · simp [hp]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (z.1, g_n z.2)]
      · split_ifs with h1 <;> simp_all
      · intro p _ hp; split_ifs with h1 <;> simp_all [Ne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hPc_le : (∑ z ∈ E, (Pn z).toReal) ≤
      (2 : ℝ) ^ (-(n : ℝ) * wakStrongConverseExp R₁' R₂ P) := by
    rcases eq_or_lt_of_le
        (Finset.sum_nonneg (s := E) fun _ _ ↦ ENNReal.toReal_nonneg (a := Pn _)) with
      hPc0 | hE_pos
    · rw [← hPc0]; positivity
    let Q := condEventPMF Pn E hE_pos
    have hPn_apply : ∀ z : (Fin n → X) × (Fin n → Y),
        Pn z = PMF.pi (fun _ : Fin n ↦ P) (e z) := fun z ↦ by
      dsimp only [Pn]
      rw [PMF.map_apply, tsum_eq_single (e z)]
      · simp
      · intro w hw; simp [show z ≠ e.symm w by intro h; exact hw (by simp [h])]
    have hQ_supp : ∀ z : (Fin n → X) × (Fin n → Y),
        Q z ≠ 0 → PMF.pi (fun _ : Fin n ↦ P) (e z) ≠ 0 := by
      intro z hz
      rw [← hPn_apply]
      exact (condEventPMF_support Pn E hE_pos hz).2
    have hkl_Q : klDivBase2 (Q.map e) (PMF.pi (fun _ : Fin n ↦ P)) =
        -Real.logb 2 (∑ z ∈ E, (Pn z).toReal) := by
      have hmap : klDivBase2 (Q.map e) (PMF.pi (fun _ : Fin n ↦ P)) = klDivBase2 Q Pn := by
        rw [klDivBase2_eq_sum, klDivBase2_eq_sum,
          ← e.sum_comp fun w ↦ ((Q.map e) w).toReal *
            Real.logb 2 (((Q.map e) w).toReal / (PMF.pi (fun _ : Fin n ↦ P) w).toReal)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hPn_apply]
        congr 2
        · rw [PMF.map_apply, tsum_eq_single z]
          · simp
          · intro z' hz'; simp [show e z ≠ e z' by intro h; exact hz' (e.injective h).symm]
        · congr 1
          rw [PMF.map_apply, tsum_eq_single z]
          · simp
          · intro z' hz'; simp [show e z ≠ e z' by intro h; exact hz' (e.injective h).symm]
      rw [hmap, klDivBase2_condEventPMF_eq]
    obtain ⟨m, PUXY, _, hPUXY_supp, h_HXU, h_ineq1, h_ineq2⟩ :=
      exists_singleLetter_of_joint_sideInfo hn hM₂ P Q hQ_supp g_n
    let QXS := Q.map fun z ↦ (z.1, g_n z.2)
    have h_HX_S : condEntropyBase2 QXS ≤ (n : ℝ) * R₁' := by
      have hsupp_xs : ∀ p : (Fin n → X) × Fin M₂, QXS p ≠ 0 →
          PXS p ≠ 0 ∧ -Real.logb 2 (condProbToReal PXS p.1 p.2) < τ := by
        intro p hp
        dsimp only [QXS] at hp
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hp
        push Not at hp
        obtain ⟨z, hz⟩ := hp
        split_ifs at hz with hpz
        · obtain ⟨hzE, _⟩ := condEventPMF_support Pn E hE_pos hz
          rw [hpz]
          exact (Finset.mem_filter.mp hzE).2
        · exact absurd rfl hz
      have h_exp_lt : ∑ p : (Fin n → X) × Fin M₂,
          (QXS p).toReal * (-Real.logb 2 (condProbToReal PXS p.1 p.2)) ≤ (n : ℝ) * R₁' := by
        calc
          ∑ p : (Fin n → X) × Fin M₂,
              (QXS p).toReal * (-Real.logb 2 (condProbToReal PXS p.1 p.2))
            ≤ ∑ p : (Fin n → X) × Fin M₂, (QXS p).toReal * τ := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := QXS p)) with hq0 | hq_pos
                · simp [← hq0]
                · have hq_ne : QXS p ≠ 0 := fun h ↦ hq_pos.ne' (by simp [h])
                  exact mul_le_mul_of_nonneg_left (hsupp_xs p hq_ne).2.le hq_pos.le
          _ = τ := by rw [← Finset.sum_mul, QXS.sum_toReal_eq_one, one_mul]
          _ = (n : ℝ) * R₁' := rfl
      have h_marg_sum : ∀ (R : PMF ((Fin n → X) × Fin M₂)) (s : Fin M₂),
          (∑ x : Fin n → X, (R (x, s)).toReal) = (R.map Prod.snd s).toReal := fun R s ↦ by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ by
            split_ifs <;> [exact R.apply_ne_top _; exact ENNReal.zero_ne_top]),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'; simp [hs'.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
      have h_ent : condEntropyBase2 QXS =
          ∑ p : (Fin n → X) × Fin M₂,
            (QXS p).toReal * (-Real.logb 2 (condProbToReal QXS p.1 p.2)) := by
        rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
          pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
          ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
          pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← sub_div]
        have h_s_eq : (∑ s : Fin M₂, Real.negMulLog ((QXS.map Prod.snd s).toReal)) =
            ∑ p : (Fin n → X) × Fin M₂,
              (QXS p).toReal * (-Real.log ((QXS.map Prod.snd p.2).toReal)) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only
          rw [← Finset.sum_mul, h_marg_sum, Real.negMulLog]
          ring
        rw [h_s_eq, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := QXS p)) with hq0 | hq_pos
        · simp [← hq0]
        · have hs_pos : 0 < (QXS.map Prod.snd p.2).toReal := by
            have hle : (QXS (p.1, p.2)).toReal ≤ (QXS.map Prod.snd p.2).toReal := by
              rw [← h_marg_sum]
              exact Finset.single_le_sum (f := fun x ↦ (QXS (x, p.2)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ p.1)
            linarith
          have hcond : condProbToReal QXS p.1 p.2 =
              (QXS p).toReal / (QXS.map Prod.snd p.2).toReal := by
            rw [condProbToReal, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
          rw [hcond, Real.logb_div hq_pos.ne' hs_pos.ne', Real.negMulLog, Real.logb, Real.logb]
          ring
      have h_kl_diff : ∑ p : (Fin n → X) × Fin M₂,
          (QXS p).toReal * (-Real.logb 2 (condProbToReal PXS p.1 p.2)) =
          condEntropyBase2 QXS +
            ∑ p : (Fin n → X) × Fin M₂,
              (QXS p).toReal *
                Real.logb 2 (condProbToReal QXS p.1 p.2 / condProbToReal PXS p.1 p.2) := by
        rw [h_ent, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := QXS p)) with hq0 | hq_pos
        · simp [← hq0]
        · have hq_ne : QXS p ≠ 0 := fun h ↦ hq_pos.ne' (by simp [h])
          have hp_ne : PXS p ≠ 0 := (hsupp_xs p hq_ne).1
          have hp_pos : 0 < (PXS p).toReal := ENNReal.toReal_pos hp_ne (PXS.apply_ne_top p)
          have hqs_pos : 0 < (QXS.map Prod.snd p.2).toReal := by
            have hle : (QXS (p.1, p.2)).toReal ≤ (QXS.map Prod.snd p.2).toReal := by
              rw [← h_marg_sum]
              exact Finset.single_le_sum (f := fun x ↦ (QXS (x, p.2)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ p.1)
            linarith
          have hps_pos : 0 < (PXS.map Prod.snd p.2).toReal := by
            have hle : (PXS (p.1, p.2)).toReal ≤ (PXS.map Prod.snd p.2).toReal := by
              rw [← h_marg_sum]
              exact Finset.single_le_sum (f := fun x ↦ (PXS (x, p.2)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ p.1)
            linarith
          have hc_q : 0 < condProbToReal QXS p.1 p.2 := by
            rw [condProbToReal, ite_eq_right_iff.mpr fun h ↦ absurd h hqs_pos.ne']
            exact div_pos hq_pos hqs_pos
          have hc_p : 0 < condProbToReal PXS p.1 p.2 := by
            rw [condProbToReal, ite_eq_right_iff.mpr fun h ↦ absurd h hps_pos.ne']
            exact div_pos hp_pos hps_pos
          rw [Real.logb_div hc_q.ne' hc_p.ne']
          ring
      have h_cond_kl_nonneg : 0 ≤ ∑ p : (Fin n → X) × Fin M₂,
          (QXS p).toReal *
            Real.logb 2 (condProbToReal QXS p.1 p.2 / condProbToReal PXS p.1 p.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_nonneg fun s _ ↦ ?_
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := QXS.map Prod.snd s)) with hqs0 | hqs_pos
        · refine (Finset.sum_eq_zero fun x _ ↦ ?_).ge
          have hx0 : (QXS (x, s)).toReal = 0 := by
            have hle : (QXS (x, s)).toReal ≤ (QXS.map Prod.snd s).toReal := by
              rw [← h_marg_sum]
              exact Finset.single_le_sum (f := fun x' ↦ (QXS (x', s)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
            linarith [ENNReal.toReal_nonneg (a := QXS (x, s))]
          simp [hx0]
        · have hps_pos : 0 < (PXS.map Prod.snd s).toReal := by
            have hex : ∃ x : Fin n → X, 0 < (QXS (x, s)).toReal := by
              by_contra hall
              push Not at hall
              have hle : (QXS.map Prod.snd s).toReal ≤ 0 := by
                rw [← h_marg_sum]; exact Finset.sum_nonpos fun x _ ↦ hall x
              linarith
            obtain ⟨x₀, hx₀⟩ := hex
            have hq_ne : QXS (x₀, s) ≠ 0 := fun h ↦ hx₀.ne' (by simp [h])
            have hp_pos : 0 < (PXS (x₀, s)).toReal :=
              ENNReal.toReal_pos (hsupp_xs (x₀, s) hq_ne).1 (PXS.apply_ne_top _)
            have hle : (PXS (x₀, s)).toReal ≤ (PXS.map Prod.snd s).toReal := by
              rw [← h_marg_sum PXS s]
              exact Finset.single_le_sum (f := fun x ↦ (PXS (x, s)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x₀)
            linarith
          have hsum_q1 : ∑ x : Fin n → X, condProbToReal QXS x s = 1 := by
            dsimp only [condProbToReal]
            simp only [hqs_pos.ne', ↓reduceIte, ← Finset.sum_div, h_marg_sum, div_self hqs_pos.ne']
          have hsum_p1 : ∑ x : Fin n → X, condProbToReal PXS x s = 1 := by
            dsimp only [condProbToReal]
            simp only [hps_pos.ne', ↓reduceIte, ← Finset.sum_div, h_marg_sum, div_self hps_pos.ne']
          have hkl := discreteKLDiv_nonneg
            (fun x ↦ condProbToReal_nonneg QXS x s) (fun x ↦ condProbToReal_nonneg PXS x s)
            hsum_q1 hsum_p1 fun x hpx0 ↦ by
              dsimp only [condProbToReal] at hpx0 ⊢
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hps_pos.ne', div_eq_zero_iff] at hpx0
              have hpx_zero : (PXS (x, s)).toReal = 0 := hpx0.resolve_right hps_pos.ne'
              have hp0 : PXS (x, s) = 0 :=
                (ENNReal.toReal_eq_zero_iff _).mp hpx_zero |>.resolve_right (PXS.apply_ne_top _)
              have hq0 : QXS (x, s) = 0 := by
                by_contra hqne; exact (hsupp_xs (x, s) hqne).1 hp0
              simp [hq0]
          have hscale : (∑ x : Fin n → X,
              (QXS (x, s)).toReal * Real.logb 2 (condProbToReal QXS x s / condProbToReal PXS x s)) =
              ((QXS.map Prod.snd s).toReal / Real.log 2) *
                discreteKLDiv
                  (fun x ↦ condProbToReal QXS x s) (fun x ↦ condProbToReal PXS x s) := by
            rw [discreteKLDiv_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← condProbToReal_mul_marg QXS x s, Real.logb]
            ring
          rw [hscale]
          exact mul_nonneg (div_nonneg hqs_pos.le (Real.log_pos one_lt_two).le) hkl
      linarith
    have hlogM₂ : Real.logb 2 M₂ / (n : ℝ) ≤ R₂ := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      calc
        Real.logb 2 M₂ ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R₂)) :=
          (Real.logb_le_logb one_lt_two (Nat.cast_pos.mpr hM₂)
            (lt_of_lt_of_le (Nat.cast_pos.mpr hM₂) hM₂_rate)).mpr hM₂_rate
        _ = (n : ℝ) * R₂ := Real.logb_rpow zero_lt_two one_lt_two.ne'
    have hR₁_cond : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁' :=
      h_HXU.trans ((div_le_iff₀ hn_pos).mpr (by linarith))
    have hobj_le : wakStrongConverseObj PUXY P R₂ ≤
        (-1 / (n : ℝ)) * Real.logb 2 (∑ z ∈ E, (Pn z).toReal) := by
      rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo PUXY P hPUXY_supp]
      have hdiv_eq : klDivBase2 (Q.map e) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) =
          (-1 / (n : ℝ)) * Real.logb 2 (∑ z ∈ E, (Pn z).toReal) := by
        rw [hkl_Q]; ring
      rcases le_total (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 with hle | hge
      · rw [max_eq_right hle, add_zero]
        exact h_ineq1.trans_eq hdiv_eq
      · rw [max_eq_left hge]
        have hmi_le : jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂ ≤
            jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - Real.logb 2 M₂ / (n : ℝ) := by
          linarith [hlogM₂]
        linarith [h_ineq2.trans_eq hdiv_eq]
    have hF_le : wakStrongConverseExp R₁' R₂ P ≤
        (-1 / (n : ℝ)) * Real.logb 2 (∑ z ∈ E, (Pn z).toReal) := by
      have hbdd_unb : BddBelow {v : ℝ | ∃ (m' : ℕ) (PUXY' : PMF (Fin m' × X × Y)),
          (∀ (x : X) (y : Y), (PUXY'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
          condEntropyBase2 (PUXY'.map fun w ↦ (w.2.1, w.1)) ≤ R₁' ∧
          v = wakStrongConverseObj PUXY' P R₂} := by
        refine ⟨0, ?_⟩
        rintro w ⟨m', Q', hsupp', _, rfl⟩
        exact wakStrongConverseObj_nonneg Q' P R₂ hsupp'
      rw [← wakStrongConverseExpUnbounded_eq_wakStrongConverseExp,
        wakStrongConverseExpUnbounded_def]
      exact (csInf_le hbdd_unb ⟨m, PUXY, hPUXY_supp, hR₁_cond, rfl⟩).trans hobj_le
    have hlog_le : Real.logb 2 (∑ z ∈ E, (Pn z).toReal) ≤
        -(n : ℝ) * wakStrongConverseExp R₁' R₂ P := by
      have hmul := mul_le_mul_of_nonneg_left hF_le hn_pos.le
      have hrew : (n : ℝ) * ((-1 / (n : ℝ)) * Real.logb 2 (∑ z ∈ E, (Pn z).toReal)) =
          -Real.logb 2 (∑ z ∈ E, (Pn z).toReal) := by
        field_simp [hn_pos.ne']
      linarith
    calc
      (∑ z ∈ E, (Pn z).toReal) =
          (2 : ℝ) ^ Real.logb 2 (∑ z ∈ E, (Pn z).toReal) :=
            (Real.rpow_logb zero_lt_two one_lt_two.ne' hE_pos).symm
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * wakStrongConverseExp R₁' R₂ P) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le
  linarith [hlem, htail_eq, hPc_le, hsqrt_le]

/-- Nonnegativity of the single-letter strong converse exponent `wakStrongConverseExp`. -/
lemma wakStrongConverseExp_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    0 ≤ wakStrongConverseExp R₁ R₂ P := by
  rw [wakStrongConverseExp_def]
  refine Real.sInf_nonneg ?_
  rintro v ⟨PUXY, hsupp, _, rfl⟩
  exact wakStrongConverseObj_nonneg PUXY P R₂ hsupp

/-- Theorem 11 positivity equivalence (`main.tex:325–327, 1061`):
for `0 ≤ R₁` and any `R₂ : ℝ`, the strong converse exponent $F(R_1, R_2 \mid P_{XY})$ is
strictly positive if and only if $(R_1, R_2) \notin \mathcal{R}_{\mathrm{WAK}}(P_{XY})$. -/
theorem wakStrongConverseExp_pos_iff_not_mem_wakAchievableRegion
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (R₂ : ℝ) (P : PMF (X × Y)) :
    0 < wakStrongConverseExp R₁ R₂ P ↔ (R₁, R₂) ∉ wakAchievableRegion P := by
  classical
  have hnn : 0 ≤ wakStrongConverseExp R₁ R₂ P := wakStrongConverseExp_nonneg R₁ R₂ P
  suffices hzero : wakStrongConverseExp R₁ R₂ P = 0 ↔ (R₁, R₂) ∈ wakAchievableRegion P by
    exact ⟨fun hpos hmem ↦ hpos.ne' (hzero.mpr hmem),
      fun hnot ↦ lt_of_le_of_ne hnn fun h0 ↦ hnot (hzero.mp h0.symm)⟩
  constructor
  · intro hF0
    let m := Fintype.card X * Fintype.card Y + 2
    have hm_pos : 0 < m := by omega
    obtain ⟨xy₀, hxy₀⟩ := P.support_nonempty
    have : Nonempty X := ⟨xy₀.1⟩
    have : Nonempty Y := ⟨xy₀.2⟩
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    let P_det : PMF (Fin m × X × Y) := PMF.pure (⟨0, hm_pos⟩, xy₀)
    have hne : {v : ℝ | ∃ (PUXY : PMF (Fin m × X × Y)),
        (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        v = wakStrongConverseObj PUXY P R₂}.Nonempty := by
      have hPsnd : P_det.map Prod.snd = PMF.pure xy₀ := by
        dsimp only [P_det]; rw [PMF.pure_map]
      refine ⟨_, P_det, ?_, ?_, rfl⟩
      · intro x y hxy
        rw [hPsnd, PMF.pure_apply] at hxy
        split_ifs at hxy with hp
        · rw [hp]; exact hxy₀
        · exact absurd rfl hxy
      · have h0 : condEntropyBase2 (P_det.map fun w ↦ (w.2.1, w.1)) ≤ 0 := by
          have hle := condEntropyBase2_le_fst (P_det.map fun w ↦ (w.2.1, w.1))
          have hfst0 : jointEntropyBase2 ((P_det.map fun w ↦ (w.2.1, w.1)).map Prod.fst) = 0 := by
            have hpure : ((P_det.map fun w ↦ (w.2.1, w.1)).map Prod.fst) = PMF.pure xy₀.1 := by
              dsimp only [P_det]; rw [PMF.map_comp, PMF.pure_map]; rfl
            rw [hpure]; exact jointEntropyBase2_pure xy₀.1
          linarith
        exact h0.trans hR₁
    have hQ_seq : ∀ k : ℕ, ∃ (Qk : PMF (Fin m × X × Y)),
        (∀ (x : X) (y : Y), (Qk.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (Qk.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        wakStrongConverseObj Qk P R₂ < 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      have hlt : wakStrongConverseExp R₁ R₂ P < 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [hF0]; positivity
      rw [wakStrongConverseExp_def] at hlt
      obtain ⟨v, ⟨Qk, hQk_supp, hQk_H, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hlt
      exact ⟨Qk, hQk_supp, hQk_H, hv_lt⟩
    let Q : ℕ → PMF (Fin m × X × Y) := fun k ↦ Classical.choose (hQ_seq k)
    have hQ_supp : ∀ k (x : X) (y : Y), ((Q k).map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 :=
      fun k ↦ (Classical.choose_spec (hQ_seq k)).1
    have hQ_H : ∀ k, condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1)) ≤ R₁ :=
      fun k ↦ (Classical.choose_spec (hQ_seq k)).2.1
    have hQ_obj : ∀ k, wakStrongConverseObj (Q k) P R₂ < 1 / ((k + 1 : ℕ) : ℝ) :=
      fun k ↦ (Classical.choose_spec (hQ_seq k)).2.2
    let K : Set ((Fin m × X × Y) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hK_cpct : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    let v : ℕ → ((Fin m × X × Y) → ℝ) := fun k z ↦ (Q k z).toReal
    have hv_mem : ∀ k, v k ∈ K := fun k z _ ↦
      ⟨ENNReal.toReal_nonneg, (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ z)).trans_eq (Q k).sum_toReal_eq_one⟩
    obtain ⟨q₀, hq₀_mem, φ, hφ_mono, hφ_lim⟩ := hK_cpct.tendsto_subseq hv_mem
    have hq₀_sum : ∑ z : Fin m × X × Y, q₀ z = 1 := by
      have hpt : ∀ z : Fin m × X × Y, Tendsto (fun k ↦ v (φ k) z) atTop (nhds (q₀ z)) :=
        fun z ↦ (continuous_apply z).continuousAt.tendsto.comp hφ_lim
      have hsum_lim : Tendsto (fun k ↦ ∑ z : Fin m × X × Y, v (φ k) z) atTop
          (nhds (∑ z : Fin m × X × Y, q₀ z)) := by
        have h : ∀ s : Finset (Fin m × X × Y), Tendsto (fun k ↦ ∑ z ∈ s, v (φ k) z) atTop
            (nhds (∑ z ∈ s, q₀ z)) := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hpt a).add ih
        exact h Finset.univ
      have hconst : (fun k ↦ ∑ z : Fin m × X × Y, v (φ k) z) = fun _ ↦ 1 :=
        funext fun k ↦ (Q (φ k)).sum_toReal_eq_one
      rw [hconst] at hsum_lim
      exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
    let Q₀ : PMF (Fin m × X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (q₀ z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ (hq₀_mem z (Set.mem_univ z)).1, hq₀_sum,
        ENNReal.ofReal_one])
    have hQ₀_toReal : ∀ z, (Q₀ z).toReal = q₀ z := fun z ↦ by
      dsimp only [Q₀]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq₀_mem z (Set.mem_univ z)).1]
    have hpt : ∀ z : Fin m × X × Y,
        Tendsto (fun k ↦ (Q (φ k) z).toReal) atTop (nhds (Q₀ z).toReal) := fun z ↦ by
      rw [hQ₀_toReal]
      exact (continuous_apply z).continuousAt.tendsto.comp hφ_lim
    have hQ₀_supp : ∀ (x : X) (y : Y), (Q₀.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
      intro x y hne
      by_contra hp0
      have hqk0 : ∀ k u, (Q (φ k) (u, x, y)).toReal = 0 := fun k u ↦ by
        by_contra hnz
        have hne_u : Q (φ k) (u, x, y) ≠ 0 := fun h ↦ hnz (by simp [h])
        have hsnd : ((Q (φ k)).map Prod.snd) (x, y) ≠ 0 := by
          rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
          exact ⟨(u, x, y), by simp [hne_u]⟩
        exact (hQ_supp (φ k) x y hsnd) hp0
      have hq₀0 : ∀ u, (Q₀ (u, x, y)).toReal = 0 := fun u ↦ by
        have ht := hpt (u, x, y)
        simp_rw [hqk0 _ u] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      apply hne
      rw [PMF.map_apply, tsum_eq_zero_iff]
      rintro ⟨u, x', y'⟩
      by_cases hxy : (x', y') = (x, y)
      · have h0 : Q₀ (u, x', y') = 0 := by
          have ht0 := hq₀0 u
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          exact (ENNReal.toReal_eq_zero_iff _).mp ht0 |>.resolve_right (PMF.apply_ne_top _ _)
        simp [h0]
      · simp [Ne.symm hxy]
    have hobj_lim := tendsto_wakStrongConverseObj_of_pointwise (fun k ↦ Q (φ k)) Q₀ P R₂
      (fun k ↦ hQ_supp (φ k)) hQ₀_supp hpt
    have hzero_rhs : Tendsto (fun k ↦ (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).comp
        hφ_mono.tendsto_atTop
    have hobj_le0 : wakStrongConverseObj Q₀ P R₂ ≤ 0 :=
      le_of_tendsto_of_tendsto hobj_lim hzero_rhs
        (Eventually.of_forall fun k ↦ (hQ_obj (φ k)).le)
    have hobj_eq0 : wakStrongConverseObj Q₀ P R₂ = 0 :=
      le_antisymm hobj_le0 (wakStrongConverseObj_nonneg Q₀ P R₂ hQ₀_supp)
    rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo Q₀ P hQ₀_supp]
      at hobj_eq0
    have hkl_nn := klDivBase2_nonneg (Q₀.map Prod.snd) P fun z hz ↦ hQ₀_supp z.1 z.2 hz
    have hcmi_nn := condMutualInfoBase2_nonneg Q₀
    have hmax_nn : 0 ≤ max (jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
      le_max_right _ _
    have hkl0 : klDivBase2 (Q₀.map Prod.snd) P = 0 := by linarith
    have hcmi0 : condMutualInfoBase2 Q₀ = 0 := by linarith
    have hmax0 : max (jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) - R₂) 0 = 0 := by
      linarith
    have hQ₀_xy : Q₀.map Prod.snd = P :=
      (klDivBase2_eq_zero_iff_eq fun z hz ↦ hQ₀_supp z.1 z.2 hz).mp hkl0
    have hQ₀_mc : IsMarkovChainUXY Q₀ := (condMutualInfoBase2_eq_zero_iff Q₀).mp hcmi0
    have hQ₀_mi : jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) ≤ R₂ := by
      have := le_max_left (jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) - R₂) 0
      linarith
    have hQ₀_H : condEntropyBase2 (Q₀.map fun w ↦ (w.2.1, w.1)) ≤ R₁ := by
      let πxu : Fin m × X × Y → X × Fin m := fun w ↦ (w.2.1, w.1)
      have heq : ∀ M : PMF (Fin m × X × Y),
          condEntropyBase2 (M.map fun w ↦ (w.2.1, w.1)) =
            (pmfShannonEntropyReal (M.map πxu) -
              pmfShannonEntropyReal (M.map Prod.fst)) / Real.log 2 := fun M ↦ by
        have hm : (M.map fun w ↦ (w.2.1, w.1)).map Prod.snd = M.map Prod.fst := by
          rw [PMF.map_comp]; rfl
        rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
          pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
          ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, hm, sub_div]
      have hH_lim : Tendsto (fun k ↦ condEntropyBase2 ((Q (φ k)).map fun w ↦ (w.2.1, w.1)))
          atTop (nhds (condEntropyBase2 (Q₀.map fun w ↦ (w.2.1, w.1)))) := by
        simp_rw [heq]
        have h1 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q (φ k)).map πxu)
          (Q₀.map πxu) (tendsto_map_pointwise (fun k ↦ Q (φ k)) Q₀ πxu hpt)
        have h2 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q (φ k)).map Prod.fst)
          (Q₀.map Prod.fst) (tendsto_map_pointwise (fun k ↦ Q (φ k)) Q₀ Prod.fst hpt)
        exact (h1.sub h2).div_const (Real.log 2)
      exact le_of_tendsto hH_lim (Eventually.of_forall fun k ↦ hQ_H (φ k))
    rw [wakAchievableRegion_eq_wakSingleLetterRegion]
    exact mem_wakSingleLetterRegion_of_fin Q₀ hQ₀_xy hQ₀_mc hQ₀_H hQ₀_mi
  · intro hach
    rw [wakAchievableRegion_eq_wakSingleLetterRegion, mem_wakSingleLetterRegion_iff] at hach
    obtain ⟨Q, hQ_xy, hQ_mc, hQ_H, hQ_mi⟩ := hach
    have hsupp : ∀ (x : X) (y : Y), (Q.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
      rw [hQ_xy]; exact fun _ _ h ↦ h
    have hcmi0 : condMutualInfoBase2 Q = 0 := (condMutualInfoBase2_eq_zero_iff Q).mpr hQ_mc
    have hmi_le : jointMutualInfoBase2 (Q.map fun w ↦ (w.1, w.2.2)) ≤ R₂ := by
      have hswap : (Q.map fun w ↦ (w.2.2, w.1)) = (Q.map fun w ↦ (w.1, w.2.2)).map Prod.swap := by
        rw [PMF.map_comp]; rfl
      rwa [hswap, jointMutualInfoBase2_swap] at hQ_mi
    have hobj0 : wakStrongConverseObj Q P R₂ = 0 := by
      rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo Q P hsupp,
        hQ_xy, klDivBase2_self, hcmi0, max_eq_right (sub_nonpos.mpr hmi_le), add_zero, zero_add]
    have hbdd : BddBelow {v : ℝ | ∃ (m' : ℕ) (PUXY : PMF (Fin m' × X × Y)),
        (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        v = wakStrongConverseObj PUXY P R₂} := by
      refine ⟨0, ?_⟩
      rintro w ⟨m', PUXY', hsupp', _, rfl⟩
      exact wakStrongConverseObj_nonneg PUXY' P R₂ hsupp'
    have hle0 : wakStrongConverseExp R₁ R₂ P ≤ 0 := by
      rw [← wakStrongConverseExpUnbounded_eq_wakStrongConverseExp,
        wakStrongConverseExpUnbounded_def, ← hobj0]
      exact csInf_le hbdd ⟨Fintype.card Y + 1, Q, hsupp, hQ_H, rfl⟩
    exact le_antisymm hle0 hnn

end ExponentialSecurity

end Papers.arxiv_2209_10275
