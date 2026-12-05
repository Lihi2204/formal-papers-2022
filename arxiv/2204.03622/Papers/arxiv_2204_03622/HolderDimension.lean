module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_03622.AlphaFractal
public import Papers.arxiv_2204_03622.OscillationDimension

/-!
# Hölder Regularity of Complex-Valued `α`-Fractal Functions

This module formalizes the Hölder space `(H^σ(J), ‖·‖_H)` on `J = [x₀, x_M]` and the
Hölder-regularity preservation theorem for complex-valued `α`-fractal functions via the
Read–Bajraktarević contraction operator from Section 3 of Verma, Priyadarshi, and Verma
(`arXiv:2204.03622v1`).

## Main declarations

- `Dynamics.holderSeminormOn`, `Dynamics.holderNormOn`, `Dynamics.alphaHolderSeminorm`,
  `Dynamics.alphaHolderNorm`, `Dynamics.minFifScaleCoeff`: `σ`-Hölder seminorm `[g]_σ`, Hölder
  norm `‖g‖_H = ‖g‖_∞ + [g]_σ`, scaling-vector Hölder norm `‖α‖_H = ‖α‖_∞ + [α]_σ`, and minimum
  horizontal contraction ratio `c = min_k a_k`.
- `Dynamics.alphaRBOperator`, `Dynamics.alphaRBOperator_of_mem`: glued Read–Bajraktarević
  operator `S g` on `ℝ` and its branch evaluation on `[x_k, x_{k+1}]`.
- `Dynamics.isAlphaFractalData_of_alphaHolderNorm_lt`,
  `Dynamics.holderOnWith_alphaFractal_with_bound`,
  `Dynamics.holderOnWith_alphaFractal`,
  `Dynamics.holderOnWith_alphaFractal_of_alphaHolderNorm_lt`: Hölder stability of complex-valued
  `α`-fractal functions under `‖α‖_H / c^σ < 1` (Theorem 3.10 / ).

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, Section 3, lines 414–446):
- Section 3, Hölder space `(H^σ(J), ‖·‖_H)` (lines 414–415): `Dynamics.holderSeminormOn`,
  `Dynamics.holderNormOn`, `Dynamics.alphaHolderSeminorm`, `Dynamics.alphaHolderNorm`.
- Section 3, Theorem 3.10 (, lines 420–446):
  `Dynamics.isAlphaFractalData_of_alphaHolderNorm_lt`,
  `Dynamics.holderOnWith_alphaFractal`,
  `Dynamics.holderOnWith_alphaFractal_of_alphaHolderNorm_lt`.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

namespace Dynamics

open _root_.Dynamics

/-! ### 1. Hölder Seminorms, Hölder Norms, and Horizontal Contraction Ratio -/

section HolderNorms

/-- The `σ`-Hölder seminorm `[g]_σ := sup_{t₁ ≠ t₂ ∈ s} ‖g t₁ - g t₂‖ / |t₁ - t₂| ^ σ` of
`g : ℝ → ℂ` over `s ⊆ ℝ` (defaulting to `0` when `s` is subsingleton or the quotient set is
unbounded). -/
noncomputable def holderSeminormOn (s : Set ℝ) (σ : ℝ) (g : ℝ → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ ≠ t₂ ∧ r = ‖g t₁ - g t₂‖ / |t₁ - t₂| ^ σ}

/-- Definitional unfolding of `Dynamics.holderSeminormOn`. -/
theorem holderSeminormOn_def (s : Set ℝ) (σ : ℝ) (g : ℝ → ℂ) :
    holderSeminormOn s σ g =
      sSup {r : ℝ | ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ ≠ t₂ ∧ r = ‖g t₁ - g t₂‖ / |t₁ - t₂| ^ σ} := rfl

/-- `Dynamics.holderSeminormOn` is always nonnegative. -/
theorem holderSeminormOn_nonneg (s : Set ℝ) (σ : ℝ) (g : ℝ → ℂ) :
    0 ≤ holderSeminormOn s σ g := by
  rw [holderSeminormOn_def]
  set Q := {r : ℝ | ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ ≠ t₂ ∧ r = ‖g t₁ - g t₂‖ / |t₁ - t₂| ^ σ}
  rcases Q.eq_empty_or_nonempty with hemp | ⟨_, t₁, ht₁, t₂, ht₂, hne, rfl⟩
  · rw [hemp, Real.sSup_empty]
  · by_cases hbdd : BddAbove Q
    · exact (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)).trans
        (le_csSup hbdd ⟨t₁, ht₁, t₂, ht₂, hne, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Upper bound on `Dynamics.holderSeminormOn` from a global `σ`-Hölder inequality on `s`. -/
theorem holderSeminormOn_le_of_bound {s : Set ℝ} {σ K : ℝ} {g : ℝ → ℂ} (hK : 0 ≤ K)
    (hg : ∀ t₁ ∈ s, ∀ t₂ ∈ s, ‖g t₁ - g t₂‖ ≤ K * |t₁ - t₂| ^ σ) :
    holderSeminormOn s σ g ≤ K := by
  rw [holderSeminormOn_def]
  set Q := {r : ℝ | ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ ≠ t₂ ∧ r = ‖g t₁ - g t₂‖ / |t₁ - t₂| ^ σ}
  rcases Q.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact hK
  · refine csSup_le hne ?_
    rintro _ ⟨t₁, ht₁, t₂, ht₂, hne_t, rfl⟩
    have hpow : 0 < |t₁ - t₂| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne_t)) σ
    exact (div_le_iff₀ hpow).mpr (hg t₁ ht₁ t₂ ht₂)

/-- Pointwise `σ`-Hölder bound controlled by `Dynamics.holderSeminormOn`. -/
theorem norm_sub_le_holderSeminormOn_mul {s : Set ℝ} {σ K : ℝ} {g : ℝ → ℂ} (hσ : 0 < σ)
    (hg : ∀ t₁ ∈ s, ∀ t₂ ∈ s, ‖g t₁ - g t₂‖ ≤ K * |t₁ - t₂| ^ σ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ‖g t₁ - g t₂‖ ≤ holderSeminormOn s σ g * |t₁ - t₂| ^ σ := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · simp [Real.zero_rpow hσ.ne']
  · have hpow : 0 < |t₁ - t₂| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) σ
    have hbdd : BddAbove {r : ℝ | ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ r = ‖g u - g v‖ / |u - v| ^ σ} := by
      refine ⟨max K 0, ?_⟩
      rintro _ ⟨u, hu, v, hv, huv, rfl⟩
      have hp : 0 < |u - v| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr huv)) σ
      exact ((div_le_iff₀ hp).mpr (hg u hu v hv)).trans (le_max_left _ _)
    have hle : ‖g t₁ - g t₂‖ / |t₁ - t₂| ^ σ ≤ holderSeminormOn s σ g :=
      le_csSup hbdd ⟨t₁, ht₁, t₂, ht₂, hne, rfl⟩
    exact (div_le_iff₀ hpow).mp hle

/-- Bridge from a `σ`-Hölder norm inequality to Mathlib's `HolderOnWith`. -/
theorem holderOnWith_of_norm_bound {s : Set ℝ} {σ K : ℝ} {g : ℝ → ℂ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hg : ∀ t₁ ∈ s, ∀ t₂ ∈ s, ‖g t₁ - g t₂‖ ≤ K * |t₁ - t₂| ^ σ) :
    HolderOnWith (Real.toNNReal K) ⟨σ, hσ⟩ g s := by
  intro t₁ ht₁ t₂ ht₂
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal (dist (g t₁) (g t₂)) ≤ ↑(Real.toNNReal K) * ENNReal.ofReal (dist t₁ t₂) ^ σ
  rw [dist_eq_norm, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K hK,
    ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (hg t₁ ht₁ t₂ ht₂)

/-- Hölder norm `‖g‖_H := ‖g‖_∞ + [g]_σ` of `g : ℝ → ℂ` over `s ⊆ ℝ`. -/
noncomputable def holderNormOn (s : Set ℝ) (σ : ℝ) (g : ℝ → ℂ) : ℝ :=
  supNormOn s g + holderSeminormOn s σ g

/-- Definitional unfolding of `Dynamics.holderNormOn`. -/
theorem holderNormOn_def (s : Set ℝ) (σ : ℝ) (g : ℝ → ℂ) :
    holderNormOn s σ g = supNormOn s g + holderSeminormOn s σ g := rfl

/-- Maximum scaling `σ`-Hölder seminorm `[α]_σ := max_{k ∈ Fin M} [α_k]_σ` over `[x₀, x_M]`. -/
noncomputable def alphaHolderSeminorm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ)
    (α : Fin M → ℝ → ℂ) : ℝ :=
  ↑(Finset.univ.sup fun k : Fin M ↦
    Real.toNNReal (holderSeminormOn (Icc (x 0) (x (Fin.last M))) σ (α k)))

/-- Definitional unfolding of `Dynamics.alphaHolderSeminorm`. -/
theorem alphaHolderSeminorm_def {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ) (α : Fin M → ℝ → ℂ) :
    alphaHolderSeminorm x σ α =
      ↑(Finset.univ.sup fun k : Fin M ↦
        Real.toNNReal (holderSeminormOn (Icc (x 0) (x (Fin.last M))) σ (α k))) := rfl

/-- `Dynamics.alphaHolderSeminorm` is always nonnegative. -/
theorem alphaHolderSeminorm_nonneg {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ) (α : Fin M → ℝ → ℂ) :
    0 ≤ alphaHolderSeminorm x σ α := NNReal.coe_nonneg _

/-- Each component seminorm is bounded by `Dynamics.alphaHolderSeminorm`. -/
theorem holderSeminormOn_le_alphaHolderSeminorm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) :
    holderSeminormOn (Icc (x 0) (x (Fin.last M))) σ (α k) ≤ alphaHolderSeminorm x σ α := by
  rw [alphaHolderSeminorm_def]
  have hle := Finset.le_sup (f := fun j : Fin M ↦
    Real.toNNReal (holderSeminormOn (Icc (x 0) (x (Fin.last M))) σ (α j))) (Finset.mem_univ k)
  exact (le_max_left _ 0).trans ((Real.coe_toNNReal' _).symm.trans_le (NNReal.coe_le_coe.mpr hle))

/-- Scaling-vector Hölder norm `‖α‖_H := ‖α‖_∞ + [α]_σ` over `[x₀, x_M]`. -/
noncomputable def alphaHolderNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ) (α : Fin M → ℝ → ℂ) : ℝ :=
  alphaSupNorm x α + alphaHolderSeminorm x σ α

/-- Definitional unfolding of `Dynamics.alphaHolderNorm`. -/
theorem alphaHolderNorm_def {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ) (α : Fin M → ℝ → ℂ) :
    alphaHolderNorm x σ α = alphaSupNorm x α + alphaHolderSeminorm x σ α := rfl

/-- `Dynamics.alphaHolderNorm` is always nonnegative. -/
theorem alphaHolderNorm_nonneg {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ) (α : Fin M → ℝ → ℂ) :
    0 ≤ alphaHolderNorm x σ α :=
  add_nonneg (alphaSupNorm_nonneg x α) (alphaHolderSeminorm_nonneg x σ α)

/-- `alphaSupNorm x α ≤ alphaHolderNorm x σ α`. -/
theorem alphaSupNorm_le_alphaHolderNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ)
    (α : Fin M → ℝ → ℂ) : alphaSupNorm x α ≤ alphaHolderNorm x σ α :=
  le_add_of_nonneg_right (alphaHolderSeminorm_nonneg x σ α)

/-- Minimum horizontal contraction ratio `c := min_{k ∈ Fin M} a_k` of the partition `x`. -/
noncomputable def minFifScaleCoeff {M : ℕ} [NeZero M] (x : Fin (M + 1) → ℝ) : ℝ :=
  ↑(Finset.univ.inf' Finset.univ_nonempty fun k : Fin M ↦ Real.toNNReal (fifScaleCoeff x k))

/-- Definitional unfolding of `Dynamics.minFifScaleCoeff`. -/
theorem minFifScaleCoeff_def {M : ℕ} [NeZero M] (x : Fin (M + 1) → ℝ) :
    minFifScaleCoeff x =
      ↑(Finset.univ.inf' Finset.univ_nonempty fun k : Fin M ↦
        Real.toNNReal (fifScaleCoeff x k)) := rfl

/-- Under `StrictMono x` (`[NeZero M]`), `minFifScaleCoeff x` is strictly positive. -/
theorem minFifScaleCoeff_pos {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} (hx : StrictMono x) :
    0 < minFifScaleCoeff x := by
  rw [minFifScaleCoeff_def, NNReal.coe_pos, Finset.lt_inf'_iff]
  intro k _
  exact Real.toNNReal_pos.mpr (fifScaleCoeff_pos hx k)

/-- Every horizontal contraction ratio `fifScaleCoeff x k` is at least `minFifScaleCoeff x`. -/
theorem minFifScaleCoeff_le {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (k : Fin M) : minFifScaleCoeff x ≤ fifScaleCoeff x k := by
  rw [minFifScaleCoeff_def]
  have hle := Finset.inf'_le (f := fun j : Fin M ↦ Real.toNNReal (fifScaleCoeff x j))
    (Finset.mem_univ k)
  exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ (fifScaleCoeff_pos hx k).le)

/-- Under `StrictMono x` (`[NeZero M]`), `minFifScaleCoeff x ≤ 1`. -/
theorem minFifScaleCoeff_le_one {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} (hx : StrictMono x) :
    minFifScaleCoeff x ≤ 1 := by
  let k₀ : Fin M := ⟨0, NeZero.pos M⟩
  have hlen : 0 < x (Fin.last M) - x 0 := sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos M)))
  have hsub : x k₀.succ - x k₀.castSucc ≤ x (Fin.last M) - x 0 :=
    sub_le_sub (hx.monotone (Fin.le_last _)) (hx.monotone (Fin.zero_le _))
  exact (minFifScaleCoeff_le hx k₀).trans
    ((div_le_one hlen).mpr hsub)

/-- Smallness `alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1` (`0 < σ`) implies strict
vertical contractivity `‖α k t‖ < 1` on `[x₀, x_M]`, constructing `Dynamics.IsAlphaFractalData`. -/
theorem isAlphaFractalData_of_alphaHolderNorm_lt {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} {σ : ℝ} (hx : StrictMono x) (hσ : 0 < σ)
    (hf_cont : ContinuousOn f (Icc (x 0) (x (Fin.last M))))
    (hb_cont : ContinuousOn b (Icc (x 0) (x (Fin.last M))))
    (hb0 : b (x 0) = f (x 0)) (hbM : b (x (Fin.last M)) = f (x (Fin.last M)))
    (hαc : ∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1) :
    IsAlphaFractalData x f b α := by
  have hc_pos : 0 < minFifScaleCoeff x := minFifScaleCoeff_pos hx
  have hc_pow_pos : 0 < (minFifScaleCoeff x) ^ σ := Real.rpow_pos_of_pos hc_pos σ
  have hc_pow_le : (minFifScaleCoeff x) ^ σ ≤ 1 :=
    Real.rpow_le_one hc_pos.le (minFifScaleCoeff_le_one hx) hσ.le
  have hnorm_lt : alphaHolderNorm x σ α < 1 :=
    ((div_lt_one hc_pow_pos).mp hαn).trans_le hc_pow_le
  refine ⟨hx, hf_cont, hb_cont, hb0, hbM, hαc, fun k t ht ↦ ?_⟩
  exact ((norm_alpha_le_alphaSupNorm hαc k ht).trans
    (alphaSupNorm_le_alphaHolderNorm x σ α)).trans_lt hnorm_lt

end HolderNorms

/-! ### 2. Read–Bajraktarević Contraction and Hölder Regularity of `f^α` -/

section HolderRegularity

private lemma fifSubInvMap_mem_node_Icc {M : ℕ} {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (k : Fin M) {u : ℝ} (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    fifSubInvMap x k u ∈ Icc (x 0) (x (Fin.last M)) := by
  rw [← image_fifSubMap_Icc hx k] at hu
  rcases hu with ⟨t, ht, rfl⟩; rwa [fifSubInvMap_fifSubMap hx k t]

private lemma abs_fifSubInvMap_sub {M : ℕ} {x : Fin (M + 1) → ℝ} (hx : StrictMono x) (k : Fin M)
    (t₁ t₂ : ℝ) :
    |fifSubInvMap x k t₁ - fifSubInvMap x k t₂| = |t₁ - t₂| / fifScaleCoeff x k := by
  rw [fifSubInvMap_apply, fifSubInvMap_apply, add_sub_add_left_eq_sub, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos (fifScaleCoeff_pos hx k)]

/-- On the `k`-th subinterval, `(fifSubInvMap x k)` expands distances by at most
`(minFifScaleCoeff x)⁻¹`, so
`|L_k⁻¹ t₁ - L_k⁻¹ t₂| ^ σ ≤ |t₁ - t₂| ^ σ / (minFifScaleCoeff x) ^ σ`. -/
theorem rpow_fifSubInvMap_sub_le {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin M) (t₁ t₂ : ℝ) :
    |fifSubInvMap x k t₁ - fifSubInvMap x k t₂| ^ σ ≤
      |t₁ - t₂| ^ σ / (minFifScaleCoeff x) ^ σ := by
  have hc_pos : 0 < minFifScaleCoeff x := minFifScaleCoeff_pos hx
  have hle : |fifSubInvMap x k t₁ - fifSubInvMap x k t₂| ≤ |t₁ - t₂| / minFifScaleCoeff x := by
    rw [abs_fifSubInvMap_sub hx k t₁ t₂]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc_pos (minFifScaleCoeff_le hx k)
  exact (Real.rpow_le_rpow (abs_nonneg _) hle hσ.le).trans_eq
    (Real.div_rpow (abs_nonneg (t₁ - t₂)) hc_pos.le σ)

private noncomputable def subHolderSeminorm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ)
    (g : ℝ → ℂ) : ℝ :=
  ↑(Finset.univ.sup fun k : Fin M ↦
    Real.toNNReal (holderSeminormOn (Icc (x k.castSucc) (x k.succ)) σ g))

private lemma subHolderSeminorm_nonneg {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ) (g : ℝ → ℂ) :
    0 ≤ subHolderSeminorm x σ g := NNReal.coe_nonneg _

private lemma holderSeminormOn_sub_le_subHolderSeminorm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : ℝ)
    (g : ℝ → ℂ) (k : Fin M) :
    holderSeminormOn (Icc (x k.castSucc) (x k.succ)) σ g ≤ subHolderSeminorm x σ g := by
  rw [subHolderSeminorm]
  have hle := Finset.le_sup (f := fun j : Fin M ↦
    Real.toNNReal (holderSeminormOn (Icc (x j.castSucc) (x j.succ)) σ g)) (Finset.mem_univ k)
  exact (le_max_left _ 0).trans ((Real.coe_toNNReal' _).symm.trans_le (NNReal.coe_le_coe.mpr hle))

private lemma subHolderSeminorm_le_of_bound {M : ℕ} (x : Fin (M + 1) → ℝ) {σ K : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℂ}
    (hg : ∀ k : Fin M, ∀ t₁ ∈ Icc (x k.castSucc) (x k.succ),
      ∀ t₂ ∈ Icc (x k.castSucc) (x k.succ), ‖g t₁ - g t₂‖ ≤ K * |t₁ - t₂| ^ σ) :
    subHolderSeminorm x σ g ≤ K := by
  rw [subHolderSeminorm, ← Real.coe_toNNReal K hK, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro k _
  exact Real.toNNReal_mono (holderSeminormOn_le_of_bound hK (hg k))

/-- Local `k`-th branch of the Read–Bajraktarević operator on `[x_k, x_{k+1}]`. -/
noncomputable def alphaHolderBranch {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (_h : IsAlphaFractalData x f b α) (g : ℝ → ℂ) (k : Fin M) (u : ℝ) : ℂ :=
  f u + α k (fifSubInvMap x k u) * (g (fifSubInvMap x k u) - b (fifSubInvMap x k u))

private lemma alphaHolderBranch_castSucc {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) {g : ℝ → ℂ} (hg0 : g (x 0) = f (x 0))
    (k : Fin M) : alphaHolderBranch h g k (x k.castSucc) = f (x k.castSucc) := by
  simp [alphaHolderBranch, fifSubInvMap_castSucc, hg0, h.base_first]

private lemma alphaHolderBranch_succ {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) {g : ℝ → ℂ}
    (hgM : g (x (Fin.last M)) = f (x (Fin.last M))) (k : Fin M) :
    alphaHolderBranch h g k (x k.succ) = f (x k.succ) := by
  simp [alphaHolderBranch, fifSubInvMap_succ h.strictMono k, hgM, h.base_last]

private lemma alphaHolderBranch_overlap {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) {g : ℝ → ℂ}
    (hg0 : g (x 0) = f (x 0)) (hgM : g (x (Fin.last M)) = f (x (Fin.last M)))
    {i j : Fin M} {u : ℝ} (hi : u ∈ Icc (x i.castSucc) (x i.succ))
    (hj : u ∈ Icc (x j.castSucc) (x j.succ)) :
    alphaHolderBranch h g i u = alphaHolderBranch h g j u := by
  have hlt {p q : Fin M} (hpq : p < q) (hp : u ∈ Icc (x p.castSucc) (x p.succ))
      (hq : u ∈ Icc (x q.castSucc) (x q.succ)) :
      alphaHolderBranch h g p u = alphaHolderBranch h g q u := by
    have hxp_le : x p.succ ≤ x q.castSucc := h.strictMono.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hpq
    have hup : u = x p.succ := le_antisymm hp.2 (hxp_le.trans hq.1)
    have huq : u = x q.castSucc := le_antisymm (hp.2.trans hxp_le) hq.1
    rw [hup, alphaHolderBranch_succ h hgM, hup.symm.trans huq,
      ← alphaHolderBranch_castSucc h hg0 q, ← huq]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- Glued Read–Bajraktarević operator `S g` on `ℝ` associated with `Dynamics.IsAlphaFractalData`. -/
noncomputable def alphaRBOperator {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) (g : ℝ → ℂ) : ℝ → ℂ :=
  Set.piecewiseCover (fun k : Fin M ↦ Icc (x k.castSucc) (x k.succ))
    (alphaHolderBranch h g) f

/-- On each subinterval `[x_k, x_{k+1}]`, `alphaRBOperator h g` evaluates to the `k`-th branch
formula whenever `g` interpolates `f` at the endpoints `x 0` and `x (Fin.last M)`. -/
theorem alphaRBOperator_of_mem {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) {g : ℝ → ℂ}
    (hg0 : g (x 0) = f (x 0)) (hgM : g (x (Fin.last M)) = f (x (Fin.last M)))
    {k : Fin M} {u : ℝ} (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    alphaRBOperator h g u =
      f u + α k (fifSubInvMap x k u) * (g (fifSubInvMap x k u) - b (fifSubInvMap x k u)) := by
  dsimp only [alphaRBOperator]
  exact Set.piecewiseCover_of_mem (S := fun j : Fin M ↦ Icc (x j.castSucc) (x j.succ)) (i := k)
    (fun _ _ _ hi hj ↦ alphaHolderBranch_overlap h hg0 hgM hi hj) hu

private noncomputable def alphaRBResidue {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ 0
  | n + 1 => fun t ↦ alphaRBOperator h (f + alphaRBResidue h n) t - f t

private lemma alphaRBResidue_node {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) :
    ∀ (n : ℕ) (i : Fin (M + 1)), alphaRBResidue h n (x i) = 0
  | 0, _ => rfl
  | n + 1, i => by
    have ih0 : (f + alphaRBResidue h n) (x 0) = f (x 0) := by
      simp [alphaRBResidue_node h n 0]
    have ihM : (f + alphaRBResidue h n) (x (Fin.last M)) = f (x (Fin.last M)) := by
      simp [alphaRBResidue_node h n (Fin.last M)]
    have hi_cov : x i ∈ ⋃ k : Fin M, Icc (x k.castSucc) (x k.succ) := by
      rw [iUnion_Icc_eq_Icc h.strictMono.monotone]
      exact ⟨h.strictMono.monotone (Fin.zero_le _), h.strictMono.monotone (Fin.le_last _)⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi_cov
    dsimp only [alphaRBResidue]
    rw [alphaRBOperator_of_mem h ih0 ihM hk]
    rcases le_or_gt (x i) (x k.castSucc) with hle_l | hgt_l
    · have heq : x i = x k.castSucc := le_antisymm hle_l hk.1
      rw [heq, fifSubInvMap_castSucc, ih0, h.base_first]; ring
    · have hlt_i : k.castSucc < i := h.strictMono.lt_iff_lt.mp hgt_l
      have hsucc_le : x k.succ ≤ x i := h.strictMono.monotone <| by
        rw [Fin.le_iff_val_le_val, Fin.val_succ]
        rw [Fin.lt_def, Fin.val_castSucc] at hlt_i
        omega
      have heq : x i = x k.succ := le_antisymm hk.2 hsucc_le
      rw [heq, fifSubInvMap_succ h.strictMono k, ihM, h.base_last]; ring

private lemma continuousOn_alphaRBResidue {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) :
    ∀ n : ℕ, ContinuousOn (alphaRBResidue h n) (Icc (x 0) (x (Fin.last M)))
  | 0 => continuousOn_const
  | n + 1 => by
    have ih0 : (f + alphaRBResidue h n) (x 0) = f (x 0) := by
      simp [alphaRBResidue_node h n 0]
    have ihM : (f + alphaRBResidue h n) (x (Fin.last M)) = f (x (Fin.last M)) := by
      simp [alphaRBResidue_node h n (Fin.last M)]
    have hcont_rb : ContinuousOn (alphaRBOperator h (f + alphaRBResidue h n))
        (Icc (x 0) (x (Fin.last M))) := by
      rw [← iUnion_Icc_eq_Icc h.strictMono.monotone]
      refine Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc)
        (fun _ _ _ hi hj ↦ alphaHolderBranch_overlap h ih0 ihM hi hj) fun k ↦ ?_
      have hsub : Icc (x k.castSucc) (x k.succ) ⊆ Icc (x 0) (x (Fin.last M)) :=
        Icc_subset_Icc (h.strictMono.monotone (Fin.zero_le _))
          (h.strictMono.monotone (Fin.le_last _))
      have hpinv : ContinuousOn (fifSubInvMap x k) (Icc (x k.castSucc) (x k.succ)) :=
        (continuous_fifSubInvMap x k).continuousOn
      have hmaps : MapsTo (fifSubInvMap x k) (Icc (x k.castSucc) (x k.succ))
          (Icc (x 0) (x (Fin.last M))) := fun _ hu ↦ fifSubInvMap_mem_node_Icc h.strictMono k hu
      exact (h.continuousOn_germ.mono hsub).add
        (((h.continuousOn_scale k).comp hpinv hmaps).mul
          (((h.continuousOn_germ.add (continuousOn_alphaRBResidue h n)).comp hpinv hmaps).sub
            (h.continuousOn_base.comp hpinv hmaps)))
    exact hcont_rb.sub h.continuousOn_germ

private lemma supNormOn_alphaRBResidue_sub_le {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) :
    ∀ n : ℕ,
      supNormOn (Icc (x 0) (x (Fin.last M))) ((f + alphaRBResidue h n) - alphaFractal h) ≤
        (alphaSupNorm x α) ^ n *
          supNormOn (Icc (x 0) (x (Fin.last M))) (f - alphaFractal h)
  | 0 => by
    have h0 : (f + alphaRBResidue h 0) - alphaFractal h = f - alphaFractal h := by
      ext t; simp [alphaRBResidue]
    rw [h0, pow_zero, one_mul]
  | n + 1 => by
    let J := Icc (x 0) (x (Fin.last M))
    have hne : J.Nonempty := nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))
    have hcont_prev : ContinuousOn ((f + alphaRBResidue h n) - alphaFractal h) J :=
      (h.continuousOn_germ.add (continuousOn_alphaRBResidue h n)).sub (continuousOn_alphaFractal h)
    have hcont_next : ContinuousOn ((f + alphaRBResidue h (n + 1)) - alphaFractal h) J :=
      (h.continuousOn_germ.add (continuousOn_alphaRBResidue h (n + 1))).sub
        (continuousOn_alphaFractal h)
    have ih0 : (f + alphaRBResidue h n) (x 0) = f (x 0) := by
      simp [alphaRBResidue_node h n 0]
    have ihM : (f + alphaRBResidue h n) (x (Fin.last M)) = f (x (Fin.last M)) := by
      simp [alphaRBResidue_node h n (Fin.last M)]
    have hstep : supNormOn J ((f + alphaRBResidue h (n + 1)) - alphaFractal h) ≤
        alphaSupNorm x α * supNormOn J ((f + alphaRBResidue h n) - alphaFractal h) := by
      refine (supNormOn_le_iff isCompact_Icc hne hcont_next).mpr fun t ht ↦ ?_
      have ht_cov : t ∈ ⋃ k : Fin M, Icc (x k.castSucc) (x k.succ) := by
        rw [iUnion_Icc_eq_Icc h.strictMono.monotone]; exact ht
      obtain ⟨k, hk⟩ := mem_iUnion.mp ht_cov
      let u := fifSubInvMap x k t
      have hu : u ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k hk
      have hdiff : ((f + alphaRBResidue h (n + 1)) - alphaFractal h) t =
          α k u * ((f + alphaRBResidue h n) - alphaFractal h) u := by
        simp only [Pi.sub_apply, Pi.add_apply, alphaRBResidue, alphaRBOperator_of_mem h ih0 ihM hk,
          alphaFractal_eq_on_subinterval h k hk, u]
        ring
      rw [hdiff, norm_mul]
      exact mul_le_mul (norm_alpha_le_alphaSupNorm h.continuousOn_scale k hu)
        (norm_le_supNormOn isCompact_Icc hcont_prev hu)
        (norm_nonneg _) (alphaSupNorm_nonneg x α)
    calc
      supNormOn J ((f + alphaRBResidue h (n + 1)) - alphaFractal h)
          ≤ alphaSupNorm x α * supNormOn J ((f + alphaRBResidue h n) - alphaFractal h) := hstep
      _ ≤ alphaSupNorm x α *
            ((alphaSupNorm x α) ^ n * supNormOn J (f - alphaFractal h)) :=
          mul_le_mul_of_nonneg_left (supNormOn_alphaRBResidue_sub_le h n) (alphaSupNorm_nonneg x α)
      _ = (alphaSupNorm x α) ^ (n + 1) * supNormOn J (f - alphaFractal h) := by
          rw [pow_succ']; ring

private lemma supNormOn_alphaRBResidue_le {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) (n : ℕ) :
    supNormOn (Icc (x 0) (x (Fin.last M))) (alphaRBResidue h n) ≤
      supNormOn (Icc (x 0) (x (Fin.last M))) (f - alphaFractal h) +
        supNormOn (Icc (x 0) (x (Fin.last M))) (alphaFractal h - f) := by
  let J := Icc (x 0) (x (Fin.last M))
  have hne : J.Nonempty := nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))
  have hcont_w : ContinuousOn (alphaRBResidue h n) J := continuousOn_alphaRBResidue h n
  have hcont_1 : ContinuousOn ((f + alphaRBResidue h n) - alphaFractal h) J :=
    (h.continuousOn_germ.add hcont_w).sub (continuousOn_alphaFractal h)
  have hcont_2 : ContinuousOn (alphaFractal h - f) J :=
    (continuousOn_alphaFractal h).sub h.continuousOn_germ
  refine (supNormOn_le_iff isCompact_Icc hne hcont_w).mpr fun t ht ↦ ?_
  have heq : alphaRBResidue h n t =
      ((f + alphaRBResidue h n) - alphaFractal h) t + (alphaFractal h - f) t := by simp
  have hpow_le : (alphaSupNorm x α) ^ n ≤ 1 :=
    pow_le_one₀ (alphaSupNorm_nonneg x α) h.alphaSupNorm_lt_one.le
  have h1 := (norm_le_supNormOn isCompact_Icc hcont_1 ht).trans
    ((supNormOn_alphaRBResidue_sub_le h n).trans
      (mul_le_of_le_one_left
        (supNormOn_nonneg isCompact_Icc hne
          (h.continuousOn_germ.sub (continuousOn_alphaFractal h))) hpow_le))
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_le_supNormOn isCompact_Icc hcont_2 ht))

private lemma boundary_bound_alphaRBResidue {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    {σ K_f K_b : ℝ} (hσ : 0 < σ) (hKf : 0 ≤ K_f) (hKb : 0 ≤ K_b)
    (hf_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖f t₁ - f t₂‖ ≤ K_f * |t₁ - t₂| ^ σ)
    (hb_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖b t₁ - b t₂‖ ≤ K_b * |t₁ - t₂| ^ σ)
    (hr : alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1) :
    let r := alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ
    let K_bd := r * (K_f + K_b) / (1 - r)
    ∀ (n : ℕ) (k : Fin M) {t : ℝ}, t ∈ Icc (x k.castSucc) (x k.succ) →
      ‖alphaRBResidue h n t‖ ≤ K_bd * |t - x k.castSucc| ^ σ ∧
        ‖alphaRBResidue h n t‖ ≤ K_bd * |t - x k.succ| ^ σ := by
  intro r K_bd
  have hc_pos : 0 < minFifScaleCoeff x := minFifScaleCoeff_pos h.strictMono
  have hc_pow_pos : 0 < (minFifScaleCoeff x) ^ σ := Real.rpow_pos_of_pos hc_pos σ
  have hr_nonneg : 0 ≤ r := div_nonneg (alphaHolderNorm_nonneg x σ α) hc_pow_pos.le
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  have hKbd_nonneg : 0 ≤ K_bd := div_nonneg (mul_nonneg hr_nonneg (add_nonneg hKf hKb)) h1r_pos.le
  have hKbd_eq : r * K_bd + r * (K_f + K_b) = K_bd := by
    dsimp [K_bd]; field_simp [h1r_pos.ne']; ring
  have hα_le_r : alphaSupNorm x α / (minFifScaleCoeff x) ^ σ ≤ r :=
    div_le_div_of_nonneg_right (alphaSupNorm_le_alphaHolderNorm x σ α) hc_pow_pos.le
  intro n
  induction n with
  | zero =>
    intro k t _
    simp only [alphaRBResidue, norm_zero]
    exact ⟨mul_nonneg hKbd_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      mul_nonneg hKbd_nonneg (Real.rpow_nonneg (abs_nonneg _) _)⟩
  | succ n ih =>
    intro k t ht
    let J := Icc (x 0) (x (Fin.last M))
    have ih0 : (f + alphaRBResidue h n) (x 0) = f (x 0) := by
      simp [alphaRBResidue_node h n 0]
    have ihM : (f + alphaRBResidue h n) (x (Fin.last M)) = f (x (Fin.last M)) := by
      simp [alphaRBResidue_node h n (Fin.last M)]
    let u := fifSubInvMap x k t
    have huJ : u ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k ht
    have hu_cov : u ∈ ⋃ j : Fin M, Icc (x j.castSucc) (x j.succ) := by
      rw [iUnion_Icc_eq_Icc h.strictMono.monotone]; exact huJ
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu_cov
    have hfb0 : (f - b) (x 0) = 0 := sub_eq_zero.mpr h.base_first.symm
    have hfbM : (f - b) (x (Fin.last M)) = 0 := sub_eq_zero.mpr h.base_last.symm
    have hfb_bound {v : ℝ} (hv : v ∈ J) :
        ‖(f - b) u - (f - b) v‖ ≤ (K_f + K_b) * |u - v| ^ σ := by
      rw [Pi.sub_apply, Pi.sub_apply,
        show (f u - b u) - (f v - b v) = (f u - f v) - (b u - b v) by ring]
      exact (norm_sub_le _ _).trans ((add_le_add (hf_hold u huJ v hv)
        (hb_hold u huJ v hv)).trans_eq (by ring))
    have heval : alphaRBResidue h (n + 1) t = α k u * (alphaRBResidue h n u + (f - b) u) := by
      simp only [alphaRBResidue, alphaRBOperator_of_mem h ih0 ihM ht, Pi.add_apply, Pi.sub_apply, u]
      ring
    have hα_norm : ‖α k u‖ ≤ alphaSupNorm x α :=
      norm_alpha_le_alphaSupNorm h.continuousOn_scale k huJ
    constructor
    · have hw_u : ‖alphaRBResidue h n u‖ ≤ K_bd * |u - x 0| ^ σ := by
        have hle1 : |u - x j.castSucc| ≤ |u - x 0| := by
          have hx0j : x 0 ≤ x j.castSucc := h.strictMono.monotone (Fin.zero_le _)
          rw [abs_of_nonneg (sub_nonneg.mpr hj.1), abs_of_nonneg (sub_nonneg.mpr huJ.1)]
          linarith
        exact (ih j hj).1.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle1 hσ.le) hKbd_nonneg)
      have hfb_u : ‖(f - b) u‖ ≤ (K_f + K_b) * |u - x 0| ^ σ := by
        have h1 := hfb_bound (left_mem_Icc.mpr (h.strictMono.monotone (Fin.zero_le _)))
        rwa [hfb0, sub_zero] at h1
      have hu0_pow : |u - x 0| ^ σ ≤ |t - x k.castSucc| ^ σ / (minFifScaleCoeff x) ^ σ := by
        simpa only [u, fifSubInvMap_castSucc] using
          rpow_fifSubInvMap_sub_le h.strictMono hσ k t (x k.castSucc)
      rw [heval, norm_mul]
      calc
        ‖α k u‖ * ‖alphaRBResidue h n u + (f - b) u‖
            ≤ alphaSupNorm x α * ((K_bd + (K_f + K_b)) * |u - x 0| ^ σ) :=
              mul_le_mul hα_norm ((norm_add_le _ _).trans ((add_le_add hw_u hfb_u).trans_eq
                (by ring))) (norm_nonneg _) (alphaSupNorm_nonneg x α)
        _ ≤ alphaSupNorm x α *
              ((K_bd + (K_f + K_b)) * (|t - x k.castSucc| ^ σ / (minFifScaleCoeff x) ^ σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu0_pow
                (add_nonneg hKbd_nonneg (add_nonneg hKf hKb))) (alphaSupNorm_nonneg x α)
        _ = (alphaSupNorm x α / (minFifScaleCoeff x) ^ σ) *
              (K_bd + (K_f + K_b)) * |t - x k.castSucc| ^ σ := by ring
        _ ≤ r * (K_bd + (K_f + K_b)) * |t - x k.castSucc| ^ σ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hα_le_r (add_nonneg hKbd_nonneg (add_nonneg hKf hKb)))
                (Real.rpow_nonneg (abs_nonneg _) _)
        _ = K_bd * |t - x k.castSucc| ^ σ := by congr 1; linarith [hKbd_eq]
    · have hw_u : ‖alphaRBResidue h n u‖ ≤ K_bd * |u - x (Fin.last M)| ^ σ := by
        have hle1 : |u - x j.succ| ≤ |u - x (Fin.last M)| := by
          have hxjM : x j.succ ≤ x (Fin.last M) := h.strictMono.monotone (Fin.le_last _)
          rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr hj.2),
            abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huJ.2)]
          linarith
        exact (ih j hj).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle1 hσ.le) hKbd_nonneg)
      have hfb_u : ‖(f - b) u‖ ≤ (K_f + K_b) * |u - x (Fin.last M)| ^ σ := by
        have h1 := hfb_bound (right_mem_Icc.mpr (h.strictMono.monotone (Fin.zero_le _)))
        rwa [hfbM, sub_zero] at h1
      have huM_pow : |u - x (Fin.last M)| ^ σ ≤ |t - x k.succ| ^ σ / (minFifScaleCoeff x) ^ σ := by
        simpa only [u, fifSubInvMap_succ h.strictMono k] using
          rpow_fifSubInvMap_sub_le h.strictMono hσ k t (x k.succ)
      rw [heval, norm_mul]
      calc
        ‖α k u‖ * ‖alphaRBResidue h n u + (f - b) u‖
            ≤ alphaSupNorm x α * ((K_bd + (K_f + K_b)) * |u - x (Fin.last M)| ^ σ) :=
              mul_le_mul hα_norm ((norm_add_le _ _).trans ((add_le_add hw_u hfb_u).trans_eq
                (by ring))) (norm_nonneg _) (alphaSupNorm_nonneg x α)
        _ ≤ alphaSupNorm x α *
              ((K_bd + (K_f + K_b)) * (|t - x k.succ| ^ σ / (minFifScaleCoeff x) ^ σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huM_pow
                (add_nonneg hKbd_nonneg (add_nonneg hKf hKb))) (alphaSupNorm_nonneg x α)
        _ = (alphaSupNorm x α / (minFifScaleCoeff x) ^ σ) *
              (K_bd + (K_f + K_b)) * |t - x k.succ| ^ σ := by ring
        _ ≤ r * (K_bd + (K_f + K_b)) * |t - x k.succ| ^ σ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hα_le_r (add_nonneg hKbd_nonneg (add_nonneg hKf hKb)))
                (Real.rpow_nonneg (abs_nonneg _) _)
        _ = K_bd * |t - x k.succ| ^ σ := by congr 1; linarith [hKbd_eq]

private lemma global_holder_of_sub_and_boundary {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) {σ K_bd : ℝ} (hσ : 0 < σ) (hKbd : 0 ≤ K_bd) {w : ℝ → ℂ}
    (hw_sub : ∀ k : Fin M, ∃ K : ℝ, 0 ≤ K ∧
      ∀ t₁ ∈ Icc (x k.castSucc) (x k.succ), ∀ t₂ ∈ Icc (x k.castSucc) (x k.succ),
        ‖w t₁ - w t₂‖ ≤ K * |t₁ - t₂| ^ σ)
    (hw_bd : ∀ (k : Fin M) {t : ℝ}, t ∈ Icc (x k.castSucc) (x k.succ) →
      ‖w t‖ ≤ K_bd * |t - x k.castSucc| ^ σ ∧ ‖w t‖ ≤ K_bd * |t - x k.succ| ^ σ)
    {u v : ℝ} (hu : u ∈ Icc (x 0) (x (Fin.last M))) (hv : v ∈ Icc (x 0) (x (Fin.last M))) :
    ‖w u - w v‖ ≤ (subHolderSeminorm x σ w + 2 * K_bd) * |u - v| ^ σ := by
  have hu_cov : u ∈ ⋃ i : Fin M, Icc (x i.castSucc) (x i.succ) := by
    rw [iUnion_Icc_eq_Icc hx.monotone]; exact hu
  have hv_cov : v ∈ ⋃ j : Fin M, Icc (x j.castSucc) (x j.succ) := by
    rw [iUnion_Icc_eq_Icc hx.monotone]; exact hv
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu_cov
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv_cov
  have hsame {k : Fin M} {a b : ℝ} (ha : a ∈ Icc (x k.castSucc) (x k.succ))
      (hb : b ∈ Icc (x k.castSucc) (x k.succ)) :
      ‖w a - w b‖ ≤ (subHolderSeminorm x σ w + 2 * K_bd) * |a - b| ^ σ := by
    obtain ⟨K, _, hK⟩ := hw_sub k
    exact (norm_sub_le_holderSeminormOn_mul hσ hK ha hb).trans
      (mul_le_mul_of_nonneg_right
        ((holderSeminormOn_sub_le_subHolderSeminorm x σ w k).trans
          (le_add_of_nonneg_right (by positivity)))
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hcross {p q : Fin M} (hpq : p < q) {a b : ℝ} (ha : a ∈ Icc (x p.castSucc) (x p.succ))
      (hb : b ∈ Icc (x q.castSucc) (x q.succ)) :
      ‖w a - w b‖ ≤ (subHolderSeminorm x σ w + 2 * K_bd) * |a - b| ^ σ := by
    have hxpq : x p.succ ≤ x q.castSucc := hx.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hpq
    have h1 : |a - x p.succ| ≤ |a - b| := by
      rw [abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr ha.2),
        abs_sub_comm a, abs_of_nonneg (by linarith [ha.2, hb.1])]
      linarith [hb.1]
    have h2 : |b - x q.castSucc| ≤ |a - b| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hb.1),
        abs_sub_comm a, abs_of_nonneg (by linarith [ha.2, hb.1])]
      linarith [ha.2]
    calc
      ‖w a - w b‖ ≤ ‖w a‖ + ‖w b‖ := norm_sub_le _ _
      _ ≤ K_bd * |a - x p.succ| ^ σ + K_bd * |b - x q.castSucc| ^ σ :=
            add_le_add (hw_bd p ha).2 (hw_bd q hb).1
      _ ≤ K_bd * |a - b| ^ σ + K_bd * |a - b| ^ σ :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h1 hσ.le) hKbd)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h2 hσ.le) hKbd)
      _ ≤ (subHolderSeminorm x σ w + 2 * K_bd) * |a - b| ^ σ := by
            have hsn := subHolderSeminorm_nonneg x σ w
            have hp := Real.rpow_nonneg (abs_nonneg (a - b)) σ
            nlinarith
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hcross hij hi hj
  · exact hsame hi hj
  · rw [norm_sub_rev, abs_sub_comm]
    exact hcross hji hj hi

/-- Explicit Hölder-constant bound for `Dynamics.alphaFractal` (Theorem 3.10 / ). -/
theorem holderOnWith_alphaFractal_with_bound {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    {σ K_f K_b S_bound FB_bound : ℝ} (hσ : 0 < σ) (hKf : 0 ≤ K_f) (hKb : 0 ≤ K_b)
    (hf_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖f t₁ - f t₂‖ ≤ K_f * |t₁ - t₂| ^ σ)
    (hb_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖b t₁ - b t₂‖ ≤ K_b * |t₁ - t₂| ^ σ)
    (hα : ∀ k : Fin M,
      ∃ K_α : ℝ≥0, HolderOnWith K_α ⟨σ, hσ.le⟩ (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1)
    (hS_bound :
      supNormOn (Icc (x 0) (x (Fin.last M))) (f - alphaFractal h) +
        supNormOn (Icc (x 0) (x (Fin.last M))) (alphaFractal h - f) ≤ S_bound)
    (hFB_bound : supNormOn (Icc (x 0) (x (Fin.last M))) (f - b) ≤ FB_bound) :
    let J := Icc (x 0) (x (Fin.last M))
    let c := minFifScaleCoeff x
    let r := alphaHolderNorm x σ α / c ^ σ
    let K_bd := r * (K_f + K_b) / (1 - r)
    let C_sub :=
      r * (2 * K_bd + K_f + K_b) + (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound)
    let B_sub := C_sub / (1 - r)
    ∀ t₁ ∈ J, ∀ t₂ ∈ J,
      ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ (K_f + B_sub + 2 * K_bd) * |t₁ - t₂| ^ σ := by
  classical
  let J := Icc (x 0) (x (Fin.last M))
  have hneJ : J.Nonempty := nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))
  have hα_hold : ∀ k : Fin M, ∀ t₁ ∈ J, ∀ t₂ ∈ J,
      ‖α k t₁ - α k t₂‖ ≤ alphaHolderSeminorm x σ α * |t₁ - t₂| ^ σ := by
    intro k t₁ ht₁ t₂ ht₂
    obtain ⟨Kα₀, hKα₀⟩ := hα k
    have hKα_bound : ∀ u ∈ J, ∀ v ∈ J, ‖α k u - α k v‖ ≤ (Kα₀ : ℝ) * |u - v| ^ σ := by
      intro u hu v hv
      have hed := hKα₀.edist_le hu hv
      rw [edist_dist, edist_dist] at hed
      change ENNReal.ofReal (dist (α k u) (α k v)) ≤ ↑Kα₀ * ENNReal.ofReal (dist u v) ^ σ at hed
      rw [dist_eq_norm, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ.le, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul Kα₀.coe_nonneg, ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg Kα₀.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))] at hed
      exact hed
    exact (norm_sub_le_holderSeminormOn_mul hσ hKα_bound ht₁ ht₂).trans
      (mul_le_mul_of_nonneg_right (holderSeminormOn_le_alphaHolderSeminorm x σ α k)
        (Real.rpow_nonneg (abs_nonneg _) _))
  let c : ℝ := minFifScaleCoeff x
  have hc_pos : 0 < c := minFifScaleCoeff_pos h.strictMono
  have hc_pow_pos : 0 < c ^ σ := Real.rpow_pos_of_pos hc_pos σ
  let r : ℝ := alphaHolderNorm x σ α / c ^ σ
  have hr_nonneg : 0 ≤ r := div_nonneg (alphaHolderNorm_nonneg x σ α) hc_pow_pos.le
  have hr_lt : r < 1 := hαn
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let K_bd : ℝ := r * (K_f + K_b) / (1 - r)
  have hKbd_nonneg : 0 ≤ K_bd := div_nonneg (mul_nonneg hr_nonneg (add_nonneg hKf hKb)) h1r_pos.le
  let S_w : ℝ := supNormOn J (f - alphaFractal h) + supNormOn J (alphaFractal h - f)
  have hSw_nonneg : 0 ≤ S_w := add_nonneg
    (supNormOn_nonneg isCompact_Icc hneJ (h.continuousOn_germ.sub (continuousOn_alphaFractal h)))
    (supNormOn_nonneg isCompact_Icc hneJ ((continuousOn_alphaFractal h).sub h.continuousOn_germ))
  have hfb_nonneg : 0 ≤ supNormOn J (f - b) :=
    supNormOn_nonneg isCompact_Icc hneJ (h.continuousOn_germ.sub h.continuousOn_base)
  let C_sub : ℝ :=
    r * (2 * K_bd + K_f + K_b) + (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound)
  have hCsub_nonneg : 0 ≤ C_sub := add_nonneg
    (mul_nonneg hr_nonneg (by linarith))
    (mul_nonneg (div_nonneg (alphaHolderSeminorm_nonneg x σ α) hc_pow_pos.le) (by linarith))
  let B_sub : ℝ := C_sub / (1 - r)
  have hBsub_nonneg : 0 ≤ B_sub := div_nonneg hCsub_nonneg h1r_pos.le
  have hBsub_eq : r * B_sub + C_sub = B_sub := by
    dsimp [B_sub]; field_simp [h1r_pos.ne']; ring
  have hbd_all := boundary_bound_alphaRBResidue h hσ hKf hKb hf_hold hb_hold hαn
  have hsub_ind : ∀ n : ℕ,
      (∀ k : Fin M, ∃ K : ℝ, 0 ≤ K ∧
        ∀ t₁ ∈ Icc (x k.castSucc) (x k.succ), ∀ t₂ ∈ Icc (x k.castSucc) (x k.succ),
          ‖alphaRBResidue h n t₁ - alphaRBResidue h n t₂‖ ≤ K * |t₁ - t₂| ^ σ) ∧
      subHolderSeminorm x σ (alphaRBResidue h n) ≤ B_sub := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [alphaRBResidue]⟩, ?_⟩
      exact (subHolderSeminorm_le_of_bound x le_rfl fun _ _ _ _ _ ↦ by
        simp [alphaRBResidue]).trans hBsub_nonneg
    | succ n ih =>
      rcases ih with ⟨ih_ex, ih_sem⟩
      have ih0 : (f + alphaRBResidue h n) (x 0) = f (x 0) := by
        simp [alphaRBResidue_node h n 0]
      have ihM : (f + alphaRBResidue h n) (x (Fin.last M)) = f (x (Fin.last M)) := by
        simp [alphaRBResidue_node h n (Fin.last M)]
      have hstep_bound : ∀ k : Fin M, ∀ t₁ ∈ Icc (x k.castSucc) (x k.succ),
          ∀ t₂ ∈ Icc (x k.castSucc) (x k.succ),
          ‖alphaRBResidue h (n + 1) t₁ - alphaRBResidue h (n + 1) t₂‖ ≤
            (r * B_sub + C_sub) * |t₁ - t₂| ^ σ := by
        intro k t₁ ht₁ t₂ ht₂
        let u₁ := fifSubInvMap x k t₁; let u₂ := fifSubInvMap x k t₂
        have hu₁ : u₁ ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k ht₁
        have hu₂ : u₂ ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k ht₂
        have heq₁ : alphaRBResidue h (n + 1) t₁ =
            α k u₁ * (alphaRBResidue h n u₁ + (f - b) u₁) := by
          simp only [alphaRBResidue, alphaRBOperator_of_mem h ih0 ihM ht₁, Pi.add_apply,
            Pi.sub_apply, u₁]; ring
        have heq₂ : alphaRBResidue h (n + 1) t₂ =
            α k u₂ * (alphaRBResidue h n u₂ + (f - b) u₂) := by
          simp only [alphaRBResidue, alphaRBOperator_of_mem h ih0 ihM ht₂, Pi.add_apply,
            Pi.sub_apply, u₂]; ring
        have hsplit : alphaRBResidue h (n + 1) t₁ - alphaRBResidue h (n + 1) t₂ =
            α k u₁ * ((alphaRBResidue h n u₁ - alphaRBResidue h n u₂) + ((f - b) u₁ - (f - b) u₂)) +
              (α k u₁ - α k u₂) * (alphaRBResidue h n u₂ + (f - b) u₂) := by
          rw [heq₁, heq₂]; ring
        have hw_diff : ‖alphaRBResidue h n u₁ - alphaRBResidue h n u₂‖ ≤
            (B_sub + 2 * K_bd) * |u₁ - u₂| ^ σ :=
          (global_holder_of_sub_and_boundary h.strictMono hσ hKbd_nonneg ih_ex (hbd_all n)
            hu₁ hu₂).trans
            (mul_le_mul_of_nonneg_right (add_le_add ih_sem le_rfl)
              (Real.rpow_nonneg (abs_nonneg _) _))
        have hfb_diff : ‖(f - b) u₁ - (f - b) u₂‖ ≤ (K_f + K_b) * |u₁ - u₂| ^ σ := by
          rw [Pi.sub_apply, Pi.sub_apply,
            show (f u₁ - b u₁) - (f u₂ - b u₂) = (f u₁ - f u₂) - (b u₁ - b u₂) by ring]
          exact (norm_sub_le _ _).trans ((add_le_add (hf_hold u₁ hu₁ u₂ hu₂)
            (hb_hold u₁ hu₁ u₂ hu₂)).trans_eq (by ring))
        have hu₂_norm : ‖alphaRBResidue h n u₂ + (f - b) u₂‖ ≤ S_bound + FB_bound :=
          ((norm_add_le _ _).trans (add_le_add
            ((norm_le_supNormOn isCompact_Icc (continuousOn_alphaRBResidue h n) hu₂).trans
              (supNormOn_alphaRBResidue_le h n))
            (norm_le_supNormOn isCompact_Icc (h.continuousOn_germ.sub h.continuousOn_base)
              hu₂))).trans
            (add_le_add hS_bound hFB_bound)
        have hu_pow : |u₁ - u₂| ^ σ ≤ |t₁ - t₂| ^ σ / c ^ σ :=
          rpow_fifSubInvMap_sub_le h.strictMono hσ k t₁ t₂
        have ht_pow_nn : 0 ≤ |t₁ - t₂| ^ σ := Real.rpow_nonneg (abs_nonneg _) _
        have hterm1 : ‖α k u₁ * ((alphaRBResidue h n u₁ - alphaRBResidue h n u₂) +
              ((f - b) u₁ - (f - b) u₂))‖ ≤
            (alphaSupNorm x α / c ^ σ) * (B_sub + 2 * K_bd + K_f + K_b) * |t₁ - t₂| ^ σ := by
          rw [norm_mul]
          calc
            ‖α k u₁‖ * ‖(alphaRBResidue h n u₁ - alphaRBResidue h n u₂) + ((f - b) u₁ - (f - b) u₂)‖
                ≤ alphaSupNorm x α * ((B_sub + 2 * K_bd + K_f + K_b) * |u₁ - u₂| ^ σ) :=
                  mul_le_mul (norm_alpha_le_alphaSupNorm h.continuousOn_scale k hu₁)
                    ((norm_add_le _ _).trans ((add_le_add hw_diff hfb_diff).trans_eq (by ring)))
                    (norm_nonneg _) (alphaSupNorm_nonneg x α)
            _ ≤ alphaSupNorm x α * ((B_sub + 2 * K_bd + K_f + K_b) * (|t₁ - t₂| ^ σ / c ^ σ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_pow (by linarith))
                    (alphaSupNorm_nonneg x α)
            _ = (alphaSupNorm x α / c ^ σ) * (B_sub + 2 * K_bd + K_f + K_b) *
                  |t₁ - t₂| ^ σ := by ring
        have hterm2 : ‖(α k u₁ - α k u₂) * (alphaRBResidue h n u₂ + (f - b) u₂)‖ ≤
            (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound) * |t₁ - t₂| ^ σ := by
          rw [norm_mul]
          calc
            ‖α k u₁ - α k u₂‖ * ‖alphaRBResidue h n u₂ + (f - b) u₂‖
                ≤ (alphaHolderSeminorm x σ α * |u₁ - u₂| ^ σ) * (S_bound + FB_bound) :=
                  mul_le_mul (hα_hold k u₁ hu₁ u₂ hu₂) hu₂_norm (norm_nonneg _)
                    (mul_nonneg (alphaHolderSeminorm_nonneg x σ α)
                      (Real.rpow_nonneg (abs_nonneg _) _))
            _ ≤ (alphaHolderSeminorm x σ α * (|t₁ - t₂| ^ σ / c ^ σ)) * (S_bound + FB_bound) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hu_pow (alphaHolderSeminorm_nonneg x σ α))
                    (by linarith)
            _ = (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound) *
                  |t₁ - t₂| ^ σ := by ring
        rw [hsplit]
        refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
        have hα_le_r : alphaSupNorm x α / c ^ σ ≤ r :=
          div_le_div_of_nonneg_right (alphaSupNorm_le_alphaHolderNorm x σ α) hc_pow_pos.le
        have hcoeff : (alphaSupNorm x α / c ^ σ) * (B_sub + 2 * K_bd + K_f + K_b) +
              (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound) ≤
            r * B_sub + C_sub := by
          dsimp [C_sub]
          nlinarith
        calc
          (alphaSupNorm x α / c ^ σ) * (B_sub + 2 * K_bd + K_f + K_b) * |t₁ - t₂| ^ σ +
              (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound) * |t₁ - t₂| ^ σ
              = ((alphaSupNorm x α / c ^ σ) * (B_sub + 2 * K_bd + K_f + K_b) +
                  (alphaHolderSeminorm x σ α / c ^ σ) * (S_bound + FB_bound)) * |t₁ - t₂| ^ σ := by
                ring
          _ ≤ (r * B_sub + C_sub) * |t₁ - t₂| ^ σ := mul_le_mul_of_nonneg_right hcoeff ht_pow_nn
      refine ⟨fun k ↦ ⟨r * B_sub + C_sub,
        add_nonneg (mul_nonneg hr_nonneg hBsub_nonneg) hCsub_nonneg, hstep_bound k⟩, ?_⟩
      exact (subHolderSeminorm_le_of_bound x
        (add_nonneg (mul_nonneg hr_nonneg hBsub_nonneg) hCsub_nonneg) hstep_bound).trans_eq hBsub_eq
  intro _ _ _ _ _ _ t₁ ht₁ t₂ ht₂
  have htend_zero : Tendsto (fun n : ℕ ↦ (alphaSupNorm x α) ^ n * supNormOn J (f - alphaFractal h))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (alphaSupNorm_nonneg x α)
        h.alphaSupNorm_lt_one).mul_const _
  have htend_pt (t : ℝ) (ht : t ∈ J) :
      Tendsto (fun n : ℕ ↦ (f + alphaRBResidue h n) t) atTop (𝓝 (alphaFractal h t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_zero
    have hcont_n : ContinuousOn ((f + alphaRBResidue h n) - alphaFractal h) J :=
      (h.continuousOn_germ.add (continuousOn_alphaRBResidue h n)).sub (continuousOn_alphaFractal h)
    exact (norm_le_supNormOn isCompact_Icc hcont_n ht).trans (supNormOn_alphaRBResidue_sub_le h n)
  have htend_norm : Tendsto (fun n : ℕ ↦
      ‖(f + alphaRBResidue h n) t₁ - (f + alphaRBResidue h n) t₂‖) atTop
      (𝓝 ‖alphaFractal h t₁ - alphaFractal h t₂‖) :=
    ((htend_pt t₁ ht₁).sub (htend_pt t₂ ht₂)).norm
  refine le_of_tendsto htend_norm (Eventually.of_forall fun n ↦ ?_)
  have hw_n := (global_holder_of_sub_and_boundary h.strictMono hσ hKbd_nonneg (hsub_ind n).1
    (hbd_all n) ht₁ ht₂).trans
    (mul_le_mul_of_nonneg_right (add_le_add (hsub_ind n).2 le_rfl)
      (Real.rpow_nonneg (abs_nonneg _) _))
  rw [Pi.add_apply, Pi.add_apply,
    show (f t₁ + alphaRBResidue h n t₁) - (f t₂ + alphaRBResidue h n t₂) =
      (f t₁ - f t₂) + (alphaRBResidue h n t₁ - alphaRBResidue h n t₂) by ring]
  exact (norm_add_le _ _).trans ((add_le_add (hf_hold t₁ ht₁ t₂ ht₂) hw_n).trans_eq (by ring))

/-- Hölder regularity of `Dynamics.alphaFractal` (Theorem 3.10 / ): if `f`, `b`,
and every scaling function `α k` are `σ`-Hölder continuous on `J = [x₀, x_M]` (`0 < σ`) and
`alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1`, then `alphaFractal h` is `σ`-Hölder
continuous on `J`. -/
theorem holderOnWith_alphaFractal {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    {σ : ℝ} (hσ : 0 < σ)
    (hf : ∃ K_f : ℝ≥0, HolderOnWith K_f ⟨σ, hσ.le⟩ f (Icc (x 0) (x (Fin.last M))))
    (hb : ∃ K_b : ℝ≥0, HolderOnWith K_b ⟨σ, hσ.le⟩ b (Icc (x 0) (x (Fin.last M))))
    (hα : ∀ k : Fin M,
      ∃ K_α : ℝ≥0, HolderOnWith K_α ⟨σ, hσ.le⟩ (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1) :
    ∃ K : ℝ≥0, HolderOnWith K ⟨σ, hσ.le⟩ (alphaFractal h) (Icc (x 0) (x (Fin.last M))) := by
  let J := Icc (x 0) (x (Fin.last M))
  have hneJ : J.Nonempty := nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))
  obtain ⟨Kf₀, hKf₀⟩ := hf
  obtain ⟨Kb₀, hKb₀⟩ := hb
  have hf_hold : ∀ t₁ ∈ J, ∀ t₂ ∈ J, ‖f t₁ - f t₂‖ ≤ (Kf₀ : ℝ) * |t₁ - t₂| ^ σ := by
    intro t₁ ht₁ t₂ ht₂
    have hed := hKf₀.edist_le ht₁ ht₂
    rw [edist_dist, edist_dist] at hed
    change ENNReal.ofReal (dist (f t₁) (f t₂)) ≤ ↑Kf₀ * ENNReal.ofReal (dist t₁ t₂) ^ σ at hed
    rw [dist_eq_norm, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul Kf₀.coe_nonneg, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg Kf₀.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))] at hed
    exact hed
  have hb_hold : ∀ t₁ ∈ J, ∀ t₂ ∈ J, ‖b t₁ - b t₂‖ ≤ (Kb₀ : ℝ) * |t₁ - t₂| ^ σ := by
    intro t₁ ht₁ t₂ ht₂
    have hed := hKb₀.edist_le ht₁ ht₂
    rw [edist_dist, edist_dist] at hed
    change ENNReal.ofReal (dist (b t₁) (b t₂)) ≤ ↑Kb₀ * ENNReal.ofReal (dist t₁ t₂) ^ σ at hed
    rw [dist_eq_norm, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul Kb₀.coe_nonneg, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg Kb₀.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))] at hed
    exact hed
  have hpt := holderOnWith_alphaFractal_with_bound h hσ Kf₀.coe_nonneg Kb₀.coe_nonneg
    hf_hold hb_hold hα hαn le_rfl le_rfl
  have hK_nn : 0 ≤ (Kf₀ : ℝ) +
      ((alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) *
        (2 * ((alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) * ((Kf₀ : ℝ) + (Kb₀ : ℝ)) /
          (1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ)) + (Kf₀ : ℝ) + (Kb₀ : ℝ)) +
        (alphaHolderSeminorm x σ α / (minFifScaleCoeff x) ^ σ) *
          (supNormOn J (f - alphaFractal h) + supNormOn J (alphaFractal h - f) +
            supNormOn J (f - b))) /
      (1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) +
      2 * ((alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) * ((Kf₀ : ℝ) + (Kb₀ : ℝ)) /
        (1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ)) := by
    have hc_pos : 0 < minFifScaleCoeff x := minFifScaleCoeff_pos h.strictMono
    have hc_pow_pos : 0 < (minFifScaleCoeff x) ^ σ := Real.rpow_pos_of_pos hc_pos σ
    have hr_nn : 0 ≤ alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ :=
      div_nonneg (alphaHolderNorm_nonneg x σ α) hc_pow_pos.le
    have h1r : 0 < 1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ := sub_pos.mpr hαn
    have hSw : 0 ≤ supNormOn J (f - alphaFractal h) + supNormOn J (alphaFractal h - f) :=
      add_nonneg
        (supNormOn_nonneg isCompact_Icc hneJ
          (h.continuousOn_germ.sub (continuousOn_alphaFractal h)))
        (supNormOn_nonneg isCompact_Icc hneJ
          ((continuousOn_alphaFractal h).sub h.continuousOn_germ))
    have hfb : 0 ≤ supNormOn J (f - b) :=
      supNormOn_nonneg isCompact_Icc hneJ (h.continuousOn_germ.sub h.continuousOn_base)
    have hKbd : 0 ≤ (alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) * ((Kf₀ : ℝ) + (Kb₀ : ℝ)) /
        (1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) :=
      div_nonneg (mul_nonneg hr_nn (add_nonneg Kf₀.coe_nonneg Kb₀.coe_nonneg)) h1r.le
    have hCsub : 0 ≤ (alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) *
        (2 * ((alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) * ((Kf₀ : ℝ) + (Kb₀ : ℝ)) /
          (1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ)) + (Kf₀ : ℝ) + (Kb₀ : ℝ)) +
        (alphaHolderSeminorm x σ α / (minFifScaleCoeff x) ^ σ) *
          (supNormOn J (f - alphaFractal h) + supNormOn J (alphaFractal h - f) +
            supNormOn J (f - b)) :=
      add_nonneg (mul_nonneg hr_nn (by linarith [Kf₀.coe_nonneg, Kb₀.coe_nonneg]))
        (mul_nonneg (div_nonneg (alphaHolderSeminorm_nonneg x σ α) hc_pow_pos.le) (by linarith))
    have hBsub : 0 ≤ _ / (1 - alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ) :=
      div_nonneg hCsub h1r.le
    linarith [Kf₀.coe_nonneg]
  exact ⟨Real.toNNReal _, holderOnWith_of_norm_bound hσ.le hK_nn hpt⟩

/-- Combined Hölder regularity theorem for complex-valued `α`-fractal functions (Theorem 3.10 /
): constructs `Dynamics.IsAlphaFractalData` and proves `σ`-Hölder continuity of
`alphaFractal h` on `[x₀, x_M]` directly from
`alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1`. -/
theorem holderOnWith_alphaFractal_of_alphaHolderNorm_lt {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} {σ : ℝ} (hx : StrictMono x) (hσ : 0 < σ)
    (hf : ∃ K_f : ℝ≥0, HolderOnWith K_f ⟨σ, hσ.le⟩ f (Icc (x 0) (x (Fin.last M))))
    (hb : ∃ K_b : ℝ≥0, HolderOnWith K_b ⟨σ, hσ.le⟩ b (Icc (x 0) (x (Fin.last M))))
    (hb0 : b (x 0) = f (x 0)) (hbM : b (x (Fin.last M)) = f (x (Fin.last M)))
    (hα : ∀ k : Fin M,
      ∃ K_α : ℝ≥0, HolderOnWith K_α ⟨σ, hσ.le⟩ (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaHolderNorm x σ α / (minFifScaleCoeff x) ^ σ < 1) :
    let h := isAlphaFractalData_of_alphaHolderNorm_lt hx hσ
      (hf.choose_spec.continuousOn (by exact_mod_cast hσ))
      (hb.choose_spec.continuousOn (by exact_mod_cast hσ))
      hb0 hbM (fun k ↦ (hα k).choose_spec.continuousOn (by exact_mod_cast hσ)) hαn
    ∃ K : ℝ≥0, HolderOnWith K ⟨σ, hσ.le⟩ (alphaFractal h) (Icc (x 0) (x (Fin.last M))) :=
  holderOnWith_alphaFractal _ hσ hf hb hα hαn

end HolderRegularity

end Dynamics

end Papers.arxiv_2204_03622

end
