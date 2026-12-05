module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.LinePacking

/-!
# 1-Grassmannian Frames, Naimark Duality, Codimension-Two Optimal Coherence, and Doubling

Formalization of Section 5 (`1-Grassmannian frames`) of Casazza, Campbell, and Tran,
*The core of a Grassmannian frame* (`main.tex`,
`arXiv:2202.07062v1`, lines 434–487), built on the `PaperLib.Analysis.GrassmannianFrame`
library.

## Main declarations

* Naimark duality for `1`-Grassmannian frames (`Papers.arxiv_2202_07062`):
  `exists_isOneGrassmannian_naimarkComplement`, `oneGrassmannianCoherence_sub_eq`,
  `exists_isOneGrassmannian_naimarkComplement_euclideanSpace`.
* Optimal codimension-two real tight-frame coherence and nonexistence of `(n + 2, n)` real ETFs
  (`Papers.arxiv_2202_07062`): `oneGrassmannianCoherence_real_add_two`,
  `welchBound_lt_oneGrassmannianCoherence_add_two`, `not_isETF_of_card_eq_finrank_add_two`,
  `not_exists_isETF_add_two`.
* Doubling construction and coherence monotonicity (`Papers.arxiv_2202_07062`):
  `doubleSplitFrame`, `doubleSplitFrame_def`, `doubleSplitFrame_apply`,
  `doubleSplitFrame_apply_of_lt_of_lt`, `doubleSplitFrame_apply_of_lt_of_le`,
  `doubleSplitFrame_apply_of_le_of_lt`, `doubleSplitFrame_apply_of_le_of_le`,
  `inner_doubleSplitFrame_lt_lt`, `inner_doubleSplitFrame_ge_ge`,
  `inner_doubleSplitFrame_lt_ge`, `inner_doubleSplitFrame_ge_lt`,
  `isUnitNorm_doubleSplitFrame`, `isTight_doubleSplitFrame`, `isUnitNormTight_doubleSplitFrame`,
  `isTight_two_mul_div_doubleSplitFrame`, `coherence_doubleSplitFrame_le`,
  `oneGrassmannianCoherence_two_mul_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 5,
lines 434–487):
*  (line 442, Casazza--Haas Naimark duality for `1`-Grassmannian frames):
  `exists_isOneGrassmannian_naimarkComplement`, `oneGrassmannianCoherence_sub_eq`,
  `exists_isOneGrassmannian_naimarkComplement_euclideanSpace`.
* Optimal `(n + 2, n)` tight-frame coherence (`\mu_{n+2, n} = \frac{2}{n}\cos\frac{\pi}{n+2}`,
  line 445): `oneGrassmannianCoherence_real_add_two`.
* Welch gap and nonexistence of `(n + 2, n)` real ETFs for `n ≥ 2` (lines 453–456):
  `welchBound_lt_oneGrassmannianCoherence_add_two`, `not_isETF_of_card_eq_finrank_add_two`,
  `not_exists_isETF_add_two`.
* Doubling theorem (`\mu_{2m, 2n} \le \mu_{m, n}` for `2 ≤ n ≤ m`, lines 460–486):
  `doubleSplitFrame`, `doubleSplitFrame_def`, `doubleSplitFrame_apply`,
  `isUnitNorm_doubleSplitFrame`, `isTight_doubleSplitFrame`, `isUnitNormTight_doubleSplitFrame`,
  `isTight_two_mul_div_doubleSplitFrame`, `coherence_doubleSplitFrame_le`,
  `oneGrassmannianCoherence_two_mul_le`.

## Formalization Notes

In `main.tex` (`arXiv:2202.07062v1`),  (line 442)
omits the explicit side condition `1 ≤ n < m` (equivalently `0 < finrank 𝕜 E < Fintype.card ι`);
when `m = n`, the complementary space `𝕜⁰` admits no unit vectors and `FUNTF(m, 𝕜⁰)` is empty
(`FiniteFrame.funtfSet_fin_zero_eq_empty`, witnessed separately in `ErrataWitnesses.lean`).
At line 460, the doubling bound `μ_{2m, 2n} ≤ μ_{m, n}` in fact holds for all `1 ≤ n ≤ m`
(and the splitting construction `doubleSplitFrame` preserves unit-normness, tightness, and an
upper bound on coherence for all `m, n : ℕ`), while `oneGrassmannianCoherence_two_mul_le` matches
the source hypothesis `2 ≤ n ≤ m` verbatim.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Casazza--Haas Naimark Duality for 1-Grassmannian Frames -/

section NaimarkDuality

/-- **Casazza--Haas Naimark duality for `1`-Grassmannian frames.** Over `[RCLike 𝕜]`, if
`Φ : ι → E` is `1`-Grassmannian with `0 < finrank 𝕜 E < Fintype.card ι` and `F` is a
finite-dimensional inner product space over `𝕜` with `finrank 𝕜 F = Fintype.card ι - finrank 𝕜 E`,
then there exists a `1`-Grassmannian frame `Ψ : ι → F` with coherence
`(finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) * coherence 𝕜 Φ`. -/
theorem exists_isOneGrassmannian_naimarkComplement {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι]
    (hdE : 0 < finrank 𝕜 E) (hdm : finrank 𝕜 E < Fintype.card ι)
    (hdF : finrank 𝕜 F = Fintype.card ι - finrank 𝕜 E)
    {Φ : ι → E} (hΦ : IsOneGrassmannian 𝕜 Φ) :
    ∃ Ψ : ι → F, IsOneGrassmannian 𝕜 Ψ ∧
      coherence 𝕜 Ψ = (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) * coherence 𝕜 Φ := by
  have hdF_pos : 0 < finrank 𝕜 F := by omega
  have hdim : finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι := by omega
  obtain ⟨Ψ, hNC⟩ := exists_naimarkComplement (F := F) hΦ.isUnitNormTight hdF_pos hdim
  exact ⟨Ψ, (isOneGrassmannian_iff_of_isNaimarkComplement hdE hdF_pos hNC).mp hΦ,
    hNC.coherence_eq hdE hdF_pos⟩

/-- Optimal tight-frame coherence duality: for `1 ≤ n < m`,
`oneGrassmannianCoherence 𝕜 m (m - n) = (n : ℝ) / (m - n : ℝ) * oneGrassmannianCoherence 𝕜 m n`.
-/
theorem oneGrassmannianCoherence_sub_eq (𝕜 : Type*) [RCLike 𝕜] {m n : ℕ}
    (hn : 1 ≤ n) (hnm : n < m) :
    oneGrassmannianCoherence 𝕜 m (m - n) =
      (n : ℝ) / (m - n : ℝ) * oneGrassmannianCoherence 𝕜 m n :=
  oneGrassmannianCoherence_sub 𝕜 hn hnm

/-- Euclidean specialization of Casazza--Haas Naimark duality: for `1 ≤ n < m`, any
`1`-Grassmannian frame `Φ : Fin m → EuclideanSpace 𝕜 (Fin n)` admits a `1`-Grassmannian Naimark
complement `Ψ : Fin m → EuclideanSpace 𝕜 (Fin (m - n))` with coherence
`(n : ℝ) / (m - n : ℝ) * coherence 𝕜 Φ`. -/
theorem exists_isOneGrassmannian_naimarkComplement_euclideanSpace {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    {Φ : Fin m → EuclideanSpace 𝕜 (Fin n)} (hΦ : IsOneGrassmannian 𝕜 Φ) :
    ∃ Ψ : Fin m → EuclideanSpace 𝕜 (Fin (m - n)),
      IsOneGrassmannian 𝕜 Ψ ∧
        coherence 𝕜 Ψ = (n : ℝ) / (m - n : ℝ) * coherence 𝕜 Φ := by
  have hdE : 0 < finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdm : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) < Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    exact hnm
  have hdF : finrank 𝕜 (EuclideanSpace 𝕜 (Fin (m - n))) =
      Fintype.card (Fin m) - finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨Ψ, hΨ, hcoh⟩ := exists_isOneGrassmannian_naimarkComplement hdE hdm hdF hΦ
  refine ⟨Ψ, hΨ, ?_⟩
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.cast_sub hnm.le] at hcoh
  exact hcoh

end NaimarkDuality

/-! ### Optimal `(n + 2, n)` Coherence, Welch Gap, and Nonexistence of Real ETFs -/

section CodimTwoNonexistence

/-- For every `n ≥ 2`, the optimal real tight-frame coherence of `n + 2` vectors in `ℝ^n` is
`(2 : ℝ) / (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 2))`. -/
theorem oneGrassmannianCoherence_real_add_two {n : ℕ} (hn : 2 ≤ n) :
    oneGrassmannianCoherence ℝ (n + 2) n =
      (2 : ℝ) / (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  have hsub := oneGrassmannianCoherence_sub_eq ℝ (m := n + 2) (n := 2)
    (by norm_num) (by omega)
  rw [Nat.add_sub_cancel, oneGrassmannianCoherence_real_two (by omega)] at hsub
  push_cast at hsub
  simpa using hsub

/-- For every `n ≥ 2`, the `(n + 2, n)` real optimal tight-frame coherence strictly exceeds the
Welch bound `welchBound (n + 2) n`. -/
theorem welchBound_lt_oneGrassmannianCoherence_add_two {n : ℕ} (hn : 2 ≤ n) :
    welchBound (n + 2) n < oneGrassmannianCoherence ℝ (n + 2) n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hwb : welchBound (n + 2) n = Real.sqrt (2 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    rw [welchBound_eq_sqrt (by omega) (by omega)]
    congr 1
    push_cast
    ring
  rw [hwb, oneGrassmannianCoherence_real_add_two hn]
  set θ : ℝ := Real.pi / ((n : ℝ) + 2)
  have hθ_nn : 0 ≤ θ := div_nonneg Real.pi_pos.le hn2_pos.le
  have h2θ_le : 2 * θ ≤ Real.pi / 2 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    dsimp [θ]
    calc 2 * (Real.pi / ((n : ℝ) + 2))
        = 2 * Real.pi / ((n : ℝ) + 2) := by ring
      _ ≤ 2 * Real.pi / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn4
      _ = Real.pi / 2 := by ring
  have hθ_le : θ ≤ Real.pi / 2 := by linarith
  have hcos_θ_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
  have hcos_2θ_nn : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2θ_le⟩
  have hrhs_nn : 0 ≤ (2 : ℝ) / (n : ℝ) * Real.cos θ :=
    mul_nonneg (div_nonneg (by norm_num) hn_pos.le) hcos_θ_nn
  have hrad_nn : 0 ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
  have hsq_diff :
      ((2 : ℝ) / (n : ℝ) * Real.cos θ) ^ 2 - 2 / ((n : ℝ) * ((n : ℝ) + 1)) =
        2 * (1 + ((n : ℝ) + 1) * Real.cos (2 * θ)) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1)) := by
    have hcos_sq : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
      rw [Real.cos_sq]
      ring
    rw [mul_pow, hcos_sq]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  have hdiff_pos : 0 < ((2 : ℝ) / (n : ℝ) * Real.cos θ) ^ 2 - 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [hsq_diff]
    have hnum_pos : 0 < 2 * (1 + ((n : ℝ) + 1) * Real.cos (2 * θ)) := by
      have hmul : 0 ≤ ((n : ℝ) + 1) * Real.cos (2 * θ) := mul_nonneg hn1_pos.le hcos_2θ_nn
      linarith
    exact div_pos hnum_pos (mul_pos (sq_pos_of_pos hn_pos) hn1_pos)
  have hsq_lt : 2 / ((n : ℝ) * ((n : ℝ) + 1)) < ((2 : ℝ) / (n : ℝ) * Real.cos θ) ^ 2 :=
    sub_pos.mp hdiff_pos
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_lt_sqrt hrad_nn hsq_lt

/-- No real finite-dimensional inner product space `E` of dimension `finrank ℝ E ≥ 2` admits an
equiangular tight frame of `finrank ℝ E + 2` vectors. -/
theorem not_isETF_of_card_eq_finrank_add_two {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hn : 2 ≤ finrank ℝ E) (hcard : Fintype.card ι = finrank ℝ E + 2) (Φ : ι → E) :
    ¬ IsETF ℝ Φ := by
  intro hETF
  have hwb := (coherence_eq_welchBound_iff_isETF hETF.isUnitNormFrame).mpr hETF
  have hmu := oneGrassmannianCoherence_le_coherence hETF.isUnitNormTight
  rw [hcard] at hwb hmu
  have hlt := welchBound_lt_oneGrassmannianCoherence_add_two hn
  linarith

/-- For every `n ≥ 2`, there exists no real equiangular tight frame of `n + 2` vectors in
`EuclideanSpace ℝ (Fin n)`. -/
theorem not_exists_isETF_add_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ Φ : Fin (n + 2) → EuclideanSpace ℝ (Fin n), IsETF ℝ Φ := by
  rintro ⟨Φ, hΦ⟩
  exact not_isETF_of_card_eq_finrank_add_two (by simpa using hn) (by simp) Φ hΦ

end CodimTwoNonexistence

/-! ### Doubling Construction and Coherence Monotonicity -/

section DoublingConstruction

/-- Split-doubling of a family `Φ : Fin m → EuclideanSpace ℝ (Fin n)` into
`Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * n))`, sending `i < m` to `(1 / √2) • (Φ i, Φ i)` and
`m + i` to `(1 / √2) • (Φ i, -Φ i)`. -/
def doubleSplitFrame {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * n)) :=
  fun k ↦ WithLp.toLp 2 fun p : Fin (2 * n) ↦
    if hk : k.val < m then
      if hp : p.val < n then
        Φ ⟨k.val, hk⟩ ⟨p.val, hp⟩ / Real.sqrt 2
      else
        Φ ⟨k.val, hk⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2
    else
      if hp : p.val < n then
        Φ ⟨k.val - m, by omega⟩ ⟨p.val, hp⟩ / Real.sqrt 2
      else
        -(Φ ⟨k.val - m, by omega⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2)

/-- Definitional equation for `doubleSplitFrame`. -/
theorem doubleSplitFrame_def {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    doubleSplitFrame Φ = fun k : Fin (2 * m) ↦ WithLp.toLp 2 fun p : Fin (2 * n) ↦
      if hk : k.val < m then
        if hp : p.val < n then
          Φ ⟨k.val, hk⟩ ⟨p.val, hp⟩ / Real.sqrt 2
        else
          Φ ⟨k.val, hk⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2
      else
        if hp : p.val < n then
          Φ ⟨k.val - m, by omega⟩ ⟨p.val, hp⟩ / Real.sqrt 2
        else
          -(Φ ⟨k.val - m, by omega⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2) :=
  rfl

/-- Coordinate evaluation of `doubleSplitFrame`. -/
@[simp, grind =]
theorem doubleSplitFrame_apply {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (k : Fin (2 * m)) (p : Fin (2 * n)) :
    doubleSplitFrame Φ k p =
      if hk : k.val < m then
        if hp : p.val < n then
          Φ ⟨k.val, hk⟩ ⟨p.val, hp⟩ / Real.sqrt 2
        else
          Φ ⟨k.val, hk⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2
      else
        if hp : p.val < n then
          Φ ⟨k.val - m, by omega⟩ ⟨p.val, hp⟩ / Real.sqrt 2
        else
          -(Φ ⟨k.val - m, by omega⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2) :=
  rfl

/-- First-half index and first-half coordinate evaluation of `doubleSplitFrame`. -/
theorem doubleSplitFrame_apply_of_lt_of_lt {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) {k : Fin (2 * m)} {p : Fin (2 * n)}
    (hk : k.val < m) (hp : p.val < n) :
    doubleSplitFrame Φ k p = Φ ⟨k.val, hk⟩ ⟨p.val, hp⟩ / Real.sqrt 2 := by
  simp [hk, hp]

/-- First-half index and second-half coordinate evaluation of `doubleSplitFrame`. -/
theorem doubleSplitFrame_apply_of_lt_of_le {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) {k : Fin (2 * m)} {p : Fin (2 * n)}
    (hk : k.val < m) (hp : n ≤ p.val) :
    doubleSplitFrame Φ k p = Φ ⟨k.val, hk⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2 := by
  simp [hk, not_lt.mpr hp]

/-- Second-half index and first-half coordinate evaluation of `doubleSplitFrame`. -/
theorem doubleSplitFrame_apply_of_le_of_lt {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) {k : Fin (2 * m)} {p : Fin (2 * n)}
    (hk : m ≤ k.val) (hp : p.val < n) :
    doubleSplitFrame Φ k p = Φ ⟨k.val - m, by omega⟩ ⟨p.val, hp⟩ / Real.sqrt 2 := by
  simp [not_lt.mpr hk, hp]

/-- Second-half index and second-half coordinate evaluation of `doubleSplitFrame`. -/
theorem doubleSplitFrame_apply_of_le_of_le {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) {k : Fin (2 * m)} {p : Fin (2 * n)}
    (hk : m ≤ k.val) (hp : n ≤ p.val) :
    doubleSplitFrame Φ k p = -(Φ ⟨k.val - m, by omega⟩ ⟨p.val - n, by omega⟩ / Real.sqrt 2) := by
  simp [not_lt.mpr hk, not_lt.mpr hp]

private lemma sum_fin_two_mul_split {k : ℕ} (f : Fin (2 * k) → ℝ) :
    ∑ p : Fin (2 * k), f p =
      (∑ i : Fin k, f ⟨i.val, by omega⟩) + ∑ i : Fin k, f ⟨k + i.val, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (two_mul k).symm) f, Fin.sum_univ_add]
  rfl

private lemma inner_doubleSplitFrame_lt_apply {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (z : EuclideanSpace ℝ (Fin (2 * n))) :
    ⟪doubleSplitFrame Φ ⟨i.val, by omega⟩, z⟫_ℝ =
      (⟪Φ i, WithLp.toLp 2 (fun p : Fin n ↦ z ⟨p.val, by omega⟩)⟫_ℝ +
        ⟪Φ i, WithLp.toLp 2 (fun p : Fin n ↦ z ⟨n + p.val, by omega⟩)⟫_ℝ) / Real.sqrt 2 := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ z ⟨p.val, by omega⟩)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ z ⟨n + p.val, by omega⟩)
  rw [PiLp.inner_apply, sum_fin_two_mul_split]
  have h1 : ∑ p : Fin n,
      inner ℝ (doubleSplitFrame Φ ⟨i.val, by omega⟩ ⟨p.val, by omega⟩)
        (z ⟨p.val, by omega⟩) = ⟪Φ i, y⟫_ℝ / Real.sqrt 2 := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
      star_trivial, star_trivial, doubleSplitFrame_apply_of_lt_of_lt Φ i.isLt p.isLt]
    dsimp [y]
    ring
  have h2 : ∑ p : Fin n,
      inner ℝ (doubleSplitFrame Φ ⟨i.val, by omega⟩ ⟨n + p.val, by omega⟩)
        (z ⟨n + p.val, by omega⟩) = ⟪Φ i, w⟫_ℝ / Real.sqrt 2 := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : (⟨n + p.val - n, by omega⟩ : Fin n) = p := Fin.ext (by dsimp; omega)
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
      star_trivial, star_trivial,
      doubleSplitFrame_apply_of_lt_of_le Φ i.isLt (by simp : n ≤ n + p.val), hsub]
    dsimp [w]
    ring
  rw [h1, h2, add_div]

private lemma inner_doubleSplitFrame_ge_apply {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (z : EuclideanSpace ℝ (Fin (2 * n))) :
    ⟪doubleSplitFrame Φ ⟨m + i.val, by omega⟩, z⟫_ℝ =
      (⟪Φ i, WithLp.toLp 2 (fun p : Fin n ↦ z ⟨p.val, by omega⟩)⟫_ℝ -
        ⟪Φ i, WithLp.toLp 2 (fun p : Fin n ↦ z ⟨n + p.val, by omega⟩)⟫_ℝ) / Real.sqrt 2 := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ z ⟨p.val, by omega⟩)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ z ⟨n + p.val, by omega⟩)
  rw [PiLp.inner_apply, sum_fin_two_mul_split]
  have h1 : ∑ p : Fin n,
      inner ℝ (doubleSplitFrame Φ ⟨m + i.val, by omega⟩ ⟨p.val, by omega⟩)
        (z ⟨p.val, by omega⟩) = ⟪Φ i, y⟫_ℝ / Real.sqrt 2 := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
      star_trivial, star_trivial,
      doubleSplitFrame_apply_of_le_of_lt Φ (by simp : m ≤ m + i.val) p.isLt, hsub]
    dsimp [y]
    ring
  have h2 : ∑ p : Fin n,
      inner ℝ (doubleSplitFrame Φ ⟨m + i.val, by omega⟩ ⟨n + p.val, by omega⟩)
        (z ⟨n + p.val, by omega⟩) = -(⟪Φ i, w⟫_ℝ / Real.sqrt 2) := by
    rw [PiLp.inner_apply, ← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsubi : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    have hsubp : (⟨n + p.val - n, by omega⟩ : Fin n) = p := Fin.ext (by dsimp; omega)
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
      star_trivial, star_trivial,
      doubleSplitFrame_apply_of_le_of_le Φ (by simp : m ≤ m + i.val) (by simp : n ≤ n + p.val),
      hsubi, hsubp]
    dsimp [w]
    ring
  rw [h1, h2, ← sub_eq_add_neg, sub_div]

private lemma splitLeft_doubleSplitFrame_lt {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    WithLp.toLp 2 (fun p : Fin n ↦ doubleSplitFrame Φ ⟨j.val, by omega⟩ ⟨p.val, by omega⟩) =
      (1 / Real.sqrt 2) • Φ j := by
  ext p
  change doubleSplitFrame Φ ⟨j.val, by omega⟩ ⟨p.val, by omega⟩ = (1 / Real.sqrt 2) * Φ j p
  rw [doubleSplitFrame_apply_of_lt_of_lt Φ j.isLt p.isLt]
  ring

private lemma splitRight_doubleSplitFrame_lt {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    WithLp.toLp 2 (fun p : Fin n ↦ doubleSplitFrame Φ ⟨j.val, by omega⟩ ⟨n + p.val, by omega⟩) =
      (1 / Real.sqrt 2) • Φ j := by
  ext p
  change doubleSplitFrame Φ ⟨j.val, by omega⟩ ⟨n + p.val, by omega⟩ = (1 / Real.sqrt 2) * Φ j p
  have hsub : (⟨n + p.val - n, by omega⟩ : Fin n) = p := Fin.ext (by dsimp; omega)
  rw [doubleSplitFrame_apply_of_lt_of_le Φ j.isLt (by simp : n ≤ n + p.val), hsub]
  ring

private lemma splitLeft_doubleSplitFrame_ge {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    WithLp.toLp 2 (fun p : Fin n ↦ doubleSplitFrame Φ ⟨m + j.val, by omega⟩ ⟨p.val, by omega⟩) =
      (1 / Real.sqrt 2) • Φ j := by
  ext p
  change doubleSplitFrame Φ ⟨m + j.val, by omega⟩ ⟨p.val, by omega⟩ = (1 / Real.sqrt 2) * Φ j p
  have hsub : (⟨m + j.val - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  rw [doubleSplitFrame_apply_of_le_of_lt Φ (by simp : m ≤ m + j.val) p.isLt, hsub]
  ring

private lemma splitRight_doubleSplitFrame_ge {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    WithLp.toLp 2
      (fun p : Fin n ↦ doubleSplitFrame Φ ⟨m + j.val, by omega⟩ ⟨n + p.val, by omega⟩) =
      -((1 / Real.sqrt 2) • Φ j) := by
  ext p
  change doubleSplitFrame Φ ⟨m + j.val, by omega⟩ ⟨n + p.val, by omega⟩ =
    -((1 / Real.sqrt 2) * Φ j p)
  have hsubj : (⟨m + j.val - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  have hsubp : (⟨n + p.val - n, by omega⟩ : Fin n) = p := Fin.ext (by dsimp; omega)
  rw [doubleSplitFrame_apply_of_le_of_le Φ (by simp : m ≤ m + j.val) (by simp : n ≤ n + p.val),
    hsubj, hsubp]
  ring

/-- Inner product between two first-half vectors of `doubleSplitFrame Φ`. -/
theorem inner_doubleSplitFrame_lt_lt {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    ⟪doubleSplitFrame Φ ⟨i.val, by omega⟩, doubleSplitFrame Φ ⟨j.val, by omega⟩⟫_ℝ =
      ⟪Φ i, Φ j⟫_ℝ := by
  rw [inner_doubleSplitFrame_lt_apply, splitLeft_doubleSplitFrame_lt,
    splitRight_doubleSplitFrame_lt, inner_smul_right]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2_ne]
  rw [hs2]
  ring

/-- Inner product between two second-half vectors of `doubleSplitFrame Φ`. -/
theorem inner_doubleSplitFrame_ge_ge {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    ⟪doubleSplitFrame Φ ⟨m + i.val, by omega⟩, doubleSplitFrame Φ ⟨m + j.val, by omega⟩⟫_ℝ =
      ⟪Φ i, Φ j⟫_ℝ := by
  rw [inner_doubleSplitFrame_ge_apply, splitLeft_doubleSplitFrame_ge,
    splitRight_doubleSplitFrame_ge, inner_neg_right, inner_smul_right]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2_ne]
  rw [hs2]
  ring

/-- Orthogonality between first-half and second-half vectors of `doubleSplitFrame Φ`. -/
theorem inner_doubleSplitFrame_lt_ge {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    ⟪doubleSplitFrame Φ ⟨i.val, by omega⟩, doubleSplitFrame Φ ⟨m + j.val, by omega⟩⟫_ℝ = 0 := by
  rw [inner_doubleSplitFrame_lt_apply, splitLeft_doubleSplitFrame_ge,
    splitRight_doubleSplitFrame_ge, inner_neg_right, add_neg_cancel, zero_div]

/-- Orthogonality between second-half and first-half vectors of `doubleSplitFrame Φ`. -/
theorem inner_doubleSplitFrame_ge_lt {m n : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    ⟪doubleSplitFrame Φ ⟨m + i.val, by omega⟩, doubleSplitFrame Φ ⟨j.val, by omega⟩⟫_ℝ = 0 := by
  rw [inner_doubleSplitFrame_ge_apply, splitLeft_doubleSplitFrame_lt,
    splitRight_doubleSplitFrame_lt, sub_self, zero_div]

/-- `doubleSplitFrame Φ` is unit-norm whenever `Φ` is unit-norm. -/
theorem isUnitNorm_doubleSplitFrame {m n : ℕ} {Φ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsUnitNorm Φ) : IsUnitNorm (doubleSplitFrame Φ) := by
  refine isUnitNorm_iff.mpr fun k ↦ ?_
  have hsq : ‖doubleSplitFrame Φ k‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ)]
    by_cases hk : k.val < m
    · have hk_eq : k = ⟨k.val, by omega⟩ := Fin.ext rfl
      conv_lhs => rw [hk_eq, inner_doubleSplitFrame_lt_lt Φ ⟨k.val, hk⟩ ⟨k.val, hk⟩]
      rw [inner_self_eq_norm_sq (𝕜 := ℝ), hΦ.norm_sq_eq_one]
    · let i : Fin m := ⟨k.val - m, by omega⟩
      have hk_eq : k = ⟨m + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
      conv_lhs => rw [hk_eq, inner_doubleSplitFrame_ge_ge Φ i i]
      rw [inner_self_eq_norm_sq (𝕜 := ℝ), hΦ.norm_sq_eq_one]
  nlinarith [norm_nonneg (doubleSplitFrame Φ k)]

/-- `doubleSplitFrame Φ` is an `A`-tight frame whenever `Φ` is an `A`-tight frame. -/
theorem isTight_doubleSplitFrame {m n : ℕ} {A : ℝ} {Φ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsTight ℝ A Φ) : IsTight ℝ A (doubleSplitFrame Φ) := by
  refine isTight_iff.mpr ⟨hΦ.pos, fun z ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ z ⟨p.val, by omega⟩)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ z ⟨n + p.val, by omega⟩)
  have hnorm : ‖z‖ ^ 2 = ‖y‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin_two_mul_split, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
  rw [sum_fin_two_mul_split]
  have hsum : ∑ i : Fin m,
        (‖⟪doubleSplitFrame Φ ⟨i.val, by omega⟩, z⟫_ℝ‖ ^ 2 +
          ‖⟪doubleSplitFrame Φ ⟨m + i.val, by omega⟩, z⟫_ℝ‖ ^ 2) =
      ∑ i : Fin m, (‖⟪Φ i, y⟫_ℝ‖ ^ 2 + ‖⟪Φ i, w⟫_ℝ‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_doubleSplitFrame_lt_apply, inner_doubleSplitFrame_ge_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2_ne]
    dsimp [y, w]
    rw [hs2]
    ring
  calc (∑ i : Fin m, ‖⟪doubleSplitFrame Φ ⟨i.val, by omega⟩, z⟫_ℝ‖ ^ 2) +
        ∑ i : Fin m, ‖⟪doubleSplitFrame Φ ⟨m + i.val, by omega⟩, z⟫_ℝ‖ ^ 2
      = ∑ i : Fin m, (‖⟪doubleSplitFrame Φ ⟨i.val, by omega⟩, z⟫_ℝ‖ ^ 2 +
          ‖⟪doubleSplitFrame Φ ⟨m + i.val, by omega⟩, z⟫_ℝ‖ ^ 2) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ i : Fin m, (‖⟪Φ i, y⟫_ℝ‖ ^ 2 + ‖⟪Φ i, w⟫_ℝ‖ ^ 2) := hsum
    _ = (∑ i : Fin m, ‖⟪Φ i, y⟫_ℝ‖ ^ 2) + ∑ i : Fin m, ‖⟪Φ i, w⟫_ℝ‖ ^ 2 :=
          Finset.sum_add_distrib
    _ = A * ‖y‖ ^ 2 + A * ‖w‖ ^ 2 := by rw [hΦ.sum_norm_inner_sq y, hΦ.sum_norm_inner_sq w]
    _ = A * ‖z‖ ^ 2 := by rw [hnorm]; ring

/-- `doubleSplitFrame Φ` is a finite unit-norm tight frame (FUNTF) whenever `Φ` is a FUNTF. -/
theorem isUnitNormTight_doubleSplitFrame {m n : ℕ} {Φ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsUnitNormTight ℝ Φ) : IsUnitNormTight ℝ (doubleSplitFrame Φ) := by
  obtain ⟨A, hA⟩ := hΦ.exists_isTight
  exact isUnitNormTight_iff.mpr
    ⟨⟨A, isTight_doubleSplitFrame hA⟩, isUnitNorm_doubleSplitFrame hΦ.isUnitNorm⟩

/-- When `1 ≤ n` and `Φ` is a FUNTF, `doubleSplitFrame Φ` is tight with frame bound
`(2 * m : ℝ) / (2 * n) = (m : ℝ) / n`. -/
theorem isTight_two_mul_div_doubleSplitFrame {m n : ℕ} (hn : 1 ≤ n)
    {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hΦ : IsUnitNormTight ℝ Φ) :
    IsTight ℝ ((2 * m : ℝ) / (2 * n)) (doubleSplitFrame Φ) ∧
      ((2 * m : ℝ) / (2 * n) = (m : ℝ) / n) := by
  have hd : 0 < finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have htight := (isUnitNormTight_doubleSplitFrame hΦ).isTight_card_div_finrank hd
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at htight
  push_cast at htight
  refine ⟨htight, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp [hn_pos.ne']

/-- Pairwise coherence does not increase under `doubleSplitFrame`:
`coherence ℝ (doubleSplitFrame Φ) ≤ coherence ℝ Φ`. -/
theorem coherence_doubleSplitFrame_le {m n : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    coherence ℝ (doubleSplitFrame Φ) ≤ coherence ℝ Φ := by
  refine (coherence_le_iff (coherence_nonneg Φ)).mpr fun k ℓ hkℓ ↦ ?_
  by_cases hk : k.val < m <;> by_cases hℓ : ℓ.val < m
  · have hik_eq : k = ⟨(⟨k.val, hk⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
    have hiℓ_eq : ℓ = ⟨(⟨ℓ.val, hℓ⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
    have hij_ne : (⟨k.val, hk⟩ : Fin m) ≠ ⟨ℓ.val, hℓ⟩ := fun h ↦
      hkℓ (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    rw [hik_eq, hiℓ_eq, inner_doubleSplitFrame_lt_lt]
    exact norm_inner_le_coherence Φ hij_ne
  · let i : Fin m := ⟨k.val, hk⟩
    let j : Fin m := ⟨ℓ.val - m, by omega⟩
    have hik_eq : k = ⟨i.val, by omega⟩ := Fin.ext rfl
    have hjℓ_eq : ℓ = ⟨m + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
    rw [hik_eq, hjℓ_eq, inner_doubleSplitFrame_lt_ge, norm_zero]
    exact coherence_nonneg Φ
  · let i : Fin m := ⟨k.val - m, by omega⟩
    let j : Fin m := ⟨ℓ.val, hℓ⟩
    have hik_eq : k = ⟨m + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
    have hjℓ_eq : ℓ = ⟨j.val, by omega⟩ := Fin.ext rfl
    rw [hik_eq, hjℓ_eq, inner_doubleSplitFrame_ge_lt, norm_zero]
    exact coherence_nonneg Φ
  · let i : Fin m := ⟨k.val - m, by omega⟩
    let j : Fin m := ⟨ℓ.val - m, by omega⟩
    have hik_eq : k = ⟨m + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
    have hjℓ_eq : ℓ = ⟨m + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
    have hij_ne : i ≠ j := fun h ↦ hkℓ (Fin.ext (by
      have hval := congrArg Fin.val h
      simp [i, j] at hval
      omega))
    rw [hik_eq, hjℓ_eq, inner_doubleSplitFrame_ge_ge]
    exact norm_inner_le_coherence Φ hij_ne

/-- **Doubling theorem for optimal tight-frame coherence.** For any `2 ≤ n ≤ m`,
`oneGrassmannianCoherence ℝ (2 * m) (2 * n) ≤ oneGrassmannianCoherence ℝ m n`. -/
theorem oneGrassmannianCoherence_two_mul_le {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    oneGrassmannianCoherence ℝ (2 * m) (2 * n) ≤ oneGrassmannianCoherence ℝ m n := by
  obtain ⟨Φ, hΦ⟩ := exists_isOneGrassmannian_euclideanSpace ℝ (by omega : 1 ≤ n) hnm
  have hcoh := ((isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin m)
    (by simpa using (by omega : 1 ≤ n)) (by simpa using hnm) Φ).mp hΦ).2
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcoh
  have hle : oneGrassmannianCoherence ℝ (2 * m) (2 * n) ≤ coherence ℝ (doubleSplitFrame Φ) := by
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using
      oneGrassmannianCoherence_le_coherence (isUnitNormTight_doubleSplitFrame hΦ.isUnitNormTight)
  exact hle.trans ((coherence_doubleSplitFrame_le Φ).trans_eq hcoh)

end DoublingConstruction

end Papers.arxiv_2202_07062
