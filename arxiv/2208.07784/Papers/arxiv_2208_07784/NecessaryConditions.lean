module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Restriction estimates for the
   flat disks over finite fields", arXiv:2208.07784, https://arxiv.org/abs/2208.07784, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126714. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07784.Defs
public import PaperLib.Analysis.FiniteFieldRestriction.HighDimExtension

import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.Positivity

/-!
# Necessary Conditions, Stein--Tomas Argument, and Flat-Disk Conjecture (`arXiv:2208.07784`)

Exponent monotonicity, Stein--Tomas $L^2 \to L^r$ extension bounds, Mockenhaupt--Tao necessary
conditions, and the flat-disk restriction conjecture for $\mathcal{F} \subseteq F^{2d}$.

## Main declarations

- Exponent monotonicity: `extensionBestConst_mono_left_var`, `extensionBestConst_mono_right_var`,
  `flatDiskRStar_anti_left`, and `flatDiskRStar_anti_right`.
- Stein--Tomas bounds: `stein_tomas_variety_bound`, `stein_tomas_variety_uniform`,
  `paraboloid_stein_tomas_ext`, and `paraboloid_stein_tomas_rStar`.
- Mockenhaupt--Tao necessary conditions: `mockenhaupt_tao_necessary_conditions` and
  `mockenhaupt_tao_necessary_r_ge`.
- Flat-disk necessary conditions & conjecture: `flatDiskSubspace`, `flatDisk_subspace_witness`,
  `flatDisk_necessary_exponents_of_subspace`, `flatDisk_necessary_conditions`,
  `FlatDiskConjecture`, `FlatDiskConjecture_iff`, and `flatDiskConjecture_of_critical_endpoint`.
- Concrete non-vacuity checks over `ZMod 3`.

## Source correspondence

From Doowon Koh, *Restriction estimates for the flat disks over finite fields*
(`arXiv:2208.07784v2`, `main.tex`):

- Sec. 1 (`\eqref{DefP}`, `\eqref{STT}`, diagonal endpoint reduction `main.tex:214-216`):
  `paraboloid_stein_tomas_ext`, `paraboloid_stein_tomas_rStar`,
  `flatDiskConjecture_of_critical_endpoint`.
- Sec. 2.1 (`Remark \ref{rem1}`, `Lemma \ref{STA}`, `Lemma \ref{MTNe}`, `Lemma \ref{NecC}`,
  `Conjecture \ref{Conj}`, `main.tex:118-130, 253-277`): `extensionBestConst_mono_left_var`,
  `extensionBestConst_mono_right_var`, `flatDiskRStar_anti_left`, `flatDiskRStar_anti_right`,
  `stein_tomas_variety_bound`, `stein_tomas_variety_uniform`,
  `mockenhaupt_tao_necessary_conditions`, `mockenhaupt_tao_necessary_r_ge`,
  `flatDisk_subspace_witness`, `flatDisk_necessary_exponents_of_subspace`,
  `flatDisk_necessary_conditions`, `FlatDiskConjecture`, `FlatDiskConjecture_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07784

open FiniteFieldRestriction
open scoped BigOperators ENNReal NNReal

/-! ### 1. Exponent Monotonicity -/

section Monotonicity

/-- Left exponent monotonicity for general varieties:
$R^*_V(p_1 \to r) \le R^*_V(p_2 \to r)$ for $1 \le p_2 \le p_1 \le \infty$ and $1 \le r$. -/
theorem extensionBestConst_mono_left_var {F : Type*} [CommRing F] [Fintype F] {α : ℕ}
    (e : AddChar F ℂ) {V : Finset (Fin α → F)} (hV : V.Nonempty)
    {p₁ p₂ r : ℝ≥0∞} (hp₂ : 1 ≤ p₂) (hp : p₂ ≤ p₁) (hr : 1 ≤ r) :
    extensionBestConst e V p₁ r ≤ extensionBestConst e V p₂ r :=
  extensionBestConst_anti_left e hV hp₂ hp hr

/-- Right exponent monotonicity for general varieties:
$R^*_V(p \to r_1) \le R^*_V(p \to r_2)$ for $1 \le p$ and $1 \le r_2 \le r_1 \le \infty$. -/
theorem extensionBestConst_mono_right_var {F : Type*} [CommRing F] [Fintype F] {α : ℕ}
    (e : AddChar F ℂ) {V : Finset (Fin α → F)} (hV : V.Nonempty)
    {p r₁ r₂ : ℝ≥0∞} (hp : 1 ≤ p) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) :
    extensionBestConst e V p r₁ ≤ extensionBestConst e V p r₂ :=
  extensionBestConst_anti_right e hV hp hr₂ hr

/-- Left exponent monotonicity for the flat disk:
$R^*_{\mathcal{F}}(p_1 \to r) \le R^*_{\mathcal{F}}(p_2 \to r)$ for $1 \le p_2 \le p_1 \le \infty$
and $1 \le r \le \infty$. -/
theorem flatDiskRStar_anti_left {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) {p₁ p₂ r : ℝ≥0∞}
    (hp₂ : 1 ≤ p₂) (hp : p₂ ≤ p₁) (hr : 1 ≤ r) :
    flatDiskRStar e d p₁ r ≤ flatDiskRStar e d p₂ r := by
  rw [flatDiskRStar_def, flatDiskRStar_def]
  exact extensionBestConst_anti_left e (flatDisk_nonempty F d) hp₂ hp hr

/-- Right exponent monotonicity for the flat disk:
$R^*_{\mathcal{F}}(p \to r_1) \le R^*_{\mathcal{F}}(p \to r_2)$ for $1 \le p \le \infty$
and $1 \le r_2 \le r_1 \le \infty$. -/
theorem flatDiskRStar_anti_right {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) {p r₁ r₂ : ℝ≥0∞}
    (hp : 1 ≤ p) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) :
    flatDiskRStar e d p r₁ ≤ flatDiskRStar e d p r₂ := by
  rw [flatDiskRStar_def, flatDiskRStar_def]
  exact extensionBestConst_anti_right e (flatDisk_nonempty F d) hp hr₂ hr

end Monotonicity

/-! ### 2. Stein--Tomas Argument for Varieties and Paraboloids -/

section SteinTomas

/-- General Stein--Tomas $L^2 \to L^r$ extension estimate for a nonempty algebraic variety
$V \subseteq F^\alpha$ satisfying $|V| \ge c_V q^s$ ($s < \alpha$) and off-origin decay
$|(d\sigma_V)^\vee(m)| \le C_K q^{-k/2}$ ($0 < k$). -/
theorem stein_tomas_variety_bound {F : Type*} [CommRing F] [Fintype F] {α : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) {V : Finset (Fin α → F)} (hV : V.Nonempty)
    {s k cV CK : ℝ} (hsα : s < α) (hk0 : 0 < k) (hcV : 0 < cV) (hCK : 0 < CK)
    (hV_card : cV * (Fintype.card F : ℝ) ^ s ≤ V.card)
    (hK_bound : ∀ m : Fin α → F, m ≠ 0 →
      ‖varietyExt e V 1 m‖ ≤ CK * (Fintype.card F : ℝ) ^ (-k / 2))
    {r : ℝ≥0∞} (hr : ENNReal.ofReal (2 + 4 * ((α : ℝ) - s) / k) ≤ r) :
    extensionBestConst e V 2 r ≤ Real.sqrt (1 + max cV⁻¹ CK) :=
  extensionBestConst_two_le_stein_tomas he hV hsα.le hk0 hcV hCK hV_card hK_bound hr

universe u in
/-- Uniform-in-$q$ Stein--Tomas extension bound: if $|V| \sim q^s$ ($s < \alpha$) and
$\max_{m \ne 0} |(d\sigma_V)^\vee(m)| \lesssim q^{-k/2}$ ($0 < k$) hold uniformly across a
family of finite-field varieties $V \subseteq F^\alpha$, then $R^*_V(2 \to r) \lesssim 1$
uniformly for all $r \ge 2 + 4(\alpha - s)/k$. -/
theorem stein_tomas_variety_uniform {ι : Type*} {α : ℕ}
    (F : ι → Type u) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (e : ∀ i, AddChar (F i) ℂ) (he : ∀ i, (e i).IsPrimitive)
    (V : ∀ i, Finset (Fin α → F i)) {s k : ℝ}
    (hsα : s < α) (hk0 : 0 < k)
    (hV_sim : ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ i : ι,
      c₁ * (Fintype.card (F i) : ℝ) ^ s ≤ (V i).card ∧
        ((V i).card : ℝ) ≤ c₂ * (Fintype.card (F i) : ℝ) ^ s)
    (hK_decay : ∃ CK > (0 : ℝ), ∀ i : ι, ∀ m : Fin α → F i, m ≠ 0 →
      ‖varietyExt (e i) (V i) 1 m‖ ≤ CK * (Fintype.card (F i) : ℝ) ^ (-k / 2)) :
    ∃ C > (0 : ℝ), ∀ i : ι, ∀ {r : ℝ≥0∞},
      ENNReal.ofReal (2 + 4 * ((α : ℝ) - s) / k) ≤ r →
      extensionBestConst (e i) (V i) 2 r ≤ C := by
  rcases hV_sim with ⟨c₁, hc₁, _, _, hV_bounds⟩
  rcases hK_decay with ⟨CK, hCK, hK⟩
  refine ⟨Real.sqrt (1 + max c₁⁻¹ CK), Real.sqrt_pos.mpr (by positivity), fun i {r} hr ↦ ?_⟩
  have hq_pos : (0 : ℝ) < Fintype.card (F i) := Nat.cast_pos.mpr Fintype.card_pos
  have hV_ne : (V i).Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos hq_pos s)) (hV_bounds i).1
  exact stein_tomas_variety_bound (he i) hV_ne hsα hk0 hc₁ hCK (hV_bounds i).1 (hK i) hr

/-- Stein--Tomas $L^2 \to L^r$ Fourier extension estimate on the paraboloid $P_d \subset F^d$
($d \ge 2$, $\mathrm{char}\,F \ne 2$) for $r \ge (2d + 2)/(d - 1)$. -/
theorem paraboloid_stein_tomas_ext {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 2 ≤ d) (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {r : ℝ} (hr : (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) ≤ r)
    (f : (Fin (d - 1) → F) × F → ℂ) :
    ffLpNorm r (paraboloidExt e f) ≤ Real.sqrt 2 * paraboloidLpNorm 2 f := by
  have hr' : ((2 * (d - 1 + 1) + 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ r := by
    refine le_trans (le_of_eq ?_) hr
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; rfl
  exact paraboloidExt_odd_dim_stein_tomas_le (by omega) hF he hr' f

/-- Stein--Tomas bound on the optimal paraboloid extension constant:
$R^*_{P_d}\bigl(2 \to \frac{2d + 2}{d - 1}\bigr) \le \sqrt{2}$ for $d \ge 2$ over any finite field
of odd characteristic. -/
theorem paraboloid_stein_tomas_rStar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 2 ≤ d) (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    extensionBestConst e (paraboloidFinset F (d - 1)) 2
        (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ Real.sqrt 2 := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hr1 : 1 ≤ (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) := by
    rw [one_le_div (sub_pos.mpr hd1)]; linarith
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    extensionBestConst_paraboloidFinset_le_iff e (by norm_num) hr1 (Real.sqrt_nonneg 2)]
  exact paraboloid_stein_tomas_ext hd hF he le_rfl

end SteinTomas

/-! ### 3. Mockenhaupt--Tao Necessary Conditions -/

section MockenhauptTaoNecessary

universe u in
/-- **Mockenhaupt--Tao necessary conditions** for a general algebraic variety
$V \subseteq F^\alpha$ of size $|V| = q^s$ ($0 < s < \alpha$) containing an
affine subspace $H \subseteq V$ of size $|H| = q^k$ ($0 < k \le s$). If
$R^*_V(p \to r) \lesssim 1$ uniformly over arbitrarily large finite fields, then
$r \ge \frac{2\alpha}{s}$, $r \ge \frac{p(\alpha - k)}{(p - 1)(s - k)}$ (when $1 < p < \infty$ and
$k < s$), and $r = \infty$ if $p = 1$ or $s = k$. -/
theorem mockenhaupt_tao_necessary_conditions {α : ℕ} {s k C : ℝ}
    (hs0 : 0 < s) (hsα : s < α) (hk0 : 0 < k) (hks : k ≤ s) (hC : 0 < C)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (h : ∀ N : ℕ, ∃ (F : Type u) (_ : Field F) (_ : Fintype F)
      (e : AddChar F ℂ) (V : Finset (Fin α → F)) (W : Submodule F (Fin α → F))
      (v₀ : Fin α → F) (H : Finset (Fin α → F)),
      e.IsPrimitive ∧ N ≤ Fintype.card F ∧
      (V.card : ℝ) = (Fintype.card F : ℝ) ^ s ∧
      (∀ x, x ∈ H ↔ x - v₀ ∈ W) ∧ H ⊆ V ∧ (H.card : ℝ) = (Fintype.card F : ℝ) ^ k ∧
      extensionBestConst e V p r ≤ C) :
    ((r⁻¹).toReal ≤ s / (2 * (α : ℝ)) ∧
      (r⁻¹).toReal ≤ (1 - (p⁻¹).toReal) * (s - k) / ((α : ℝ) - k)) ∧
      (r ≠ ⊤ → 2 * (α : ℝ) / s ≤ r.toReal) ∧
      (1 < p → p ≠ ⊤ → k < s → r ≠ ⊤ →
        p.toReal * ((α : ℝ) - k) / ((p.toReal - 1) * (s - k)) ≤ r.toReal) ∧
      ((p = 1 ∨ s = k) → r = ⊤) := by
  obtain ⟨h1, h2⟩ := necessary_exponents_of_uniform_extensionBestConst hk0 hks hC hp hr h
  have hα_pos : (0 : ℝ) < (α : ℝ) := by linarith
  have hαk_pos : (0 : ℝ) < (α : ℝ) - k := by linarith
  refine ⟨⟨(le_div_iff₀ (by positivity)).mpr (by linarith), (le_div_iff₀ hαk_pos).mpr h2⟩,
    fun hrtop ↦ ?_, fun hp_gt1 hptop hks_lt hrtop ↦ ?_, fun hdeg ↦
      necessary_r_eq_top_of_uniform_extensionBestConst hsα hk0 hks hC hp hr hdeg h⟩
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrtop
    rw [ENNReal.toReal_inv, inv_mul_eq_div, div_le_iff₀ hr_pos] at h1
    exact (div_le_iff₀ hs0).mpr (by linarith)
  · have hge := (necessary_r_ge_of_uniform_extensionBestConst hk0 hks_lt hC hp_gt1 hr hrtop h).2
    have hp_gt1R : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp_gt1
    have hp_pos : 0 < p.toReal := by linarith
    have hp1_ne : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1R.ne'
    have hsk_ne : s - k ≠ 0 := (sub_pos.mpr hks_lt).ne'
    rw [ENNReal.toReal_inv] at hge
    calc
      p.toReal * ((α : ℝ) - k) / ((p.toReal - 1) * (s - k))
        = (1 - p.toReal⁻¹)⁻¹ * (((α : ℝ) - k) / (s - k)) := by
          field_simp [hp_pos.ne', hp1_ne, hsk_ne]
      _ ≤ r.toReal := hge

universe u in
/-- Necessary lower bound on $r$ in the Mockenhaupt--Tao setting covering all $1 < p \le \infty$
(including $p = \infty$, where $(1 - 1/p)^{-1} = 1$). -/
theorem mockenhaupt_tao_necessary_r_ge {α : ℕ} {s k C : ℝ}
    (hk0 : 0 < k) (hks : k < s) (hC : 0 < C) {p r : ℝ≥0∞}
    (hp : 1 < p) (hr : 1 ≤ r) (hrtop : r ≠ ⊤)
    (h : ∀ N : ℕ, ∃ (F : Type u) (_ : Field F) (_ : Fintype F)
      (e : AddChar F ℂ) (V : Finset (Fin α → F)) (W : Submodule F (Fin α → F))
      (v₀ : Fin α → F) (H : Finset (Fin α → F)),
      e.IsPrimitive ∧ N ≤ Fintype.card F ∧
      (V.card : ℝ) = (Fintype.card F : ℝ) ^ s ∧
      (∀ x, x ∈ H ↔ x - v₀ ∈ W) ∧ H ⊆ V ∧ (H.card : ℝ) = (Fintype.card F : ℝ) ^ k ∧
      extensionBestConst e V p r ≤ C) :
    2 * (α : ℝ) / s ≤ r.toReal ∧
      (1 - (p⁻¹).toReal)⁻¹ * (((α : ℝ) - k) / (s - k)) ≤ r.toReal :=
  necessary_r_ge_of_uniform_extensionBestConst hk0 hks hC hp hr hrtop h

end MockenhauptTaoNecessary

/-! ### 4. Flat-Disk Subspace Witness and Necessary Conditions -/

section FlatDiskNecessary

/-- The $(d - 1)$-dimensional linear subspace $H = \{\mathbf{0}\} \times F^{d - 1} \times \{0\}
\subset \mathcal{F} \subset F^{2d}$ (`{0}` for $d = 0$). -/
def flatDiskSubspace (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] :
    (d : ℕ) → Finset (Fin (2 * d) → F)
  | 0 => {0}
  | m + 1 => Finset.univ.image fun v : Fin m → F ↦ flatDiskLift 0 v

/-- Definition of `flatDiskSubspace` for `d = 0`. -/
theorem flatDiskSubspace_zero (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] :
    flatDiskSubspace F 0 = {0} := by rfl

/-- Definition of `flatDiskSubspace` for `d = m + 1`. -/
theorem flatDiskSubspace_succ (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (m : ℕ) :
    flatDiskSubspace F (m + 1) =
      Finset.univ.image (fun v : Fin m → F ↦ flatDiskLift 0 v) := by rfl

/-- Membership criterion for `flatDiskSubspace F 0`. -/
@[simp] theorem mem_flatDiskSubspace_zero_iff {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] (x : Fin (2 * 0) → F) : x ∈ flatDiskSubspace F 0 ↔ x = 0 := by
  rw [flatDiskSubspace_zero, Finset.mem_singleton]

/-- Coordinate characterization of `flatDiskSubspace F (m + 1)`:
$H = \{\mathbf{0}\} \times F^m \times \{0\}$. -/
@[simp] theorem mem_flatDiskSubspace_succ_iff {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] {m : ℕ} (x : Fin (2 * (m + 1)) → F) :
    x ∈ flatDiskSubspace F (m + 1) ↔
      (∀ i : Fin (m + 1), x ⟨i.1, by omega⟩ = 0) ∧ x ⟨2 * m + 1, by omega⟩ = 0 := by
  have hd : 1 ≤ m + 1 := Nat.succ_pos m
  rw [flatDiskSubspace_succ, Finset.mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i.1 < m
      · have h := flatDiskCoordEquiv_apply_fst_fst hd (flatDiskLift (0 : Fin m → F) v) ⟨i.1, hi⟩
        rw [flatDiskCoordEquiv_flatDiskLift] at h; simpa using h.symm
      · rw [show (⟨i.1, by omega⟩ : Fin (2 * (m + 1))) = ⟨(m + 1) - 1, by omega⟩ from
            Fin.ext (by simp; omega),
          ← flatDiskCoordEquiv_apply_fst_snd hd (flatDiskLift (0 : Fin m → F) v),
          flatDiskCoordEquiv_flatDiskLift]
        exact dotProd_zero_left _
    · rw [show (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (m + 1) - 1, by omega⟩ from
          Fin.ext (by dsimp; omega),
        ← flatDiskCoordEquiv_apply_snd_snd hd (flatDiskLift (0 : Fin m → F) v),
        flatDiskCoordEquiv_flatDiskLift]
      exact dotProd_zero_left _
  · rintro ⟨hfirst, hlast⟩
    let v : Fin m → F := (flatDiskCoordEquiv F hd x).2.1
    refine ⟨v, Finset.mem_univ v, ?_⟩
    rw [← flatDiskCoordEquiv_symm_lift hd 0 v]
    apply (flatDiskCoordEquiv F hd).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) (Prod.ext rfl ?_)
    · rw [flatDiskCoordEquiv_apply_fst_fst]; simpa using (hfirst ⟨i.1, by omega⟩).symm
    · rw [flatDiskCoordEquiv_apply_fst_snd, dotProd_zero_left]; exact (hfirst ⟨m, by omega⟩).symm
    · dsimp only; rw [flatDiskCoordEquiv_apply_snd_snd, dotProd_zero_left]
      rw [show (⟨2 * (m + 1) - 1, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * m + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact hlast.symm

/-- Coordinate characterization of `flatDiskSubspace F d` for $d \ge 1$. -/
theorem mem_flatDiskSubspace_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    x ∈ flatDiskSubspace F d ↔
      (∀ i : Fin d, x ⟨i.1, by omega⟩ = 0) ∧ x ⟨2 * d - 1, by omega⟩ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [mem_flatDiskSubspace_succ_iff,
    show (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (m + 1) - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)]

/-- The subspace $H = \{\mathbf{0}\} \times F^{d - 1} \times \{0\}$ lies in `flatDisk F d`. -/
theorem flatDiskSubspace_subset_flatDisk (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d : ℕ) : flatDiskSubspace F d ⊆ flatDisk F d := by
  cases d with
  | zero =>
    intro x hx; exact (mem_flatDisk_zero_iff x).mpr ((mem_flatDiskSubspace_zero_iff x).mp hx)
  | succ m =>
    intro x hx; rw [mem_flatDiskSubspace_succ_iff] at hx; rw [mem_flatDisk_succ_iff]
    exact ⟨(hx.1 ⟨m, by omega⟩).trans (Finset.sum_eq_zero fun i _ ↦ by
      simp [hx.1 ⟨i.1, by omega⟩]).symm,
      hx.2.trans (Finset.sum_eq_zero fun i _ ↦ by simp [hx.1 ⟨i.1, by omega⟩]).symm⟩

/-- Cardinality of `flatDiskSubspace F (m + 1)` is $|F|^m$. -/
theorem card_flatDiskSubspace_succ (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (m : ℕ) : (flatDiskSubspace F (m + 1)).card = Fintype.card F ^ m := by
  have hinj : Function.Injective (fun v : Fin m → F ↦ flatDiskLift 0 v) := fun v₁ v₂ h ↦ by
    have hc := congrArg (fun x ↦ (flatDiskCoordEquiv F (Nat.succ_pos m) x).2.1) h
    rwa [flatDiskCoordEquiv_flatDiskLift, flatDiskCoordEquiv_flatDiskLift] at hc
  rw [flatDiskSubspace_succ, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- Cardinality of `flatDiskSubspace F d` is $|F|^{d - 1}$ for $d \ge 1$. -/
@[simp] theorem card_flatDiskSubspace (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) : (flatDiskSubspace F d).card = Fintype.card F ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact card_flatDiskSubspace_succ F m

private def flatDiskSubspaceModule (F : Type*) [CommSemiring F] (d : ℕ) :
    Submodule F (Fin (2 * d) → F) where
  carrier := {x | (∀ i : Fin d, x ⟨i.1, by omega⟩ = 0) ∧
    (∀ hd : 1 ≤ d, x ⟨2 * d - 1, by omega⟩ = 0)}
  add_mem' ha hb := ⟨fun i ↦ by simp [ha.1 i, hb.1 i], fun hd ↦ by simp [ha.2 hd, hb.2 hd]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' c _ hx := ⟨fun i ↦ by simp [hx.1 i], fun hd ↦ by simp [hx.2 hd]⟩

/-- Explicit linear subspace witness inside the flat disk: for $d \ge 2$ ($n = 2d$),
$H = \{\mathbf{0}\} \times F^{d - 1} \times \{0\} \subseteq \mathcal{F}$ is a $(d - 1)$-dim
linear subspace with $|H| = q^{d - 1} = q^{(n - 2) / 2}$ and $|\mathcal{F}| = q^{n - 2}$. -/
theorem flatDisk_subspace_witness (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ W : Submodule F (Fin (2 * d) → F),
      (∀ x, x ∈ flatDiskSubspace F d ↔ x - 0 ∈ W) ∧
      flatDiskSubspace F d ⊆ flatDisk F d ∧
      (flatDiskSubspace F d).card = Fintype.card F ^ (d - 1) ∧
      ((flatDiskSubspace F d).card : ℝ) = (Fintype.card F : ℝ) ^ ((2 * (d : ℝ) - 2) / 2) ∧
      (flatDisk F d).card = Fintype.card F ^ (2 * d - 2) ∧
      ((flatDisk F d).card : ℝ) = (Fintype.card F : ℝ) ^ (2 * (d : ℝ) - 2) := by
  have hd1 : 1 ≤ d := by omega
  have hH := card_flatDiskSubspace F hd1; have hF := card_flatDisk F hd1
  refine ⟨flatDiskSubspaceModule F d, fun x ↦ ?_, flatDiskSubspace_subset_flatDisk F d, hH, ?_,
    hF, ?_⟩
  · rw [mem_flatDiskSubspace_iff hd1, sub_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hd1⟩⟩
  · rw [hH, Nat.cast_pow, ← Real.rpow_natCast]; congr 1; rw [Nat.cast_sub hd1]; push_cast; ring
  · rw [hF, Nat.cast_pow, ← Real.rpow_natCast]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ 2 * d)]; push_cast; ring

universe u in
/-- Necessary exponent conditions for $\mathcal{F} \subset F^{2d}$ ($n = 2d \ge 4$) derived
directly from `flatDisk_subspace_witness` and `mockenhaupt_tao_necessary_conditions` with
$\alpha = n$, $s = n - 2$, $k = (n - 2)/2$. -/
theorem flatDisk_necessary_exponents_of_subspace {d : ℕ} (hd : 2 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hunif : ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
        flatDiskRStar e d p r ≤ C) :
    (r⁻¹).toReal ≤ (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ))) ∧
      (2 * (d : ℝ) - 2) * (p⁻¹).toReal + (2 * (d : ℝ) + 2) * (r⁻¹).toReal ≤ 2 * (d : ℝ) - 2 := by
  obtain ⟨C, hC, hbound⟩ := hunif
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmt := (mockenhaupt_tao_necessary_conditions (α := 2 * d) (s := 2 * (d : ℝ) - 2)
    (k := (2 * (d : ℝ) - 2) / 2) (by linarith) (by push_cast; linarith) (by linarith)
    (by linarith) hC hp hr fun N ↦ ?_).1
  · refine ⟨by simpa [Nat.cast_mul, Nat.cast_ofNat] using hmt.1, ?_⟩
    have hm := (le_div_iff₀ (show (0 : ℝ) < ((2 * d : ℕ) : ℝ) - (2 * (d : ℝ) - 2) / 2 by
      push_cast; linarith)).mp hmt.2
    push_cast at hm; linarith
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max N 3)
    have hfact : Fact q.Prime := ⟨hq_prime⟩
    let F := ULift.{u} (ZMod q); let φ : F ≃+* ZMod q := ULift.ringEquiv
    have hchar : ringChar F ≠ 2 := by
      intro h2
      have hcast : ((2 : ℕ) : F) = 0 := @CharP.cast_eq_zero _ _ 2 (ringChar.eq_iff.mp h2)
      have hz : ((2 : ℕ) : ZMod q) = 0 := by
        simpa [one_add_one_eq_two] using
          congrArg ULift.down (by simpa [one_add_one_eq_two] using hcast : (1 + 1 : F) = 0)
      have hqle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp hz)
      omega
    let e : AddChar F ℂ := (ZMod.stdAddChar (N := q)).compAddMonoidHom φ.toAddMonoidHom
    have he : e.IsPrimitive := fun a ha h1 ↦
      ZMod.isPrimitive_stdAddChar q (fun h ↦ ha (φ.injective (h.trans (map_zero φ).symm)))
        (by ext x; simpa [e, AddChar.mulShift_apply, map_mul] using
          DFunLike.congr_fun h1 (φ.symm x))
    obtain ⟨W, hW_eq, hHF, _, hH_card, _, hF_card⟩ := flatDisk_subspace_witness F hd
    refine ⟨F, inferInstance, inferInstance, e, flatDisk F d, W, 0, flatDiskSubspace F d, he,
      by rw [Fintype.card_ulift, ZMod.card]; exact (le_max_left N 3).trans hq_ge,
      hF_card, hW_eq, hHF, hH_card, ?_⟩
    rw [← flatDiskRStar_def]; exact hbound F hchar e he

universe u in
/-- **Necessary conditions for the flat disk**: for $d \ge 2$ ($n = 2d$) and
$1 \le p, r \le \infty$, uniform-in-$q$ boundedness of $R^*_{\mathcal{F}}(p \to r)$ forces
$1/r \le \frac{n - 2}{2n}$ and $(n - 2)/p + (n + 2)/r \le n - 2$, equivalently
$r \ge \frac{2n}{n - 2}$, $r \ge \frac{p(n + 2)}{(p - 1)(n - 2)}$ ($1 < p < \infty$, $r < \infty$),
and $r = \infty$ when $p = 1$. -/
theorem flatDisk_necessary_conditions {d : ℕ} (hd : 2 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hunif : ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
        flatDiskRStar e d p r ≤ C) :
    ((r⁻¹).toReal ≤ (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ))) ∧
      (2 * (d : ℝ) - 2) * (p⁻¹).toReal + (2 * (d : ℝ) + 2) * (r⁻¹).toReal ≤ 2 * (d : ℝ) - 2) ∧
      (r ≠ ⊤ → 2 * (2 * (d : ℝ)) / (2 * (d : ℝ) - 2) ≤ r.toReal) ∧
      (1 < p → p ≠ ⊤ → r ≠ ⊤ →
        p.toReal * (2 * (d : ℝ) + 2) / ((p.toReal - 1) * (2 * (d : ℝ) - 2)) ≤ r.toReal) ∧
      (p = 1 → r = ⊤) := by
  obtain ⟨C, hC, h⟩ := hunif
  obtain ⟨hvol, hknapp⟩ := necessary_conds_of_uniform_flatDisk_extensionBestConst hd hp hr
    ⟨C, hC, fun F _ _ _ hchar e he ↦ by
      rw [← flatDisk_def, ← flatDiskRStar_def]; exact h F hchar e he⟩
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hvol_n : (r⁻¹).toReal ≤ (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ))) := by
    rwa [show ((d : ℝ) - 1) / (2 * (d : ℝ)) = (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ))) by
      field_simp] at hvol
  have hknapp_n : (2 * (d : ℝ) - 2) * (p⁻¹).toReal + (2 * (d : ℝ) + 2) * (r⁻¹).toReal ≤
      2 * (d : ℝ) - 2 := by linarith
  have hdm2_pos : 0 < 2 * (d : ℝ) - 2 := by linarith
  refine ⟨⟨hvol_n, hknapp_n⟩, fun hrtop ↦ ?_, fun hp_gt1 hptop hrtop ↦ ?_, fun hp1 ↦ ?_⟩
  · have hr_pos := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrtop
    rw [ENNReal.toReal_inv] at hvol_n
    have h1 := (le_div_iff₀ (by positivity)).mp hvol_n
    rw [inv_mul_eq_div, div_le_iff₀ hr_pos] at h1
    exact (div_le_iff₀ hdm2_pos).mpr (by linarith)
  · have hr_pos := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrtop
    have hp_gt1R : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp_gt1
    have hp_pos : 0 < p.toReal := by linarith
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at hknapp_n
    have h1 : (2 * (d : ℝ) + 2) / r.toReal ≤ (2 * (d : ℝ) - 2) * ((p.toReal - 1) / p.toReal) := by
      have hsub : 1 - p.toReal⁻¹ = (p.toReal - 1) / p.toReal := by field_simp [hp_pos.ne']
      rw [div_eq_mul_inv, ← hsub]; linarith
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr_pos).mp h1) hp_pos.le
    rw [div_le_iff₀ (mul_pos (sub_pos.mpr hp_gt1R) hdm2_pos)]
    have h3 : (2 * (d : ℝ) - 2) * ((p.toReal - 1) / p.toReal) * r.toReal * p.toReal =
        (p.toReal - 1) * (2 * (d : ℝ) - 2) * r.toReal := by field_simp [hp_pos.ne']
    linarith
  · by_contra hrtop; subst hp1
    simp only [inv_one, ENNReal.toReal_one, mul_one] at hknapp_n
    have hr_pos := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrtop
    have hpos : 0 < (2 * (d : ℝ) + 2) * (r⁻¹).toReal := by
      rw [ENNReal.toReal_inv]; exact mul_pos (by linarith) (inv_pos.mpr hr_pos)
    linarith

end FlatDiskNecessary

/-! ### 5. Flat-Disk Restriction Conjecture and Critical Endpoint Reduction -/

section FlatDiskConjectureSection

universe u in
/-- **Flat-disk restriction conjecture**: uniform-in-$q$ extension boundedness
for $\mathcal{F} \subset F^{2d}$ ($n = 2d \ge 4$) across the conjectured exponent region. -/
def FlatDiskConjecture (d : ℕ) : Prop :=
  FiniteFieldRestriction.FlatDiskRestrictionConjecture.{u} d

universe u in
/-- Definitional identity for `FlatDiskConjecture`. -/
theorem FlatDiskConjecture_def (d : ℕ) :
    FlatDiskConjecture.{u} d =
      FiniteFieldRestriction.FlatDiskRestrictionConjecture.{u} d := by rfl

universe u in
/-- **Four-vertex convex-hull formulation** of `FlatDiskConjecture d` ($n = 2d \ge 4$). -/
theorem FlatDiskConjecture_iff {d : ℕ} (hd : 2 ≤ d) :
    FlatDiskConjecture.{u} d ↔
      ∀ {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r →
        (((p⁻¹).toReal, (r⁻¹).toReal) ∈
          convexHull ℝ
            ({(0, 0),
              (0, (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ)))),
              ((2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ))),
                (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ)))),
              (1, 0)} : Set (ℝ × ℝ))) →
        ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
          ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
            flatDiskRStar e d p r ≤ C := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [FlatDiskConjecture_def, flatDiskRestrictionConjecture_iff_necessary_conds hd,
    show (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ))) = ((d : ℝ) - 1) / (2 * (d : ℝ)) by
      field_simp [hd_pos.ne']]
  simp_rw [flatDiskRStar_def, flatDisk_def]

universe u in
/-- **Critical diagonal endpoint reduction**: uniform boundedness of
$R^*_{\mathcal{F}}\bigl(\frac{2n}{n - 2} \to \frac{2n}{n - 2}\bigr)$ ($n = 2d \ge 4$) over odd
characteristic finite fields implies `FlatDiskConjecture d`. -/
theorem flatDiskConjecture_of_critical_endpoint {d : ℕ} (hd : 2 ≤ d)
    (hend : ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
        flatDiskRStar e d
          (ENNReal.ofReal (2 * (2 * (d : ℝ)) / (2 * (d : ℝ) - 2)))
          (ENNReal.ofReal (2 * (2 * (d : ℝ)) / (2 * (d : ℝ) - 2))) ≤ C) :
    FlatDiskConjecture.{u} d := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfrac : 2 * (2 * (d : ℝ)) / (2 * (d : ℝ) - 2) = 2 * (d : ℝ) / ((d : ℝ) - 1) := by
    field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]
  rw [FlatDiskConjecture_def]
  refine flatDiskRestrictionConjecture_of_endpoint hd ?_
  rcases hend with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun F _ _ _ hchar e he ↦ ?_⟩
  rw [← flatDisk_def, ← flatDiskRStar_def, ← hfrac]; exact hbound F hchar e he

end FlatDiskConjectureSection

/-! ### 6. Joint Non-Vacuity Checks over `ZMod 3` -/

section ZMod3Witnesses

private lemma ringChar_zmod3_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Non-vacuity check for `paraboloid_stein_tomas_rStar` at $d = 2$ ($r = 6$)
over $\mathbb{F}_3$. -/
theorem paraboloid_stein_tomas_rStar_zmod3_dim2 :
    extensionBestConst (canonicalAddChar (ZMod 3)) (paraboloidFinset (ZMod 3) (2 - 1)) 2 6 ≤
      Real.sqrt 2 := by
  have h := paraboloid_stein_tomas_rStar (F := ZMod 3) (d := 2) (by norm_num)
    ringChar_zmod3_ne_two (isPrimitive_canonicalAddChar (ZMod 3))
  rwa [show ENNReal.ofReal ((2 * ((2 : ℕ) : ℝ) + 2) / (((2 : ℕ) : ℝ) - 1)) = 6 by norm_num] at h

/-- Non-vacuity check for `paraboloid_stein_tomas_rStar` at $d = 3$ ($r = 4$)
over $\mathbb{F}_3$. -/
theorem paraboloid_stein_tomas_rStar_zmod3_dim3 :
    extensionBestConst (canonicalAddChar (ZMod 3)) (paraboloidFinset (ZMod 3) (3 - 1)) 2 4 ≤
      Real.sqrt 2 := by
  have h := paraboloid_stein_tomas_rStar (F := ZMod 3) (d := 3) (by norm_num)
    ringChar_zmod3_ne_two (isPrimitive_canonicalAddChar (ZMod 3))
  rwa [show ENNReal.ofReal ((2 * ((3 : ℕ) : ℝ) + 2) / (((3 : ℕ) : ℝ) - 1)) = 4 by norm_num] at h

/-- Non-vacuity check for `stein_tomas_variety_bound` on `paraboloidFinset (ZMod 3) 2`. -/
theorem stein_tomas_variety_bound_zmod3 :
    extensionBestConst (ZMod.stdAddChar (N := 3)) (paraboloidFinset (ZMod 3) 2) 2 4 ≤
      Real.sqrt 2 := by
  have hcard : (1 : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (2 : ℝ) ≤
      ((paraboloidFinset (ZMod 3) 2).card : ℝ) := by
    rw [card_paraboloidFinset_zmod3, ZMod.card]; norm_num
  have hst := stein_tomas_variety_bound (α := 3) (ZMod.isPrimitive_stdAddChar 3)
    (paraboloidFinset_nonempty (ZMod 3) 2) (s := 2) (k := 2) (cV := 1) (CK := 1)
    (by norm_num) (by norm_num) one_pos one_pos hcard
    (fun m hm ↦ by simpa [ZMod.card] using norm_varietyExt_one_paraboloidFinset_zmod3_le m hm)
    (r := 4) (by norm_num)
  norm_num at hst; exact hst

/-- Non-vacuity check for `flatDiskRStar_anti_left` over $\mathbb{F}_3$ ($d = 2$). -/
theorem flatDiskRStar_anti_left_zmod3 :
    flatDiskRStar (canonicalAddChar (ZMod 3)) 2 4 4 ≤
      flatDiskRStar (canonicalAddChar (ZMod 3)) 2 2 4 :=
  flatDiskRStar_anti_left (canonicalAddChar (ZMod 3)) 2 (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity check for `flatDiskRStar_anti_right` over $\mathbb{F}_3$ ($d = 2$). -/
theorem flatDiskRStar_anti_right_zmod3 :
    flatDiskRStar (canonicalAddChar (ZMod 3)) 2 2 6 ≤
      flatDiskRStar (canonicalAddChar (ZMod 3)) 2 2 4 :=
  flatDiskRStar_anti_right (canonicalAddChar (ZMod 3)) 2 (by norm_num) (by norm_num) (by norm_num)

/-- Non-triviality bounds on $R^*_{\mathcal{F}}(4 \to 4)$ over $\mathbb{F}_3$ ($d = 2$). -/
theorem flatDiskRStar_zmod3_bounds :
    1 ≤ flatDiskRStar (ZMod.stdAddChar (N := 3)) 2 4 4 ∧
      flatDiskRStar (ZMod.stdAddChar (N := 3)) 2 4 4 ≤ Real.sqrt 3 := by
  rw [flatDiskRStar_def, flatDisk_def]; exact extensionBestConst_flatDiskFinset_zmod3

/-- Non-vacuity check for `flatDisk_subspace_witness` over $\mathbb{F}_3$ ($d = 2$):
$H \subseteq \mathcal{F}$ and $|H| = 3$. -/
theorem flatDiskSubspace_zmod3_witness :
    flatDiskSubspace (ZMod 3) 2 ⊆ flatDisk (ZMod 3) 2 ∧
      (flatDiskSubspace (ZMod 3) 2).card = 3 ∧
      (![0, 0, 1, 0] : Fin (2 * 2) → ZMod 3) ∈ flatDiskSubspace (ZMod 3) 2 ∧
      (![1, 1, 2, 2] : Fin (2 * 2) → ZMod 3) ∉ flatDiskSubspace (ZMod 3) 2 := by
  obtain ⟨_, _, hsub, hcard, _, _, _⟩ := flatDisk_subspace_witness (ZMod 3) (d := 2) (by norm_num)
  rw [ZMod.card] at hcard
  refine ⟨hsub, by simpa using hcard, ?_, ?_⟩ <;>
    · rw [mem_flatDiskSubspace_iff (by norm_num)]; decide

end ZMod3Witnesses

end Papers.arxiv_2208_07784
