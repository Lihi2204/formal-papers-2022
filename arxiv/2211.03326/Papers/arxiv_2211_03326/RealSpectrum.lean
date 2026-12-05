module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03326.Defs
public import Papers.arxiv_2211_03326.SpectralCharacterization
public import Papers.arxiv_2211_03326.ChebyshevDiscriminant
public import Papers.arxiv_2211_03326.TaylorDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Spectral Band Structure and Outer-Band Convergence for Real Coupling

Formalizes Sections 5.3–5.6 of Kaminaga (`arXiv:2211.03326v1`):
the real Hill discriminant $\Delta_L(E)$ and real spectral characterization, existence and
uniqueness of the $L$-band spectral decomposition for $v \in \mathbb{R} \setminus \{0\}$, the
counterexamples and sharp repair for `cor:bandlocation`, and uniform convergence of the outer
spectral band to $\mathrm{sgn}(v)\sqrt{4 + v^2}$ as $L \to \infty$ (with `thm:Kato` and the
coarse perturbation bound formalized in `Papers.«arxiv-2211.03326».KatoPerturbation`).

## Main declarations

- `discriminantReal`, `discriminantRealPoly`, `discriminantReal_eq_chebyshev`,
  `discriminantReal_neg`, `deriv_discriminantReal_betaRoot`,
  `mem_spectrum_real_sparseSchrodinger_iff`, `neg_mem_spectrum_real_iff`: real discriminant bridge.
- `poly_band_decomposition`, `spectral_bands_unique`, `sparse_spectrum_real_eq_iUnion_bands`:
  polynomial root-counting, band uniqueness, and the $L$-band theorem (`thm:realstructure`).
- `cor_bandlocation_literal_L1_false`, `cor_bandlocation_literal_L2_false`,
  `cor_bandlocation_literal_left_L2_false`, `band_location_L1`, `band_location_repaired`,
  `band_location_outside_of_abs_gt`: `cor:bandlocation` disproofs, repair, and band isolation.
- `outerBand`, `outerBand_eq_band_zero_of_gt`, `outerBand_eq_band_last_of_lt`,
  `outerBand_nonempty_eventually`, `outerBand_uniform_bound_pos`, `outerBand_uniform_tendsto`,
  `tendsto_sSup_dist_outerBand`: outer-band convergence (`eq:limit`, L695–720).

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Section 5 (`thm:realstructure`, `cor:bandlocation`, `eq:limit`, and the
outer-band convergence Corollary, lines 645–720).
-/

public section

noncomputable section

open scoped Topology
open Filter Metric Polynomial Polynomial.Chebyshev Set

namespace Papers.arxiv_2211_03326

/-! ### 3. Real Discriminant and Real Spectrum Bridge -/

/-- Real-valued Hill discriminant $\Delta_L(E) \in \mathbb{R}$ for real coupling $v \in \mathbb{R}$
and real energy $E \in \mathbb{R}$. -/
def discriminantReal (L : ℕ) (v E : ℝ) : ℝ := (discriminant L (v : ℂ) (E : ℂ)).re

/-- Definitional equality for `discriminantReal`. -/
lemma discriminantReal_def (L : ℕ) (v E : ℝ) :
    discriminantReal L v E = (discriminant L (v : ℂ) (E : ℂ)).re := by rfl

/-- Imaginary part vanishing: for real $v$ and $E$, $\Delta_L(E)$ is real. -/
theorem discriminant_ofReal_im_eq_zero (L : ℕ) (v E : ℝ) :
    (discriminant L (v : ℂ) (E : ℂ)).im = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [discriminant_def, hillDiscriminant_def, transferMat_zero]
  · rw [discriminant_eq_chebyshev hL, show (E : ℂ) / 2 = ((E / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← complex_ofReal_eval_T, ← complex_ofReal_eval_U,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    norm_cast

/-- Canonical coercion identity `(discriminantReal L v E : ℂ) = discriminant L (v : ℂ) (E : ℂ)`. -/
@[simp] theorem ofReal_discriminantReal (L : ℕ) (v E : ℝ) :
    (discriminantReal L v E : ℂ) = discriminant L (v : ℂ) (E : ℂ) :=
  Complex.ext rfl (discriminant_ofReal_im_eq_zero L v E).symm

private lemma discriminantReal_one (v E : ℝ) : discriminantReal 1 v E = E - v := by
  apply Complex.ofReal_injective; rw [ofReal_discriminantReal, discriminant_one]; push_cast; rfl

/-- Chebyshev representation of `discriminantReal` for $1 \le L$:
$\Delta_L(E) = 2 T_L(E/2) - v U_{L-1}(E/2)$. -/
theorem discriminantReal_eq_chebyshev {L : ℕ} (hL : 1 ≤ L) (v E : ℝ) :
    discriminantReal L v E =
      2 * (T ℝ (L : ℤ)).eval (E / 2) - v * (U ℝ ((L - 1 : ℕ) : ℤ)).eval (E / 2) := by
  apply Complex.ofReal_injective
  rw [ofReal_discriminantReal, discriminant_eq_chebyshev hL,
    show (E : ℂ) / 2 = ((E / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← complex_ofReal_eval_T, ← complex_ofReal_eval_U]; push_cast; rfl

/-- Parity symmetry $\Delta_L(-E; -v) = (-1)^L \Delta_L(E; v)$ for all $L \in \mathbb{N}$ and
$v, E \in \mathbb{R}$. -/
theorem discriminantReal_neg (L : ℕ) (v E : ℝ) :
    discriminantReal L (-v) (-E) = (-1 : ℝ) ^ L * discriminantReal L v E := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [discriminantReal_def, discriminant_def, hillDiscriminant_def, transferMat_zero]
  · rw [discriminantReal_eq_chebyshev hL, discriminantReal_eq_chebyshev hL,
      show (-E) / 2 = -(E / 2) by ring, T_neg_eval, U_neg_eval,
      show (-1 : ℝ) ^ (L - 1) = -((-1 : ℝ) ^ L) by
        conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ]; ring]; ring

/-- Real discriminant polynomial $\Delta_L(X) \in \mathbb{R}[X]$ for a real sparse potential. -/
def discriminantRealPoly (L : ℕ) (v : ℝ) : ℝ[X] :=
  JacobiOperator.floquetDiscriminant L (sparsePotentialReal L v)

/-- Definitional equality for `discriminantRealPoly`. -/
lemma discriminantRealPoly_def (L : ℕ) (v : ℝ) :
    discriminantRealPoly L v = JacobiOperator.floquetDiscriminant L (sparsePotentialReal L v) := by
  rfl

/-- Polynomial evaluation of `discriminantRealPoly` equals `discriminantReal`. -/
@[simp, grind =] theorem eval_discriminantRealPoly (L : ℕ) (v E : ℝ) :
    (discriminantRealPoly L v).eval E = discriminantReal L v E := by
  apply Complex.ofReal_injective
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [ofReal_discriminantReal, discriminantRealPoly_def,
      JacobiOperator.coe_eval_floquetDiscriminant, JacobiOperator.transferProd_zero,
      discriminant_def, hillDiscriminant_def, Nat.cast_zero, transferMat_zero]
  · rw [ofReal_discriminantReal, discriminant_ofReal_eq_floquetDiscriminant hL,
      show (E : ℂ) = algebraMap ℝ ℂ E from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]; rfl

/-- For $1 \le L$, `discriminantRealPoly L v` has degree $L$. -/
theorem natDegree_discriminantRealPoly {L : ℕ} (hL : 1 ≤ L) (v : ℝ) :
    (discriminantRealPoly L v).natDegree = L :=
  JacobiOperator.natDegree_floquetDiscriminant hL (sparsePotentialReal L v)

/-- For $1 \le L$, `discriminantRealPoly L v` is monic. -/
theorem monic_discriminantRealPoly {L : ℕ} (hL : 1 ≤ L) (v : ℝ) :
    (discriminantRealPoly L v).Monic :=
  JacobiOperator.monic_floquetDiscriminant hL (sparsePotentialReal L v)

/-- Chebyshev polynomial identity for `discriminantRealPoly` when $1 \le L$. -/
theorem discriminantRealPoly_eq_chebyshev {L : ℕ} (hL : 1 ≤ L) (v : ℝ) :
    discriminantRealPoly L v =
      2 * (T ℝ (L : ℤ)).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) -
        Polynomial.C v *
          (U ℝ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) :=
  Polynomial.funext fun E ↦ by
    simp only [eval_discriminantRealPoly, discriminantReal_eq_chebyshev hL, eval_sub, eval_mul,
      eval_ofNat, eval_C, eval_comp, eval_X, show (1 / 2 : ℝ) * E = E / 2 by ring]

/-- Mapping `discriminantRealPoly L v` to $\mathbb{C}[X]$ recovers `discriminantPoly L (v : ℂ)`. -/
theorem map_discriminantRealPoly (L : ℕ) (v : ℝ) :
    (discriminantRealPoly L v).map (algebraMap ℝ ℂ) = discriminantPoly L (v : ℂ) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [Polynomial.eval_map_algebraMap, eval_discriminantPoly]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · change Polynomial.aeval z (JacobiOperator.floquetDiscriminant 0 (sparsePotentialReal 0 v)) = _
    rw [JacobiOperator.aeval_floquetDiscriminant, JacobiOperator.transferProd_zero,
      discriminant_def, hillDiscriminant_def, Nat.cast_zero, transferMat_zero]
  · rw [discriminantRealPoly_def, ← discriminant_ofReal_eq_floquetDiscriminant hL]

/-- Derivative relation for `discriminantReal L v` as a real function. -/
theorem hasDerivAt_discriminantReal (L : ℕ) (v E : ℝ) :
    HasDerivAt (discriminantReal L v) ((discriminantRealPoly L v).derivative.eval E) E := by
  simpa only [show (fun x : ℝ ↦ (discriminantRealPoly L v).eval x) = discriminantReal L v from
    funext fun x ↦ eval_discriminantRealPoly L v x] using (discriminantRealPoly L v).hasDerivAt E

/-- Pointwise derivative `deriv (discriminantReal L v) E = (discriminantRealPoly L v)'.eval E`. -/
theorem deriv_discriminantReal_eq_poly (L : ℕ) (v E : ℝ) :
    deriv (discriminantReal L v) E = (discriminantRealPoly L v).derivative.eval E :=
  (hasDerivAt_discriminantReal L v E).deriv

/-- Complex-real derivative compatibility for `discriminantReal`. -/
theorem deriv_discriminantReal_eq (L : ℕ) (v E : ℝ) :
    Complex.ofReal (deriv (discriminantReal L v) E) =
      deriv (discriminant L (v : ℂ)) (E : ℂ) := by
  rw [deriv_discriminantReal_eq_poly, deriv_discriminant_eq_poly, ← map_discriminantRealPoly,
    Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
    show (E : ℂ) = algebraMap ℝ ℂ E from rfl,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]; rfl

/-- Exact real derivative at $\beta_k = 2\cos\frac{k\pi}{L}$ for $1 \le k < L$:
$\Delta_L'(\beta_k) = \frac{v L (-1)^k}{2\sin^2(k\pi/L)}$. -/
theorem deriv_discriminantReal_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℝ) :
    deriv (discriminantReal L v) (betaRoot L k) =
      v * (L : ℝ) * (-1 : ℝ) ^ k / (2 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2) := by
  apply Complex.ofReal_injective
  rw [deriv_discriminantReal_eq, deriv_discriminant_betaRoot hk hkL (v : ℂ)]; push_cast; rfl

/-- `HasDerivAt` formulation of `deriv_discriminantReal_betaRoot`. -/
theorem hasDerivAt_discriminantReal_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℝ) :
    HasDerivAt (discriminantReal L v)
      (v * (L : ℝ) * (-1 : ℝ) ^ k / (2 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2))
      (betaRoot L k) := by
  have h := hasDerivAt_discriminantReal L v (betaRoot L k)
  rwa [← deriv_discriminantReal_eq_poly, deriv_discriminantReal_betaRoot hk hkL v] at h

/-- Real discriminant value at $\beta_k$: $\Delta_L(\beta_k) = 2(-1)^k$ for $1 \le k < L$. -/
theorem discriminantReal_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℝ) :
    discriminantReal L v (betaRoot L k) = 2 * (-1 : ℝ) ^ k := by
  apply Complex.ofReal_injective
  rw [ofReal_discriminantReal, discriminant_betaRoot hk hkL (v : ℂ)]; push_cast; rfl

/-- Real discriminant value at $E = 2$: $\Delta_L(2) = 2 - Lv$ for $1 \le L$. -/
theorem discriminantReal_two_eq {L : ℕ} (hL : 1 ≤ L) (v : ℝ) :
    discriminantReal L v 2 = 2 - (L : ℝ) * v := by
  apply Complex.ofReal_injective; rw [ofReal_discriminantReal]; simpa using discriminant_two_eq hL v

/-- Real discriminant value at $E = -2$: $\Delta_L(-2) = (-1)^L (2 + Lv)$ for $1 \le L$. -/
theorem discriminantReal_neg_two_eq {L : ℕ} (hL : 1 ≤ L) (v : ℝ) :
    discriminantReal L v (-2) = (-1 : ℝ) ^ L * (2 + (L : ℝ) * v) := by
  apply Complex.ofReal_injective
  rw [ofReal_discriminantReal]; simpa using discriminant_neg_two_eq hL (v : ℂ)

/-- Real spectral characterization for $1 \le L$ and $v \in \mathbb{R}$:
$E \in \sigma_{\mathbb{R}}(H)$ if and only if $\Delta_L(E) \in [-2, 2]$. -/
theorem mem_spectrum_real_sparseSchrodinger_iff {L : ℕ} (hL : 1 ≤ L) (v E : ℝ) :
    E ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) ↔ discriminantReal L v E ∈ Set.Icc (-2 : ℝ) 2 := by
  have hspecC : E ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) ↔
      (E : ℂ) ∈ spectrum ℂ (sparseSchrodinger L (v : ℂ)) := by
    rw [spectrum_complex_sparseSchrodinger_ofReal]
    exact ⟨fun h ↦ ⟨E, h, rfl⟩, fun ⟨_, hx, hEq⟩ ↦ Complex.ofReal_injective hEq ▸ hx⟩
  rw [hspecC, mem_spectrum_sparseSchrodinger_iff hL]
  exact ⟨fun ⟨_, hx, hEq⟩ ↦
      (Complex.ofReal_injective ((ofReal_discriminantReal L v E).trans hEq)).symm ▸ hx,
    fun hx ↦ ⟨discriminantReal L v E, hx, (ofReal_discriminantReal L v E).symm⟩⟩

/-- Reflection symmetry of the real spectrum: for $1 \le L$ and $v \in \mathbb{R}$,
$E \in \sigma_{\mathbb{R}}(H_v) \iff -E \in \sigma_{\mathbb{R}}(H_{-v})$. -/
theorem neg_mem_spectrum_real_iff {L : ℕ} (hL : 1 ≤ L) (v E : ℝ) :
    E ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) ↔
      -E ∈ spectrum ℝ (sparseSchrodinger L ((-v : ℝ) : ℂ)) := by
  rw [mem_spectrum_real_sparseSchrodinger_iff hL, mem_spectrum_real_sparseSchrodinger_iff hL,
    discriminantReal_neg]
  rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h]
  · simp
  · exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every $\beta_k$ ($1 \le k < L$) lies in the real spectrum $\sigma_{\mathbb{R}}(H)$. -/
theorem betaRoot_mem_spectrum_real {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℝ) :
    betaRoot L k ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) := by
  rw [mem_spectrum_real_sparseSchrodinger_iff (by omega : 1 ≤ L), discriminantReal_betaRoot hk hkL]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> constructor <;> norm_num

/-- Reflection symmetry $\beta_{L - k} = -\beta_k$ for $k \le L$. -/
theorem betaRoot_sub_eq_neg {L k : ℕ} (hL : 1 ≤ L) (hkL : k ≤ L) :
    betaRoot L (L - k) = -betaRoot L k := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [betaRoot_def, betaRoot_def, Nat.cast_sub hkL,
    show ((L : ℝ) - (k : ℝ)) * Real.pi / (L : ℝ) = Real.pi - (k : ℝ) * Real.pi / (L : ℝ) by
      rw [sub_mul, sub_div, mul_div_cancel_left₀ _ hLne], Real.cos_pi_sub]; ring

/-- Strict antitone ordering of $\beta_k = 2\cos\frac{k\pi}{L}$ for $0 \le k_1 < k_2 \le L$. -/
theorem betaRoot_strictAnti {L k₁ k₂ : ℕ} (hL : 1 ≤ L) (hk : k₁ < k₂) (hk₂ : k₂ ≤ L) :
    betaRoot L k₂ < betaRoot L k₁ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h2 : (k₂ : ℝ) * Real.pi / (L : ℝ) ≤ Real.pi := (div_le_iff₀ hLpos).mpr <| by
    have : (k₂ : ℝ) ≤ L := Nat.cast_le.mpr hk₂; nlinarith [Real.pi_pos]
  have hlt : (k₁ : ℝ) * Real.pi / (L : ℝ) < (k₂ : ℝ) * Real.pi / (L : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hk) Real.pi_pos) hLpos
  rw [betaRoot_def, betaRoot_def]
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 hlt]

/-! ### 4. Real Spectral Band Structure (`thm:realstructure`) -/

private lemma band_lt_of_lt {L : ℕ} (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    {i j : Fin L} (hij : i < j) : b j < a i := by
  have h : ∀ m : ℕ, i.1 + 1 ≤ m → (hm : m < L) → b ⟨m, hm⟩ < a i := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => intro hm; simpa [Fin.eta] using hsep i.1 hm
    | succ m hm ih =>
      intro hm'; exact (hsep m hm').trans_le ((hab ⟨m, by omega⟩).trans_lt (ih (by omega))).le
  simpa [Fin.eta] using h j.1 hij j.2

private lemma band_left_antitone {L : ℕ} (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    {i j : Fin L} (hij : i ≤ j) : a j ≤ a i :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    ((hab j).trans_lt (band_lt_of_lt a b hab hsep hlt)).le

private lemma band_right_antitone {L : ℕ} (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    {i j : Fin L} (hij : i ≤ j) : b j ≤ b i :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    ((band_lt_of_lt a b hab hsep hlt).trans_le (hab i)).le

private lemma band_lt_of_lt_asc {L : ℕ} (x y : Fin L → ℝ) (hxy : ∀ k : Fin L, x k < y k)
    (hsep : ∀ i : ℕ, (hi : i + 1 < L) → y ⟨i, by omega⟩ < x ⟨i + 1, hi⟩)
    {i j : Fin L} (hij : i < j) : y i < x j :=
  neg_lt_neg_iff.mp <| band_lt_of_lt (fun k ↦ -y k) (fun k ↦ -x k)
    (fun k ↦ neg_le_neg (hxy k).le) (fun k hk ↦ neg_lt_neg (hsep k hk)) hij

private lemma fin_rev_mk {L k : ℕ} (hk : k < L) : Fin.rev ⟨k, hk⟩ = ⟨L - 1 - k, by omega⟩ := by
  ext; simp [Fin.val_rev]; omega

private lemma fin_rev_zero {L : ℕ} (hL : 1 ≤ L) : Fin.rev ⟨0, hL⟩ = ⟨L - 1, by omega⟩ := by
  simpa using fin_rev_mk (L := L) (k := 0) hL

private lemma fin_rev_last {L : ℕ} (hL : 1 ≤ L) : Fin.rev ⟨L - 1, by omega⟩ = ⟨0, hL⟩ := by
  ext; simp [Fin.val_rev]; omega

private lemma reflect_bands_props {L : ℕ} (hL : 1 ≤ L) {v : ℝ} {a b : Fin L → ℝ}
    (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hspec : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k)) :
    (∀ k : Fin L, -b (Fin.rev k) ≤ -a (Fin.rev k)) ∧
    (∀ k : ℕ, (hk : k + 1 < L) →
      -a (Fin.rev ⟨k + 1, hk⟩) < -b (Fin.rev ⟨k, by omega⟩)) ∧
    spectrum ℝ (sparseSchrodinger L ((-v : ℝ) : ℂ)) =
      ⋃ k : Fin L, Set.Icc (-b (Fin.rev k)) (-a (Fin.rev k)) := by
  refine ⟨fun k ↦ by linarith [hab (Fin.rev k)], fun k hk ↦ ?_, ?_⟩
  · rw [fin_rev_mk hk, fin_rev_mk (by omega : k < L)]
    have hsep0 := hsep (L - 1 - (k + 1)) (by omega)
    rw [show (⟨L - 1 - (k + 1) + 1, by omega⟩ : Fin L) = ⟨L - 1 - k, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hsep0
    linarith
  · ext E; rw [← show -(-E) = E by ring, ← neg_mem_spectrum_real_iff hL, hspec]
    simp only [Set.mem_iUnion, Set.mem_Icc]
    exact ⟨fun ⟨j, _⟩ ↦ ⟨Fin.rev j, by rw [Fin.rev_rev]; linarith, by rw [Fin.rev_rev]; linarith⟩,
      fun ⟨k, _⟩ ↦ ⟨Fin.rev k, by linarith, by linarith⟩⟩

private lemma monic_eq_prod_of_roots {L : ℕ} {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = L)
    (r : Fin L → ℝ) (hinj : Function.Injective r) (hroot : ∀ i : Fin L, Q.IsRoot (r i)) :
    Q = ∏ i : Fin L, (Polynomial.X - Polynomial.C (r i)) := by
  classical
  let s : Finset ℝ := Finset.univ.image r
  have hcard_val : s.val.card = L := by
    rw [Finset.card_val, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  have hsub : ∀ a ∈ s.val, a ∈ Q.roots := fun a ha ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
    exact (Polynomial.mem_roots hmon.ne_zero).mpr (hroot i)
  have hle_card : s.val.card ≤ Q.roots.card := by
    rw [← Multiset.toFinset_card_of_nodup s.nodup]
    exact (Finset.card_le_card fun a ha ↦ Multiset.mem_toFinset.mpr
      (hsub a (Multiset.mem_toFinset.mp ha))).trans (Multiset.toFinset_card_le _)
  have hcard_eq : Q.roots.card = Q.natDegree :=
    Nat.le_antisymm (Polynomial.card_roots' Q) (by omega)
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_eq
  rw [hmon.leadingCoeff, map_one, one_mul] at hsplit
  have hroots_eq : s.val = Q.roots := Multiset.eq_of_le_of_card_le (by
    rw [Multiset.le_iff_count]; intro a; by_cases ha : a ∈ s.val
    · rw [Multiset.count_eq_one_of_mem s.nodup ha]
      exact Multiset.one_le_count_iff_mem.mpr (hsub a ha)
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _) (by rw [hcard_val, hcard_eq, hdeg])
  rw [← hsplit, ← hroots_eq]
  change (Multiset.map (fun a : ℝ ↦ Polynomial.X - Polynomial.C a) s.val).prod = _
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_image (fun i _ j _ hij ↦ hinj hij)]

private lemma monic_sub_C_props {L : ℕ} (hL : 1 ≤ L) {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = L) (c : ℝ) :
    (P - Polynomial.C c).Monic ∧ (P - Polynomial.C c).natDegree = L :=
  have hdegC : (Polynomial.C c).degree < P.degree := Polynomial.degree_C_le.trans_lt (by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact Nat.cast_pos.mpr hL)
  have hnatC : (Polynomial.C c).natDegree < P.natDegree := by
    rw [Polynomial.natDegree_C, hdeg]; exact hL
  ⟨by rw [Polynomial.Monic.def, Polynomial.leadingCoeff_sub_of_degree_lt hdegC, hmon.leadingCoeff],
    by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnatC, hdeg]⟩

/-- General polynomial root-counting band decomposition: if a monic degree-$L$ real polynomial
$P$ ($1 \le L$) attains alternating boundary values $\pm 2$ at $2L$ strictly increasing points
$x_0 < y_0 < x_1 < y_1 < \dots < x_{L-1} < y_{L-1}$, then
$\{E \in \mathbb{R} : P(E) \in [-2, 2]\} = \bigcup_{i=0}^{L-1} [x_i, y_i]$. -/
theorem poly_band_decomposition {L : ℕ} (hL : 1 ≤ L) {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = L) (x y : Fin L → ℝ) (hxy : ∀ i : Fin L, x i < y i)
    (hsep : ∀ i : ℕ, (hi : i + 1 < L) → y ⟨i, by omega⟩ < x ⟨i + 1, hi⟩)
    (hval : ∀ i : Fin L, P.eval (x i) = 2 ∨ P.eval (x i) = -2)
    (hflip : ∀ i : Fin L, P.eval (y i) = -P.eval (x i)) :
    {E : ℝ | P.eval E ∈ Set.Icc (-2 : ℝ) 2} = ⋃ i : Fin L, Set.Icc (x i) (y i) := by
  have hmono_y : ∀ {i j : Fin L}, i < j → y i < x j := band_lt_of_lt_asc x y hxy hsep
  let rPlus : Fin L → ℝ := fun i ↦ if P.eval (x i) = 2 then x i else y i
  let rMinus : Fin L → ℝ := fun i ↦ if P.eval (x i) = -2 then x i else y i
  have hrPlus_le : ∀ i, x i ≤ rPlus i ∧ rPlus i ≤ y i := fun i ↦ by
    dsimp [rPlus]; split_ifs <;> simp [(hxy i).le]
  have hrMinus_le : ∀ i, x i ≤ rMinus i ∧ rMinus i ≤ y i := fun i ↦ by
    dsimp [rMinus]; split_ifs <;> simp [(hxy i).le]
  have hrPlus_mono : StrictMono rPlus := fun i j hij ↦
    lt_of_le_of_lt (hrPlus_le i).2 (lt_of_lt_of_le (hmono_y hij) (hrPlus_le j).1)
  have hrMinus_mono : StrictMono rMinus := fun i j hij ↦
    lt_of_le_of_lt (hrMinus_le i).2 (lt_of_lt_of_le (hmono_y hij) (hrMinus_le j).1)
  have hrPlus_root : ∀ i, (P - Polynomial.C 2).IsRoot (rPlus i) := fun i ↦ by
    dsimp [rPlus, Polynomial.IsRoot]; rcases hval i with hx | hx
    · simp only [hx, ↓reduceIte, eval_sub, eval_C]; ring
    · simp only [hx, show ((-2 : ℝ) = 2) ↔ False by norm_num, ↓reduceIte, eval_sub, eval_C, hflip i]
      ring
  have hrMinus_root : ∀ i, (P - Polynomial.C (-2)).IsRoot (rMinus i) := fun i ↦ by
    dsimp [rMinus, Polynomial.IsRoot]; rcases hval i with hx | hx
    · simp only [hx, show ((2 : ℝ) = -2) ↔ False by norm_num, ↓reduceIte, eval_sub, eval_C, hflip i]
      ring
    · simp only [hx, ↓reduceIte, eval_sub, eval_C]; ring
  obtain ⟨hmP, hdP⟩ := monic_sub_C_props hL hmon hdeg 2
  obtain ⟨hmM, hdM⟩ := monic_sub_C_props hL hmon hdeg (-2)
  have hP_eq := monic_eq_prod_of_roots hmP hdP rPlus hrPlus_mono.injective hrPlus_root
  have hM_eq := monic_eq_prod_of_roots hmM hdM rMinus hrMinus_mono.injective hrMinus_root
  have hprod_eq : ∀ E : ℝ,
      (P.eval E - 2) * (P.eval E + 2) = ∏ i : Fin L, (E - x i) * (E - y i) := fun E ↦ by
    have hp : P.eval E - 2 = ∏ i : Fin L, (E - rPlus i) := by
      simpa only [eval_sub, eval_C, eval_prod, eval_X] using congrArg (Polynomial.eval E) hP_eq
    have hm : P.eval E + 2 = ∏ i : Fin L, (E - rMinus i) := by
      simpa only [eval_sub, eval_C, sub_neg_eq_add, eval_prod, eval_X] using
        congrArg (Polynomial.eval E) hM_eq
    rw [hp, hm, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [rPlus, rMinus]; rcases hval i with hx | hx
    · simp only [hx, ↓reduceIte, show ((2 : ℝ) = -2) ↔ False by norm_num]
    · simp only [hx, ↓reduceIte, show ((-2 : ℝ) = 2) ↔ False by norm_num]; ring
  ext E
  have hIcc_iff : (P.eval E ∈ Set.Icc (-2 : ℝ) 2) ↔ (P.eval E - 2) * (P.eval E + 2) ≤ 0 := by
    rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    constructor <;> intro h <;> nlinarith
  rw [Set.mem_ofPred_eq, hIcc_iff, hprod_eq E]; simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · intro hle; by_contra! hnot
    have hpos : 0 < ∏ i : Fin L, (E - x i) * (E - y i) := Finset.prod_pos fun i _ ↦ by
      rcases lt_or_ge E (x i) with hlt | hge
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hlt.trans (hxy i)))
      · exact mul_pos (sub_pos.mpr ((hxy i).trans (hnot i hge))) (sub_pos.mpr (hnot i hge))
    linarith
  · rintro ⟨i, hxi, hyi⟩; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxi) (sub_nonpos.mpr hyi))
      (Finset.prod_nonneg fun j hj ↦ ?_)
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hji | hij
    · have hlt : y j < E := (hmono_y hji).trans_le hxi
      exact mul_nonneg (sub_nonneg.mpr ((hxy j).le.trans hlt.le)) (sub_nonneg.mpr hlt.le)
    · have hlt : E < x j := hyi.trans_lt (hmono_y hij)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
        (sub_nonpos.mpr (hlt.le.trans (hxy j).le))

private lemma unique_b_le_step {L : ℕ} {a₀ b₀ a₁ b₁ : Fin L → ℝ}
    (h₀ : ∀ k, a₀ k ≤ b₀ k) (hs₀ : ∀ k (hk : k + 1 < L), b₀ ⟨k + 1, hk⟩ < a₀ ⟨k, by omega⟩)
    (h₁ : ∀ k, a₁ k ≤ b₁ k) (hs₁ : ∀ k (hk : k + 1 < L), b₁ ⟨k + 1, hk⟩ < a₁ ⟨k, by omega⟩)
    (hU : (⋃ k : Fin L, Set.Icc (a₀ k) (b₀ k)) = ⋃ k : Fin L, Set.Icc (a₁ k) (b₁ k))
    (k : ℕ) (hk : k < L)
    (hprev : ∀ j : ℕ, (hj : j < k) → a₀ ⟨j, by omega⟩ = a₁ ⟨j, by omega⟩ ∧
      b₀ ⟨j, by omega⟩ = b₁ ⟨j, by omega⟩) : b₀ ⟨k, hk⟩ ≤ b₁ ⟨k, hk⟩ := by
  have hb_in : b₀ ⟨k, hk⟩ ∈ ⋃ j : Fin L, Set.Icc (a₁ j) (b₁ j) := by
    rw [← hU]; exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, h₀ _, le_rfl⟩
  obtain ⟨j, hj_mem⟩ := Set.mem_iUnion.mp hb_in
  have hkj : k ≤ (j : ℕ) := by
    by_contra! hjlt
    have ha_eq : a₀ ⟨j.1, by omega⟩ = a₁ j := by simpa [Fin.eta] using (hprev j.1 hjlt).1
    have hsep0 := band_lt_of_lt a₀ b₀ h₀ hs₀ (show (⟨j.1, by omega⟩ : Fin L) < ⟨k, hk⟩ from hjlt)
    linarith [hj_mem.1]
  rcases eq_or_lt_of_le hkj with hEq | hlt
  · rw [show j = ⟨k, hk⟩ from Fin.ext hEq.symm] at hj_mem; exact hj_mem.2
  · exact hj_mem.2.trans ((band_lt_of_lt a₁ b₁ h₁ hs₁ hlt).le.trans (h₁ _))

private lemma unique_a_le_step {L : ℕ} {a₀ b₀ a₁ b₁ : Fin L → ℝ}
    (h₀ : ∀ k, a₀ k ≤ b₀ k) (hs₀ : ∀ k (hk : k + 1 < L), b₀ ⟨k + 1, hk⟩ < a₀ ⟨k, by omega⟩)
    (h₁ : ∀ k, a₁ k ≤ b₁ k) (hs₁ : ∀ k (hk : k + 1 < L), b₁ ⟨k + 1, hk⟩ < a₁ ⟨k, by omega⟩)
    (hU : (⋃ k : Fin L, Set.Icc (a₀ k) (b₀ k)) = ⋃ k : Fin L, Set.Icc (a₁ k) (b₁ k))
    (k : ℕ) (hk : k < L)
    (hprev : ∀ j : ℕ, (hj : j < k) → a₀ ⟨j, by omega⟩ = a₁ ⟨j, by omega⟩ ∧
      b₀ ⟨j, by omega⟩ = b₁ ⟨j, by omega⟩)
    (hbeq : b₀ ⟨k, hk⟩ = b₁ ⟨k, hk⟩) : a₀ ⟨k, hk⟩ ≤ a₁ ⟨k, hk⟩ := by
  have ha_in : a₁ ⟨k, hk⟩ ∈ ⋃ j : Fin L, Set.Icc (a₀ j) (b₀ j) := by
    rw [hU]; exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, le_rfl, h₁ _⟩
  obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp ha_in
  have hki : k ≤ (i : ℕ) := by
    by_contra! hilt
    have ha_eq : a₀ i = a₁ i := by simpa [Fin.eta] using (hprev i.1 hilt).1
    have hsep1 := band_lt_of_lt a₁ b₁ h₁ hs₁ (show i < ⟨k, hk⟩ from hilt)
    linarith [hi_mem.1, h₁ ⟨k, hk⟩]
  rcases eq_or_lt_of_le hki with hEq | hlt
  · rw [show i = ⟨k, hk⟩ from Fin.ext hEq.symm] at hi_mem; exact hi_mem.1
  · by_contra! hgt
    have hk1 : k + 1 < L := by omega
    have hbi := band_right_antitone a₀ b₀ h₀ hs₀ (show (⟨k + 1, hk1⟩ : Fin L) ≤ i by exact hlt)
    let m : ℝ := (b₀ ⟨k + 1, hk1⟩ + a₀ ⟨k, hk⟩) / 2
    have hm1 : b₀ ⟨k + 1, hk1⟩ < m := by dsimp [m]; linarith [hs₀ k hk1]
    have hm2 : m < a₀ ⟨k, hk⟩ := by dsimp [m]; linarith [hs₀ k hk1]
    have hm_U : m ∈ ⋃ r : Fin L, Set.Icc (a₀ r) (b₀ r) := by
      rw [hU]; exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ⟨by linarith [hi_mem.2, hbi, hm1],
        by linarith [h₀ ⟨k, hk⟩, hbeq, hm2]⟩⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hm_U
    rcases le_or_gt (r : ℕ) k with hrk | hkr
    · linarith [hr.1, band_left_antitone a₀ b₀ h₀ hs₀ (show r ≤ ⟨k, hk⟩ from hrk), hm2]
    · linarith [hr.2, band_right_antitone a₀ b₀ h₀ hs₀
        (show (⟨k + 1, hk1⟩ : Fin L) ≤ r by exact hkr), hm1]

/-- Uniqueness of strictly separated $L$-band decompositions: if two families of closed intervals
$[a_k, b_k]$ and $[a'_k, b'_k]$ ordered right-to-left ($b_{k+1} < a_k$) have the same union,
then $a' = a$ and $b' = b$. -/
theorem spectral_bands_unique {L : ℕ} (a b a' b' : Fin L → ℝ)
    (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hab' : ∀ k : Fin L, a' k ≤ b' k)
    (hsep' : ∀ k : ℕ, (hk : k + 1 < L) → b' ⟨k + 1, hk⟩ < a' ⟨k, by omega⟩)
    (heq : (⋃ k : Fin L, Set.Icc (a k) (b k)) = ⋃ k : Fin L, Set.Icc (a' k) (b' k)) :
    a' = a ∧ b' = b := by
  have hind : ∀ k : ℕ, (hk : k < L) → a ⟨k, hk⟩ = a' ⟨k, hk⟩ ∧ b ⟨k, hk⟩ = b' ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk
      have h1 : ∀ j (hj : j < k), a ⟨j, by omega⟩ = a' ⟨j, by omega⟩ ∧
          b ⟨j, by omega⟩ = b' ⟨j, by omega⟩ := fun j hj ↦ ih j hj (by omega)
      have h2 : ∀ j (hj : j < k), a' ⟨j, by omega⟩ = a ⟨j, by omega⟩ ∧
          b' ⟨j, by omega⟩ = b ⟨j, by omega⟩ := fun j hj ↦ ⟨(h1 j hj).1.symm, (h1 j hj).2.symm⟩
      have hbeq : b ⟨k, hk⟩ = b' ⟨k, hk⟩ := le_antisymm
        (unique_b_le_step hab hsep hab' hsep' heq k hk h1)
        (unique_b_le_step hab' hsep' hab hsep heq.symm k hk h2)
      exact ⟨le_antisymm (unique_a_le_step hab hsep hab' hsep' heq k hk h1 hbeq)
        (unique_a_le_step hab' hsep' hab hsep heq.symm k hk h2 hbeq.symm), hbeq⟩
  exact ⟨funext fun k ↦ (hind k.1 k.2).1.symm, funext fun k ↦ (hind k.1 k.2).2.symm⟩

private lemma exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {x₀ d : ℝ}
    (hf : HasDerivAt f d x₀) (hd : 0 < d) {x₁ : ℝ} (hx : x₀ < x₁) :
    ∃ c ∈ Set.Ioo x₀ x₁, f x₀ < f c := by
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hf)) d hd
  let t : ℝ := min (δ / 2) ((x₁ - x₀) / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have hball := hδ (by linarith : x₀ + t ≠ x₀) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  rw [Real.dist_eq, abs_lt] at hball
  rcases div_pos_iff.mp (by
    simpa [slope_def_field] using show 0 < slope f x₀ (x₀ + t) by linarith [hball.1]) with
    ⟨_, _⟩ | ⟨_, _⟩
  · exact ⟨x₀ + t, ⟨by linarith, by linarith [min_le_right (δ / 2) ((x₁ - x₀) / 2)]⟩, by linarith⟩
  · linarith

private lemma exists_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {x₀ d : ℝ}
    (hf : HasDerivAt f d x₀) (hd : d < 0) {x₁ : ℝ} (hx : x₀ < x₁) :
    ∃ c ∈ Set.Ioo x₀ x₁, f c < f x₀ := by
  obtain ⟨c, hc, hgt⟩ := exists_gt_of_hasDerivAt_pos hf.neg (neg_pos.mpr hd) hx
  dsimp only [Pi.neg_apply] at hgt; exact ⟨c, hc, by linarith⟩

private lemma continuous_discriminantReal (L : ℕ) (v : ℝ) : Continuous (discriminantReal L v) := by
  have heq : discriminantReal L v = fun E ↦ (discriminantRealPoly L v).eval E :=
    funext fun E ↦ (eval_discriminantRealPoly L v E).symm
  rw [heq]; exact (discriminantRealPoly L v).continuous

private lemma sin_beta_pos {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    0 < Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) :=
  Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos) (Nat.cast_pos.mpr (by omega))) <|
    (div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < L)).mpr <| by
      have : (k : ℝ) < L := Nat.cast_lt.mpr hkL; nlinarith [Real.pi_pos]

private lemma exists_band_left_interior {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) {v : ℝ}
    (hv : 0 < v) :
    ∃ x ∈ Set.Ioo (if k + 1 < L then betaRoot L (k + 1) else -2) (betaRoot L k),
      discriminantReal L v x = -2 * (-1 : ℝ) ^ k := by
  have hL : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hβ0 := discriminantReal_betaRoot hk hkL v
  by_cases hnext : k + 1 < L
  · simp only [hnext, ↓reduceIte]
    have hlt := betaRoot_strictAnti hL (by omega : k < k + 1) (by omega)
    have hβ1 := discriminantReal_betaRoot (by omega : 1 ≤ k + 1) hnext v
    have hd := hasDerivAt_discriminantReal_betaRoot (by omega : 1 ≤ k + 1) hnext v
    have hsin := sq_pos_of_pos (sin_beta_pos (L := L) (k := k + 1) (by omega) hnext)
    by_cases hev : Even (k + 1)
    · have h1 : (-1 : ℝ) ^ (k + 1) = 1 := hev.neg_one_pow
      have h0 : (-1 : ℝ) ^ k = -1 := by rw [pow_succ'] at h1; linarith
      obtain ⟨c, hc, hc_gt⟩ := exists_gt_of_hasDerivAt_pos hd
        (by rw [h1, mul_one]; exact div_pos (mul_pos hv hLpos) (mul_pos two_pos hsin)) hlt
      rw [hβ1, h1, mul_one] at hc_gt
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hc.2.le
        (continuous_discriminantReal L v).continuousOn
        (show (2 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hβ0, h0]; norm_num, hc_gt⟩)
      exact ⟨x, ⟨hc.1.trans hx.1, hx.2⟩, by rw [hfx, h0]; norm_num⟩
    · have h1 : (-1 : ℝ) ^ (k + 1) = -1 := (Nat.not_even_iff_odd.mp hev).neg_one_pow
      have h0 : (-1 : ℝ) ^ k = 1 := by rw [pow_succ'] at h1; linarith
      obtain ⟨c, hc, hc_lt⟩ := exists_lt_of_hasDerivAt_neg hd
        (by rw [h1]; exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos two_pos hsin)) hlt
      rw [hβ1, h1] at hc_lt
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hc.2.le
        (continuous_discriminantReal L v).continuousOn
        (show (-2 : ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, by rw [hβ0, h0]; norm_num⟩)
      exact ⟨x, ⟨hc.1.trans hx.1, hx.2⟩, by rw [hfx, h0]; norm_num⟩
  · simp only [hnext, ↓reduceIte]
    have hlt : (-2 : ℝ) < betaRoot L k := (betaRoot_mem_Ioo hk hkL).1
    have hL_eq : k + 1 = L := by omega
    have hm2 := discriminantReal_neg_two_eq hL v
    have hLv : 0 < (L : ℝ) * v := mul_pos hLpos hv
    by_cases hev : Even L
    · have hL1 : (-1 : ℝ) ^ L = 1 := hev.neg_one_pow
      have hk1 : (-1 : ℝ) ^ k = -1 := by rw [← hL_eq, pow_succ'] at hL1; linarith
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hlt.le
        (continuous_discriminantReal L v).continuousOn
        (show (2 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hβ0, hk1]; norm_num, by rw [hm2, hL1]; linarith⟩)
      exact ⟨x, hx, by rw [hfx, hk1]; norm_num⟩
    · have hL1 : (-1 : ℝ) ^ L = -1 := (Nat.not_even_iff_odd.mp hev).neg_one_pow
      have hk1 : (-1 : ℝ) ^ k = 1 := by rw [← hL_eq, pow_succ'] at hL1; linarith
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hlt.le
        (continuous_discriminantReal L v).continuousOn
        (show (-2 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hm2, hL1]; linarith, by rw [hβ0, hk1]; norm_num⟩)
      exact ⟨x, hx, by rw [hfx, hk1]; norm_num⟩

private lemma exists_band_zero_pos {L : ℕ} (hL : 2 ≤ L) {v : ℝ} (hv : 0 < v) :
    ∃ a₀ b₀ : ℝ, betaRoot L 1 < a₀ ∧ a₀ < b₀ ∧
      discriminantReal L v a₀ = -2 ∧ discriminantReal L v b₀ = 2 := by
  have hd1 := hasDerivAt_discriminantReal_betaRoot (L := L) (k := 1) (by omega) (by omega) v
  have hsin1 := sq_pos_of_pos (sin_beta_pos (L := L) (k := 1) (by omega) (by omega))
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_neg : v * (L : ℝ) * (-1 : ℝ) ^ 1 /
      (2 * Real.sin (((1 : ℕ) : ℝ) * Real.pi / (L : ℝ)) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by rw [pow_one]; nlinarith) (mul_pos two_pos hsin1)
  obtain ⟨c₀, hc₀, hc₀_lt⟩ := exists_lt_of_hasDerivAt_neg hd1 hd1_neg (lt_add_one (betaRoot L 1))
  rw [discriminantReal_betaRoot (L := L) (k := 1) (by omega) (by omega),
    show (2 : ℝ) * (-1 : ℝ) ^ 1 = -2 by norm_num] at hc₀_lt
  have htend : Tendsto (discriminantReal L v) atTop atTop := by
    have hdeg : 0 < (discriminantRealPoly L v).degree := by
      rw [Polynomial.degree_eq_natDegree (monic_discriminantRealPoly (by omega) v).ne_zero,
        natDegree_discriminantRealPoly (by omega) v]; exact Nat.cast_pos.mpr (by omega)
    have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg
      (by rw [(monic_discriminantRealPoly (by omega) v).leadingCoeff]; exact zero_le_one)
    rwa [show (fun x : ℝ ↦ (discriminantRealPoly L v).eval x) = discriminantReal L v from
      funext (eval_discriminantRealPoly L v)] at ht
  obtain ⟨R, hc₀R, hR_gt⟩ := ((eventually_gt_atTop c₀).and (htend.eventually_gt_atTop 2)).exists
  obtain ⟨b₀, hb₀, hb₀_val⟩ := intermediate_value_Ioo hc₀R.le
    (continuous_discriminantReal L v).continuousOn
    (show (2 : ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, hR_gt⟩)
  obtain ⟨a₀, ha₀, ha₀_val⟩ := intermediate_value_Ioo hb₀.1.le
    (continuous_discriminantReal L v).continuousOn
    (show (-2 : ℝ) ∈ Set.Ioo _ _ from ⟨hc₀_lt, by linarith⟩)
  exact ⟨a₀, b₀, hc₀.1.trans ha₀.1, ha₀.2, ha₀_val, hb₀_val⟩

private lemma discriminantReal_gt_neg_two_of_gt_a0 {L : ℕ} (hL : 1 ≤ L) (v : ℝ)
    (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k < b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hvals : ∀ k : Fin L, discriminantReal L v (a k) = -2 * (-1 : ℝ) ^ (k : ℕ) ∧
      discriminantReal L v (b k) = 2 * (-1 : ℝ) ^ (k : ℕ)) :
    ∀ E : ℝ, a ⟨0, by omega⟩ < E → -2 < discriminantReal L v E := by
  intro E hE
  let rMinus : Fin L → ℝ := fun k ↦ if Even (k : ℕ) then a k else b k
  have hrMinus_le : ∀ k : Fin L, rMinus k ≤ a ⟨0, by omega⟩ := fun k ↦ by
    dsimp only [rMinus]; by_cases hk0 : (k : ℕ) = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simp
    · have hlt_a0 := band_lt_of_lt a b (fun m ↦ (hab m).le) hsep
        (show (⟨0, by omega⟩ : Fin L) < k from Nat.pos_of_ne_zero hk0)
      split_ifs; exacts [((hab k).trans hlt_a0).le, hlt_a0.le]
  have hrMinus_mono : StrictAnti rMinus := fun k₁ k₂ hk ↦ by
    have h2 : rMinus k₂ ≤ b k₂ := by dsimp [rMinus]; split_ifs <;> first | rfl | exact (hab k₂).le
    have h1 : a k₁ ≤ rMinus k₁ := by dsimp [rMinus]; split_ifs <;> first | rfl | exact (hab k₁).le
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le (band_lt_of_lt a b (fun m ↦ (hab m).le) hsep hk) h1)
  have hrMinus_root : ∀ k : Fin L, (discriminantRealPoly L v - Polynomial.C (-2)).IsRoot
      (rMinus k) := fun k ↦ by
    rw [Polynomial.IsRoot, eval_sub, eval_C, eval_discriminantRealPoly]
    dsimp only [rMinus]; split_ifs with hev
    · rw [(hvals k).1, hev.neg_one_pow]; norm_num
    · rw [(hvals k).2, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
  obtain ⟨hmM, hdM⟩ := monic_sub_C_props hL
    (monic_discriminantRealPoly hL v) (natDegree_discriminantRealPoly hL v) (-2)
  have hprod := monic_eq_prod_of_roots hmM hdM rMinus hrMinus_mono.injective hrMinus_root
  have hev_prod : discriminantReal L v E + 2 = ∏ k : Fin L, (E - rMinus k) := by
    simpa only [eval_sub, eval_C, sub_neg_eq_add, eval_discriminantRealPoly, eval_prod, eval_X]
      using congrArg (Polynomial.eval E) hprod
  have hpos : 0 < ∏ k : Fin L, (E - rMinus k) :=
    Finset.prod_pos fun k _ ↦ sub_pos.mpr ((hrMinus_le k).trans_lt hE)
  linarith

private lemma sparse_spectrum_real_bands_pos {L : ℕ} (hL : 2 ≤ L) {v : ℝ} (hv : 0 < v) :
    ∃ a b : Fin L → ℝ,
      (∀ k : Fin L, a k < b k) ∧
      (∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩) ∧
      (∀ k : ℕ, (hk0 : 1 ≤ k) → (hkL : k < L) → b ⟨k, hkL⟩ = betaRoot L k) ∧
      a ⟨L - 1, by omega⟩ ∈ Set.Ioo (-2 : ℝ) (betaRoot L (L - 1)) ∧
      (∀ k : Fin L, discriminantReal L v (a k) = -2 * (-1 : ℝ) ^ (k : ℕ) ∧
        discriminantReal L v (b k) = 2 * (-1 : ℝ) ^ (k : ℕ)) ∧
      spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k) ∧
      (∀ E : ℝ, a ⟨0, by omega⟩ < E → -2 < discriminantReal L v E) := by
  obtain ⟨a₀, b₀, ha₀_gt, ha₀_lt_b₀, ha₀_val, hb₀_val⟩ := exists_band_zero_pos hL hv
  let a : Fin L → ℝ := fun k ↦ if hk : (k : ℕ) = 0 then a₀ else
    (exists_band_left_interior (Nat.pos_of_ne_zero hk) k.isLt hv).choose
  let b : Fin L → ℝ := fun k ↦ if hk : (k : ℕ) = 0 then b₀ else betaRoot L k.1
  have ha_lt_b : ∀ k : Fin L, a k < b k := fun k ↦ by
    by_cases hk : (k : ℕ) = 0 <;> simp only [a, b, hk, ↓reduceDIte]
    · exact ha₀_lt_b₀
    · exact (exists_band_left_interior (Nat.pos_of_ne_zero hk) k.isLt hv).choose_spec.1.2
  have hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩ := fun k hk ↦ by
    simp only [a, b, Nat.succ_ne_zero k, ↓reduceDIte]; by_cases hk0 : k = 0
    · subst hk0; simp [ha₀_gt]
    · simp only [hk0, ↓reduceDIte]; simpa [hk] using (exists_band_left_interior
        (Nat.pos_of_ne_zero hk0) (by omega : k < L) hv).choose_spec.1.1
  have hb_eq : ∀ k (hk0 : 1 ≤ k) (hkL : k < L), b ⟨k, hkL⟩ = betaRoot L k :=
    fun k hk0 hkL ↦ by dsimp [b]; simp [show k ≠ 0 by omega]
  have ha_last : a ⟨L - 1, by omega⟩ ∈ Set.Ioo (-2 : ℝ) (betaRoot L (L - 1)) := by
    have hnz : L - 1 ≠ 0 := by omega
    simp only [a, hnz, ↓reduceDIte]; simpa [show ¬ (L - 1 + 1 < L) by omega] using
      (exists_band_left_interior (Nat.pos_of_ne_zero hnz) (by omega : L - 1 < L) hv).choose_spec.1
  have hvals : ∀ k : Fin L, discriminantReal L v (a k) = -2 * (-1 : ℝ) ^ (k : ℕ) ∧
      discriminantReal L v (b k) = 2 * (-1 : ℝ) ^ (k : ℕ) := fun k ↦ by
    by_cases hk : (k : ℕ) = 0
    · simp [a, b, hk, ha₀_val, hb₀_val]
    · simp only [a, b, hk, ↓reduceDIte]
      exact ⟨(exists_band_left_interior (Nat.pos_of_ne_zero hk) k.isLt hv).choose_spec.2,
        discriminantReal_betaRoot (Nat.pos_of_ne_zero hk) k.isLt v⟩
  have hspec_eq : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k) := by
    let x : Fin L → ℝ := fun i ↦ a (Fin.rev i)
    let y : Fin L → ℝ := fun i ↦ b (Fin.rev i)
    have hsep_xy : ∀ i : ℕ, (hi : i + 1 < L) → y ⟨i, by omega⟩ < x ⟨i + 1, hi⟩ := fun i hi ↦ by
      dsimp [x, y]; rw [fin_rev_mk (by omega : i < L), fin_rev_mk hi]
      have hsep' := hsep (L - 1 - (i + 1)) (by omega)
      rwa [show (⟨L - 1 - (i + 1) + 1, by omega⟩ : Fin L) = ⟨L - 1 - i, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hsep'
    have hval_xy : ∀ i : Fin L, (discriminantRealPoly L v).eval (x i) = 2 ∨
        (discriminantRealPoly L v).eval (x i) = -2 := fun i ↦ by
      rw [eval_discriminantRealPoly, (hvals (Fin.rev i)).1]
      rcases neg_one_pow_eq_or ℝ (Fin.rev i : ℕ) with h | h
      · right; rw [h]; norm_num
      · left; rw [h]; norm_num
    have hflip_xy : ∀ i : Fin L, (discriminantRealPoly L v).eval (y i) =
        -(discriminantRealPoly L v).eval (x i) := fun i ↦ by
      simp only [eval_discriminantRealPoly, x, y, (hvals (Fin.rev i)).1, (hvals (Fin.rev i)).2]
      ring
    have hpoly := poly_band_decomposition (by omega : 1 ≤ L)
      (monic_discriminantRealPoly (by omega) v) (natDegree_discriminantRealPoly (by omega) v)
      x y (fun i ↦ ha_lt_b (Fin.rev i)) hsep_xy hval_xy hflip_xy
    ext E; rw [mem_spectrum_real_sparseSchrodinger_iff (by omega), ← eval_discriminantRealPoly]
    change E ∈ {E : ℝ | (discriminantRealPoly L v).eval E ∈ Set.Icc (-2 : ℝ) 2} ↔ _
    rw [hpoly]; simp only [Set.mem_iUnion, x, y]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.rev j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.rev j, by simpa using hj⟩⟩
  exact ⟨a, b, ha_lt_b, hsep, hb_eq, ha_last, hvals, hspec_eq,
    discriminantReal_gt_neg_two_of_gt_a0 (by omega) v a b ha_lt_b hsep hvals⟩

/-- **Real Spectral Band Structure (`thm:realstructure`)**: for $1 \le L$ and any nonzero real
coupling $v \in \mathbb{R} \setminus \{0\}$, the real spectrum $\sigma_{\mathbb{R}}(H)$ is the
union of exactly $L$ pairwise disjoint nondegenerate closed intervals $[a_k, b_k]$ ordered
right-to-left ($b_{k+1} < a_k$). For $L \ge 2$, the interior endpoints are $\beta_k$ (right
endpoints for $v > 0$, left endpoints for $v < 0$). -/
theorem sparse_spectrum_real_eq_iUnion_bands {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : v ≠ 0) :
    ∃ a b : Fin L → ℝ,
      (∀ k : Fin L, a k < b k) ∧
      (∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩) ∧
      spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k) ∧
      (2 ≤ L → 0 < v →
        (∀ k : ℕ, (hk0 : 1 ≤ k) → (hkL : k < L) → b ⟨k, hkL⟩ = betaRoot L k) ∧
        a ⟨L - 1, by omega⟩ ∈ Set.Ioo (-2 : ℝ) (betaRoot L (L - 1))) ∧
      (2 ≤ L → v < 0 →
        (∀ k : ℕ, (hkL : k + 1 < L) → a ⟨k, by omega⟩ = betaRoot L (k + 1)) ∧
        b ⟨L - 1, by omega⟩ < betaRoot L (L - 1)) := by
  by_cases hL1 : L = 1
  · subst hL1
    refine ⟨fun _ ↦ v - 2, fun _ ↦ v + 2, fun _ ↦ by linarith, fun k hk ↦ by omega, ?_,
      fun h ↦ by omega, fun h ↦ by omega⟩
    ext E; rw [mem_spectrum_real_sparseSchrodinger_iff le_rfl, discriminantReal_one]
    simp only [Set.mem_Icc, Set.mem_iUnion]
    exact ⟨fun _ ↦ ⟨0, by linarith, by linarith⟩, fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · have hL2 : 2 ≤ L := by omega
    rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
    · obtain ⟨a', b', hab', hsep', hb'_eq, _, _, hspec', _⟩ :=
        sparse_spectrum_real_bands_pos hL2 (neg_pos.mpr hv_neg)
      let a : Fin L → ℝ := fun k ↦ -b' (Fin.rev k)
      let b : Fin L → ℝ := fun k ↦ -a' (Fin.rev k)
      obtain ⟨_, href_sep, href_spec⟩ := reflect_bands_props hL (fun k ↦ (hab' k).le) hsep' hspec'
      rw [neg_neg] at href_spec
      refine ⟨a, b, fun k ↦ by dsimp [a, b]; linarith [hab' (Fin.rev k)], href_sep, href_spec,
        fun _ hpos ↦ by linarith, fun _ _ ↦ ⟨?_, ?_⟩⟩
      · intro k hkL; dsimp only [a]
        rw [fin_rev_mk (by omega : k < L), hb'_eq (L - 1 - k) (by omega) (by omega),
          show L - 1 - k = L - (k + 1) by omega, betaRoot_sub_eq_neg hL (by omega), neg_neg]
      · dsimp only [b]; rw [fin_rev_last hL]
        have hlt1 : betaRoot L 1 < a' ⟨0, by omega⟩ := by
          simpa [hb'_eq 1 (by omega) hL2] using hsep' 0 hL2
        rw [betaRoot_sub_eq_neg hL (by omega : 1 ≤ L)]; linarith
    · obtain ⟨a, b, hab, hsep, hb_eq, ha_last, _, hspec, _⟩ :=
        sparse_spectrum_real_bands_pos hL2 hv_pos
      exact ⟨a, b, hab, hsep, hspec, fun _ _ ↦ ⟨hb_eq, ha_last⟩, fun _ hneg ↦ by linarith⟩

/-! ### 5. Band Location (`cor:bandlocation`) — Erratum 4 Disproofs and Repair -/

private lemma iUnion_fin_one (s : Fin 1 → Set ℝ) : (⋃ k : Fin 1, s k) = s 0 := by ext x; simp
private lemma iUnion_fin_two (s : Fin 2 → Set ℝ) : (⋃ k : Fin 2, s k) = s 0 ∪ s 1 := by
  ext x; simp [Fin.exists_fin_two]

/-- Exact real spectrum for $L = 1$ and any real coupling $v \in \mathbb{R}$:
$\sigma_{\mathbb{R}}(H) = [v - 2, v + 2]$. -/
theorem band_location_L1 (v : ℝ) :
    spectrum ℝ (sparseSchrodinger 1 (v : ℂ)) = Set.Icc (v - 2) (v + 2) ∧
      ((2 : ℝ) ∈ Set.Icc (v - 2) (v + 2) ↔ 0 ≤ v ∧ v ≤ 4) ∧
      ((-2 : ℝ) ∈ Set.Icc (v - 2) (v + 2) ↔ -4 ≤ v ∧ v ≤ 0) ∧
      ((Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (v - 2) (v + 2)).Nonempty ↔ -4 ≤ v ∧ v ≤ 4) := by
  have hspec : spectrum ℝ (sparseSchrodinger 1 (v : ℂ)) = Set.Icc (v - 2) (v + 2) := by
    ext E; rw [mem_spectrum_real_sparseSchrodinger_iff le_rfl, discriminantReal_one]
    simp only [Set.mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  refine ⟨hspec, ?_, ?_, ?_⟩
  · simp only [Set.mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · simp only [Set.mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · exact ⟨fun ⟨x, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦
      ⟨max (-2) (v - 2), ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩,
        ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩⟩⟩

/-- Disproof of the literal `cor:bandlocation` at $L = 1, v = -1$:
$\sigma_{\mathbb{R}}(H) = [-3, 1]$ meets $[-2, 2]$, yet $v = -1 \notin [0, 4]$. -/
theorem cor_bandlocation_literal_L1_false :
    spectrum ℝ (sparseSchrodinger 1 (-1 : ℂ)) = Set.Icc (-3) 1 ∧
      (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (-3) 1).Nonempty ∧
      ¬ (0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 4 / (1 : ℝ)) := by
  have h1 := (band_location_L1 (-1)).1; norm_num at h1
  exact ⟨by simpa using h1,
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩

private lemma lt_band_zero_of_disc_lt {L : ℕ} (hL : 1 ≤ L) {v : ℝ}
    (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hspec : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k))
    (hgt : ∀ E : ℝ, a ⟨0, hL⟩ < E → -2 < discriminantReal L v E)
    {E₀ : ℝ} (hE₀ : discriminantReal L v E₀ < -2) : E₀ < a ⟨0, hL⟩ := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hm : a ⟨0, hL⟩ ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) :=
      hspec ▸ Set.mem_iUnion.mpr ⟨⟨0, hL⟩, le_rfl, hab _⟩
    rw [mem_spectrum_real_sparseSchrodinger_iff hL] at hm; linarith [hm.1]
  · exact absurd (hgt E₀ hlt) (not_lt.mpr hE₀.le)

private lemma band_location_pos_core {L : ℕ} (hL : 2 ≤ L) {u : ℝ} (hu : 0 < u)
    (c d : Fin L → ℝ) (hcd : ∀ k, c k ≤ d k)
    (hsep_cd : ∀ k (hk : k + 1 < L), d ⟨k + 1, hk⟩ < c ⟨k, by omega⟩)
    (hspec_cd : spectrum ℝ (sparseSchrodinger L (u : ℂ)) = ⋃ k : Fin L, Set.Icc (c k) (d k)) :
    ((2 : ℝ) ∈ Set.Icc (c ⟨0, by omega⟩) (d ⟨0, by omega⟩) ↔ u ≤ 4 / (L : ℝ)) ∧
    ((Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (c ⟨0, by omega⟩) (d ⟨0, by omega⟩)).Nonempty ↔
      u ≤ 4 / (L : ℝ)) ∧
    (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (c ⟨L - 1, by omega⟩) (d ⟨L - 1, by omega⟩)).Nonempty := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨a₀, b₀, ha₀b₀, hsep₀, hb₀_eq, _, _, hspec₀, hgt₀⟩ := sparse_spectrum_real_bands_pos hL hu
  obtain ⟨ha_eq, hb_eq⟩ := spectral_bands_unique a₀ b₀ c d (fun k ↦ (ha₀b₀ k).le) hsep₀ hcd
    hsep_cd (hspec₀.symm.trans hspec_cd)
  rw [ha_eq, hb_eq]
  have hb1_lt2 : b₀ ⟨1, by omega⟩ < 2 := by
    rw [hb₀_eq 1 (by omega) hL]; exact (betaRoot_mem_Ioo (by omega) hL).2
  have h2_mem : (2 : ℝ) ∈ Set.Icc (a₀ ⟨0, by omega⟩) (b₀ ⟨0, by omega⟩) ↔ u ≤ 4 / (L : ℝ) := by
    have h2_eq : (2 : ℝ) ∈ Set.Icc (a₀ ⟨0, by omega⟩) (b₀ ⟨0, by omega⟩) ↔
        (2 : ℝ) ∈ spectrum ℝ (sparseSchrodinger L (u : ℂ)) := by
      rw [hspec₀, Set.mem_iUnion]; refine ⟨fun h ↦ ⟨⟨0, by omega⟩, h⟩, ?_⟩
      rintro ⟨k, hk⟩; rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · exact (Fin.ext hk0 : k = ⟨0, by omega⟩) ▸ hk
      · linarith [hk.2, (band_right_antitone a₀ b₀ (fun m ↦ (ha₀b₀ m).le) hsep₀ hkpos).trans_lt
          hb1_lt2]
    rw [h2_eq, mem_spectrum_real_sparseSchrodinger_iff (by omega),
      discriminantReal_two_eq (by omega)]
    refine ⟨fun ⟨_, h2⟩ ↦ (le_div_iff₀ hLpos).mpr (by linarith), fun hle ↦ ?_⟩
    have hmul : (L : ℝ) * u ≤ 4 := by rw [mul_comm]; exact (le_div_iff₀ hLpos).mp hle
    exact ⟨by linarith, by linarith [mul_nonneg hLpos.le hu.le]⟩
  have hinter_0 : (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a₀ ⟨0, by omega⟩) (b₀ ⟨0, by omega⟩)).Nonempty ↔
      u ≤ 4 / (L : ℝ) := by
    refine ⟨?_, fun hle ↦ ⟨2, ⟨by norm_num, le_rfl⟩, h2_mem.mpr hle⟩⟩
    rintro ⟨x, ⟨_, hx2⟩, hxa, _⟩; by_contra! hgt
    have hd2 : discriminantReal L u 2 < -2 := by
      rw [discriminantReal_two_eq (by omega)]
      linarith [show 4 < (L : ℝ) * u by rw [mul_comm]; exact (div_lt_iff₀ hLpos).mp hgt]
    exact absurd ((lt_band_zero_of_disc_lt (by omega) a₀ b₀ (fun k ↦ (ha₀b₀ k).le) hspec₀ hgt₀
      hd2).trans_le hxa) (not_lt.mpr hx2)
  have hβ_mem := betaRoot_mem_Ioo (L := L) (k := L - 1) (by omega) (by omega)
  exact ⟨h2_mem, hinter_0, ⟨b₀ ⟨L - 1, by omega⟩,
    by rw [hb₀_eq (L - 1) (by omega) (by omega)]; exact ⟨hβ_mem.1.le, hβ_mem.2.le⟩,
    (ha₀b₀ _).le, le_rfl⟩⟩

/-- Repaired band-location characterization (`cor:bandlocation`) for $2 \le L$ and $v \ne 0$:
for the unique right-to-left $L$-band decomposition $\sigma_{\mathbb{R}}(H) = \bigcup_{k=0}^{L-1}
[a_k, b_k]$, we have $2 \in [a_0, b_0] \iff 0 < v \le 4/L$,
$[-2, 2] \cap [a_0, b_0] \ne \emptyset \iff v \le 4/L$,
$-2 \in [a_{L-1}, b_{L-1}] \iff -4/L \le v < 0$, and
$[-2, 2] \cap [a_{L-1}, b_{L-1}] \ne \emptyset \iff -4/L \le v$. -/
theorem band_location_repaired {L : ℕ} (hL : 2 ≤ L) {v : ℝ} (hv : v ≠ 0)
    (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hspec : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k)) :
    ((2 : ℝ) ∈ Set.Icc (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) ↔ 0 < v ∧ v ≤ 4 / (L : ℝ)) ∧
    ((Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a ⟨0, by omega⟩) (b ⟨0, by omega⟩)).Nonempty ↔
      v ≤ 4 / (L : ℝ)) ∧
    ((-2 : ℝ) ∈ Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩) ↔
      -4 / (L : ℝ) ≤ v ∧ v < 0) ∧
    ((Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩)).Nonempty ↔
      -4 / (L : ℝ) ≤ v) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : 1 ≤ L := by omega
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · let a' : Fin L → ℝ := fun k ↦ -b (Fin.rev k); let b' : Fin L → ℝ := fun k ↦ -a (Fin.rev k)
    obtain ⟨ha'b', hsep', hspec'⟩ := reflect_bands_props hL1 hab hsep hspec
    obtain ⟨hm2', hint0', hintLast'⟩ :=
      band_location_pos_core hL (neg_pos.mpr hv_neg) a' b' ha'b' hsep' hspec'
    have ha'0 : a' ⟨0, by omega⟩ = -b ⟨L - 1, by omega⟩ := by dsimp [a']; rw [fin_rev_zero hL1]
    have hb'0 : b' ⟨0, by omega⟩ = -a ⟨L - 1, by omega⟩ := by dsimp [b']; rw [fin_rev_zero hL1]
    have hm2 : (-2 : ℝ) ∈ Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩) ↔
        -4 / (L : ℝ) ≤ v ∧ v < 0 := by
      trans (2 : ℝ) ∈ Set.Icc (a' ⟨0, by omega⟩) (b' ⟨0, by omega⟩)
      · rw [ha'0, hb'0]; simp only [Set.mem_Icc]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
      · rw [hm2', neg_div]; exact ⟨fun h ↦ ⟨by linarith, hv_neg⟩, fun h ↦ by linarith [h.1]⟩
    have hint0 : (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a ⟨0, by omega⟩) (b ⟨0, by omega⟩)).Nonempty ↔
        v ≤ 4 / (L : ℝ) := by
      refine ⟨fun _ ↦ by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hLpos], fun _ ↦ ?_⟩
      obtain ⟨x, ⟨_, _⟩, hx3, hx4⟩ := hintLast'
      simp only [a', b', fin_rev_last hL1] at hx3 hx4
      exact ⟨-x, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hintLast : (Set.Icc (-2 : ℝ) 2 ∩
        Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩)).Nonempty ↔ -4 / (L : ℝ) ≤ v := by
      trans (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a' ⟨0, by omega⟩) (b' ⟨0, by omega⟩)).Nonempty
      · rw [ha'0, hb'0]; constructor <;> rintro ⟨x, ⟨_, _⟩, _, _⟩ <;>
          exact ⟨-x, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rw [hint0', neg_div]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    refine ⟨⟨fun h2 ↦ ?_, fun ⟨hpos, _⟩ ↦ by linarith⟩, hint0, hm2, hintLast⟩
    have h2' : (2 : ℝ) ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) :=
      hspec ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, h2⟩
    rw [mem_spectrum_real_sparseSchrodinger_iff hL1, discriminantReal_two_eq hL1] at h2'
    linarith [h2'.2, mul_neg_of_pos_of_neg hLpos hv_neg]
  · obtain ⟨h2, hint0, hintLast⟩ := band_location_pos_core hL hv_pos a b hab hsep hspec
    have hv_ge : -4 / (L : ℝ) ≤ v := by
      linarith [div_neg_of_neg_of_pos (by norm_num : (-4 : ℝ) < 0) hLpos]
    refine ⟨by rw [h2]; exact ⟨fun hle ↦ ⟨hv_pos, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩, hint0,
      ⟨fun hm2 ↦ ?_, fun ⟨_, hneg⟩ ↦ by linarith⟩, ⟨fun _ ↦ hv_ge, fun _ ↦ hintLast⟩⟩
    have hm2' : (-2 : ℝ) ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) :=
      hspec ▸ Set.mem_iUnion.mpr ⟨⟨L - 1, by omega⟩, hm2⟩
    rw [neg_mem_spectrum_real_iff hL1, show -(-2 : ℝ) = 2 by norm_num,
      mem_spectrum_real_sparseSchrodinger_iff hL1, discriminantReal_two_eq hL1] at hm2'
    linarith [hm2'.2, mul_neg_of_pos_of_neg hLpos (neg_neg_of_pos hv_pos)]

/-- Disproof of the literal right-band claim in `cor:bandlocation` at $L = 2, v = -5$:
for the unique 2-band decomposition, $[-2, 2] \cap [a_0, b_0] \ne \emptyset$, yet
$v = -5 \notin [0, 4/2]$. -/
theorem cor_bandlocation_literal_L2_false :
    (∃ a b : Fin 2 → ℝ, (∀ k : Fin 2, a k < b k) ∧ b 1 < a 0 ∧
      spectrum ℝ (sparseSchrodinger 2 (-5 : ℂ)) =
        Set.Icc (a 0) (b 0) ∪ Set.Icc (a 1) (b 1)) ∧
    (∀ a b : Fin 2 → ℝ, (∀ k : Fin 2, a k < b k) → b 1 < a 0 →
      spectrum ℝ (sparseSchrodinger 2 (-5 : ℂ)) =
        Set.Icc (a 0) (b 0) ∪ Set.Icc (a 1) (b 1) →
      (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a 0) (b 0)).Nonempty ∧
        ¬ (0 ≤ (-5 : ℝ) ∧ (-5 : ℝ) ≤ 4 / (2 : ℝ))) := by
  have h5 : ((-5 : ℝ) : ℂ) = (-5 : ℂ) := by push_cast; rfl
  refine ⟨?_, fun a b hab hsep hspec ↦ ?_⟩
  · obtain ⟨a, b, hab, hsep, hspec, _, _⟩ :=
      sparse_spectrum_real_eq_iUnion_bands (L := 2) (by omega) (v := -5) (by norm_num)
    exact ⟨a, b, hab, hsep 0 (by omega), by rw [← h5, hspec, iUnion_fin_two]⟩
  · obtain ⟨_, hint0, _, _⟩ := band_location_repaired (L := 2) le_rfl (v := -5) (by norm_num)
      a b (fun k ↦ (hab k).le) (fun k hk ↦ by obtain rfl : k = 0 := (by omega); simpa using hsep)
      (by rw [h5, hspec, iUnion_fin_two])
    exact ⟨hint0.mpr (by norm_num), by norm_num⟩

/-- Disproof of the literal left-band claim in `cor:bandlocation` at $L = 2, v = 5$:
for the unique 2-band decomposition, $[-2, 2] \cap [a_1, b_1] \ne \emptyset$, yet
$v = 5 \notin [-4/2, 0]$. -/
theorem cor_bandlocation_literal_left_L2_false :
    (∃ a b : Fin 2 → ℝ, (∀ k : Fin 2, a k < b k) ∧ b 1 < a 0 ∧
      spectrum ℝ (sparseSchrodinger 2 (5 : ℂ)) =
        Set.Icc (a 0) (b 0) ∪ Set.Icc (a 1) (b 1)) ∧
    (∀ a b : Fin 2 → ℝ, (∀ k : Fin 2, a k < b k) → b 1 < a 0 →
      spectrum ℝ (sparseSchrodinger 2 (5 : ℂ)) =
        Set.Icc (a 0) (b 0) ∪ Set.Icc (a 1) (b 1) →
      (Set.Icc (-2 : ℝ) 2 ∩ Set.Icc (a 1) (b 1)).Nonempty ∧
        ¬ (-4 / (2 : ℝ) ≤ (5 : ℝ) ∧ (5 : ℝ) ≤ 0)) := by
  have h5 : ((5 : ℝ) : ℂ) = (5 : ℂ) := by push_cast; rfl
  refine ⟨?_, fun a b hab hsep hspec ↦ ?_⟩
  · obtain ⟨a, b, hab, hsep, hspec, _, _⟩ :=
      sparse_spectrum_real_eq_iUnion_bands (L := 2) (by omega) (v := 5) (by norm_num)
    exact ⟨a, b, hab, hsep 0 (by omega), by rw [← h5, hspec, iUnion_fin_two]⟩
  · obtain ⟨_, _, _, hint1⟩ := band_location_repaired (L := 2) le_rfl (v := 5) (by norm_num)
      a b (fun k ↦ (hab k).le) (fun k hk ↦ by obtain rfl : k = 0 := (by omega); simpa using hsep)
      (by rw [h5, hspec, iUnion_fin_two])
    exact ⟨hint1.mpr (by norm_num), by norm_num⟩

private lemma band_location_outside_pos {L : ℕ} (hL : 2 ≤ L) {u : ℝ} (hu : 4 / (L : ℝ) < u)
    (c d : Fin L → ℝ) (hcd : ∀ k, c k ≤ d k)
    (hsep_cd : ∀ k (hk : k + 1 < L), d ⟨k + 1, hk⟩ < c ⟨k, by omega⟩)
    (hspec_cd : spectrum ℝ (sparseSchrodinger L (u : ℂ)) = ⋃ k : Fin L, Set.Icc (c k) (d k)) :
    Set.Icc (c ⟨0, by omega⟩) (d ⟨0, by omega⟩) ⊆ Set.Ioi 2 ∧
    (∀ k : Fin L, k ≠ ⟨0, by omega⟩ → Set.Icc (c k) (d k) ⊆ Set.Icc (-2 : ℝ) 2) ∧
    spectrum ℝ (sparseSchrodinger L (u : ℂ)) \ Set.Icc (-2 : ℝ) 2 =
      Set.Icc (c ⟨0, by omega⟩) (d ⟨0, by omega⟩) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨a₀, b₀, ha₀b₀, hsep₀, hb₀_eq, ha₀_last, _, hspec₀, hgt₀⟩ :=
    sparse_spectrum_real_bands_pos hL (lt_trans (div_pos (by norm_num) hLpos) hu)
  obtain ⟨ha_eq, hb_eq⟩ := spectral_bands_unique a₀ b₀ c d (fun k ↦ (ha₀b₀ k).le) hsep₀ hcd
    hsep_cd (hspec₀.symm.trans hspec_cd)
  rw [ha_eq, hb_eq]
  have hd2 : discriminantReal L u 2 < -2 := by
    rw [discriminantReal_two_eq (by omega)]
    linarith [show 4 < (L : ℝ) * u by rw [mul_comm]; exact (div_lt_iff₀ hLpos).mp hu]
  have h0_sub : Set.Icc (a₀ ⟨0, by omega⟩) (b₀ ⟨0, by omega⟩) ⊆ Set.Ioi 2 := fun _ hx ↦
    (lt_band_zero_of_disc_lt (by omega) a₀ b₀ (fun k ↦ (ha₀b₀ k).le) hspec₀ hgt₀ hd2).trans_le hx.1
  have hrest_sub : ∀ k : Fin L, k ≠ ⟨0, by omega⟩ →
      Set.Icc (a₀ k) (b₀ k) ⊆ Set.Icc (-2 : ℝ) 2 := fun k hk0 _ hx ↦ by
    have hk_pos : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    have ha_ge := band_left_antitone a₀ b₀ (fun m ↦ (ha₀b₀ m).le) hsep₀
      (Fin.le_def.mpr (Nat.le_pred_of_lt k.isLt) : k ≤ ⟨L - 1, by omega⟩)
    have hb_le := band_right_antitone a₀ b₀ (fun m ↦ (ha₀b₀ m).le) hsep₀
      (Fin.le_def.mpr hk_pos : ⟨1, by omega⟩ ≤ k)
    have hβ1_lt2 : b₀ ⟨1, by omega⟩ < 2 := by
      rw [hb₀_eq 1 (by omega) hL]; exact (betaRoot_mem_Ioo (by omega) hL).2
    exact ⟨ha₀_last.1.le.trans (ha_ge.trans hx.1), hx.2.trans (hb_le.trans hβ1_lt2.le)⟩
  refine ⟨h0_sub, hrest_sub, ?_⟩
  rw [hspec₀]; ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_Icc]
  refine ⟨fun ⟨⟨k, hk⟩, hnot⟩ ↦ ?_, fun hx ↦ ⟨⟨⟨0, by omega⟩, hx⟩, fun hIcc ↦ by
    linarith [hIcc.2, show 2 < x from h0_sub hx]⟩⟩
  by_cases hk0 : k = ⟨0, by omega⟩
  · exact hk0 ▸ hk
  · exact absurd (hrest_sub k hk0 hk) hnot

/-- Outer-band isolation (Remark L691): when $2 \le L$ and $|v| > 4/L$, exactly one spectral
band lies outside $[-2, 2]$ ($[a_0, b_0] \subseteq (2, \infty)$ if $v > 0$, or
$[a_{L-1}, b_{L-1}] \subseteq (-\infty, -2)$ if $v < 0$), and the remaining $L - 1$ bands lie
inside $[-2, 2]$. -/
theorem band_location_outside_of_abs_gt {L : ℕ} (hL : 2 ≤ L) {v : ℝ}
    (hv : 4 / (L : ℝ) < |v|) (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hspec : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k)) :
    (0 < v →
      Set.Icc (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) ⊆ Set.Ioi 2 ∧
      (∀ k : Fin L, k ≠ ⟨0, by omega⟩ → Set.Icc (a k) (b k) ⊆ Set.Icc (-2 : ℝ) 2) ∧
      spectrum ℝ (sparseSchrodinger L (v : ℂ)) \ Set.Icc (-2 : ℝ) 2 =
        Set.Icc (a ⟨0, by omega⟩) (b ⟨0, by omega⟩)) ∧
    (v < 0 →
      Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩) ⊆ Set.Iio (-2) ∧
      (∀ k : Fin L, k ≠ ⟨L - 1, by omega⟩ → Set.Icc (a k) (b k) ⊆ Set.Icc (-2 : ℝ) 2) ∧
      spectrum ℝ (sparseSchrodinger L (v : ℂ)) \ Set.Icc (-2 : ℝ) 2 =
        Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩)) := by
  have hL1 : 1 ≤ L := by omega
  refine ⟨fun hv_pos ↦ ?_, fun hv_neg ↦ ?_⟩
  · rw [abs_of_pos hv_pos] at hv; exact band_location_outside_pos hL hv a b hab hsep hspec
  · rw [abs_of_neg hv_neg] at hv
    let a' : Fin L → ℝ := fun k ↦ -b (Fin.rev k); let b' : Fin L → ℝ := fun k ↦ -a (Fin.rev k)
    obtain ⟨ha'b', hsep', hspec'⟩ := reflect_bands_props hL1 hab hsep hspec
    obtain ⟨h0_sub', hrest_sub', _⟩ := band_location_outside_pos hL hv a' b' ha'b' hsep' hspec'
    have hrev0 : Fin.rev ⟨0, hL1⟩ = ⟨L - 1, by omega⟩ := fin_rev_zero hL1
    have hlast_sub : Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩) ⊆ Set.Iio (-2) :=
      fun x hx ↦ Set.mem_Iio.mpr <| lt_neg.mp <| Set.mem_Ioi.mp <| h0_sub' (a := -x) (by
        dsimp [a', b']; rw [hrev0]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have hrest_sub : ∀ k : Fin L, k ≠ ⟨L - 1, by omega⟩ →
        Set.Icc (a k) (b k) ⊆ Set.Icc (-2 : ℝ) 2 := fun k hk x hx ↦ by
      have hrev_ne : Fin.rev k ≠ ⟨0, hL1⟩ := fun heq ↦ hk <| by
        have h1 := congrArg Fin.rev heq; rw [Fin.rev_rev, hrev0] at h1; exact h1
      have hIcc := hrest_sub' (Fin.rev k) hrev_ne (a := -x)
        (by dsimp [a', b']; rw [Fin.rev_rev]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      exact ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩
    refine ⟨hlast_sub, hrest_sub, ?_⟩
    rw [hspec]; ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ⟨⟨k, hk⟩, hnot⟩ ↦ ?_, fun hx ↦ ⟨⟨⟨L - 1, by omega⟩, hx⟩, fun hIcc ↦ by
      linarith [hIcc.1, show x < -2 from hlast_sub hx]⟩⟩
    by_cases hkl : k = ⟨L - 1, by omega⟩
    · exact hkl ▸ hk
    · exact absurd (hrest_sub k hkl hk) hnot

/-! ### 6. Outer-Band Convergence Corollary (`eq:limit`, L695–720) -/

/-- The outer part of the real spectrum outside $[-2, 2]$:
$I_* = \sigma_{\mathbb{R}}(H) \setminus [-2, 2]$. -/
def outerBand (L : ℕ) (v : ℝ) : Set ℝ :=
  spectrum ℝ (sparseSchrodinger L (v : ℂ)) \ Set.Icc (-2 : ℝ) 2

/-- Definitional equality for `outerBand`. -/
lemma outerBand_def (L : ℕ) (v : ℝ) :
    outerBand L v = spectrum ℝ (sparseSchrodinger L (v : ℂ)) \ Set.Icc (-2 : ℝ) 2 := by rfl

/-- Membership characterization for `outerBand`. -/
@[simp, grind =] lemma mem_outerBand_iff (L : ℕ) (v E : ℝ) :
    E ∈ outerBand L v ↔ E ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)) ∧ ¬ (-2 ≤ E ∧ E ≤ 2) := by
  simp [outerBand_def]

private lemma outerBand_one_eq {v : ℝ} (hv : 4 < |v|) (a b : Fin 1 → ℝ) (hab : ∀ k, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < 1) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hspec : spectrum ℝ (sparseSchrodinger 1 (v : ℂ)) = ⋃ k : Fin 1, Set.Icc (a k) (b k)) :
    a 0 = v - 2 ∧ b 0 = v + 2 ∧ outerBand 1 v = Set.Icc (v - 2) (v + 2) ∧
      (outerBand 1 v).Nonempty := by
  have h1 := (band_location_L1 v).1
  obtain ⟨ha_eq, hb_eq⟩ := spectral_bands_unique (fun _ ↦ v - 2) (fun _ ↦ v + 2) a b
    (fun _ ↦ by linarith) (fun _ hk ↦ by omega) hab hsep
    (by rw [iUnion_fin_one, iUnion_fin_one, ← h1, hspec, iUnion_fin_one])
  have hout : outerBand 1 v = Set.Icc (v - 2) (v + 2) := by
    rw [outerBand_def, h1]; ext x; simp only [Set.mem_sdiff, Set.mem_Icc]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hx2 ↦ ?_⟩⟩
    rcases lt_or_gt_of_ne (abs_pos.mp (by linarith : 0 < |v|)) with hv_neg | hv_pos
    · rw [abs_of_neg hv_neg] at hv; linarith [hx2.1]
    · rw [abs_of_pos hv_pos] at hv; linarith [hx2.2]
  exact ⟨by simp [ha_eq], by simp [hb_eq], hout, hout ▸ ⟨v - 2, by linarith, by linarith⟩⟩

/-- When $1 \le L$ and $v > 4/L$, the outer band coincides with the rightmost band $[a_0, b_0]$
and lies strictly inside $(2, \infty)$. -/
theorem outerBand_eq_band_zero_of_gt {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 4 / (L : ℝ) < v)
    (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hspec : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k)) :
    outerBand L v = Set.Icc (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) ∧
      (outerBand L v).Nonempty ∧ outerBand L v ⊆ Set.Ioi 2 := by
  by_cases hL1 : L = 1
  · subst hL1
    obtain ⟨ha0, hb0, hout, hne⟩ := outerBand_one_eq
      (by rw [abs_of_pos (by linarith : 0 < v)]; simpa using hv) a b hab hsep hspec
    rw [show (⟨0, hL⟩ : Fin 1) = 0 from rfl, ha0, hb0]
    exact ⟨hout, hne, fun _ hx ↦ (by linarith : (2 : ℝ) < v - 2).trans_le (hout ▸ hx).1⟩
  · have hv_pos : 0 < v := lt_trans (div_pos (by norm_num) (Nat.cast_pos.mpr hL)) hv
    obtain ⟨h0_sub, _, hdiff⟩ := (band_location_outside_of_abs_gt (by omega)
      (by rwa [abs_of_pos hv_pos]) a b hab hsep hspec).1 hv_pos
    rw [← outerBand_def] at hdiff
    exact ⟨hdiff, hdiff ▸ ⟨a ⟨0, by omega⟩, le_rfl, hab _⟩, hdiff ▸ h0_sub⟩

/-- When $1 \le L$ and $v < -4/L$, the outer band coincides with the leftmost band
$[a_{L-1}, b_{L-1}]$ and lies strictly inside $(-\infty, -2)$. -/
theorem outerBand_eq_band_last_of_lt {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : v < -4 / (L : ℝ))
    (a b : Fin L → ℝ) (hab : ∀ k : Fin L, a k ≤ b k)
    (hsep : ∀ k : ℕ, (hk : k + 1 < L) → b ⟨k + 1, hk⟩ < a ⟨k, by omega⟩)
    (hspec : spectrum ℝ (sparseSchrodinger L (v : ℂ)) = ⋃ k : Fin L, Set.Icc (a k) (b k)) :
    outerBand L v = Set.Icc (a ⟨L - 1, by omega⟩) (b ⟨L - 1, by omega⟩) ∧
      (outerBand L v).Nonempty ∧ outerBand L v ⊆ Set.Iio (-2) := by
  by_cases hL1 : L = 1
  · subst hL1; have hm4 : v < -4 := by simpa using hv
    obtain ⟨ha0, hb0, hout, hne⟩ := outerBand_one_eq
      (by rw [abs_of_neg (by linarith)]; linarith) a b hab hsep hspec
    rw [show (⟨1 - 1, by omega⟩ : Fin 1) = 0 from rfl, ha0, hb0]
    exact ⟨hout, hne, fun _ hx ↦ (hout ▸ hx).2.trans_lt (by linarith)⟩
  · have hv_neg : v < 0 := lt_trans hv (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hL))
    have habs : 4 / (L : ℝ) < |v| := by rw [abs_of_neg hv_neg, neg_div] at *; linarith
    obtain ⟨hlast_sub, _, hdiff⟩ :=
      (band_location_outside_of_abs_gt (by omega) habs a b hab hsep hspec).2 hv_neg
    rw [← outerBand_def] at hdiff
    exact ⟨hdiff, hdiff ▸ ⟨a ⟨L - 1, by omega⟩, le_rfl, hab _⟩, hdiff ▸ hlast_sub⟩

/-- Whenever $1 \le L$ and $|v| > 4/L$, the outer spectral band is nonempty. -/
theorem outerBand_nonempty_of_abs_gt {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 4 / (L : ℝ) < |v|) :
    (outerBand L v).Nonempty := by
  have hv_ne : v ≠ 0 := abs_pos.mp ((div_pos (by norm_num) (Nat.cast_pos.mpr hL)).trans hv)
  obtain ⟨a, b, hab, hsep, hspec, _, _⟩ := sparse_spectrum_real_eq_iUnion_bands hL hv_ne
  rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
  · rw [abs_of_neg hv_neg] at hv
    exact (outerBand_eq_band_last_of_lt hL (by rw [neg_div]; linarith) a b
      (fun k ↦ (hab k).le) hsep hspec).2.1
  · rw [abs_of_pos hv_pos] at hv
    exact (outerBand_eq_band_zero_of_gt hL hv a b (fun k ↦ (hab k).le) hsep hspec).2.1

/-- For any $v \ne 0$, the outer spectral band `outerBand L v` is nonempty for all sufficiently
large $L$. -/
theorem outerBand_nonempty_eventually {v : ℝ} (hv : v ≠ 0) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → (outerBand L v).Nonempty := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 / |v|)
  refine ⟨max N0 1, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hL_gt : 4 / |v| < (L : ℝ) := hN0.trans_le (by exact_mod_cast le_trans (le_max_left _ _) hL)
  exact outerBand_nonempty_of_abs_gt hL1 ((div_lt_iff₀ (Nat.cast_pos.mpr hL1)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (abs_pos.mpr hv)).mp hL_gt))

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have h0 := monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) (fun t ↦ by
    rw [((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv]; linarith [Real.one_le_cosh t]) hx
  simp only [Pi.sub_apply, Real.sinh_zero, id_eq, sub_zero] at h0; linarith

private lemma sinh_one_lt_two : Real.sinh 1 < 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have hexp_half : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have hexp1 : Real.exp 1 < 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
  rw [Real.sinh_eq]; linarith [Real.exp_pos (-1)]

private lemma abs_sqrt_one_add_sq_sub_le (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have ha : 0 ≤ 1 + a ^ 2 := by positivity
  have hb : 0 ≤ 1 + b ^ 2 := by positivity
  refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ?_
  rw [sq_abs, sq_abs, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc 2, ← Real.sqrt_mul ha]
  have hcs : 1 + a * b ≤ Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by
    by_cases hnonneg : 0 ≤ 1 + a * b
    · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - b)])
    · exact (by linarith : 1 + a * b ≤ 0).trans (Real.sqrt_nonneg _)
  linarith

private lemma outerBand_xi_lower {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 0 < v)
    (hsinh_gt : 2 < Real.sinh ((L : ℝ) * Real.arsinh (v / 4))) {E : ℝ} (hE : E ∈ outerBand L v) :
    4 / (L : ℝ) < v ∧ 2 < E ∧ 2 * Real.cosh (Real.arsinh (v / 4)) < E := by
  let ξ₀ : ℝ := Real.arsinh (v / 4); let S₀ : ℝ := Real.sinh ((L : ℝ) * ξ₀)
  have hξ₀_le : ξ₀ ≤ v / 4 := Real.sinh_le_sinh.mp <| by
    rw [Real.sinh_arsinh]; exact self_le_sinh_of_nonneg (by positivity)
  have hLξ₀_gt1 : 1 < (L : ℝ) * ξ₀ := Real.sinh_lt_sinh.mp (sinh_one_lt_two.trans hsinh_gt)
  have h4L : 4 / (L : ℝ) < v := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    rw [div_lt_iff₀ hLpos]; linarith [hLξ₀_gt1.trans_le (mul_le_mul_of_nonneg_left hξ₀_le hLpos.le)]
  have hE_gt2 : 2 < E := by
    obtain ⟨a, b, hab, hsep, hspec, _, _⟩ := sparse_spectrum_real_eq_iUnion_bands hL hv.ne'
    exact (outerBand_eq_band_zero_of_gt hL h4L a b (fun k ↦ (hab k).le) hsep hspec).2.2 hE
  let E₀ : ℝ := 2 * Real.cosh ξ₀
  have hdisc_E₀ : discriminantReal L v E₀ < -2 := by
    have hsq : Real.cosh ((L : ℝ) * ξ₀) ^ 2 - S₀ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hC₀_lt : Real.cosh ((L : ℝ) * ξ₀) < 2 * S₀ - 1 := by
      nlinarith [Real.cosh_pos ((L : ℝ) * ξ₀)]
    rw [discriminantReal_eq_chebyshev hL, show E₀ / 2 = Real.cosh ξ₀ by simp [E₀],
      T_real_cosh_eq, U_real_cosh_eq _ (by rw [Real.sinh_arsinh]; positivity), Nat.cast_sub hL]
    push_cast; rw [show (((L : ℝ) - 1) + 1) * ξ₀ = (L : ℝ) * ξ₀ by ring, Real.sinh_arsinh]
    have hv4 : v * (S₀ / (v / 4)) = 4 * S₀ := by field_simp [hv.ne']
    rw [show Real.sinh ((L : ℝ) * ξ₀) = S₀ by rfl, hv4]; linarith
  refine ⟨h4L, hE_gt2, ?_⟩
  by_cases hL1 : L = 1
  · subst hL1; rw [discriminantReal_one] at hdisc_E₀
    have h1 := (band_location_L1 v).1; rw [outerBand_def, h1] at hE; linarith [hE.1.1]
  · obtain ⟨a, b, hab, hsep, _, _, _, hspec, hgt_a0⟩ :=
      sparse_spectrum_real_bands_pos (L := L) (by omega) hv
    rw [(outerBand_eq_band_zero_of_gt hL h4L a b (fun k ↦ (hab k).le) hsep hspec).1] at hE
    exact (lt_band_zero_of_disc_lt hL a b (fun k ↦ (hab k).le) hspec hgt_a0 hdisc_E₀).trans_le hE.1

/-- Quantitative uniform bound on the outer spectral band for $v > 0$ (`eq:limit`):
for $\xi_0 = \mathrm{arsinh}(v/4) > 0$, if $L \ge 1$ satisfies $\sinh(L\xi_0) > 2$ and
$2 / \sinh(L\xi_0) \le 1/2$, then every $E \in \text{`outerBand`} \; L \; v$ satisfies
$|E - \sqrt{4 + v^2}| \le \frac{4v}{\sinh(L\xi_0)}$. -/
theorem outerBand_uniform_bound_pos {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 0 < v)
    (hsinh_gt : 2 < Real.sinh ((L : ℝ) * Real.arsinh (v / 4)))
    (hdiv_le : 2 / Real.sinh ((L : ℝ) * Real.arsinh (v / 4)) ≤ 1 / 2)
    {E : ℝ} (hE : E ∈ outerBand L v) :
    |E - Real.sqrt (4 + v ^ 2)| ≤ 4 * v / Real.sinh ((L : ℝ) * Real.arsinh (v / 4)) := by
  let ξ₀ : ℝ := Real.arsinh (v / 4); let S₀ : ℝ := Real.sinh ((L : ℝ) * ξ₀)
  obtain ⟨_, hE_gt2, hE₀_lt_E⟩ := outerBand_xi_lower hL hv hsinh_gt hE
  let ξ : ℝ := Real.arcosh (E / 2)
  have hξ₀_pos : 0 < ξ₀ := Real.arsinh_pos_iff.mpr (by positivity)
  have hξ₀_lt_ξ : ξ₀ < ξ := by
    rw [← Real.arcosh_cosh hξ₀_pos.le]
    exact (Real.arcosh_lt_arcosh (Real.cosh_pos ξ₀) (by linarith)).mpr (by linarith)
  have hcosh_ξ : Real.cosh ξ = E / 2 := Real.cosh_arcosh (by linarith)
  let s : ℝ := Real.sinh ξ; have hs_pos : 0 < s := Real.sinh_pos_iff.mpr (hξ₀_pos.trans hξ₀_lt_ξ)
  let S : ℝ := Real.sinh ((L : ℝ) * ξ); have hS₀_pos : 0 < S₀ := lt_trans (by norm_num) hsinh_gt
  have hS₀_lt_S : S₀ < S := Real.sinh_lt_sinh.mpr
    (mul_lt_mul_of_pos_left hξ₀_lt_ξ (Nat.cast_pos.mpr hL))
  have hS_pos : 0 < S := hS₀_pos.trans hS₀_lt_S
  have hdisc_eq : discriminantReal L v E = 2 * Real.cosh ((L : ℝ) * ξ) - v * (S / s) := by
    rw [discriminantReal_eq_chebyshev hL, ← hcosh_ξ, T_real_cosh_eq,
      U_real_cosh_eq _ hs_pos.ne', Nat.cast_sub hL]
    push_cast; rw [show (((L : ℝ) - 1) + 1) * ξ = (L : ℝ) * ξ by ring]
  have hdisc_bd : |discriminantReal L v E| ≤ 2 :=
    abs_le.mpr ((mem_spectrum_real_sparseSchrodinger_iff hL v E).mp hE.1)
  have hsqS : (Real.cosh ((L : ℝ) * ξ) - S) * (Real.cosh ((L : ℝ) * ξ) + S) = 1 := by
    have := Real.cosh_sq_sub_sinh_sq ((L : ℝ) * ξ); dsimp [S]; linarith
  have hC_gt_S : S < Real.cosh ((L : ℝ) * ξ) := by
    have := Real.cosh_sq_sub_sinh_sq ((L : ℝ) * ξ); dsimp [S]
    nlinarith [Real.cosh_pos ((L : ℝ) * ξ)]
  have hC_sub_S : Real.cosh ((L : ℝ) * ξ) - S < 1 / (2 * S) := by
    rw [eq_one_div_of_mul_eq_one_left hsqS]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hcoth_eq : 2 * (Real.cosh ((L : ℝ) * ξ) / S - 1) =
      2 * (Real.cosh ((L : ℝ) * ξ) - S) / S := by field_simp [hS_pos.ne']
  have hcoth_pos : 0 < 2 * (Real.cosh ((L : ℝ) * ξ) / S - 1) := by
    rw [hcoth_eq]; exact div_pos (mul_pos two_pos (sub_pos.mpr hC_gt_S)) hS_pos
  have hcoth_lt : 2 * (Real.cosh ((L : ℝ) * ξ) / S - 1) < 1 / S ^ 2 := by
    rw [hcoth_eq, show 1 / S ^ 2 = 2 * (1 / (2 * S)) / S by field_simp [hS_pos.ne']]; gcongr
  have hv_div_eq : v / s - 2 =
      2 * (Real.cosh ((L : ℝ) * ξ) / S - 1) - discriminantReal L v E / S := by
    rw [hdisc_eq]; field_simp [hS_pos.ne', hs_pos.ne']; ring
  have hs_le_v : s ≤ v := (one_le_div hs_pos).mp <| by
    have := div_le_div_of_nonneg_right (abs_le.mp hdisc_bd).2 hS_pos.le
    have := (div_le_div_of_nonneg_left (by norm_num) hS₀_pos hS₀_lt_S.le).trans hdiv_le; linarith
  have herr_bd : |v / s - 2| ≤ 4 / S₀ := by
    have h1 : |2 * (Real.cosh ((L : ℝ) * ξ) / S - 1)| ≤ 2 / S :=
      (abs_of_pos hcoth_pos ▸ hcoth_lt.le).trans <| by
        rw [div_le_div_iff₀ (sq_pos_of_pos hS_pos) hS_pos]; nlinarith [hsinh_gt]
    have h2 : |discriminantReal L v E / S| ≤ 2 / S := by
      rw [abs_div, abs_of_pos hS_pos]; exact div_le_div_of_nonneg_right hdisc_bd hS_pos.le
    have h3 : |v / s - 2| ≤ 4 / S := by
      rw [hv_div_eq]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    exact h3.trans (div_le_div_of_nonneg_left (by norm_num) hS₀_pos hS₀_lt_S.le)
  have hE_eq : E = 2 * Real.sqrt (1 + s ^ 2) := by
    have hsq : Real.cosh ξ ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
    rw [show 1 + s ^ 2 = Real.cosh ξ ^ 2 by linarith, Real.sqrt_sq (Real.cosh_pos ξ).le,
      hcosh_ξ]; ring
  have hrt_v : Real.sqrt (4 + v ^ 2) = 2 * Real.sqrt (1 + (v / 2) ^ 2) := by
    rw [show 4 + v ^ 2 = 2 ^ 2 * (1 + (v / 2) ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  calc |E - Real.sqrt (4 + v ^ 2)|
      = 2 * |Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + (v / 2) ^ 2)| := by
        rw [hE_eq, hrt_v, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 2 * |s - v / 2| :=
        mul_le_mul_of_nonneg_left (abs_sqrt_one_add_sq_sub_le s (v / 2)) (by norm_num)
    _ = s * |v / s - 2| := by
        rw [show s * |v / s - 2| = |s * (v / s - 2)| by rw [abs_mul, abs_of_pos hs_pos],
          show 2 * |s - v / 2| = |2 * (s - v / 2)| by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
          show (2 : ℝ) * (s - v / 2) = -(s * (v / s - 2)) by field_simp [hs_pos.ne']; ring,
          abs_neg]
    _ ≤ v * (4 / S₀) := mul_le_mul hs_le_v herr_bd (abs_nonneg _) hv.le
    _ = 4 * v / S₀ := by ring

private lemma outerBand_uniform_tendsto_pos {u : ℝ} (hu : 0 < u) :
    ∀ ε > 0, ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
      (outerBand L u).Nonempty ∧ ∀ E ∈ outerBand L u, dist E (Real.sqrt (4 + u ^ 2)) < ε := by
  intro ε hε; let ξ₀ : ℝ := Real.arsinh (u / 4)
  have hξ₀_pos : 0 < ξ₀ := Real.arsinh_pos_iff.mpr (by positivity)
  have htend_sinh : Tendsto (fun L : ℕ ↦ Real.sinh ((L : ℝ) * ξ₀)) atTop atTop :=
    (tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun _ hx ↦ self_le_sinh_of_nonneg hx)
      tendsto_id).comp ((tendsto_natCast_atTop_atTop).atTop_mul_const hξ₀_pos)
  have hev : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ 4 / u < (L : ℝ) ∧
      4 < Real.sinh ((L : ℝ) * ξ₀) ∧ 4 * u / Real.sinh ((L : ℝ) * ξ₀) < ε := by
    refine ((eventually_ge_atTop 1).and
      ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 / u)).and
        ((htend_sinh.eventually_gt_atTop 4).and
          (htend_sinh.eventually_gt_atTop (4 * u / ε))))).mono
      fun L ⟨h1, hLu, hS4, hSε⟩ ↦ ⟨h1, hLu, hS4, (div_lt_iff₀ (by linarith)).mpr
        (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hSε)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev; refine ⟨N, fun L hL ↦ ?_⟩
  obtain ⟨hL1, hLu, hgt4, hbd_ε⟩ := hN L hL
  have hdiv2 : 2 / Real.sinh ((L : ℝ) * ξ₀) ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith : 0 < Real.sinh ((L : ℝ) * ξ₀))).mpr (by linarith)
  have h4L : 4 / (L : ℝ) < |u| := by
    rw [abs_of_pos hu, div_lt_iff₀ (Nat.cast_pos.mpr hL1), mul_comm]
    exact (div_lt_iff₀ hu).mp hLu
  refine ⟨outerBand_nonempty_of_abs_gt hL1 h4L, fun E hE ↦ ?_⟩
  rw [Real.dist_eq]
  exact (outerBand_uniform_bound_pos hL1 hu (by linarith) hdiv2 hE).trans_lt hbd_ε

/-- **Outer-Band Convergence Corollary (Uniform Pointwise Bound, L695–720)**: for any $v \ne 0$,
$\sup_{E \in I_*} |E - \mathrm{sgn}(v)\sqrt{4 + v^2}| \to 0$ as $L \to \infty$ (with $I_* =
\text{`outerBand`} \; L \; v$ nonempty for all sufficiently large $L$). -/
theorem outerBand_uniform_tendsto {v : ℝ} (hv : v ≠ 0) :
    ∀ ε > 0, ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
      (outerBand L v).Nonempty ∧
        ∀ E ∈ outerBand L v, dist E (Real.sign v * Real.sqrt (4 + v ^ 2)) < ε := by
  intro ε hε; rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · obtain ⟨N, hN⟩ := outerBand_uniform_tendsto_pos (neg_pos.mpr hv_neg) ε hε
    refine ⟨max N 1, fun L hL ↦ ?_⟩; have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    obtain ⟨⟨E', hE'⟩, hbd'⟩ := hN L (le_trans (le_max_left _ _) hL)
    have hmem_iff : ∀ E : ℝ, E ∈ outerBand L v ↔ -E ∈ outerBand L (-v) := fun E ↦ by
      simp only [mem_outerBand_iff]; rw [neg_mem_spectrum_real_iff hL1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, _⟩ ↦ h2 ⟨by linarith, by linarith⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, _⟩ ↦ h2 ⟨by linarith, by linarith⟩⟩⟩
    refine ⟨⟨-E', (hmem_iff (-E')).mpr (by simpa using hE')⟩, fun E hE ↦ ?_⟩
    have hE'' := hbd' (-E) ((hmem_iff E).mp hE)
    rw [Real.sign_of_neg hv_neg, neg_one_mul, Real.dist_eq]; rw [Real.dist_eq, neg_sq] at hE''
    simpa only [show E - -Real.sqrt (4 + v ^ 2) = -(-E - Real.sqrt (4 + v ^ 2)) by ring,
      abs_neg] using hE''
  · obtain ⟨N, hN⟩ := outerBand_uniform_tendsto_pos hv_pos ε hε
    exact ⟨N, fun L hL ↦ by simpa [Real.sign_of_pos hv_pos] using hN L hL⟩

/-- **Outer-Band Convergence Corollary (`Tendsto` supremum form, L698–703)**: for any $v \ne 0$,
$\sup_{E \in I_*} \mathrm{dist}(E, \{\mathrm{sgn}(v)\sqrt{4 + v^2}\}) \to 0$ as $L \to \infty$.
-/
theorem tendsto_sSup_dist_outerBand {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun L : ℕ ↦ sSup ((fun E : ℝ ↦
      dist E (Real.sign v * Real.sqrt (4 + v ^ 2))) '' outerBand L v)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := outerBand_uniform_tendsto hv (ε / 2) (by linarith)
  refine ⟨N, fun L hL ↦ ?_⟩; obtain ⟨⟨E₀, hE₀⟩, hbd⟩ := hN L hL
  set S : Set ℝ := (fun E : ℝ ↦ dist E (Real.sign v * Real.sqrt (4 + v ^ 2))) '' outerBand L v
  have h0_le : 0 ≤ sSup S := le_csSup_of_le ⟨ε / 2, by rintro _ ⟨E, hE, rfl⟩; exact (hbd E hE).le⟩
    ⟨E₀, hE₀, rfl⟩ dist_nonneg
  have hsSup_le : sSup S ≤ ε / 2 :=
    Real.sSup_le (by rintro _ ⟨E, hE, rfl⟩; exact (hbd E hE).le) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]; linarith

end Papers.arxiv_2211_03326
