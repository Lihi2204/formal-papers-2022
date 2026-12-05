module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibyendu Roy, Divij Mishra, Tomaž Prosen,
   "Spectral form factor in a minimal bosonic model of many-body quantum chaos",
   arXiv:2203.05439 (v1), https://arxiv.org/abs/2203.05439, DOI:
   https://doi.org/10.1103/PhysRevE.106.024208. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05439.SU11Symmetry
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Single-Boson Circulant Spectrum, Subleading Eigenvalue, and Quadratic Thouless-Time Scaling

This module formalizes the single-boson ($N = 1$) restriction of the particle-number-conserving
($\Delta = 0$) Trotter Markov generator $\mathcal{M}_{\mathrm{Trotter}}(J, 0)|_{N=1}$, its
identification with a symmetric nearest-neighbor circulant matrix on `Fin L`, its exact Fourier-mode
eigenvalues $\mu_k = 1 - 4 J^2 \sin^2(\pi k / L)$, the subleading eigenvalue
$\lambda_1(L) = 1 - 4 J^2 \sin^2(\pi / L)$ at momentum $k = 2\pi / L$, the asymptotic scaling
$L^2 (1 - \lambda_1(L)) \to 4\pi^2 J^2$ and $t^*(L) / L^2 \to 1 / (4\pi^2 J^2)$, the long-time
exponential spectral form factor scaling $(1 - 1/t^*(L))^{\lfloor \tau t^*(L) \rfloor} \to
e^{-\tau}$, and the $\mathfrak{su}(1,1)$ descendant persistence of $\lambda_1(L)$ across all
boson-number sectors $N \ge 1$.

## Main declarations

* `singleBosonConfig`, `singleBosonEquiv`: canonical bijection `Fin L ≃ FockSector L 1`.
* `singleBosonCirculantVec`, `restrictToIndex_singleBoson_trotterMarkovOp_zero`: exact circulant
  matrix form of $\mathcal{M}_{\mathrm{Trotter}}(J, 0)|_{N=1}$ (Eq. 21).
* `singleBosonCirculantEigenvalue`, `singleBosonCirculant_eigenvalue_eq`,
  `singleBosonFourierState`, `trotterMarkovOp_zero_singleBosonFourierState`: exact Fourier
  spectrum $1 - 4J^2 \sin^2(\pi k / L)$ and Fock eigenstates for $k \in \mathrm{Fin}\,L$.
* `subleadingEigenvalueTrotter`, `thoulessTime`: subleading eigenvalue $\lambda_1(L)$ at
  momentum $2\pi / L$ and Thouless time $t^*(L) = 1 / (1 - \lambda_1(L))$ (Eq. 9).
* `tendsto_subleadingEigenvalueTrotter_asymptotic`, `tendsto_thoulessTimeTrotter_div_sq`,
  `tendsto_sffRPA_twoMode_scaled`: asymptotic $1/L^2$ gap, quadratic Thouless-time scaling
  $t^*(L) \sim L^2 / (4\pi^2 J^2)$, and exponential SFF relaxation.
* `trotterMarkovOp_zero_delta_subleading_all_sectors`: main theorem combining the single-boson
  circulant spectrum with $\mathfrak{su}(1,1)$ descendant multiplets to establish $N$-independent
  subleading eigenvalue $\lambda_1(L) = 1 - 4J^2 \sin^2(\pi / L)$ across every sector $N \ge 1$.

## Source correspondence

`ChaosJClat9.tex` (`arXiv:2203.05439v1`, lines 163–168, 227–233):
Eq. (9), Eq. (21), and quadratic Thouless-time scaling $t^* \simeq L^2 / (4\pi^2 J^2)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05439

open _root_.Matrix PaperLib
open scoped BigOperators

/-! ### Single-boson sector $N = 1$ and circulant matrix representation (Eq. 21) -/

/-- Single-boson Fock configuration $|0,\dots,1_i,\dots,0\rangle$ localized at site `i`. -/
def singleBosonConfig (L : ℕ) (i : Fin L) : FockConfig L :=
  Pi.single i 1

theorem singleBosonConfig_def (L : ℕ) (i : Fin L) :
    singleBosonConfig L i = Pi.single i 1 := by rfl

@[simp]
theorem singleBosonConfig_apply_self {L : ℕ} (i : Fin L) :
    singleBosonConfig L i i = 1 := by
  simp [singleBosonConfig_def]

@[simp]
theorem singleBosonConfig_apply_of_ne {L : ℕ} {i j : Fin L} (hij : j ≠ i) :
    singleBosonConfig L i j = 0 := by
  simp [singleBosonConfig_def, hij]

@[simp]
theorem totalNumber_singleBosonConfig (L : ℕ) (i : Fin L) :
    totalNumber (singleBosonConfig L i) = 1 := by
  simp [singleBosonConfig_def]

theorem singleBosonConfig_injective (L : ℕ) :
    Function.Injective (singleBosonConfig L) := by
  intro i j h
  by_contra hij
  have hv := congrFun h i
  simp [hij] at hv

private lemma exists_site_of_totalNumber_eq_one {L : ℕ} {n : FockConfig L}
    (hn : totalNumber n = 1) : ∃ i : Fin L, n = singleBosonConfig L i := by
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin L)), n i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : totalNumber n = 0 := by
      rw [totalNumber_def]
      exact Finset.sum_eq_zero fun i hi ↦ hall i hi
    omega
  obtain ⟨i, _, hne⟩ := hex
  have hle : n i ≤ totalNumber n := by
    rw [totalNumber_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hni : n i = 1 := by omega
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hni]
  · simp only [singleBosonConfig_apply_of_ne hji]
    have hsum2 : n i + n j ≤ totalNumber n := by
      rw [totalNumber_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_le : n j ≤ ∑ k ∈ Finset.univ.erase i, n k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      omega
    omega

/-- Canonical equivalence `Fin L ≃ FockSector L 1` identifying single-boson Fock basis states
with lattice sites. -/
noncomputable def singleBosonEquiv (L : ℕ) : Fin L ≃ FockSector L 1 where
  toFun i := ⟨singleBosonConfig L i, totalNumber_singleBosonConfig L i⟩
  invFun x := Classical.choose (exists_site_of_totalNumber_eq_one x.2)
  left_inv i := by
    have hspec := Classical.choose_spec
      (exists_site_of_totalNumber_eq_one (totalNumber_singleBosonConfig L i))
    exact singleBosonConfig_injective L hspec.symm
  right_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec (exists_site_of_totalNumber_eq_one x.2)).symm

/-- First column generator $c : \mathrm{Fin}\,L \to \mathbb{C}$ of the single-boson Trotter
circulant matrix $\mathcal{M}_{\mathrm{Trotter}}(J, 0)|_{N=1} = (1 - 2J^2)\mathbf{1} +
J^2(S + S^{-1})$ (Eq. 21). -/
noncomputable def singleBosonCirculantVec (J : ℝ) (L : ℕ) [NeZero L] (r : Fin L) : ℂ :=
  (if r = 0 then (1 - 2 * (J : ℂ) ^ 2) else 0) +
    (if r = 1 then (J : ℂ) ^ 2 else 0) +
    (if r = -1 then (J : ℂ) ^ 2 else 0)

theorem singleBosonCirculantVec_def (J : ℝ) (L : ℕ) [NeZero L] (r : Fin L) :
    singleBosonCirculantVec J L r =
      (if r = 0 then (1 - 2 * (J : ℂ) ^ 2) else 0) +
        (if r = 1 then (J : ℂ) ^ 2 else 0) +
        (if r = -1 then (J : ℂ) ^ 2 else 0) := by rfl

private lemma fin_one_ne_zero_of_three_le {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    (1 : Fin L) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv

private lemma fin_neg_one_ne_zero_of_three_le {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    (-1 : Fin L) ≠ 0 := by
  intro h
  have h10 : (1 : Fin L) = 0 := neg_eq_zero.mp h
  exact fin_one_ne_zero_of_three_le hL h10

private lemma fin_one_ne_neg_one_of_three_le {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    (1 : Fin L) ≠ -1 := by
  intro h
  have h20 : (1 : Fin L) + 1 = 0 := by
    have := congrArg (fun x : Fin L ↦ x + 1) h
    simpa using this
  have hv := congrArg Fin.val h20
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L),
    Nat.mod_eq_of_lt (by omega : 2 < L)] at hv

private lemma singleBoson_siteAdd_siteSub {L : ℕ} [NeZero L] (hL : 3 ≤ L) (j : Fin L) :
    siteAdd (siteSub (singleBosonConfig L (j + 1)) (j + 1)) j = singleBosonConfig L j ∧
      siteAdd (siteSub (singleBosonConfig L j) j) (j + 1) = singleBosonConfig L (j + 1) := by
  have hj1 : j ≠ j + 1 := by
    intro h
    have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun x : Fin L ↦ x - j) h
    exact fin_one_ne_zero_of_three_le hL h10
  constructor
  · ext k
    by_cases hkj : k = j
    · subst hkj; simp [hj1]
    · by_cases hkj1 : k = j + 1
      · subst hkj1; simp [Ne.symm hj1]
      · simp [hkj, hkj1]
  · ext k
    by_cases hkj1 : k = j + 1
    · subst hkj1; simp [Ne.symm hj1]
    · by_cases hkj : k = j
      · subst hkj; simp [hj1]
      · simp [hkj, hkj1]

/-- Action of $\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ on a single-boson basis ket
$|0,\dots,1_j,\dots,0\rangle$ for periodic chains of length $L \ge 3$ (Eq. 21). -/
theorem trotterMarkovOp_zero_singleBosonKet {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ)
    (j : Fin L) :
    trotterMarkovOp J 0 L (fockKet (singleBosonConfig L j)) =
      (1 - 2 * (J : ℂ) ^ 2) • fockKet (singleBosonConfig L j) +
        (J : ℂ) ^ 2 • fockKet (singleBosonConfig L (j - 1)) +
        (J : ℂ) ^ 2 • fockKet (singleBosonConfig L (j + 1)) := by
  have hne : ∀ k : Fin L, k ≠ k + 1 := by
    intro k h
    have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun x : Fin L ↦ x - k) h
    exact fin_one_ne_zero_of_three_le hL h10
  rw [trotterMarkovOp_def]
  dsimp only
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_mul, zero_smul, sub_zero, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, one_apply_eq_self, totalNumberOp_fockKet,
    totalNumber_singleBosonConfig, Nat.cast_one]
  have hnum_zero : ∀ k : Fin L,
      (-2 * (J : ℂ) ^ 2) • ((numberOp L k * numberOp L (k + 1))
        (fockKet (singleBosonConfig L j))) = 0 := by
    intro k
    simp only [mul_apply_eq_comp, numberOp_fockKet]
    by_cases hkj : k = j
    · subst hkj; simp [Ne.symm (hne k)]
    · simp [hkj]
  have hhop_left : ∀ k : Fin L,
      (sqrtNumberOp L k * createOp L k * annihilOp L (k + 1) * sqrtNumberOp L (k + 1))
        (fockKet (singleBosonConfig L j)) =
          if k = j - 1 then fockKet (singleBosonConfig L (j - 1)) else 0 := by
    intro k
    simp only [mul_apply_eq_comp, sqrtNumberOp_fockKet]
    by_cases hk1 : k + 1 = j
    · subst hk1
      obtain ⟨hback, _⟩ := singleBoson_siteAdd_siteSub hL k
      have hsub_eq : k + 1 - 1 = k := add_sub_cancel_right k 1
      simp only [hsub_eq, ↓reduceIte, singleBosonConfig_apply_self, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_smul, annihilOp_fockKet, one_ne_zero, createOp_fockKet,
        sqrtNumberOp_fockKet, hback,
        siteSub_apply_of_ne (singleBosonConfig L (k + 1)) (k + 1) k (hne k),
        singleBosonConfig_apply_of_ne (hne k), Nat.cast_zero, zero_add]
    · have hne_sub : j - 1 ≠ k := fun h ↦ hk1 (by rw [← h, sub_add_cancel])
      simp [hk1, hne_sub.symm]
  have hhop_right : ∀ k : Fin L,
      (sqrtNumberOp L (k + 1) * createOp L (k + 1) * annihilOp L k * sqrtNumberOp L k)
        (fockKet (singleBosonConfig L j)) =
          if k = j then fockKet (singleBosonConfig L (j + 1)) else 0 := by
    intro k
    simp only [mul_apply_eq_comp, sqrtNumberOp_fockKet]
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨_, hfwd⟩ := singleBoson_siteAdd_siteSub hL k
      simp only [↓reduceIte, singleBosonConfig_apply_self, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_smul, annihilOp_fockKet, one_ne_zero, createOp_fockKet,
        sqrtNumberOp_fockKet, hfwd,
        siteSub_apply_of_ne (singleBosonConfig L k) k (k + 1) (hne k).symm,
        singleBosonConfig_apply_of_ne (hne k).symm, Nat.cast_zero, zero_add]
    · simp [hkj]
  simp only [hnum_zero, zero_add, hhop_left, hhop_right, smul_add, Finset.sum_add_distrib,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [one_smul, sub_smul, one_smul]
  abel

/-- On the single-boson sector ($N = 1$), $\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ restricts
identically to the symmetric nearest-neighbor circulant matrix
`Matrix.circulant (singleBosonCirculantVec J L)` (Eq. 21). -/
theorem restrictToIndex_singleBoson_trotterMarkovOp_zero {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (J : ℝ) :
    restrictToIndex (singleBosonConfig L) (trotterMarkovOp J 0 L) =
      Matrix.circulant (singleBosonCirculantVec J L) := by
  ext i j
  rw [restrictToIndex_apply, fockMatrixElem_def, trotterMarkovOp_zero_singleBosonKet hL J j,
    Matrix.circulant_apply, singleBosonCirculantVec_def]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have h_eq0 : (singleBosonConfig L j = singleBosonConfig L i) ↔ i - j = 0 :=
    ⟨fun h ↦ sub_eq_zero.mpr ((singleBosonConfig_injective L h).symm),
      fun h ↦ by rw [sub_eq_zero.mp h]⟩
  have h_eq1 : (singleBosonConfig L (j + 1) = singleBosonConfig L i) ↔ i - j = 1 :=
    ⟨fun h ↦ by rw [← singleBosonConfig_injective L h, add_sub_cancel_left],
      fun h ↦ by rw [eq_add_of_sub_eq h, add_comm]⟩
  have h_eqm1 : (singleBosonConfig L (j - 1) = singleBosonConfig L i) ↔ i - j = -1 :=
    ⟨fun h ↦ by rw [← singleBosonConfig_injective L h]; abel,
      fun h ↦ by
        have hi : i = j - 1 := by
          rw [← sub_eq_zero] at h ⊢
          convert h using 1
          abel
        rw [hi]⟩
  simp only [h_eq0, h_eq1, h_eqm1]
  abel

/-! ### Exact circulant eigenvalues via discrete Fourier modes -/

/-- Closed-form real eigenvalues $\mu_k = 1 - 4 J^2 \sin^2(\pi k / L)$ of the single-boson
Trotter generator for Fourier momentum index $k \in \mathrm{Fin}\,L$. -/
noncomputable def singleBosonCirculantEigenvalue (J : ℝ) (L : ℕ) (k : Fin L) : ℝ :=
  1 - 4 * J ^ 2 * Real.sin (Real.pi * (k : ℝ) / L) ^ 2

theorem singleBosonCirculantEigenvalue_def (J : ℝ) (L : ℕ) (k : Fin L) :
    singleBosonCirculantEigenvalue J L k =
      1 - 4 * J ^ 2 * Real.sin (Real.pi * (k : ℝ) / L) ^ 2 := by rfl

@[simp]
theorem singleBosonCirculantEigenvalue_zero (J : ℝ) (L : ℕ) [NeZero L] :
    singleBosonCirculantEigenvalue J L 0 = 1 := by
  simp [singleBosonCirculantEigenvalue_def]

/-- Primitive $L$-th root of unity $\omega_L = \exp(2\pi i / L)$. -/
noncomputable def latticeRootOfUnity (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / L)

theorem latticeRootOfUnity_pow {L : ℕ} [NeZero L] :
    latticeRootOfUnity L ^ L = 1 :=
  (Complex.isPrimitiveRoot_exp L (NeZero.ne L)).pow_eq_one

private lemma fin_neg_val_of_ne_zero {L : ℕ} [NeZero L] {k : Fin L} (hk0 : (k : ℕ) ≠ 0) :
    ((-k : Fin L) : ℕ) = L - (k : ℕ) := by
  have hk_ne : k ≠ 0 := Fin.ext_iff.not.mpr hk0
  have hmk_ne : (-k : Fin L) ≠ 0 := neg_ne_zero.mpr hk_ne
  have hmk_val_ne : ((-k : Fin L) : ℕ) ≠ 0 := fun h0 ↦ hmk_ne (Fin.ext h0)
  have hmod := congrArg Fin.val (add_neg_cancel k)
  have hzero : ((0 : Fin L) : ℕ) = 0 := Fin.val_eq_zero_iff.mpr rfl
  simp only [Fin.val_add, hzero] at hmod
  have hk_lt := k.isLt
  have hmk_lt := (-k).isLt
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases q with _ | _ | q
  · omega
  · omega
  · have hq2 : L * (q + 1 + 1) = L * q + 2 * L := by ring
    omega

private lemma latticeRootOfUnity_pow_add_neg {L : ℕ} [NeZero L] (k : Fin L) :
    latticeRootOfUnity L ^ (k : ℕ) + latticeRootOfUnity L ^ ((-k : Fin L) : ℕ) =
      ((2 * Real.cos (2 * Real.pi * (k : ℝ) / L) : ℝ) : ℂ) := by
  have hpowL := latticeRootOfUnity_pow (L := L)
  have hneg_mul :
      latticeRootOfUnity L ^ ((-k : Fin L) : ℕ) * latticeRootOfUnity L ^ (k : ℕ) = 1 := by
    rw [← pow_add]
    by_cases hk0 : (k : ℕ) = 0
    · have hk : k = 0 := Fin.ext hk0
      subst hk; simp
    · rw [fin_neg_val_of_ne_zero hk0, Nat.sub_add_cancel (le_of_lt k.isLt), hpowL]
  have hinv : latticeRootOfUnity L ^ ((-k : Fin L) : ℕ) = (latticeRootOfUnity L ^ (k : ℕ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hneg_mul
  have hexp_k : latticeRootOfUnity L ^ (k : ℕ) =
      Complex.exp ((2 * Real.pi * (k : ℝ) / L : ℝ) * Complex.I) := by
    rw [latticeRootOfUnity, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp_neg : (latticeRootOfUnity L ^ (k : ℕ))⁻¹ =
      Complex.exp ((-(2 * Real.pi * (k : ℝ) / L : ℝ)) * Complex.I) := by
    rw [hexp_k, ← Complex.exp_neg]
    congr 1
    ring
  rw [hinv, hexp_neg, hexp_k, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

/-- The circulant eigenvalue `Matrix.circulantEigenvalue (singleBosonCirculantVec J L) ω_L k`
equals `1 - 4 J^2 sin^2(π k / L)`. -/
theorem singleBosonCirculant_eigenvalue_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) (k : Fin L) :
    Matrix.circulantEigenvalue (singleBosonCirculantVec J L) (latticeRootOfUnity L) k =
      (singleBosonCirculantEigenvalue J L k : ℂ) := by
  rw [Matrix.circulantEigenvalue_def]
  have h01 := fin_one_ne_zero_of_three_le hL
  have h0m1 := fin_neg_one_ne_zero_of_three_le hL
  have h1m1 := fin_one_ne_neg_one_of_three_le hL
  have hsupp : ∀ r : Fin L, r ∉ ({0, 1, -1} : Finset (Fin L)) →
      singleBosonCirculantVec J L (-r) * latticeRootOfUnity L ^ ((r : ℕ) * (k : ℕ)) = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rcases hr with ⟨hr0, hr1, hrm1⟩
    have hnr0 : -r ≠ 0 := neg_ne_zero.mpr hr0
    have hnr1 : -r ≠ 1 := fun h ↦ hrm1 (neg_eq_iff_eq_neg.mp h)
    have hnrm1 : -r ≠ -1 := fun h ↦ hr1 (neg_inj.mp h)
    simp [singleBosonCirculantVec_def, hnr0, hnr1, hnrm1]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, -1} : Finset (Fin L)))
    (fun r _ hr ↦ hsupp r hr)]
  have h1_not_m1 : (1 : Fin L) ∉ ({-1} : Finset (Fin L)) := by simp [h1m1]
  have h0_not_1m1 : (0 : Fin L) ∉ ({1, -1} : Finset (Fin L)) := by simp [h01.symm, h0m1.symm]
  rw [Finset.sum_insert h0_not_1m1, Finset.sum_insert h1_not_m1, Finset.sum_singleton]
  simp only [neg_zero, Fin.val_zero, zero_mul, pow_zero, mul_one, neg_neg,
    singleBosonCirculantVec_def, ↓reduceIte, h01, h01.symm, h0m1, h0m1.symm, h1m1, h1m1.symm,
    add_zero, zero_add]
  have hpow1 : latticeRootOfUnity L ^ ((1 : Fin L).val * (k : ℕ)) =
      latticeRootOfUnity L ^ (k : ℕ) := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
  have hpowm1 : latticeRootOfUnity L ^ (((-1 : Fin L) : ℕ) * (k : ℕ)) =
      latticeRootOfUnity L ^ ((-k : Fin L) : ℕ) := by
    have hpowL := latticeRootOfUnity_pow (L := L)
    by_cases hk0 : (k : ℕ) = 0
    · have hk : k = 0 := Fin.ext hk0
      subst hk; simp
    · have h1_val : ((1 : Fin L) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : 1 < L)
      have hm1_val : ((-1 : Fin L) : ℕ) = L - 1 := by
        rw [fin_neg_val_of_ne_zero (by rw [h1_val]; omega), h1_val]
      rw [hm1_val, fin_neg_val_of_ne_zero hk0]
      have hmul : latticeRootOfUnity L ^ ((L - 1) * (k : ℕ)) * latticeRootOfUnity L ^ (k : ℕ) =
          latticeRootOfUnity L ^ (L - (k : ℕ)) * latticeRootOfUnity L ^ (k : ℕ) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (le_of_lt k.isLt)]
        have heq : (L - 1) * (k : ℕ) + (k : ℕ) = L * (k : ℕ) := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
        rw [heq, pow_mul, hpowL, one_pow]
      exact mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) hmul
  rw [hpow1, hpowm1, ← mul_add, latticeRootOfUnity_pow_add_neg,
    singleBosonCirculantEigenvalue_def]
  have hcos : Real.cos (2 * Real.pi * (k : ℝ) / L) =
      1 - 2 * Real.sin (Real.pi * (k : ℝ) / L) ^ 2 := by
    have h2 : 2 * Real.pi * (k : ℝ) / L = 2 * (Real.pi * (k : ℝ) / L) := by ring
    rw [h2, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / L)]
    ring
  rw [hcos]
  push_cast
  ring

/-- Single-boson discrete Fourier mode state $|\psi_k^{(1)}\rangle = \sum_{j=0}^{L-1}
\omega_L^{jk} |0,\dots,1_j,\dots,0\rangle$ in `FockSpace L`. -/
noncomputable def singleBosonFourierState (L : ℕ) (k : Fin L) : FockSpace L :=
  ∑ j : Fin L, Matrix.fourierMode (latticeRootOfUnity L) k j • fockKet (singleBosonConfig L j)

theorem singleBosonFourierState_ne_zero {L : ℕ} [NeZero L] (k : Fin L) :
    singleBosonFourierState L k ≠ 0 := by
  intro h0
  have hv := congrArg (fun ψ : FockSpace L ↦ ψ (singleBosonConfig L 0)) h0
  have hsum : (∑ j : Fin L,
      Matrix.fourierMode (latticeRootOfUnity L) k j • fockKet (singleBosonConfig L j))
        (singleBosonConfig L 0) =
      ∑ j : Fin L,
        (Matrix.fourierMode (latticeRootOfUnity L) k j • fockKet (singleBosonConfig L j))
          (singleBosonConfig L 0) := by
    classical
    induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  rw [singleBosonFourierState, hsum] at hv
  simp only [Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finsupp.zero_apply] at hv
  have hinj : ∀ j : Fin L, (singleBosonConfig L j = singleBosonConfig L 0) ↔ j = 0 :=
    fun j ↦ ⟨fun h ↦ singleBosonConfig_injective L h, fun h ↦ by rw [h]⟩
  simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.fourierMode_apply_zero] at hv
  exact one_ne_zero hv

theorem singleBosonFourierState_support_totalNumber {L : ℕ} (k : Fin L) :
    ∀ m : FockConfig L, singleBosonFourierState L k m ≠ 0 → totalNumber m = 1 := by
  intro m hm
  have hsum : (∑ j : Fin L,
      Matrix.fourierMode (latticeRootOfUnity L) k j • fockKet (singleBosonConfig L j)) m =
      ∑ j : Fin L,
        (Matrix.fourierMode (latticeRootOfUnity L) k j • fockKet (singleBosonConfig L j)) m := by
    classical
    induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  rw [singleBosonFourierState, hsum] at hm
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  simp only [Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_zero, ne_eq,
    ite_eq_right_iff, Classical.not_imp] at hj
  rw [← hj.1, totalNumber_singleBosonConfig]

/-- Exact eigenstate equation $\mathcal{M}_{\mathrm{Trotter}}(J, 0) |\psi_k^{(1)}\rangle =
\bigl(1 - 4 J^2 \sin^2(\pi k / L)\bigr) |\psi_k^{(1)}\rangle$ for every Fourier mode
$k \in \mathrm{Fin}\,L$ on periodic chains of length $L \ge 3$. -/
theorem trotterMarkovOp_zero_singleBosonFourierState {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ)
    (k : Fin L) :
    trotterMarkovOp J 0 L (singleBosonFourierState L k) =
      (singleBosonCirculantEigenvalue J L k : ℂ) • singleBosonFourierState L k := by
  have hvec := Matrix.circulant_mulVec_fourierMode (singleBosonCirculantVec J L)
    (latticeRootOfUnity_pow (L := L)) k
  rw [singleBosonCirculant_eigenvalue_eq hL J k] at hvec
  have hbasis : ∀ j : Fin L,
      trotterMarkovOp J 0 L (fockKet (singleBosonConfig L j)) =
        ∑ i : Fin L, Matrix.circulant (singleBosonCirculantVec J L) i j •
          fockKet (singleBosonConfig L i) := by
    intro j
    rw [← restrictToIndex_singleBoson_trotterMarkovOp_zero hL J,
      trotterMarkovOp_zero_singleBosonKet hL J j]
    ext m
    have hsum : (∑ i : Fin L,
        restrictToIndex (singleBosonConfig L) (trotterMarkovOp J 0 L) i j •
          fockKet (singleBosonConfig L i)) m =
        ∑ i : Fin L,
          (restrictToIndex (singleBosonConfig L) (trotterMarkovOp J 0 L) i j •
            fockKet (singleBosonConfig L i)) m := by
      classical
      induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
      | empty => simp
      | insert a s ha => simp [Finset.sum_insert ha]
    rw [hsum]
    have hinj : ∀ a b : Fin L,
        (singleBosonConfig L a = singleBosonConfig L b) ↔ b = a :=
      fun a b ↦ ⟨fun h ↦ (singleBosonConfig_injective L h).symm, fun h ↦ by rw [h]⟩
    simp only [restrictToIndex_apply, fockMatrixElem_def,
      trotterMarkovOp_zero_singleBosonKet hL J j, Finsupp.add_apply, Finsupp.smul_apply,
      fockKet_apply, hinj, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hsplit : ∀ x : Fin L,
        (if singleBosonConfig L x = m then
          ((if x = j then (1 - 2 * (J : ℂ) ^ 2) else 0) +
            (if x = j - 1 then (J : ℂ) ^ 2 else 0)) +
          (if x = j + 1 then (J : ℂ) ^ 2 else 0)
        else 0) =
        (if x = j then
          (if singleBosonConfig L j = m then (1 - 2 * (J : ℂ) ^ 2) else 0) else 0) +
        (if x = j - 1 then
          (if singleBosonConfig L (j - 1) = m then (J : ℂ) ^ 2 else 0) else 0) +
        (if x = j + 1 then
          (if singleBosonConfig L (j + 1) = m then (J : ℂ) ^ 2 else 0) else 0) := by
      intro x
      have hneq1 : j ≠ j - 1 := fun h ↦ by
        have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun a : Fin L ↦ a - (j - 1)) h
        exact fin_one_ne_zero_of_three_le hL h10
      have hneq2 : j ≠ j + 1 := fun h ↦ by
        have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun a : Fin L ↦ a - j) h
        exact fin_one_ne_zero_of_three_le hL h10
      have hneq3 : j - 1 ≠ j + 1 := fun h ↦ by
        have h11 : (1 : Fin L) + 1 = 0 := by
          have := congrArg (fun a : Fin L ↦ a - (j - 1)) h
          rw [sub_self] at this
          calc (1 : Fin L) + 1 = j + 1 - (j - 1) := by abel
            _ = 0 := this.symm
        have hval := congrArg Fin.val h11
        have hzero : ((0 : Fin L) : ℕ) = 0 := Fin.val_eq_zero_iff.mpr rfl
        rw [Fin.val_add, Fin.val_one', hzero, Nat.mod_eq_of_lt (show 1 < L by omega)] at hval
        rw [Nat.mod_eq_of_lt (show 1 + 1 < L by omega)] at hval
        omega
      by_cases hm : singleBosonConfig L x = m
      · rw [ite_eq_left hm]
        have h1 : x = j → singleBosonConfig L j = m := fun h ↦ h ▸ hm
        have h2 : x = j - 1 → singleBosonConfig L (j - 1) = m := fun h ↦ h ▸ hm
        have h3 : x = j + 1 → singleBosonConfig L (j + 1) = m := fun h ↦ h ▸ hm
        by_cases hx1 : x = j <;> by_cases hx2 : x = j - 1 <;> by_cases hx3 : x = j + 1 <;>
          simp [hx1, hx2, hx3, h1, h2, h3, hneq1, hneq1.symm, hneq2, hneq2.symm,
            hneq3, hneq3.symm]
      · rw [ite_eq_right hm]
        have h1 : x = j → singleBosonConfig L j ≠ m := fun h ↦ h ▸ hm
        have h2 : x = j - 1 → singleBosonConfig L (j - 1) ≠ m := fun h ↦ h ▸ hm
        have h3 : x = j + 1 → singleBosonConfig L (j + 1) ≠ m := fun h ↦ h ▸ hm
        by_cases hx1 : x = j <;> by_cases hx2 : x = j - 1 <;> by_cases hx3 : x = j + 1 <;>
          simp [hx1, hx2, hx3, h1, h2, h3, hneq1, hneq1.symm, hneq2, hneq2.symm,
            hneq3, hneq3.symm]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [singleBosonFourierState, map_sum]
  simp only [map_smul, hbasis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow := congrFun hvec i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  have hfactor : (∑ j : Fin L,
      Matrix.fourierMode (latticeRootOfUnity L) k j *
        Matrix.circulant (singleBosonCirculantVec J L) i j) =
      (singleBosonCirculantEigenvalue J L k : ℂ) *
        Matrix.fourierMode (latticeRootOfUnity L) k i := by
    calc (∑ j : Fin L,
          Matrix.fourierMode (latticeRootOfUnity L) k j *
            Matrix.circulant (singleBosonCirculantVec J L) i j)
        = ∑ j : Fin L, Matrix.circulant (singleBosonCirculantVec J L) i j *
            Matrix.fourierMode (latticeRootOfUnity L) k j := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = (singleBosonCirculantEigenvalue J L k : ℂ) *
            Matrix.fourierMode (latticeRootOfUnity L) k i := hrow
  rw [← Finset.sum_smul, hfactor]

/-! ### Subleading eigenvalue $\lambda_1(L)$, Thouless time $t^*(L)$, and asymptotic $L^2$
scaling -/

/-- Subleading eigenvalue $\lambda_1(L) = 1 - 4 J^2 \sin^2(\pi / L)$ (momentum $k = 2\pi / L$)
of the particle-number-conserving Trotter Markov matrix. -/
noncomputable def subleadingEigenvalueTrotter (J : ℝ) (L : ℕ) : ℝ :=
  1 - 4 * J ^ 2 * Real.sin (Real.pi / L) ^ 2

theorem subleadingEigenvalueTrotter_def (J : ℝ) (L : ℕ) :
    subleadingEigenvalueTrotter J L = 1 - 4 * J ^ 2 * Real.sin (Real.pi / L) ^ 2 := by rfl

theorem singleBosonCirculantEigenvalue_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (J : ℝ) :
    singleBosonCirculantEigenvalue J L (1 : Fin L) = subleadingEigenvalueTrotter J L := by
  simp [singleBosonCirculantEigenvalue_def, subleadingEigenvalueTrotter_def,
    Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- Thouless time $t^* = 1 / (1 - \lambda_1)$ defined by $\lambda_1 = 1 - 1/t^*$ (Eq. 9). -/
noncomputable def thoulessTime (lambda₁ : ℝ) : ℝ :=
  1 / (1 - lambda₁)

theorem thoulessTime_def (lambda₁ : ℝ) : thoulessTime lambda₁ = 1 / (1 - lambda₁) := by rfl

private lemma tendsto_sin_div_one :
    Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simpa only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul, inv_mul_eq_div]
    using hd

private lemma tendsto_pi_div_nat_nhdsWithin :
    Filter.Tendsto (fun L : ℕ ↦ Real.pi / (L : ℝ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact div_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- Asymptotic $1/L^2$ spectral gap scaling
$\lim_{L \to \infty} L^2 \bigl(1 - \lambda_1(L)\bigr) = 4\pi^2 J^2$ (line 232). -/
theorem tendsto_subleadingEigenvalueTrotter_asymptotic (J : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 * (1 - subleadingEigenvalueTrotter J L))
      Filter.atTop (nhds (4 * Real.pi ^ 2 * J ^ 2)) := by
  have hlim_sin : Filter.Tendsto (fun L : ℕ ↦ Real.sin (Real.pi / (L : ℝ)) / (Real.pi / (L : ℝ)))
      Filter.atTop (nhds 1) :=
    tendsto_sin_div_one.comp tendsto_pi_div_nat_nhdsWithin
  have hlim_prod : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ) * Real.sin (Real.pi / (L : ℝ)))
      Filter.atTop (nhds Real.pi) := by
    have hmul := tendsto_const_nhds (x := Real.pi).mul hlim_sin
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hLne]
  have hlim_sq :
      Filter.Tendsto (fun L : ℕ ↦ 4 * J ^ 2 * ((L : ℝ) * Real.sin (Real.pi / (L : ℝ))) ^ 2)
        Filter.atTop (nhds (4 * J ^ 2 * Real.pi ^ 2)) :=
    tendsto_const_nhds.mul (hlim_prod.pow 2)
  have heq_target : 4 * J ^ 2 * Real.pi ^ 2 = 4 * Real.pi ^ 2 * J ^ 2 := by ring
  rw [heq_target] at hlim_sq
  refine hlim_sq.congr fun L ↦ ?_
  rw [subleadingEigenvalueTrotter_def]
  ring

/-- Universal quadratic scaling of the Thouless time $t^*(L) = 1 / (1 - \lambda_1(L))$ with
system size $L$: $\lim_{L \to \infty} t^*(L) / L^2 = 1 / (4\pi^2 J^2)$ for $J \ne 0$ (line 232). -/
theorem tendsto_thoulessTimeTrotter_div_sq {J : ℝ} (hJ : J ≠ 0) :
    Filter.Tendsto (fun L : ℕ ↦ thoulessTime (subleadingEigenvalueTrotter J L) / (L : ℝ) ^ 2)
      Filter.atTop (nhds (1 / (4 * Real.pi ^ 2 * J ^ 2))) := by
  have hden_ne : 4 * Real.pi ^ 2 * J ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) (pow_ne_zero 2 hJ)
  have hinv := (tendsto_subleadingEigenvalueTrotter_asymptotic J).inv₀ hden_ne
  rw [← one_div] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [thoulessTime_def]
  field_simp [hLne]

/-- Exponential relaxation of the two-mode SFF approximation $(1 - 1/t^*(L))^{\lfloor \tau t^*(L)
\rfloor} \to e^{-\tau}$ as $t^*(L) \to \infty$ (Eq. 9). -/
theorem tendsto_sffRPA_twoMode_scaled {tStar : ℕ → ℝ}
    (ht : Filter.Tendsto tStar Filter.atTop Filter.atTop) {τ : ℝ} (hτ : 0 ≤ τ) :
    Filter.Tendsto (fun L : ℕ ↦ (1 - 1 / tStar L) ^ Nat.floor (τ * tStar L))
      Filter.atTop (nhds (Real.exp (-τ))) := by
  have hd_log :
      Filter.Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hd := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero
    simpa only [Real.log_one, sub_zero, inv_one, smul_eq_mul, inv_mul_eq_div] using hd
  have hu_tendsto :
      Filter.Tendsto (fun L : ℕ ↦ -(1 / tStar L)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop ht).neg, ?_⟩
    filter_upwards [ht.eventually_gt_atTop 1] with L hL
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (by linarith))
  have hlog_quot : Filter.Tendsto (fun L : ℕ ↦ Real.log (1 - 1 / tStar L) / (-(1 / tStar L)))
      Filter.atTop (nhds 1) := by
    refine (hd_log.comp hu_tendsto).congr fun L ↦ ?_
    simp only [Function.comp_apply, sub_eq_add_neg]
  have hfloor_ratio : Filter.Tendsto (fun L : ℕ ↦ (Nat.floor (τ * tStar L) : ℝ) / tStar L)
      Filter.atTop (nhds τ) := by
    have hlim_g : Filter.Tendsto (fun L : ℕ ↦ τ - 1 / tStar L) Filter.atTop (nhds τ) := by
      simpa using tendsto_const_nhds (x := τ).sub
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop ht)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun L : ℕ ↦ τ - 1 / tStar L) (h := fun _ : ℕ ↦ τ) hlim_g
      tendsto_const_nhds ?_ ?_
    · filter_upwards [ht.eventually_gt_atTop 1] with L hL
      have htpos : 0 < tStar L := by linarith
      have htne : tStar L ≠ 0 := ne_of_gt htpos
      have hfl : τ * tStar L - 1 ≤ (Nat.floor (τ * tStar L) : ℝ) := by
        linarith [Nat.lt_floor_add_one (τ * tStar L)]
      have hrewrite : τ - 1 / tStar L = (τ * tStar L - 1) / tStar L := by
        field_simp [htne]
      rw [hrewrite]
      exact (div_le_div_iff_of_pos_right htpos).mpr hfl
    · filter_upwards [ht.eventually_gt_atTop 1] with L hL
      have htpos : 0 < tStar L := by linarith
      have hfl : (Nat.floor (τ * tStar L) : ℝ) ≤ τ * tStar L :=
        Nat.floor_le (mul_nonneg hτ (le_of_lt htpos))
      exact (div_le_iff₀ htpos).mpr hfl
  have hexp_arg : Filter.Tendsto
      (fun L : ℕ ↦ (Nat.floor (τ * tStar L) : ℝ) * Real.log (1 - 1 / tStar L))
      Filter.atTop (nhds (-τ)) := by
    have hmul := hfloor_ratio.mul hlog_quot.neg
    rw [mul_neg_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 1] with L hL
    have htne : tStar L ≠ 0 := by linarith
    field_simp [htne]
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine hexp_lim.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1] with L hL
  have hbase_pos : 0 < 1 - 1 / tStar L := by
    have ht1 : 1 < tStar L := hL
    have hdiv : 1 / tStar L < 1 := (div_lt_one (by linarith)).mpr ht1
    linarith
  simp only [Function.comp_apply, Real.exp_nat_mul, Real.exp_log hbase_pos]

/-! ### Main theorem: $N$-independent subleading eigenvalue across all boson sectors -/

/-- **Main Theorem (Particle-number-independent subleading eigenvalue and quadratic Thouless
time scaling)**: for any periodic bosonic chain of length $L \ge 3$, hopping amplitude $J \in
\mathbb{R}$, pairing $\Delta = 0$, and **any** boson-number sector $N \ge 1$, the subleading
eigenvalue $\lambda_1(L) = 1 - 4 J^2 \sin^2(\pi / L)$ is realized by an explicit nonzero
$\mathfrak{su}(1,1)$ descendant eigenstate $\Psi_{L,N} = (\hat{K}^-)^{N-1}|\psi_1^{(1)}\rangle$
supported strictly in the $N$-boson sector `FockSector L N`, independently of $N$. -/
theorem trotterMarkovOp_zero_delta_subleading_all_sectors {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (J : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ ψ : FockSpace L, ψ ≠ 0 ∧
      (∀ m : FockConfig L, ψ m ≠ 0 → totalNumber m = N) ∧
      trotterMarkovOp J 0 L ψ = (subleadingEigenvalueTrotter J L : ℂ) • ψ := by
  have heig1 : trotterMarkovOp J 0 L (singleBosonFourierState L (1 : Fin L)) =
      (subleadingEigenvalueTrotter J L : ℂ) • singleBosonFourierState L (1 : Fin L) := by
    rw [trotterMarkovOp_zero_singleBosonFourierState hL J (1 : Fin L),
      singleBosonCirculantEigenvalue_one (by omega) J]
  obtain ⟨hne, hsupp, heig⟩ := trotterMarkovOp_zero_delta_eigenstate_descendant hL J
    (singleBosonFourierState_ne_zero (1 : Fin L))
    (singleBosonFourierState_support_totalNumber (1 : Fin L))
    heig1 (N - 1)
  refine ⟨(globalKMinusOp L ^ (N - 1)) (singleBosonFourierState L (1 : Fin L)), hne, ?_, heig⟩
  intro m hm
  have h1 := hsupp m hm
  omega

end Papers.arxiv_2203_05439
