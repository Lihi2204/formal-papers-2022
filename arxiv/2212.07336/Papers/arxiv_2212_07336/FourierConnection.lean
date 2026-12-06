module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Wing Tat Leung, Hayden
   Schaeffer, "BelNet: Basis enhanced learning, a mesh-free neural operator", arXiv:2212.07336
   (v1), https://arxiv.org/abs/2212.07336. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2212_07336.Defs

/-!
# Discrete Fourier Convolution as a Special Case of Linear BelNet

Formalization under standard Lean axioms of Section 3.1 (`Connection to FNO`,
lines 316–343) of Zecheng Zhang, Wing Tat Leung, and Hayden Schaeffer,
*BelNet: Basis enhanced learning, a mesh-free neural operator* (`arXiv:2212.07336v1`; *Proceedings
of the Royal Society A* **479**, 20230043, 2023, DOI `10.1098/rspa.2023.0043`).

## Main declarations and source correspondence

* **Normalized DFT and inverse (`main.tex` lines 319–324, 333, Eq. (6))**: `dftBasis`,
  `idftBasis`, `dftBasis_eq_exp`, `idftBasis_eq_inv_mul_exp`, `sum_dftBasis_mul_idftBasis`,
  `sum_idftBasis_mul_dftBasis`, `dft`, `idft`, `dft_eq_zmodDft`, `idft_eq_zmodInvDFT`,
  `dft_eq_addChar_dft`, `idft_dft`, `dft_idft`, `dftLinearEquiv`.
* **Cyclic convolution and convolution theorem (`main.tex` lines 325–328, Eq. (7))**:
  `discreteConv` (reusing `AddChar.discreteConv` from
  `PaperLib.Analysis.Fourier.FiniteAbelian`), `discreteConv_apply`, `dft_discreteConv`,
  `idft_dft_discreteConv`, `discreteConv_eq_idft_mul`.
* **Exact `linearBelNetEval` specialization (`main.tex` lines 329–341)**: `fnoBelNetWeight`,
  `discreteConv_eq_sum_idftBasis_fnoBelNetWeight`, `discreteConv_eq_linearBelNetEval`,
  `truncatedFourierConv_eq_linearBelNetEval`.
* **Printed formula counterexamples and `ZMod 4` witness (`main.tex` lines 324, 333)**:
  `literalPaperDftBasis`, `literalPaperIdftBasis`, `literalPaperDftBasis_eq_one`,
  `literalPaperIdftBasis_eq_one`, `unnormalized_dft_convolution_counterexample`,
  `zmodFourConv_linearBelNet_witness`.

## Formula notes

On lines 324 and 333 of `main.tex` (`arXiv:2212.07336v1`), the
discrete Fourier bases on an $M$-point grid are printed as $b(n, k) = e^{-i 2\pi n k}$ and
$w(k, m) = e^{i 2\pi k m}$, omitting the $1 / M$ phase division and $1 / M$ inverse scaling. For
integer indices $e^{\mp i 2\pi n k} = 1$ identically (`literalPaperDftBasis_eq_one`,
`literalPaperIdftBasis_eq_one`), and omitting the $1 / M$ inverse factor rescales $(u * h)(m)$ by
$M$ (`unnormalized_dft_convolution_counterexample`). Restoring $b(n, k) = e^{-2\pi i n k / M}$ and
$w(k, m) = M^{-1} e^{2\pi i k m / M}$ yields exact inversion and `discreteConv_eq_linearBelNetEval`.
-/

public section

namespace Papers.arxiv_2212_07336

open scoped BigOperators Real

/-! ### 1. Normalized discrete Fourier transform and inverse on `ZMod M → ℂ` -/

section DFT

/-- Forward discrete Fourier basis $b(n, k) = e^{-2\pi i n k / M}$ on `ZMod M`, defined via
Mathlib's circle-valued additive character `ZMod.toCircle`. -/
noncomputable def dftBasis (M : ℕ) [NeZero M] (n k : ZMod M) : ℂ :=
  ((ZMod.toCircle (-(n * k)) : Circle) : ℂ)

/-- Definitional unfolding of `dftBasis`. -/
theorem dftBasis_def (M : ℕ) [NeZero M] (n k : ZMod M) :
    dftBasis M n k = ((ZMod.toCircle (-(n * k)) : Circle) : ℂ) := by rfl

/-- Identification of `dftBasis` with Mathlib's `ZMod.stdAddChar`. -/
theorem dftBasis_eq_stdAddChar (M : ℕ) [NeZero M] (n k : ZMod M) :
    dftBasis M n k = ZMod.stdAddChar (-(n * k)) := by rfl

/-- Normalized inverse discrete Fourier basis $w(k, m) = M^{-1} e^{2\pi i k m / M}$ on
`ZMod M`. -/
noncomputable def idftBasis (M : ℕ) [NeZero M] (k m : ZMod M) : ℂ :=
  (M : ℂ)⁻¹ * ((ZMod.toCircle (k * m) : Circle) : ℂ)

/-- Definitional unfolding of `idftBasis`. -/
theorem idftBasis_def (M : ℕ) [NeZero M] (k m : ZMod M) :
    idftBasis M k m = (M : ℂ)⁻¹ * ((ZMod.toCircle (k * m) : Circle) : ℂ) := by rfl

/-- Identification of `idftBasis` with `(M : ℂ)⁻¹ * ZMod.stdAddChar (k * m)`. -/
theorem idftBasis_eq_inv_mul_stdAddChar (M : ℕ) [NeZero M] (k m : ZMod M) :
    idftBasis M k m = (M : ℂ)⁻¹ * ZMod.stdAddChar (k * m) := by rfl

/-- Explicit complex-exponential representation
$b(n, k) = \exp(-2\pi i \, n_{\mathrm{val}} k_{\mathrm{val}} / M)$ on `ZMod M`. -/
theorem dftBasis_eq_exp (M : ℕ) [NeZero M] (n k : ZMod M) :
    dftBasis M n k =
      Complex.exp (-2 * Real.pi * Complex.I * ((n.val : ℂ) * (k.val : ℂ)) / (M : ℂ)) := by
  have hcast : (-(n * k) : ZMod M) = (((-((n.val : ℤ) * (k.val : ℤ))) : ℤ) : ZMod M) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [dftBasis_def, hcast, ZMod.toCircle_intCast]
  congr 1; push_cast; ring

/-- Explicit complex-exponential representation
$w(k, m) = M^{-1} \exp(2\pi i \, k_{\mathrm{val}} m_{\mathrm{val}} / M)$ on `ZMod M`. -/
theorem idftBasis_eq_inv_mul_exp (M : ℕ) [NeZero M] (k m : ZMod M) :
    idftBasis M k m =
      (M : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (m.val : ℂ)) / (M : ℂ)) := by
  have hcast : (k * m : ZMod M) = ((((k.val : ℤ) * (m.val : ℤ)) : ℤ) : ZMod M) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [idftBasis_def, hcast, ZMod.toCircle_intCast]
  congr 2; push_cast; ring

/-- Evaluating `dftBasis` at `n = 0` yields `1`. -/
@[simp, grind =]
theorem dftBasis_zero_left (M : ℕ) [NeZero M] (k : ZMod M) : dftBasis M 0 k = 1 := by
  simp [dftBasis_eq_stdAddChar]

/-- Evaluating `dftBasis` at `k = 0` yields `1`. -/
@[simp, grind =]
theorem dftBasis_zero_right (M : ℕ) [NeZero M] (n : ZMod M) : dftBasis M n 0 = 1 := by
  simp [dftBasis_eq_stdAddChar]

/-- Additivity of `dftBasis` in its first argument:
$b(n_1 + n_2, k) = b(n_1, k) b(n_2, k)$. -/
theorem dftBasis_add_left (M : ℕ) [NeZero M] (n₁ n₂ k : ZMod M) :
    dftBasis M (n₁ + n₂) k = dftBasis M n₁ k * dftBasis M n₂ k := by
  rw [dftBasis_eq_stdAddChar, dftBasis_eq_stdAddChar, dftBasis_eq_stdAddChar,
    add_mul, neg_add, AddChar.map_add_eq_mul]

/-- Symmetry of `dftBasis`: $b(n, k) = b(k, n)$. -/
theorem dftBasis_symm (M : ℕ) [NeZero M] (n k : ZMod M) : dftBasis M n k = dftBasis M k n := by
  rw [dftBasis_def, dftBasis_def, mul_comm]

/-- Primal character orthogonality on `ZMod M`:
$\sum_{k \in \mathbb{Z}/M\mathbb{Z}} b(n, k) w(k, m) = \delta_{n, m}$. -/
theorem sum_dftBasis_mul_idftBasis (M : ℕ) [NeZero M] (n m : ZMod M) :
    ∑ k : ZMod M, dftBasis M n k * idftBasis M k m = if n = m then 1 else 0 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hterm : (fun k : ZMod M ↦ dftBasis M n k * idftBasis M k m) =
      fun k ↦ (M : ℂ)⁻¹ * ZMod.stdAddChar ((m - n) * k) := by
    ext k
    rw [dftBasis_eq_stdAddChar, idftBasis_eq_inv_mul_stdAddChar]
    have hmul : ZMod.stdAddChar (-(n * k)) * ZMod.stdAddChar (k * m) =
        ZMod.stdAddChar ((m - n) * k) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc
      ZMod.stdAddChar (-(n * k)) * ((M : ℂ)⁻¹ * ZMod.stdAddChar (k * m)) =
          (M : ℂ)⁻¹ * (ZMod.stdAddChar (-(n * k)) * ZMod.stdAddChar (k * m)) := by ring
      _ = (M : ℂ)⁻¹ * ZMod.stdAddChar ((m - n) * k) := by rw [hmul]
  rw [Fintype.sum_congr _ _ (congrFun hterm), ← Finset.mul_sum]
  split_ifs with hnm
  · subst hnm; simp [ZMod.card, inv_mul_cancel₀ hM]
  · have hprim := ZMod.isPrimitive_stdAddChar M (sub_ne_zero.mpr (Ne.symm hnm))
    simp_rw [← AddChar.mulShift_apply]
    rw [AddChar.sum_eq_zero_of_ne_one hprim, mul_zero]

/-- Dual character orthogonality on `ZMod M`:
$\sum_{n \in \mathbb{Z}/M\mathbb{Z}} w(k_1, n) b(n, k_2) = \delta_{k_1, k_2}$. -/
theorem sum_idftBasis_mul_dftBasis (M : ℕ) [NeZero M] (k₁ k₂ : ZMod M) :
    ∑ n : ZMod M, idftBasis M k₁ n * dftBasis M n k₂ = if k₁ = k₂ then 1 else 0 := by
  have hswap : (∑ n : ZMod M, idftBasis M k₁ n * dftBasis M n k₂) =
      ∑ n : ZMod M, dftBasis M k₂ n * idftBasis M n k₁ :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [dftBasis_symm, idftBasis_def, idftBasis_def, mul_comm k₁ n]; ring
  rw [hswap, sum_dftBasis_mul_idftBasis]
  by_cases hk : k₁ = k₂ <;> simp [hk, eq_comm]

/-- Discrete Fourier transform
$\mathcal{F}(u)(k) = \sum_{n \in \mathbb{Z}/M\mathbb{Z}} u(n) b(n, k)$ on `ZMod M → ℂ`. -/
noncomputable def dft {M : ℕ} [NeZero M] (u : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  ∑ n : ZMod M, u n * dftBasis M n k

/-- Definitional unfolding of `dft`. -/
theorem dft_def {M : ℕ} [NeZero M] (u : ZMod M → ℂ) :
    dft u = fun k ↦ ∑ n : ZMod M, u n * dftBasis M n k := by rfl

/-- Pointwise evaluation formula for `dft`. -/
theorem dft_apply {M : ℕ} [NeZero M] (u : ZMod M → ℂ) (k : ZMod M) :
    dft u k = ∑ n : ZMod M, u n * dftBasis M n k := by rfl

/-- Inverse discrete Fourier transform
$\mathcal{F}^{-1}(v)(m) = \sum_{k \in \mathbb{Z}/M\mathbb{Z}} v(k) w(k, m)$ on `ZMod M → ℂ`. -/
noncomputable def idft {M : ℕ} [NeZero M] (v : ZMod M → ℂ) (m : ZMod M) : ℂ :=
  ∑ k : ZMod M, v k * idftBasis M k m

/-- Definitional unfolding of `idft`. -/
theorem idft_def {M : ℕ} [NeZero M] (v : ZMod M → ℂ) :
    idft v = fun m ↦ ∑ k : ZMod M, v k * idftBasis M k m := by rfl

/-- Pointwise evaluation formula for `idft`. -/
theorem idft_apply {M : ℕ} [NeZero M] (v : ZMod M → ℂ) (m : ZMod M) :
    idft v m = ∑ k : ZMod M, v k * idftBasis M k m := by rfl

/-- Exact agreement between `dft` and Mathlib's `ZMod.dft`. -/
theorem dft_eq_zmodDft {M : ℕ} [NeZero M] (u : ZMod M → ℂ) : dft u = ZMod.dft u := by
  ext k; rw [dft_apply, ZMod.dft_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [dftBasis_eq_stdAddChar, smul_eq_mul, mul_comm]

/-- Exact agreement between `idft` and Mathlib's `ZMod.dft.symm`. -/
theorem idft_eq_zmodInvDFT {M : ℕ} [NeZero M] (v : ZMod M → ℂ) : idft v = ZMod.dft.symm v := by
  ext m; rw [idft_apply, ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [idftBasis_eq_inv_mul_stdAddChar, smul_eq_mul]; ring

/-- Compatibility of `dft` with `AddChar.dft` evaluated at the shifted standard character. -/
theorem dft_eq_addChar_dft {M : ℕ} [NeZero M] (u : ZMod M → ℂ) (k : ZMod M) :
    dft u k = AddChar.dft u (ZMod.stdAddChar.mulShift k) := by
  rw [dft_apply, AddChar.dft_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dftBasis_eq_stdAddChar, AddChar.mulShift_apply, smul_eq_mul, mul_comm]; congr 2; ring

/-- Left Fourier inversion on `ZMod M → ℂ`: $\mathcal{F}^{-1}(\mathcal{F}(u)) = u$. -/
@[simp, grind =]
theorem idft_dft {M : ℕ} [NeZero M] (u : ZMod M → ℂ) : idft (dft u) = u := by
  rw [dft_eq_zmodDft, idft_eq_zmodInvDFT, ZMod.dft.symm_apply_apply]

/-- Right Fourier inversion on `ZMod M → ℂ`: $\mathcal{F}(\mathcal{F}^{-1}(v)) = v$. -/
@[simp, grind =]
theorem dft_idft {M : ℕ} [NeZero M] (v : ZMod M → ℂ) : dft (idft v) = v := by
  rw [idft_eq_zmodInvDFT, dft_eq_zmodDft, ZMod.dft.apply_symm_apply]

/-- `dft` and `idft` packaged as a $\mathbb{C}$-linear equivalence
`(ZMod M → ℂ) ≃ₗ[ℂ] (ZMod M → ℂ)`. -/
noncomputable def dftLinearEquiv (M : ℕ) [NeZero M] : (ZMod M → ℂ) ≃ₗ[ℂ] (ZMod M → ℂ) where
  toFun := dft
  invFun := idft
  map_add' u₁ u₂ := by rw [dft_eq_zmodDft, dft_eq_zmodDft, dft_eq_zmodDft, map_add]
  map_smul' c u := by rw [dft_eq_zmodDft, dft_eq_zmodDft, map_smul, RingHom.id_apply]
  left_inv := idft_dft
  right_inv := dft_idft

/-- Forward evaluation of `dftLinearEquiv`. -/
@[simp, grind =]
theorem dftLinearEquiv_apply (M : ℕ) [NeZero M] (u : ZMod M → ℂ) :
    dftLinearEquiv M u = dft u := by rfl

/-- Inverse evaluation of `dftLinearEquiv`. -/
@[simp, grind =]
theorem dftLinearEquiv_symm_apply (M : ℕ) [NeZero M] (v : ZMod M → ℂ) :
    (dftLinearEquiv M).symm v = idft v := by rfl

end DFT

/-! ### 2. Discrete cyclic convolution and the discrete convolution theorem -/

section Convolution

/-- Discrete cyclic convolution $(u * h)(m) = \sum_{n \in \mathbb{Z}/M\mathbb{Z}} u(n) h(m - n)$
on `ZMod M → ℂ`, reusing `AddChar.discreteConv`. -/
abbrev discreteConv {M : ℕ} [NeZero M] (u h : ZMod M → ℂ) : ZMod M → ℂ :=
  AddChar.discreteConv u h

/-- Pointwise evaluation formula for `discreteConv`. -/
theorem discreteConv_apply {M : ℕ} [NeZero M] (u h : ZMod M → ℂ) (m : ZMod M) :
    discreteConv u h m = ∑ n : ZMod M, u n * h (m - n) :=
  AddChar.discreteConv_apply u h m

/-- Multiplicativity of `dft` under cyclic convolution:
$\mathcal{F}(u * h)(k) = \mathcal{F}(u)(k) \mathcal{F}(h)(k)$. -/
theorem dft_discreteConv {M : ℕ} [NeZero M] (u h : ZMod M → ℂ) (k : ZMod M) :
    dft (discreteConv u h) k = dft u k * dft h k := by
  simpa only [dft_eq_addChar_dft] using
    AddChar.dft_discreteConv_apply u h (ZMod.stdAddChar.mulShift k)

/-- Exact Fourier inversion of a cyclic convolution:
$\mathcal{F}^{-1}(\mathcal{F}(u * h)) = u * h$. -/
theorem idft_dft_discreteConv {M : ℕ} [NeZero M] (u h : ZMod M → ℂ) :
    idft (dft (discreteConv u h)) = discreteConv u h :=
  idft_dft (discreteConv u h)

/-- Discrete convolution theorem on `ZMod M → ℂ`:
$u * h = \mathcal{F}^{-1}(k \mapsto \mathcal{F}(u)(k) \mathcal{F}(h)(k))$. -/
theorem discreteConv_eq_idft_mul {M : ℕ} [NeZero M] (u h : ZMod M → ℂ) :
    discreteConv u h = idft (fun k ↦ dft u k * dft h k) := by
  rw [← idft_dft (discreteConv u h)]
  congr 1
  ext k
  exact dft_discreteConv u h k

end Convolution

/-! ### 3. Exact reduction of discrete Fourier convolution to `linearBelNetEval` -/

section FNOBridge

/-- Coupled Fourier projection weight
$r(n, k) = b(n, k) \sum_{l \in \mathbb{Z}/M\mathbb{Z}} h(l) b(l, k)$ associated with convolution
kernel `h : ZMod M → ℂ`. -/
noncomputable def fnoBelNetWeight {M : ℕ} [NeZero M] (h : ZMod M → ℂ) (n k : ZMod M) : ℂ :=
  dftBasis M n k * ∑ l : ZMod M, h l * dftBasis M l k

/-- Definitional unfolding of `fnoBelNetWeight`. -/
theorem fnoBelNetWeight_def {M : ℕ} [NeZero M] (h : ZMod M → ℂ) (n k : ZMod M) :
    fnoBelNetWeight h n k = dftBasis M n k * ∑ l : ZMod M, h l * dftBasis M l k := by rfl

/-- Identification of `fnoBelNetWeight` in terms of `dftBasis` and `dft`. -/
@[simp, grind =]
theorem fnoBelNetWeight_apply {M : ℕ} [NeZero M] (h : ZMod M → ℂ) (n k : ZMod M) :
    fnoBelNetWeight h n k = dftBasis M n k * dft h k := by rfl

/-- Modewise expansion of cyclic convolution in terms of `idftBasis` and `fnoBelNetWeight`:
$(u * h)(m) = \sum_k w(k, m) \sum_n r(n, k) u(n)$. -/
theorem discreteConv_eq_sum_idftBasis_fnoBelNetWeight {M : ℕ} [NeZero M]
    (u h : ZMod M → ℂ) (m : ZMod M) :
    discreteConv u h m =
      ∑ k : ZMod M, idftBasis M k m * ∑ n : ZMod M, fnoBelNetWeight h n k * u n := by
  have hconv := congrFun (discreteConv_eq_idft_mul u h) m
  rw [hconv, idft_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft_apply, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_mul _ _ _).trans ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fnoBelNetWeight_apply]
  ring

/-- Exact specialization of `linearBelNetEval`: every discrete cyclic convolution operator
$u \mapsto u * h$ on `ZMod M → ℂ` is an exact instance of `linearBelNetEval` with construction
basis `idftBasis M`, projection weights `fun k n ↦ fnoBelNetWeight h n k`, and grid sensors
`id : ZMod M → ZMod M`. -/
theorem discreteConv_eq_linearBelNetEval {M : ℕ} [NeZero M]
    (u h : ZMod M → ℂ) (m : ZMod M) :
    discreteConv u h m =
      linearBelNetEval (fun k x ↦ idftBasis M k x) (fun k n ↦ fnoBelNetWeight h n k) id u m := by
  rw [linearBelNetEval_apply, discreteConv_eq_sum_idftBasis_fnoBelNetWeight]
  rfl

/-- Frequency-truncated linear FNO layer over any subset of wave numbers `S : Finset (ZMod M)` as
an exact `S`-indexed `linearBelNetEval` operator. -/
theorem truncatedFourierConv_eq_linearBelNetEval {M : ℕ} [NeZero M]
    (S : Finset (ZMod M)) (u h : ZMod M → ℂ) (m : ZMod M) :
    ∑ k ∈ S, (dft u k * dft h k) * idftBasis M k m =
      linearBelNetEval (fun (k : S) x ↦ idftBasis M k.1 x)
        (fun (k : S) n ↦ fnoBelNetWeight h n k.1) id u m := by
  rw [linearBelNetEval_apply, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fnoBelNetWeight_apply, Function.id_def]
  ring

end FNOBridge

/-! ### 4. Unnormalized wave-number and inverse-scaling counterexamples -/

section Counterexamples

/-- Literal unnormalized forward exponential $\exp(-i 2\pi n k)$ evaluated at integer grid/mode
indices $n, k \in \mathbb{Z}$ without division by $M$. -/
noncomputable def literalPaperDftBasis (n k : ℤ) : ℂ :=
  Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) * (k : ℂ))

/-- Definitional unfolding of `literalPaperDftBasis`. -/
theorem literalPaperDftBasis_def (n k : ℤ) :
    literalPaperDftBasis n k =
      Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) * (k : ℂ)) := by rfl

/-- Literal unnormalized inverse exponential $\exp(i 2\pi k m)$ evaluated at integer mode/grid
indices $k, m \in \mathbb{Z}$ without division by $M$ or $1 / M$ scaling. -/
noncomputable def literalPaperIdftBasis (k m : ℤ) : ℂ :=
  Complex.exp (Complex.I * 2 * Real.pi * (k : ℂ) * (m : ℂ))

/-- Definitional unfolding of `literalPaperIdftBasis`. -/
theorem literalPaperIdftBasis_def (k m : ℤ) :
    literalPaperIdftBasis k m =
      Complex.exp (Complex.I * 2 * Real.pi * (k : ℂ) * (m : ℂ)) := by rfl

/-- Because $2\pi i$ is a period of $\exp$ and $n k \in \mathbb{Z}$, `literalPaperDftBasis n k = 1`
for all $n, k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem literalPaperDftBasis_eq_one (n k : ℤ) : literalPaperDftBasis n k = 1 := by
  rw [literalPaperDftBasis_def]
  have harg : -Complex.I * 2 * Real.pi * (n : ℂ) * (k : ℂ) =
      ((-(n * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I (-(n * k))

/-- Because $2\pi i$ is a period of $\exp$ and $k m \in \mathbb{Z}$,
`literalPaperIdftBasis k m = 1` for all $k, m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem literalPaperIdftBasis_eq_one (k m : ℤ) : literalPaperIdftBasis k m = 1 := by
  rw [literalPaperIdftBasis_def]
  have harg : Complex.I * 2 * Real.pi * (k : ℂ) * (m : ℂ) =
      ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I (k * m)

private lemma discreteConv_single_zero_left {M : ℕ} [NeZero M] (h : ZMod M → ℂ) :
    discreteConv (Pi.single 0 1) h = h := by
  ext m
  rw [discreteConv_apply, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [Pi.single_eq_of_ne hn]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Counterexample on `ZMod 2` with unit impulse signals `u = h = Pi.single 0 1`: the true cyclic
convolution satisfies $(u * h)(0) = 1$ and $(u * h)(1) = 0$, whereas both the unnormalized
exponentials `literalPaperDftBasis`/`literalPaperIdftBasis` and the unscaled inverse basis
`ZMod.toCircle (k * m)` yield $2 \neq 1$ at $m = 0$. -/
theorem unnormalized_dft_convolution_counterexample :
    let u : ZMod 2 → ℂ := Pi.single 0 1
    let h : ZMod 2 → ℂ := Pi.single 0 1
    discreteConv u h 0 = 1 ∧
      discreteConv u h 1 = 0 ∧
      (∀ m : ZMod 2,
        (∑ k : ZMod 2,
          (∑ n : ZMod 2, u n * literalPaperDftBasis (n.val : ℤ) (k.val : ℤ)) *
            (∑ n : ZMod 2, h n * literalPaperDftBasis (n.val : ℤ) (k.val : ℤ)) *
            literalPaperIdftBasis (k.val : ℤ) (m.val : ℤ)) = 2) ∧
      (fun m : ZMod 2 ↦
        ∑ k : ZMod 2,
          (∑ n : ZMod 2, u n * literalPaperDftBasis (n.val : ℤ) (k.val : ℤ)) *
            (∑ n : ZMod 2, h n * literalPaperDftBasis (n.val : ℤ) (k.val : ℤ)) *
            literalPaperIdftBasis (k.val : ℤ) (m.val : ℤ)) ≠ discreteConv u h ∧
      (∑ k : ZMod 2,
        (∑ n : ZMod 2, u n * dftBasis 2 n k) *
          (∑ n : ZMod 2, h n * dftBasis 2 n k) *
          ((ZMod.toCircle (k * (0 : ZMod 2)) : Circle) : ℂ)) = 2 ∧
      (∑ k : ZMod 2,
        (∑ n : ZMod 2, u n * dftBasis 2 n k) *
          (∑ n : ZMod 2, h n * dftBasis 2 n k) *
          ((ZMod.toCircle (k * (0 : ZMod 2)) : Circle) : ℂ)) ≠ discreteConv u h 0 := by
  dsimp only
  let δ : ZMod 2 → ℂ := Pi.single 0 1
  have hc0 : discreteConv δ δ 0 = 1 := by
    rw [discreteConv_single_zero_left]
    simp [δ]
  have hc1 : discreteConv δ δ 1 = 0 := by
    rw [discreteConv_single_zero_left]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    exact Pi.single_eq_of_ne h10 1
  have hsum_delta : (∑ n : ZMod 2, δ n) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [δ]
    · intro n _ hn; exact Pi.single_eq_of_ne hn 1
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hlit : ∀ m : ZMod 2,
      (∑ k : ZMod 2,
        (∑ n : ZMod 2, δ n * literalPaperDftBasis (n.val : ℤ) (k.val : ℤ)) *
          (∑ n : ZMod 2, δ n * literalPaperDftBasis (n.val : ℤ) (k.val : ℤ)) *
          literalPaperIdftBasis (k.val : ℤ) (m.val : ℤ)) = 2 := fun m ↦ by
    simp only [literalPaperDftBasis_eq_one, literalPaperIdftBasis_eq_one, mul_one, hsum_delta]
    simp [ZMod.card]
  have hunscaled :
      (∑ k : ZMod 2,
        (∑ n : ZMod 2, δ n * dftBasis 2 n k) *
          (∑ n : ZMod 2, δ n * dftBasis 2 n k) *
          ((ZMod.toCircle (k * (0 : ZMod 2)) : Circle) : ℂ)) = 2 := by
    have hdft_delta : ∀ k : ZMod 2, (∑ n : ZMod 2, δ n * dftBasis 2 n k) = 1 := fun k ↦ by
      rw [Finset.sum_eq_single 0]
      · simp [δ]
      · intro n _ hn; simp [δ, Pi.single_eq_of_ne hn]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp [hdft_delta, ZMod.card]
  refine ⟨hc0, hc1, hlit, ?_, hunscaled, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    rw [hlit 0, hc0] at h0
    norm_num at h0
  · rw [hunscaled, hc0]
    norm_num

end Counterexamples

/-! ### 5. Concrete non-vacuity witness on `ZMod 4` -/

section Witness

/-- Concrete `ZMod 4` witness with asymmetric multi-point signals `u = (1, 2, 0, 0)` and
`h = (3, 0, 1, 0)`: `discreteConv u h` takes four pairwise distinct nonzero values `(3, 6, 1, 2)`
and agrees identically with `linearBelNetEval` equipped with `idftBasis 4` and
`fnoBelNetWeight h`. -/
theorem zmodFourConv_linearBelNet_witness :
    let u : ZMod 4 → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then 2 else 0
    let h : ZMod 4 → ℂ := fun n ↦ if n = 0 then 3 else if n = 2 then 1 else 0
    discreteConv u h 0 = 3 ∧
      discreteConv u h 1 = 6 ∧
      discreteConv u h 2 = 1 ∧
      discreteConv u h 3 = 2 ∧
      ∀ m : ZMod 4,
        linearBelNetEval (fun k x ↦ idftBasis 4 k x) (fun k n ↦ fnoBelNetWeight h n k) id u m =
          discreteConv u h m := by
  dsimp only
  let u : ZMod 4 → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then 2 else 0
  let h : ZMod 4 → ℂ := fun n ↦ if n = 0 then 3 else if n = 2 then 1 else 0
  have hsum4 (f : ZMod 4 → ℂ) : (∑ n : ZMod 4, f n) = f 0 + f 1 + f 2 + f 3 := by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
      Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
      Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))), Finset.sum_singleton]
    ring
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 2 := by simp [u, show (1 : ZMod 4) ≠ 0 by decide]
  have hu2 : u 2 = 0 := by
    simp [u, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
  have hu3 : u 3 = 0 := by
    simp [u, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide]
  have hh0 : h 0 = 3 := by simp [h]
  have hh1 : h 1 = 0 := by
    simp [h, show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide]
  have hh2 : h 2 = 1 := by simp [h, show (2 : ZMod 4) ≠ 0 by decide]
  have hh3 : h 3 = 0 := by
    simp [h, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  have hconv_simp (m : ZMod 4) : discreteConv u h m = h m + 2 * h (m - 1) := by
    rw [discreteConv_apply, hsum4, hu0, hu1, hu2, hu3, sub_zero]; ring
  refine ⟨?_, ?_, ?_, ?_, fun m ↦ (discreteConv_eq_linearBelNetEval u h m).symm⟩
  · rw [hconv_simp, show (0 - 1 : ZMod 4) = 3 by decide, hh0, hh3]; norm_num
  · rw [hconv_simp, sub_self, hh1, hh0]; norm_num
  · rw [hconv_simp, show (2 - 1 : ZMod 4) = 1 by decide, hh2, hh1]; norm_num
  · rw [hconv_simp, show (3 - 1 : ZMod 4) = 2 by decide, hh3, hh2]; norm_num

end Witness

end Papers.arxiv_2212_07336
