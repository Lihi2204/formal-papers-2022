module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08771.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Background Quasi-Newton Theory and Wright Complementarity Bounds (`arXiv:2208.08771`)

Implements Section 2 (`back`) of Gondzio and Sobral (2022) plus the standard Wright (1997)
complementarity estimates used in Sections 3–4:

1. Invertibility of `kktJacobian` (`isUnit_kktJacobian`, `kktJacobian_mul_inv`).
2. Broyden "bad" algebraic identities (`broydenBadStep_eq_add`, `broydenBadChain_eq_sum`,
   `matProdSeq_proj_mulVec`, `broydenBadChain_mulVec_eq`), secant vector expansion
   `secantY_eq_formula` (`def:skyk`), and Lemma 1 (`l:bbroyd`, `broydenBadChain_kktJacobian_mulVec`)
   with its `ℓ = 1` specialization (`IsQNStep.kktJacobian_prev_mulVec`).
3. Complementarity expansion identities `newtonStep_comp_prod` (`CProds-kp1`),
   `qnStep_useful_result` (`useful-result`), `qnStep_error_comp` (`errorZdXpXdZ`),
   `qnStep_single_prod` (`NewComplProds`, `singleProd`), and `qnStep_dotProduct_eq` (`CP-afterQN`).
4. Orthogonal rank-1 projection bound `abs_broydenGamma_one_le` (`projection`) and Lemma 2
   (`l:ykbnd`, `secantY_vecNorm_ge`).
5. Wright (1997) Lemmas 5.3, 5.4, and 5.10 (`vecNorm_mul_le_of_dotProduct_eq_zero`,
   `newton_comp_norm_le_n2`, `newton_comp_norm_le_ns`).
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section JacobianInvertibility

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `kktJacobian A x z` is invertible whenever `A` has full row rank and `x, z > 0`. -/
theorem isUnit_kktJacobian [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ}
    {x z : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j) :
    IsUnit (kktJacobian A x z) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hvne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  set dx := v ∘ Sum.inl
  set dlam := v ∘ Sum.inr ∘ Sum.inl
  set dz := v ∘ Sum.inr ∘ Sum.inr
  have hv_pack : v = packKKT dx dlam dz := by
    ext (i | p | q) <;> simp [dx, dlam, dz]
  rw [hv_pack, kktJacobian_mulVec_packKKT, ← packKKT_zero, packKKT_inj_iff] at hv0
  obtain ⟨h1, h2, h3⟩ := hv0
  have huniq := existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
    (fun j ↦ ⟨hx j, hz j⟩) 0 0 0
  have hsol_v : IsUnreducedNewtonStep 0 A x z 0 0 0 dx dlam dz := by
    rw [isUnreducedNewtonStep_iff]
    refine ⟨h2, ?_, h3⟩
    simpa only [neg_zero, Matrix.zero_mulVec, zero_add] using h1
  have hsol_0 : IsUnreducedNewtonStep 0 A x z 0 0 0 (0 : n → ℝ) (0 : m → ℝ) (0 : n → ℝ) := by
    rw [isUnreducedNewtonStep_iff]
    refine ⟨Matrix.mulVec_zero _, ?_, ?_⟩
    · simp
    · ext j; simp
  have heq : (dx, dlam, dz) = (0, 0, 0) := huniq.unique hsol_v hsol_0
  simp only [Prod.mk.injEq] at heq
  apply hvne
  rw [hv_pack, heq.1, heq.2.1, heq.2.2, packKKT_zero]

theorem kktJacobian_mul_inv [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ}
    {x z : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j) :
    kktJacobian A x z * (kktJacobian A x z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kktJacobian hA hx hz))

theorem kktJacobian_mulVec_inv_mulVec [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ}
    {x z : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j)
    (v : n ⊕ m ⊕ n → ℝ) :
    kktJacobian A x z *ᵥ ((kktJacobian A x z)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, kktJacobian_mul_inv hA hx hz, Matrix.one_mulVec]

end JacobianInvertibility

section BroydenIdentities

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
private theorem vecMulVec_mulVec_real (u v w : N → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  simpa [smul_eq_mul] using Matrix.vecMulVec_mulVec u v w

omit [DecidableEq N] in
private theorem finset_sum_mulVec {ι M : Type*} (s : Finset ι)
    (f : ι → Matrix M N ℝ) (v : N → ℝ) :
    (∑ i ∈ s, f i) *ᵥ v = ∑ i ∈ s, f i *ᵥ v := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.zero_mulVec]
  | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem broydenProj_mulVec (y v : N → ℝ) :
    broydenProj y *ᵥ v = v - ((y ⬝ᵥ v) / (y ⬝ᵥ y)) • y := by
  rw [broydenProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_real, smul_smul, one_div_mul_eq_div]

/-- Additive Broyden "bad" update identity (`bbroyd1`). -/
theorem broydenBadStep_eq_add (H : Matrix N N ℝ) (s y : N → ℝ) :
    broydenBadStep H s y = H + (1 / (y ⬝ᵥ y)) • Matrix.vecMulVec (s - H *ᵥ y) y := by
  rw [broydenBadStep_def, broydenProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_vecMulVec, sub_eq_add_neg, add_assoc]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

theorem broydenBadStep_mulVec_secant (H : Matrix N N ℝ) (s y : N → ℝ) (hy : y ≠ 0) :
    broydenBadStep H s y *ᵥ y = s := by
  have hyy : y ⬝ᵥ y ≠ 0 := dotProduct_self_eq_zero.not.mpr hy
  rw [broydenBadStep_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real,
    smul_smul, one_div_mul_eq_div, div_self hyy, one_smul, add_sub_cancel]

/-- Multi-step explicit sum formula for Broyden "bad" updates (`bbroyd2`). -/
theorem broydenBadChain_eq_sum (H0 : Matrix N N ℝ) (s y : ℕ → N → ℝ) (base ℓ : ℕ) :
    broydenBadChain H0 s y base ℓ =
      H0 * matProdSeq (fun j ↦ broydenProj (y j)) base ℓ +
        ∑ i ∈ Finset.Icc 1 ℓ,
          ((1 / (y (base + ℓ - i) ⬝ᵥ y (base + ℓ - i))) •
            Matrix.vecMulVec (s (base + ℓ - i)) (y (base + ℓ - i))) *
            matProdSeq (fun j ↦ broydenProj (y j)) (base + ℓ - i + 1) (i - 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [broydenBadChain_succ, broydenBadStep_def, ih, Matrix.add_mul, Matrix.mul_assoc,
      ← matProdSeq_succ, add_assoc]
    congr 1
    have hsum_mul :
        (∑ i ∈ Finset.Icc 1 ℓ,
          ((1 / (y (base + ℓ - i) ⬝ᵥ y (base + ℓ - i))) •
            Matrix.vecMulVec (s (base + ℓ - i)) (y (base + ℓ - i))) *
            matProdSeq (fun j ↦ broydenProj (y j)) (base + ℓ - i + 1) (i - 1)) *
          broydenProj (y (base + ℓ)) =
        ∑ i ∈ Finset.Icc 1 ℓ,
          ((1 / (y (base + (ℓ + 1) - (i + 1)) ⬝ᵥ y (base + (ℓ + 1) - (i + 1)))) •
            Matrix.vecMulVec (s (base + (ℓ + 1) - (i + 1))) (y (base + (ℓ + 1) - (i + 1)))) *
            matProdSeq (fun j ↦ broydenProj (y j)) (base + (ℓ + 1) - (i + 1) + 1)
              (i + 1 - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiℓ : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
      have hsub : base + (ℓ + 1) - (i + 1) = base + ℓ - i := by omega
      have hlen : (i + 1 - 1 : ℕ) = (i - 1) + 1 := by omega
      have hind : base + ℓ - i + 1 + (i - 1) = base + ℓ := by omega
      rw [hsub, hlen, Matrix.mul_assoc]
      congr 2
      rw [matProdSeq_succ, hind]
    have hIcc : Finset.Icc 1 (ℓ + 1) = insert 1 ((Finset.Icc 1 ℓ).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨hx1, hx2⟩
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
    have h1_not : (1 : ℕ) ∉ (Finset.Icc 1 ℓ).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc]
      rintro ⟨a, ⟨ha1, _⟩, ha⟩; omega
    have htop : base + (ℓ + 1) - 1 = base + ℓ := by omega
    rw [hsum_mul, hIcc, Finset.sum_insert h1_not,
      Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    simp only [htop, Nat.sub_self, matProdSeq_zero, Matrix.mul_one]
    rw [add_comm]

theorem matProdSeq_proj_mulVec (y : ℕ → N → ℝ) (base ℓ : ℕ) (v : N → ℝ) :
    matProdSeq (fun j ↦ broydenProj (y j)) base ℓ *ᵥ v =
      v - ∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v • y (base + ℓ - i) := by
  induction ℓ generalizing v with
  | zero => simp
  | succ ℓ ih =>
    rw [matProdSeq_succ, ← Matrix.mulVec_mulVec, ih (broydenProj (y (base + ℓ)) *ᵥ v)]
    have htop : base + (ℓ + 1) - 1 = base + ℓ := by omega
    have hγ1 : ((y (base + ℓ) ⬝ᵥ v) / (y (base + ℓ) ⬝ᵥ y (base + ℓ))) =
        broydenGamma y (base + (ℓ + 1)) 1 v := by
      rw [broydenGamma_one, htop]
    have hγ_shift : ∀ i ∈ Finset.Icc 1 ℓ,
        broydenGamma y (base + ℓ) i (broydenProj (y (base + ℓ)) *ᵥ v) =
          broydenGamma y (base + (ℓ + 1)) (i + 1) v := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiℓ : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
      rw [broydenGamma_def, broydenGamma_def]
      have hidx : base + (ℓ + 1) - (i + 1) = base + ℓ - i := by omega
      have hidx1 : base + ℓ - i + 1 + (i - 1) = base + ℓ := by omega
      have hlen : (i + 1 - 1 : ℕ) = (i - 1) + 1 := by omega
      rw [hidx, hlen, matProdSeq_succ, hidx1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have hIcc : Finset.Icc 1 (ℓ + 1) = insert 1 ((Finset.Icc 1 ℓ).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨hx1, hx2⟩
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
    have h1_not : (1 : ℕ) ∉ (Finset.Icc 1 ℓ).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨a, ⟨ha1, _⟩, ha⟩; omega
    have hsum_eq : ∑ i ∈ Finset.Icc 1 ℓ,
        broydenGamma y (base + ℓ) i (broydenProj (y (base + ℓ)) *ᵥ v) • y (base + ℓ - i) =
        ∑ i ∈ (Finset.Icc 1 ℓ).image (· + 1),
          broydenGamma y (base + (ℓ + 1)) i v • y (base + (ℓ + 1) - i) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hγ_shift i hi, show base + (ℓ + 1) - (i + 1) = base + ℓ - i by omega]
    rw [hIcc, Finset.sum_insert h1_not, ← hsum_eq, broydenProj_mulVec, ← hγ1, htop]
    abel

/-- Expansion of `H_k v` into `H_{k-ℓ} v + ∑_{i=1}^ℓ γ_i (s_{k-i} - H_{k-ℓ} y_{k-i})`. -/
theorem broydenBadChain_mulVec_eq (H0 : Matrix N N ℝ) (s y : ℕ → N → ℝ) (base ℓ : ℕ)
    (v : N → ℝ) :
    broydenBadChain H0 s y base ℓ *ᵥ v =
      H0 *ᵥ v + ∑ i ∈ Finset.Icc 1 ℓ,
        broydenGamma y (base + ℓ) i v • (s (base + ℓ - i) - H0 *ᵥ y (base + ℓ - i)) := by
  rw [broydenBadChain_eq_sum, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    matProdSeq_proj_mulVec, Matrix.mulVec_sub, finset_sum_mulVec]
  have hsum1 :
      H0 *ᵥ ∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v • y (base + ℓ - i) =
        ∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v • (H0 *ᵥ y (base + ℓ - i)) := by
    induction Finset.Icc 1 ℓ using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha, Matrix.mulVec_add, Matrix.mulVec_smul, ih]
  have hsum2 :
      ∑ i ∈ Finset.Icc 1 ℓ,
          (((1 / (y (base + ℓ - i) ⬝ᵥ y (base + ℓ - i))) •
              Matrix.vecMulVec (s (base + ℓ - i)) (y (base + ℓ - i))) *
            matProdSeq (fun j ↦ broydenProj (y j)) (base + ℓ - i + 1) (i - 1)) *ᵥ v =
        ∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v • s (base + ℓ - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real, smul_smul,
      broydenGamma_def, one_div_mul_eq_div, Matrix.dotProduct_mulVec]
  rw [hsum1, hsum2]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

end BroydenIdentities

section LemmaBbroyd

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exact block formula for the LP secant residual difference `y_j = F_{j+1} - F_j` (`def:skyk`). -/
theorem secantY_eq_formula (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {α : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    {xNext : n → ℝ} {lamNext : m → ℝ} {zNext : n → ℝ}
    (hx : xNext = x + α • dx) (hlam : lamNext = lam + α • dlam)
    (hz : zNext = z + α • dz) :
    secantY A b c x lam z xNext lamNext zNext =
      packKKT (α • (Aᵀ *ᵥ dlam + dz)) (α • (A *ᵥ dx))
        (fun j ↦ xNext j * zNext j - x j * z j) := by
  ext (j | p | j)
  · simp only [secantY_def, Pi.sub_apply, kktMap_inl, packKKT_inl, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hlam, hz, Matrix.mulVec_add, Matrix.mulVec_smul]
    ring
  · simp only [secantY_def, Pi.sub_apply, kktMap_inr_inl, packKKT_inr_inl, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hx, Matrix.mulVec_add, Matrix.mulVec_smul]
    ring
  · simp [secantY_def]

/-- **Lemma 1 (`l:bbroyd`)**: Solving `r = H_k v` via `ℓ` Broyden "bad" updates from
`H_{k-ℓ} = J_{k-ℓ}⁻¹` is equivalent to solving `J_{k-ℓ} r = v + [0, 0, ∑ γ_i (...)]`. -/
theorem broydenBadChain_kktJacobian_mulVec [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ} {α : ℕ → ℝ}
    (hA : A.HasFullRowRank) {base ℓ : ℕ}
    (hx_pos : ∀ j, 0 < x base j) (hz_pos : ∀ j, 0 < z base j)
    (hx_step : ∀ i, x (i + 1) = x i + α i • dx i)
    (hlam_step : ∀ i, lam (i + 1) = lam i + α i • dlam i)
    (hz_step : ∀ i, z (i + 1) = z i + α i • dz i)
    (v : n ⊕ m ⊕ n → ℝ) :
    let s := fun i ↦ secantS (α i) (dx i) (dlam i) (dz i)
    let y := fun i ↦ secantY A b c (x i) (lam i) (z i) (x (i + 1)) (lam (i + 1)) (z (i + 1))
    let H0 := (kktJacobian A (x base) (z base))⁻¹
    kktJacobian A (x base) (z base) *ᵥ (broydenBadChain H0 s y base ℓ *ᵥ v) =
      v + packKKT 0 0 (∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v •
        fun j ↦ α (base + ℓ - i) * (z base j * dx (base + ℓ - i) j +
          x base j * dz (base + ℓ - i) j) -
          (x (base + ℓ - i + 1) j * z (base + ℓ - i + 1) j -
            x (base + ℓ - i) j * z (base + ℓ - i) j)) := by
  intro s y H0
  rw [broydenBadChain_mulVec_eq, Matrix.mulVec_add, kktJacobian_mulVec_inv_mulVec hA hx_pos hz_pos]
  congr 1
  have hmul_sum :
      kktJacobian A (x base) (z base) *ᵥ
        ∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v •
          (s (base + ℓ - i) - H0 *ᵥ y (base + ℓ - i)) =
      ∑ i ∈ Finset.Icc 1 ℓ, broydenGamma y (base + ℓ) i v •
        (kktJacobian A (x base) (z base) *ᵥ s (base + ℓ - i) - y (base + ℓ - i)) := by
    induction Finset.Icc 1 ℓ using Finset.induction with
    | empty => simp [Matrix.mulVec_zero]
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        H0, kktJacobian_mulVec_inv_mulVec hA hx_pos hz_pos, ih]
  rw [hmul_sum]
  have hterm : ∀ i,
      kktJacobian A (x base) (z base) *ᵥ s i - y i =
        packKKT 0 0 (fun j ↦ α i * (z base j * dx i j + x base j * dz i j) -
          (x (i + 1) j * z (i + 1) j - x i j * z i j)) := by
    intro i
    simp only [s, secantS_def, packKKT_smul, kktJacobian_mulVec_packKKT,
      y, secantY_eq_formula A b c (hx_step i) (hlam_step i) (hz_step i), packKKT_sub]
    ext (j | p | j)
    · simp only [packKKT_inl, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_smul, Pi.add_apply]
      ring
    · simp only [packKKT_inr_inl, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_smul]
      ring
    · simp only [packKKT_inr_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm]
  induction Finset.Icc 1 ℓ using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, packKKT_smul]
    simp only [smul_zero, packKKT_add, add_zero]

/-- `ℓ = 1` specialization of Lemma 1 (`l:bbroyd`) for a quasi-Newton step. -/
theorem IsQNStep.kktJacobian_prev_mulVec [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    (hA : A.HasFullRowRank) (hxk : ∀ j, 0 < xk j) (hzk : ∀ j, 0 < zk j)
    (hx_step : xk1 = xk + αk • dxk) (hlam_step : lamk1 = lamk + αk • dlamk)
    (hz_step : zk1 = zk + αk • dzk)
    (hqn : IsQNStep A b c (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) xk1 lamk1 zk1 σk1 dxk1 dlamk1 dzk1) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    Aᵀ *ᵥ dlamk1 + dzk1 = dualResidual 0 A c xk1 lamk1 zk1 ∧
    A *ᵥ dxk1 = primalResidual A b xk1 ∧
    ∀ j, zk j * dxk1 j + xk j * dzk1 j =
      (σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j) +
        γ₁ * (αk * (zk j * dxk j + xk j * dzk j) - (xk1 j * zk1 j - xk j * zk j)) := by
  intro yk v γ₁
  rw [isQNStep_iff] at hqn
  have h1 : kktJacobian A xk zk *ᵥ packKKT dxk1 dlamk1 dzk1 =
      v + γ₁ • (kktJacobian A xk zk *ᵥ secantS αk dxk dlamk dzk - yk) := by
    rw [hqn]
    have hmul : broydenBadStep (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk) yk *ᵥ v =
        (kktJacobian A xk zk)⁻¹ *ᵥ v +
          γ₁ • (secantS αk dxk dlamk dzk - (kktJacobian A xk zk)⁻¹ *ᵥ yk) := by
      rw [broydenBadStep_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real,
        smul_smul, one_div_mul_eq_div]
    rw [hmul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      kktJacobian_mulVec_inv_mulVec hA hxk hzk, kktJacobian_mulVec_inv_mulVec hA hxk hzk]
  rw [kktJacobian_mulVec_packKKT] at h1
  have hyk : yk = packKKT (αk • (Aᵀ *ᵥ dlamk + dzk)) (αk • (A *ᵥ dxk))
      (fun j ↦ xk1 j * zk1 j - xk j * zk j) :=
    secantY_eq_formula A b c hx_step hlam_step hz_step
  have hsk : kktJacobian A xk zk *ᵥ secantS αk dxk dlamk dzk - yk =
      packKKT 0 0 (fun j ↦ αk * (zk j * dxk j + xk j * dzk j) -
        (xk1 j * zk1 j - xk j * zk j)) := by
    rw [secantS_def, packKKT_smul, kktJacobian_mulVec_packKKT, hyk, packKKT_sub]
    ext (j | p | j)
    · simp [Matrix.mulVec_smul]
    · simp [Matrix.mulVec_smul]
    · simp; ring
  rw [hsk, packKKT_smul] at h1
  simp only [smul_zero] at h1
  dsimp only [v] at h1
  rw [newtonRhs_def, packKKT_add] at h1
  simp only [add_zero] at h1
  rw [packKKT_inj_iff] at h1
  refine ⟨h1.1, h1.2.1, fun j ↦ ?_⟩
  have := congrFun h1.2.2 j
  simpa only [Pi.add_apply, compResidual_apply, Pi.smul_apply, smul_eq_mul] using this

end LemmaBbroyd

section ComplementarityIdentities

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Componentwise Newton complementarity product expansion (`CProds-kp1`). -/
theorem newtonStep_comp_prod {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {zk1 : n → ℝ}
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hx : xk1 = xk + αk • dxk) (hz : zk1 = zk + αk • dzk) (j : n) :
    xk1 j * zk1 j =
      (1 - αk) * (xk j * zk j) + αk * σk * compMeasure xk zk + αk ^ 2 * (dxk j * dzk j) := by
  have hc := hN.comp_eq j
  simp only [hx, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (xk j + αk * dxk j) * (zk j + αk * dzk j)
        = xk j * zk j + αk * (zk j * dxk j + xk j * dzk j) + αk ^ 2 * (dxk j * dzk j) := by
      ring
    _ = xk j * zk j + αk * (σk * compMeasure xk zk - xk j * zk j) +
          αk ^ 2 * (dxk j * dzk j) := by rw [hc]
    _ = (1 - αk) * (xk j * zk j) + αk * σk * compMeasure xk zk + αk ^ 2 * (dxk j * dzk j) := by
      ring

/-- Newton complementarity measure update formula. -/
theorem newtonStep_compMeasure_eq [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {zk1 : n → ℝ}
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hx : xk1 = xk + αk • dxk) (hz : zk1 = zk + αk • dzk) :
    compMeasure xk1 zk1 =
      (1 - αk + αk * σk) * compMeasure xk zk +
        αk ^ 2 * (dxk ⬝ᵥ dzk) / (Fintype.card n : ℝ) := by
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [compMeasure_eq_div, dotProduct]
  simp_rw [newtonStep_comp_prod hN hx hz, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdot : ∑ i : n, xk i * zk i = (Fintype.card n : ℝ) * compMeasure xk zk := by
    rw [← dotProduct, compMeasure_eq_div]
    field_simp
  have hdd : ∑ i : n, dxk i * dzk i = dxk ⬝ᵥ dzk := rfl
  rw [hdot, hdd]
  field_simp

/-- Identity (`useful-result`) for `Z^k Δx^{k+1} + X^k Δz^{k+1}`. -/
theorem qnStep_useful_result [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) (j : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    zk j * dxk1 j + xk j * dzk1 j =
      σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j - γ₁ * αk ^ 2 * (dxk j * dzk j) := by
  intro yk v γ₁
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨hxk, hzk, _, _, hN, hx1, hlam1, hz1, hqn, _⟩
  have hjac := (hqn.kktJacobian_prev_mulVec hA hxk hzk hx1 hlam1 hz1).2.2 j
  have hc := hN.comp_eq j
  have hprod := newtonStep_comp_prod hN hx1 hz1 j
  dsimp only [yk, v, γ₁] at hjac ⊢
  rw [hjac, hc, hprod]
  ring

/-- Identity (`errorZdXpXdZ`) for `Z^{k+1} Δx^{k+1} + X^{k+1} Δz^{k+1}`. -/
theorem qnStep_error_comp [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) (j : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    zk1 j * dxk1 j + xk1 j * dzk1 j =
      αk * (dzk j * dxk1 j + dxk j * dzk1 j) +
        σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j - γ₁ * αk ^ 2 * (dxk j * dzk j) := by
  intro yk v γ₁
  have huse := qnStep_useful_result hA hp j
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨_, _, _, _, _, hx1, _, hz1, _⟩
  have hxk1j : xk1 j = xk j + αk * dxk j := by simp [hx1]
  have hzk1j : zk1 j = zk j + αk * dzk j := by simp [hz1]
  rw [hxk1j, hzk1j]
  have hdiff : (zk j + αk * dzk j) * dxk1 j + (xk j + αk * dxk j) * dzk1 j =
      αk * (dzk j * dxk1 j + dxk j * dzk1 j) + (zk j * dxk1 j + xk j * dzk1 j) := by ring
  rw [hdiff]
  dsimp only [yk, v, γ₁] at huse ⊢
  rw [← hxk1j, ← hzk1j]
  linarith [huse]

/-- Componentwise post-QN complementarity expansion (`NewComplProds`, `singleProd`). -/
theorem qnStep_single_prod [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) (j : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    xk2 j * zk2 j =
      (1 - αbar) * (xk1 j * zk1 j) +
        (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) +
        αbar * σk1 * compMeasure xk1 zk1 -
        (1 + αbar * γ₁) * αk ^ 2 * (dxk j * dzk j) := by
  intro yk v γ₁
  have herr := qnStep_error_comp hA hp j
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, _, _, hx2, _, hz2⟩
  have hxk2j : xk2 j = xk1 j + αbar * dxk1 j := by simp [hx2]
  have hzk2j : zk2 j = zk1 j + αbar * dzk1 j := by simp [hz2]
  rw [hxk2j, hzk2j]
  calc
    (xk1 j + αbar * dxk1 j) * (zk1 j + αbar * dzk1 j)
        = xk1 j * zk1 j + αbar * (zk1 j * dxk1 j + xk1 j * dzk1 j) +
            αbar ^ 2 * (dxk1 j * dzk1 j) := by ring
    _ = xk1 j * zk1 j + αbar * (αk * (dzk j * dxk1 j + dxk j * dzk1 j) +
          σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j - γ₁ * αk ^ 2 * (dxk j * dzk j)) +
          αbar ^ 2 * (dxk1 j * dzk1 j) := by rw [herr]
    _ = (1 - αbar) * (xk1 j * zk1 j) +
          (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) +
          αbar * σk1 * compMeasure xk1 zk1 -
          (1 + αbar * γ₁) * αk ^ 2 * (dxk j * dzk j) := by ring

/-- Post-QN total complementarity dot product (`CP-afterQN`). -/
theorem qnStep_dotProduct_eq [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    xk2 ⬝ᵥ zk2 =
      (1 - αbar * (1 - σk1)) * (xk1 ⬝ᵥ zk1) +
        (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) -
        (1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk) := by
  intro yk v γ₁
  by_cases hcard : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
    simp [dotProduct]
  · simp only [dotProduct]
    have hsum_single : ∑ j : n, xk2 j * zk2 j =
        ∑ j : n, ((1 - αbar) * (xk1 j * zk1 j) +
          (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) +
          αbar * σk1 * compMeasure xk1 zk1 -
          (1 + αbar * γ₁) * αk ^ 2 * (dxk j * dzk j)) :=
      Finset.sum_congr rfl fun j _ ↦ qnStep_single_prod hA hp j
    rw [hsum_single]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hμ : αbar * σk1 * ((Fintype.card n : ℝ) * compMeasure xk1 zk1) =
        αbar * σk1 * ∑ j : n, xk1 j * zk1 j := by
      have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      simp only [compMeasure_def, hcard, ↓reduceIte, dotProduct]
      field_simp
    rw [hμ]
    ring

end ComplementarityIdentities

section ProjectionAndYkBound

variable {N : Type*} [Fintype N]

/-- Orthogonal rank-1 projection bound (`projection`): `|γ₁| ≤ ‖v‖ / ‖y‖`. -/
theorem abs_broydenGamma_one_le (y v : N → ℝ) :
    |(y ⬝ᵥ v) / (y ⬝ᵥ y)| ≤ vecNorm v / vecNorm y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hypos : 0 < vecNorm y := vecNorm_pos_iff.mpr hy
    have hysq : y ⬝ᵥ y = vecNorm y ^ 2 := (vecNorm_sq y).symm
    have hcs_sq : (y ⬝ᵥ v) ^ 2 ≤ vecNorm y ^ 2 * vecNorm v ^ 2 := by
      rw [vecNorm_sq, vecNorm_sq]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y v
    have hcs : |y ⬝ᵥ v| ≤ vecNorm y * vecNorm v := by
      have h1 : (y ⬝ᵥ v) ^ 2 ≤ (vecNorm y * vecNorm v) ^ 2 := by
        linarith [mul_pow (vecNorm y) (vecNorm v) 2]
      simpa only [Real.sqrt_sq_eq_abs] using
        (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (mul_nonneg hypos.le (vecNorm_nonneg v)))
    rw [abs_div, hysq, abs_of_pos (sq_pos_of_pos hypos)]
    have hdiv : |y ⬝ᵥ v| / vecNorm y ^ 2 ≤ (vecNorm y * vecNorm v) / vecNorm y ^ 2 :=
      div_le_div_of_nonneg_right hcs (sq_nonneg _)
    refine hdiv.trans_eq ?_
    have hyne : vecNorm y ≠ 0 := hypos.ne'
    field_simp

/-- **Lemma 2 (`l:ykbnd`)**: Lower bound `‖y_k‖ ≥ (ρ_k / 2) α_k μ_k` under sufficient decrease
`μ_{k+1} ≤ (1 - ρ_k α_k) μ_k`. -/
theorem secantY_vecNorm_ge {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ)
    {ρk αk : ℝ}
    (hρ0 : 0 ≤ ρk) (hα0 : 0 ≤ αk)
    (hμ0 : 0 ≤ compMeasure xk zk)
    (hdec : compMeasure xk1 zk1 ≤ (1 - ρk * αk) * compMeasure xk zk) :
    (ρk / 2) * αk * compMeasure xk zk ≤
      vecNorm (secantY A b c xk lamk zk xk1 lamk1 zk1) := by
  by_contra hlt
  push Not at hlt
  have hcomp_lt : ∀ j : n,
      |xk1 j * zk1 j - xk j * zk j| < (ρk / 2) * αk * compMeasure xk zk := by
    intro j
    have hj_sq : (xk1 j * zk1 j - xk j * zk j) ^ 2 ≤
        vecNorm (secantY A b c xk lamk zk xk1 lamk1 zk1) ^ 2 := by
      rw [vecNorm_sq, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hsingle : (xk1 j * zk1 j - xk j * zk j) ^ 2 ≤
          ∑ i : n, secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr i)) *
            secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr i)) := by
        calc
          (xk1 j * zk1 j - xk j * zk j) ^ 2
              = secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr j)) *
                  secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr j)) := by
            simp only [secantY_def, Pi.sub_apply, kktMap_inr_inr, sq]
          _ ≤ ∑ i : n, secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr i)) *
                secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr i)) :=
            Finset.single_le_sum
              (fun i _ ↦
                mul_self_nonneg (secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inr i))))
              (Finset.mem_univ j)
      have hn1 : 0 ≤ ∑ i : n, secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inl i) *
          secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inl i) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hn2 : 0 ≤ ∑ p : m, secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inl p)) *
          secantY A b c xk lamk zk xk1 lamk1 zk1 (Sum.inr (Sum.inl p)) :=
        Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
      linarith
    have hj_abs : |xk1 j * zk1 j - xk j * zk j| ≤
        vecNorm (secantY A b c xk lamk zk xk1 lamk1 zk1) := by
      simpa only [Real.sqrt_sq_eq_abs] using
        (Real.sqrt_le_sqrt hj_sq).trans_eq (Real.sqrt_sq (vecNorm_nonneg _))
    exact hj_abs.trans_lt hlt
  have hlower_j : ∀ j : n, -((ρk / 2) * αk * compMeasure xk zk) <
      xk1 j * zk1 j - xk j * zk j := fun j ↦ neg_lt_of_abs_lt (hcomp_lt j)
  have hsum_lt : -((Fintype.card n : ℝ) * ((ρk / 2) * αk * compMeasure xk zk)) <
      ∑ j : n, (xk1 j * zk1 j - xk j * zk j) := by
    have hlt_sum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlower_j j
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg] using hlt_sum
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∑ j : n, (xk1 j * zk1 j - xk j * zk j) =
      (Fintype.card n : ℝ) * (compMeasure xk1 zk1 - compMeasure xk zk) := by
    rw [Finset.sum_sub_distrib, compMeasure_eq_div, compMeasure_eq_div, dotProduct, dotProduct]
    have hne : (Fintype.card n : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  rw [hsum_eq] at hsum_lt
  have hμ_lt : -((ρk / 2) * αk * compMeasure xk zk) < compMeasure xk1 zk1 - compMeasure xk zk := by
    nlinarith
  have hμ_le : compMeasure xk1 zk1 - compMeasure xk zk ≤ -(ρk * αk * compMeasure xk zk) := by
    linarith
  have hcontr : 0 ≤ (ρk / 2) * αk * compMeasure xk zk := by positivity
  linarith

end ProjectionAndYkBound

section WrightComplementarity

variable {n : Type*} [Fintype n]

/-- **Wright (1997), Lemma 5.3**: If `u ⬝ᵥ v = 0`, then
`vecNorm (fun j ↦ u j * v j) ≤ 2 ^ (-3 / 2) * vecNorm (u + v) ^ 2`. -/
theorem vecNorm_mul_le_of_dotProduct_eq_zero {u v : n → ℝ} (horth : u ⬝ᵥ v = 0) :
    vecNorm (fun j ↦ u j * v j) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) * vecNorm (u + v) ^ 2 := by
  classical
  set P := Finset.univ.filter (fun j : n ↦ 0 ≤ u j * v j)
  set Q := Finset.univ.filter (fun j : n ↦ ¬ (0 ≤ u j * v j))
  set M := ∑ j ∈ P, u j * v j
  have hP_nn : ∀ j ∈ P, 0 ≤ u j * v j := fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hQ_neg : ∀ j ∈ Q, u j * v j < 0 := fun j hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg hP_nn
  have hPQ : ∑ j ∈ P, u j * v j + ∑ j ∈ Q, u j * v j = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : n ↦ 0 ≤ u j * v j) (fun j ↦ u j * v j)
    rw [← dotProduct] at hsplit
    linarith
  have hQ_sum : ∑ j ∈ Q, (-(u j * v j)) = M := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hP_sq : ∑ j ∈ P, (u j * v j) ^ 2 ≤ M ^ 2 := by
    calc
      ∑ j ∈ P, (u j * v j) ^ 2 = ∑ j ∈ P, (u j * v j) * (u j * v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ sq _
      _ ≤ ∑ j ∈ P, M * (u j * v j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hle : u j * v j ≤ M := Finset.single_le_sum hP_nn hj
        exact mul_le_mul_of_nonneg_right hle (hP_nn j hj)
      _ = M ^ 2 := by rw [← Finset.mul_sum, sq]
  have hQ_sq : ∑ j ∈ Q, (u j * v j) ^ 2 ≤ M ^ 2 := by
    calc
      ∑ j ∈ Q, (u j * v j) ^ 2 = ∑ j ∈ Q, (-(u j * v j)) * (-(u j * v j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Q, M * (-(u j * v j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hqnn : 0 ≤ -(u j * v j) := neg_nonneg.mpr (hQ_neg j hj).le
        have hle : -(u j * v j) ≤ M := by
          rw [← hQ_sum]
          exact Finset.single_le_sum (fun k hk ↦ neg_nonneg.mpr (hQ_neg k hk).le) hj
        exact mul_le_mul_of_nonneg_right hle hqnn
      _ = M ^ 2 := by rw [← Finset.mul_sum, hQ_sum, sq]
  have hsum_sq : vecNorm (fun j ↦ u j * v j) ^ 2 ≤ 2 * M ^ 2 := by
    rw [vecNorm_sq, dotProduct]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : n ↦ 0 ≤ u j * v j) (fun j ↦ (u j * v j) ^ 2)
    have hP_eq : ∑ j ∈ P, (u j * v j) ^ 2 = ∑ j ∈ P, (u j * v j) * (u j * v j) :=
      Finset.sum_congr rfl fun j _ ↦ sq _
    have hQ_eq : ∑ j ∈ Q, (u j * v j) ^ 2 = ∑ j ∈ Q, (u j * v j) * (u j * v j) :=
      Finset.sum_congr rfl fun j _ ↦ sq _
    simp only [sq] at hsplit
    linarith
  have hM_le : 4 * M ≤ vecNorm (u + v) ^ 2 := by
    have h4 : 4 * M ≤ ∑ j ∈ P, (u j + v j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      nlinarith [sq_nonneg (u j - v j)]
    have hsub : ∑ j ∈ P, (u j + v j) ^ 2 ≤ vecNorm (u + v) ^ 2 := by
      rw [vecNorm_sq, dotProduct]
      calc
        ∑ j ∈ P, (u j + v j) ^ 2 ≤ ∑ j : n, (u j + v j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ sq_nonneg _
        _ = ∑ j : n, (u + v) j * (u + v) j := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply, sq]
    exact h4.trans hsub
  have hcoeff_sq : ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = 1 / 8 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have hsq_le : vecNorm (fun j ↦ u j * v j) ^ 2 ≤
      ((2 : ℝ) ^ (-(3 : ℝ) / 2) * vecNorm (u + v) ^ 2) ^ 2 := by
    rw [mul_pow, hcoeff_sq]
    have hM2 : M ^ 2 ≤ (vecNorm (u + v) ^ 2) ^ 2 / 16 := by
      nlinarith [sq_nonneg M, sq_nonneg (vecNorm (u + v) ^ 2)]
    linarith
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.rpow_nonneg zero_le_two _) (sq_nonneg _))

private theorem dotProduct_eq_zero_of_feasible_newton {m : Type*} [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (hf : InFeasibleSet A b c x lam z) (hN : IsNewtonStep A b c x lam z σ dx dlam dz) :
    dx ⬝ᵥ dz = 0 := by
  have hp : A *ᵥ dx = 0 := by rw [hN.primal_eq, hf.primalResidual_eq_zero]
  have hd : Aᵀ *ᵥ dlam + dz = 0 := by rw [hN.dual_eq, hf.dualResidual_eq_zero]
  rw [eq_neg_of_add_eq_zero_right hd, dotProduct_neg]
  have hperp : dx ⬝ᵥ (Aᵀ *ᵥ dlam) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hp,
      zero_dotProduct]
  rw [hperp, neg_zero]

/-- **Wright (1997), Lemma 5.4**: For `(x, λ, z) ∈ 𝒩₂(θ)` (`θ ∈ (0, 1)`) and Newton step
`(dx, dλ, dz)`, `‖ΔX ΔZ e‖ ≤ (θ² + n(1 - σ)²) / (2^{3/2} (1 - θ)) μ`. -/
theorem newton_comp_norm_le_n2 {m : Type*} [Fintype m] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {θ σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hn2 : InN2Nbhd A b c θ x lam z) (hN : IsNewtonStep A b c x lam z σ dx dlam dz) :
    vecNorm (fun j ↦ dx j * dz j) ≤
      (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ)) * compMeasure x z := by
  have hf := hn2.inFeasibleSet
  have hμ : 0 < compMeasure x z := compMeasure_pos hf.x_pos hf.z_pos
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have horth_dx : dx ⬝ᵥ dz = 0 := dotProduct_eq_zero_of_feasible_newton hf hN
  set u : n → ℝ := fun j ↦ Real.sqrt (z j / x j) * dx j
  set v : n → ℝ := fun j ↦ Real.sqrt (x j / z j) * dz j
  have hsqrt_prod : ∀ j, Real.sqrt (z j / x j) * Real.sqrt (x j / z j) = 1 := by
    intro j
    rw [← Real.sqrt_mul (div_nonneg (hf.z_pos j).le (hf.x_pos j).le)]
    have hxne := (hf.x_pos j).ne'
    have hzne := (hf.z_pos j).ne'
    rw [show (z j / x j) * (x j / z j) = 1 by field_simp, Real.sqrt_one]
  have huv_eq : ∀ j, u j * v j = dx j * dz j := by
    intro j
    calc
      u j * v j = (Real.sqrt (z j / x j) * Real.sqrt (x j / z j)) * (dx j * dz j) := by
        simp only [u, v]; ring
      _ = dx j * dz j := by rw [hsqrt_prod j, one_mul]
  have horth_uv : u ⬝ᵥ v = 0 := by
    simpa only [dotProduct, huv_eq] using horth_dx
  have h53 := vecNorm_mul_le_of_dotProduct_eq_zero horth_uv
  simp_rw [huv_eq] at h53
  have hlow : ∀ j, (1 - θ) * compMeasure x z ≤ x j * z j := by
    intro j
    have hsq : (x j * z j - compMeasure x z) ^ 2 ≤
        vecNorm (fun i ↦ x i * z i - compMeasure x z) ^ 2 := by
      rw [vecNorm_sq, dotProduct]
      simp_rw [← sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k * z k - compMeasure x z))
        (Finset.mem_univ j)
    have habs : |x j * z j - compMeasure x z| ≤
        vecNorm (fun i ↦ x i * z i - compMeasure x z) := by
      simpa only [Real.sqrt_sq_eq_abs] using
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg _))
    linarith [(abs_le.mp (habs.trans hn2.norm_le)).1]
  have huv_sq : ∀ j, (u j + v j) ^ 2 = (σ * compMeasure x z - x j * z j) ^ 2 / (x j * z j) := by
    intro j
    have hxj := hf.x_pos j
    have hzj := hf.z_pos j
    have hxne := hxj.ne'
    have hzne := hzj.ne'
    calc
      (u j + v j) ^ 2
          = Real.sqrt (z j / x j) ^ 2 * dx j ^ 2 +
              2 * (Real.sqrt (z j / x j) * Real.sqrt (x j / z j)) * (dx j * dz j) +
              Real.sqrt (x j / z j) ^ 2 * dz j ^ 2 := by simp only [u, v]; ring
      _ = (z j / x j) * dx j ^ 2 + 2 * 1 * (dx j * dz j) + (x j / z j) * dz j ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hzj.le hxj.le), Real.sq_sqrt (div_nonneg hxj.le hzj.le),
          hsqrt_prod j]
      _ = (z j * dx j + x j * dz j) ^ 2 / (x j * z j) := by field_simp; ring
      _ = (σ * compMeasure x z - x j * z j) ^ 2 / (x j * z j) := by rw [hN.comp_eq j]
  have hsum_num : ∑ j : n, (σ * compMeasure x z - x j * z j) ^ 2 ≤
      (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) * compMeasure x z ^ 2 := by
    have hzero_sum : ∑ j : n, (compMeasure x z - x j * z j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        compMeasure_eq_div, dotProduct]
      have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring
    have hexp : ∑ j : n, (σ * compMeasure x z - x j * z j) ^ 2 =
        (Fintype.card n : ℝ) * (1 - σ) ^ 2 * compMeasure x z ^ 2 +
          vecNorm (fun j ↦ x j * z j - compMeasure x z) ^ 2 := by
      have hid : ∀ j : n, (σ * compMeasure x z - x j * z j) ^ 2 =
          (1 - σ) ^ 2 * compMeasure x z ^ 2 -
            2 * (1 - σ) * compMeasure x z * (compMeasure x z - x j * z j) +
            (x j * z j - compMeasure x z) ^ 2 := fun j ↦ by ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hzero_sum, mul_zero, sub_zero,
        vecNorm_sq, dotProduct]
      simp_rw [← sq]
      ring
    have hn2_sq : vecNorm (fun j ↦ x j * z j - compMeasure x z) ^ 2 ≤
        (θ * compMeasure x z) ^ 2 :=
      pow_le_pow_left₀ (vecNorm_nonneg _) hn2.norm_le 2
    rw [hexp]
    linarith [hn2_sq]
  have hnorm_uv : vecNorm (u + v) ^ 2 ≤
      (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) / (1 - θ) * compMeasure x z := by
    rw [vecNorm_sq, dotProduct]
    simp only [Pi.add_apply, ← sq]
    simp_rw [huv_sq]
    have hterm : ∀ j : n, (σ * compMeasure x z - x j * z j) ^ 2 / (x j * z j) ≤
        (σ * compMeasure x z - x j * z j) ^ 2 / ((1 - θ) * compMeasure x z) :=
      fun j ↦ div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1θ hμ) (hlow j)
    calc
      ∑ j : n, (σ * compMeasure x z - x j * z j) ^ 2 / (x j * z j)
          ≤ ∑ j : n, (σ * compMeasure x z - x j * z j) ^ 2 / ((1 - θ) * compMeasure x z) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : n, (σ * compMeasure x z - x j * z j) ^ 2) / ((1 - θ) * compMeasure x z) := by
        rw [Finset.sum_div]
      _ ≤ ((θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) * compMeasure x z ^ 2) /
            ((1 - θ) * compMeasure x z) :=
        div_le_div_of_nonneg_right hsum_num (mul_pos h1θ hμ).le
      _ = (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) / (1 - θ) * compMeasure x z := by
        have hμne := hμ.ne'
        have hθne := h1θ.ne'
        field_simp
  have hrpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg zero_le_two, one_div]
  have hfinal := h53.trans (mul_le_mul_of_nonneg_left hnorm_uv (Real.rpow_nonneg zero_le_two _))
  refine hfinal.trans_eq ?_
  rw [hrpow]
  have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h1θne : 1 - θ ≠ 0 := h1θ.ne'
  field_simp

/-- **Wright (1997), Lemma 5.10 / Colombo–Gondzio (2008)**: For `(x, λ, z) ∈ 𝒩_s(γ)` and
Newton step `(dx, dλ, dz)` with `σ ∈ [0, 1]`,
`‖ΔX ΔZ e‖ ≤ ((1 + γ) / γ) * (n / 2^{3/2}) * μ`. -/
theorem newton_comp_norm_le_ns {m : Type*} [Fintype m] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {γ σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hns : InNsNbhd A b c γ x lam z) (hN : IsNewtonStep A b c x lam z σ dx dlam dz) :
    vecNorm (fun j ↦ dx j * dz j) ≤
      ((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * compMeasure x z := by
  have hf := hns.inFeasibleSet
  have hμ : 0 < compMeasure x z := compMeasure_pos hf.x_pos hf.z_pos
  have horth_dx : dx ⬝ᵥ dz = 0 := dotProduct_eq_zero_of_feasible_newton hf hN
  set u : n → ℝ := fun j ↦ Real.sqrt (z j / x j) * dx j
  set v : n → ℝ := fun j ↦ Real.sqrt (x j / z j) * dz j
  have hsqrt_prod : ∀ j, Real.sqrt (z j / x j) * Real.sqrt (x j / z j) = 1 := by
    intro j
    rw [← Real.sqrt_mul (div_nonneg (hf.z_pos j).le (hf.x_pos j).le)]
    have hxne := (hf.x_pos j).ne'
    have hzne := (hf.z_pos j).ne'
    rw [show (z j / x j) * (x j / z j) = 1 by field_simp, Real.sqrt_one]
  have huv_eq : ∀ j, u j * v j = dx j * dz j := by
    intro j
    calc
      u j * v j = (Real.sqrt (z j / x j) * Real.sqrt (x j / z j)) * (dx j * dz j) := by
        simp only [u, v]; ring
      _ = dx j * dz j := by rw [hsqrt_prod j, one_mul]
  have horth_uv : u ⬝ᵥ v = 0 := by simpa only [dotProduct, huv_eq] using horth_dx
  have h53 := vecNorm_mul_le_of_dotProduct_eq_zero horth_uv
  simp_rw [huv_eq] at h53
  have huv_sq : ∀ j, (u j + v j) ^ 2 =
      σ ^ 2 * compMeasure x z ^ 2 / (x j * z j) - 2 * σ * compMeasure x z + x j * z j := by
    intro j
    have hxj := hf.x_pos j
    have hzj := hf.z_pos j
    have hxne := hxj.ne'
    have hzne := hzj.ne'
    calc
      (u j + v j) ^ 2
          = Real.sqrt (z j / x j) ^ 2 * dx j ^ 2 +
              2 * (Real.sqrt (z j / x j) * Real.sqrt (x j / z j)) * (dx j * dz j) +
              Real.sqrt (x j / z j) ^ 2 * dz j ^ 2 := by simp only [u, v]; ring
      _ = (z j / x j) * dx j ^ 2 + 2 * 1 * (dx j * dz j) + (x j / z j) * dz j ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hzj.le hxj.le), Real.sq_sqrt (div_nonneg hxj.le hzj.le),
          hsqrt_prod j]
      _ = (z j * dx j + x j * dz j) ^ 2 / (x j * z j) := by field_simp; ring
      _ = (σ * compMeasure x z - x j * z j) ^ 2 / (x j * z j) := by rw [hN.comp_eq j]
      _ = σ ^ 2 * compMeasure x z ^ 2 / (x j * z j) - 2 * σ * compMeasure x z + x j * z j := by
        field_simp; ring
  have hnorm_uv : vecNorm (u + v) ^ 2 ≤ ((1 + γ) / γ) * (Fintype.card n : ℝ) * compMeasure x z := by
    rw [vecNorm_sq, dotProduct]
    simp only [Pi.add_apply, ← sq]
    simp_rw [huv_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hinv : ∑ j : n, σ ^ 2 * compMeasure x z ^ 2 / (x j * z j) ≤
        (Fintype.card n : ℝ) * (σ ^ 2 * compMeasure x z ^ 2 / (γ * compMeasure x z)) := by
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_left (by positivity) (mul_pos hγ0 hμ) (hns.comp_lower j)
    have hxs : ∑ j : n, x j * z j = (Fintype.card n : ℝ) * compMeasure x z := by
      rw [← dotProduct, compMeasure_eq_div]
      have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    have hpoly : σ ^ 2 / γ - 2 * σ + 1 ≤ (1 + γ) / γ := by
      have hid : (1 + γ) / γ - (σ ^ 2 / γ - 2 * σ + 1) = (1 - σ ^ 2 + 2 * γ * σ) / γ := by
        have hγne := hγ0.ne'
        field_simp; ring
      rw [← sub_nonneg, hid]
      exact div_nonneg (add_nonneg (sub_nonneg.mpr (by nlinarith)) (by positivity)) hγ0.le
    calc
      ∑ j : n, σ ^ 2 * compMeasure x z ^ 2 / (x j * z j) -
          (Fintype.card n : ℝ) * (2 * σ * compMeasure x z) + ∑ j : n, x j * z j
          ≤ (Fintype.card n : ℝ) * (σ ^ 2 * compMeasure x z ^ 2 / (γ * compMeasure x z)) -
              (Fintype.card n : ℝ) * (2 * σ * compMeasure x z) +
              (Fintype.card n : ℝ) * compMeasure x z := by linarith
      _ = (σ ^ 2 / γ - 2 * σ + 1) * ((Fintype.card n : ℝ) * compMeasure x z) := by
        have hμne := hμ.ne'
        have hγne := hγ0.ne'
        field_simp
      _ ≤ ((1 + γ) / γ) * ((Fintype.card n : ℝ) * compMeasure x z) :=
        mul_le_mul_of_nonneg_right hpoly (mul_nonneg (Nat.cast_nonneg _) hμ.le)
      _ = ((1 + γ) / γ) * (Fintype.card n : ℝ) * compMeasure x z := by ring
  have hrpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg zero_le_two, one_div]
  have hfinal := h53.trans (mul_le_mul_of_nonneg_left hnorm_uv (Real.rpow_nonneg zero_le_two _))
  refine hfinal.trans_eq ?_
  rw [hrpow]
  have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hγne : γ ≠ 0 := hγ0.ne'
  field_simp

end WrightComplementarity

end Papers.arxiv_2208_08771
