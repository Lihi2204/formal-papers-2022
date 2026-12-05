module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hooshmand, Farhad Naserizadeh, Jalil
   Mazloum, "Hardware Implementation of a Polar Code-based Public Key Cryptosystem",
   arXiv:2212.13421, https://arxiv.org/abs/2212.13421. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.CyclicGenerator
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Section 2.1–2.2: Polar Transform, Polar Codes, Parity-Check Matrix, and Principal Submatrices

This module formalizes the algebraic polar-code construction from Sections 2.1 and 2.2
(`paper.md`, lines 37–69) of Hooshmand, Naserizadeh, and Mazloum (`arXiv:2212.13421`) on top of
canonical `TauCeti.LinearCode`, `PaperLib` (`Coding.linearCodeRate`), and `Mathlib` matrix
carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_13421.arikanKernel`: Arıkan's $2 \times 2$ kernel
  $F = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ over $\mathbb{F}_2$ (`paper.md:39`).
* `Papers.arxiv_2212_13421.polarTransformMatrix`: the $2^m \times 2^m$ Kronecker power
  $G_{2^m} = F^{\otimes m}$ (Section 2.1 Step 1, `paper.md:41`).
* `Papers.arxiv_2212_13421.polarGeneratorMatrix`, `Papers.arxiv_2212_13421.polarCode`:
  the polar generator matrix $G_{\mathcal{A}}$ and binary linear code
  $\mathcal{P}(m, \mathcal{A}) \le \mathbb{F}_2^{2^m}$ (Section 2.1 Step 5, `paper.md:51`).
* `Papers.arxiv_2212_13421.polarParityCheckMatrix`: the polar parity-check matrix $H_P$ whose
  transpose selects the columns of $G_{2^m}$ indexed by $\mathcal{A}^c$
  (Section 2.1 Step 6, `paper.md:52`).
* `Papers.arxiv_2212_13421.infoOrderEmb`, `Papers.arxiv_2212_13421.polarPrincipalSubmatrix`:
  the $k \times k$ principal submatrix $S = (G_{2^m})_{\mathcal{A}, \mathcal{A}}$
  (`paper.md:54`, Algorithm 1 Step 10 `paper.md:132`).

## Main results

* `Papers.arxiv_2212_13421.polarTransformMatrix_mul_self`,
  `Papers.arxiv_2212_13421.polarTransformMatrix_isLowerTriangular`,
  `Papers.arxiv_2212_13421.polarTransformMatrix_diag`: involutivity $G_{2^m}^2 = I_{2^m}$,
  lower-triangularity, and unit diagonal.
* `Papers.arxiv_2212_13421.finrank_polarCode`,
  `Papers.arxiv_2212_13421.hammingMinDist_polarCode_eq_inf'`: exact dimension $|\mathcal{A}|$
  and exact minimum Hamming distance $\min_{i \in \mathcal{A}} 2^{w_2(i)}$.
* `Papers.arxiv_2212_13421.isParityCheckMatrix_polarParityCheckMatrix`: full-rank parity-check
  characterization of $H_P$ for `polarCode m A` (Section 2.1 Step 6, `paper.md:52`).
* `Papers.arxiv_2212_13421.polarPrincipalSubmatrix_isLowerTriangular`,
  `Papers.arxiv_2212_13421.isUnit_polarPrincipalSubmatrix`,
  `Papers.arxiv_2212_13421.isInformationSet_polarCode`: unit lower-triangularity and
  invertibility of $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$ (`paper.md:54`) and `IsInformationSet`.
* `Papers.arxiv_2212_13421.polarEncode_eq_add_frozen`,
  `Papers.arxiv_2212_13421.linearCodeRate_polarCode`: polar encoding decomposition Equation (4)
  and rate identity Equation (5) (`paper.md:61–68`).
-/

public section

noncomputable section

open Finset Matrix TauCeti
open scoped BigOperators Kronecker

namespace Papers.arxiv_2212_13421

/-! ### 1. Arıkan's kernel $F$ and Kronecker power $G_{2^m} = F^{\otimes m}$ -/

/-- Arıkan's $2 \times 2$ polar kernel matrix $F = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$
over $\mathbb{F}_2$ (`ZMod 2`) (Section 2.1, `paper.md:39`). -/
def arikanKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1

/-- Entrywise evaluation of `arikanKernel`. -/
@[simp]
theorem arikanKernel_apply (i j : Fin 2) :
    arikanKernel i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1 := (rfl)

/-- Arıkan's kernel is an involution over $\mathbb{F}_2$: $F^2 = I_2$. -/
@[simp]
theorem arikanKernel_mul_self : arikanKernel * arikanKernel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Most-significant-bit dyadic index equivalence
$\mathrm{Fin}\, 2 \times \mathrm{Fin}(2^m) \simeq \mathrm{Fin}(2^{m+1})$ sending
$(a, r) \mapsto 2^m a + r$. -/
def twoProdFinEquiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun p := ⟨2 ^ m * p.1.1 + p.2.1, by
    have h1 : p.1.1 + 1 ≤ 2 := p.1.2
    have h2 : p.2.1 < 2 ^ m := p.2.2
    calc
      2 ^ m * p.1.1 + p.2.1 < 2 ^ m * p.1.1 + 2 ^ m := by omega
      _ = 2 ^ m * (p.1.1 + 1) := by ring
      _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_left (2 ^ m) h1
      _ = 2 ^ (m + 1) := by rw [pow_succ]⟩
  invFun k :=
    (⟨k.1 / 2 ^ m, by
        have hk : k.1 < 2 ^ m * 2 := by rw [← pow_succ]; exact k.2
        exact Nat.div_lt_of_lt_mul hk⟩,
     ⟨k.1 % 2 ^ m, Nat.mod_lt k.1 (Nat.two_pow_pos m)⟩)
  left_inv := fun ⟨a, r⟩ ↦ by
    ext
    · dsimp
      rw [Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt r.2, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  right_inv k := by
    ext
    dsimp
    exact Nat.div_add_mod k.1 (2 ^ m)

/-- Evaluation of `twoProdFinEquiv m`. -/
@[simp]
theorem twoProdFinEquiv_apply (m : ℕ) (p : Fin 2 × Fin (2 ^ m)) :
    (twoProdFinEquiv m p).val = 2 ^ m * p.1.1 + p.2.1 := (rfl)

/-- Evaluation of `(twoProdFinEquiv m).symm` first component. -/
@[simp]
theorem twoProdFinEquiv_symm_fst (m : ℕ) (k : Fin (2 ^ (m + 1))) :
    ((twoProdFinEquiv m).symm k).1.val = k.val / 2 ^ m := (rfl)

/-- Evaluation of `(twoProdFinEquiv m).symm` second component. -/
@[simp]
theorem twoProdFinEquiv_symm_snd (m : ℕ) (k : Fin (2 ^ (m + 1))) :
    ((twoProdFinEquiv m).symm k).2.val = k.val % 2 ^ m := (rfl)

/-- The $2^m \times 2^m$ polar transform matrix $G_{2^m} = F^{\otimes m}$ over $\mathbb{F}_2$,
defined recursively by the Kronecker product $G_{2^{m+1}} = F \otimes G_{2^m}$
(Section 2.1 Step 1, `paper.md:41`). -/
def polarTransformMatrix : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2)
  | 0 => 1
  | m + 1 =>
    (arikanKernel ⊗ₖ polarTransformMatrix m).submatrix
      (twoProdFinEquiv m).symm (twoProdFinEquiv m).symm

/-- At $m = 0$, the $1 \times 1$ polar transform matrix is the identity matrix. -/
@[simp]
theorem polarTransformMatrix_zero : polarTransformMatrix 0 = 1 := (rfl)

/-- Kronecker product identity $G_{2^{m+1}} = F \otimes G_{2^m}$ under `twoProdFinEquiv m`
(Section 2.1 Step 1, `paper.md:41`). -/
theorem polarTransformMatrix_succ_submatrix (m : ℕ) :
    (polarTransformMatrix (m + 1)).submatrix (twoProdFinEquiv m) (twoProdFinEquiv m) =
      arikanKernel ⊗ₖ polarTransformMatrix m := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp [polarTransformMatrix]

/-- Entrywise Kronecker recursion for `polarTransformMatrix (m + 1)`. -/
theorem polarTransformMatrix_succ_apply (m : ℕ) (a b : Fin 2) (r s : Fin (2 ^ m)) :
    polarTransformMatrix (m + 1) (twoProdFinEquiv m (a, r)) (twoProdFinEquiv m (b, s)) =
      arikanKernel a b * polarTransformMatrix m r s := by
  have h := congrFun (congrFun (polarTransformMatrix_succ_submatrix m) (a, r)) (b, s)
  simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using h

/-- Every diagonal entry of `polarTransformMatrix m` equals $1$. -/
@[simp]
theorem polarTransformMatrix_diag (m : ℕ) (i : Fin (2 ^ m)) :
    polarTransformMatrix m i i = 1 := by
  induction m with
  | zero =>
    fin_cases i
    simp
  | succ m ih =>
    obtain ⟨⟨a, r⟩, rfl⟩ := (twoProdFinEquiv m).surjective i
    rw [polarTransformMatrix_succ_apply, ih r]
    fin_cases a <;> simp

/-- The polar transform matrix $G_{2^m} = F^{\otimes m}$ is lower triangular
(Section 2.1, `paper.md:54`). -/
theorem polarTransformMatrix_isLowerTriangular (m : ℕ) :
    (polarTransformMatrix m).IsLowerTriangular := by
  induction m with
  | zero =>
    intro i j hij
    fin_cases i; fin_cases j
    exact (lt_irrefl _ hij).elim
  | succ m ih =>
    intro i j hij
    obtain ⟨⟨a, r⟩, rfl⟩ := (twoProdFinEquiv m).surjective i
    obtain ⟨⟨b, s⟩, rfl⟩ := (twoProdFinEquiv m).surjective j
    rw [polarTransformMatrix_succ_apply]
    have hlt : 2 ^ m * a.val + r.val < 2 ^ m * b.val + s.val := hij
    have hr := r.isLt
    have hs := s.isLt
    fin_cases a <;> fin_cases b
    · have hrs : r < s := by
        change r.val < s.val
        change 2 ^ m * 0 + r.val < 2 ^ m * 0 + s.val at hlt
        omega
      rw [ih hrs, mul_zero]
    · simp
    · change 2 ^ m * 1 + r.val < 2 ^ m * 0 + s.val at hlt
      omega
    · have hrs : r < s := by
        change r.val < s.val
        change 2 ^ m * 1 + r.val < 2 ^ m * 1 + s.val at hlt
        omega
      rw [ih hrs, mul_zero]

/-- The polar transform matrix $G_{2^m}$ is an involution over $\mathbb{F}_2$:
$G_{2^m}^2 = I_{2^m}$. -/
@[simp]
theorem polarTransformMatrix_mul_self (m : ℕ) :
    polarTransformMatrix m * polarTransformMatrix m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hkr :
        (arikanKernel ⊗ₖ polarTransformMatrix m) *
            (arikanKernel ⊗ₖ polarTransformMatrix m) = 1 := by
      rw [← Matrix.mul_kronecker_mul, arikanKernel_mul_self, ih, Matrix.one_kronecker_one]
    ext i j
    obtain ⟨p, rfl⟩ := (twoProdFinEquiv m).surjective i
    obtain ⟨q, rfl⟩ := (twoProdFinEquiv m).surjective j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hsum :=
      Fintype.sum_equiv (twoProdFinEquiv m).symm
        (fun k ↦ polarTransformMatrix (m + 1) (twoProdFinEquiv m p) k *
          polarTransformMatrix (m + 1) k (twoProdFinEquiv m q))
        (fun r ↦ (arikanKernel ⊗ₖ polarTransformMatrix m) p r *
          (arikanKernel ⊗ₖ polarTransformMatrix m) r q)
        (fun k ↦ by
          obtain ⟨⟨c, t⟩, rfl⟩ := (twoProdFinEquiv m).surjective k
          rcases p with ⟨a, r⟩
          rcases q with ⟨b, s⟩
          simp only [Equiv.symm_apply_apply, polarTransformMatrix_succ_apply,
            Matrix.kroneckerMap_apply])
    rw [hsum]
    have hkr_pq := congrFun (congrFun hkr p) q
    simp only [Matrix.mul_apply, Matrix.one_apply] at hkr_pq
    rw [hkr_pq]
    simp only [(twoProdFinEquiv m).injective.eq_iff]

/-- Vector-matrix involution: $(u G_{2^m}) G_{2^m} = u$. -/
theorem vecMul_polarTransformMatrix_vecMul (m : ℕ) (u : Fin (2 ^ m) → ZMod 2) :
    (u ᵥ* polarTransformMatrix m) ᵥ* polarTransformMatrix m = u := by
  rw [Matrix.vecMul_vecMul, polarTransformMatrix_mul_self, Matrix.vecMul_one]

/-- The polar encoding bijection $u \mapsto u G_{2^m}$ on $\mathbb{F}_2^{2^m}$. -/
def polarEncodeEquiv (m : ℕ) : (Fin (2 ^ m) → ZMod 2) ≃ (Fin (2 ^ m) → ZMod 2) where
  toFun u := u ᵥ* polarTransformMatrix m
  invFun x := x ᵥ* polarTransformMatrix m
  left_inv := vecMul_polarTransformMatrix_vecMul m
  right_inv := vecMul_polarTransformMatrix_vecMul m

/-- Evaluation of `polarEncodeEquiv m`. -/
@[simp]
theorem polarEncodeEquiv_apply (m : ℕ) (u : Fin (2 ^ m) → ZMod 2) :
    polarEncodeEquiv m u = u ᵥ* polarTransformMatrix m := (rfl)

/-- The $i$-th row of $G_{2^m}$. -/
def polarTransformRow (m : ℕ) (i : Fin (2 ^ m)) : Fin (2 ^ m) → ZMod 2 :=
  (polarTransformMatrix m).row i

/-- Coordinate evaluation of `polarTransformRow`. -/
@[simp]
theorem polarTransformRow_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    polarTransformRow m i j = polarTransformMatrix m i j := (rfl)

/-- The rows of $G_{2^m}$ are linearly independent over $\mathbb{F}_2$. -/
theorem polarTransformRow_linearIndependent (m : ℕ) :
    LinearIndependent (ZMod 2) (polarTransformRow m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hvec : g ᵥ* polarTransformMatrix m = 0 := by
    ext j
    have hj := congrFun hg j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hg0 : g = 0 := by
    have := congrArg (· ᵥ* polarTransformMatrix m) hvec
    rw [vecMul_polarTransformMatrix_vecMul, Matrix.zero_vecMul] at this
    exact this
  exact congrFun hg0 i

/-! ### 2. Binary weight of indices and exact polar-code minimum distance -/

/-- The binary Hamming weight (number of `1`-bits in the $m$-bit representation) of an index
`i : Fin (2 ^ m)`. -/
def indexBitWeight (m : ℕ) (i : Fin (2 ^ m)) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ i.val.testBit k.val = true).card

private lemma indexBitWeight_twoProd (m : ℕ) (a : Fin 2) (r : Fin (2 ^ m)) :
    indexBitWeight (m + 1) (twoProdFinEquiv m (a, r)) = a.val + indexBitWeight m r := by
  unfold indexBitWeight
  have hsplit :
      (Finset.univ.filter fun k : Fin (m + 1) ↦
          (2 ^ m * a.val + r.val).testBit k.val = true).card =
        (if (2 ^ m * a.val + r.val).testBit m = true then 1 else 0) +
          (Finset.univ.filter fun k : Fin m ↦
            (2 ^ m * a.val + r.val).testBit k.val = true).card := by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert last (Finset.univ.map Fin.castSuccEmb) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        true_and, true_iff]
      by_cases hk : k.val = m
      · exact Or.inl (Fin.ext hk)
      · exact Or.inr ⟨⟨k.val, by omega⟩, Fin.ext rfl⟩
    have hnot : last ∉ Finset.univ.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
      intro k hk
      have := congrArg Fin.val hk
      dsimp [last] at this
      omega
    rw [huniv, Finset.filter_insert]
    have hcard_map :
        (Finset.filter (fun k : Fin (m + 1) ↦ (2 ^ m * a.val + r.val).testBit k.val = true)
            (Finset.univ.map Fin.castSuccEmb)).card =
          (Finset.univ.filter fun k : Fin m ↦
            (2 ^ m * a.val + r.val).testBit k.val = true).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    split_ifs with hlast
    · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_filter.mp hm).1), hcard_map]
      omega
    · rw [hcard_map, zero_add]
  have hbit_top : (if (2 ^ m * a.val + r.val).testBit m = true then 1 else 0) = a.val := by
    have hr := r.isLt
    fin_cases a
    · change (if (2 ^ m * 0 + r.val).testBit m = true then 1 else 0) = 0
      rw [mul_zero, zero_add, Nat.testBit_lt_two_pow hr]
      rfl
    · change (if (2 ^ m * 1 + r.val).testBit m = true then 1 else 0) = 1
      have hdiv : (2 ^ m * 1 + r.val) / 2 ^ m = 1 := by
        rw [mul_one, add_comm, Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hr]
      have htb : (2 ^ m * 1 + r.val).testBit m = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rfl
      rw [htb]
      rfl
  have hbit_low : ∀ k : Fin m,
      (2 ^ m * a.val + r.val).testBit k.val = r.val.testBit k.val := by
    intro k
    have hk := k.isLt
    have hpow : 2 ^ m = 2 ^ k.val * 2 ^ (m - k.val) := by
      rw [← pow_add]; congr 1; omega
    have hdiv : (2 ^ m * a.val + r.val) / 2 ^ k.val =
        r.val / 2 ^ k.val + 2 ^ (m - k.val) * a.val := by
      have hmul : 2 ^ m * a.val + r.val = r.val + 2 ^ k.val * (2 ^ (m - k.val) * a.val) := by
        calc
          2 ^ m * a.val + r.val = r.val + 2 ^ m * a.val := add_comm _ _
          _ = r.val + (2 ^ k.val * 2 ^ (m - k.val)) * a.val :=
                congrArg (fun x ↦ r.val + x * a.val) hpow
          _ = r.val + 2 ^ k.val * (2 ^ (m - k.val) * a.val) := by rw [mul_assoc]
      rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    have heven : 2 ∣ 2 ^ (m - k.val) * a.val :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rcases heven with ⟨q, hq⟩
    have hmod : (r.val / 2 ^ k.val + 2 ^ (m - k.val) * a.val) % 2 = (r.val / 2 ^ k.val) % 2 := by
      rw [hq]
      omega
    rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod]
  simp only [twoProdFinEquiv_apply, hsplit, hbit_top]
  congr 1
  congr 1
  ext k
  simp [hbit_low k]

/-- Base case of `indexBitWeight`: at $m = 0$, the unique index has binary weight $0$. -/
@[simp]
theorem indexBitWeight_zero (i : Fin (2 ^ 0)) : indexBitWeight 0 i = 0 := by
  simp [indexBitWeight]

/-- Recursive bit-splitting formula for `indexBitWeight`: removing the most significant bit of an
$(m + 1)$-bit index splits its weight into $i / 2^m$ plus the weight of $i \bmod 2^m$. -/
theorem indexBitWeight_succ (m : ℕ) (i : Fin (2 ^ (m + 1))) :
    indexBitWeight (m + 1) i =
      i.val / 2 ^ m + indexBitWeight m ⟨i.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ := by
  have hlt : i.val < 2 ^ m * 2 := by simpa [pow_succ] using i.isLt
  let a : Fin 2 := ⟨i.val / 2 ^ m, Nat.div_lt_of_lt_mul (by omega)⟩
  let r : Fin (2 ^ m) := ⟨i.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
  have heq : i = twoProdFinEquiv m (a, r) := by
    ext
    simp only [twoProdFinEquiv_apply, a, r]
    exact (Nat.div_add_mod i.val (2 ^ m)).symm
  conv_lhs => rw [heq]
  exact indexBitWeight_twoProd m a r

private lemma hammingNorm_splitTwo (m : ℕ) (x : Fin (2 ^ (m + 1)) → ZMod 2) :
    hammingNorm x =
      hammingNorm (fun r : Fin (2 ^ m) ↦ x (twoProdFinEquiv m (0, r))) +
        hammingNorm (fun r : Fin (2 ^ m) ↦ x (twoProdFinEquiv m (1, r))) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← (twoProdFinEquiv m).sum_comp, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma vecMul_polarTransformMatrix_succ_zero (m : ℕ)
    (u : Fin (2 ^ (m + 1)) → ZMod 2) (s : Fin (2 ^ m)) :
    (u ᵥ* polarTransformMatrix (m + 1)) (twoProdFinEquiv m (0, s)) =
      ((fun r ↦ u (twoProdFinEquiv m (0, r))) ᵥ* polarTransformMatrix m) s +
        ((fun r ↦ u (twoProdFinEquiv m (1, r))) ᵥ* polarTransformMatrix m) s := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← (twoProdFinEquiv m).sum_comp, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
  · rw [polarTransformMatrix_succ_apply]; simp
  · rw [polarTransformMatrix_succ_apply]; simp

private lemma vecMul_polarTransformMatrix_succ_one (m : ℕ)
    (u : Fin (2 ^ (m + 1)) → ZMod 2) (s : Fin (2 ^ m)) :
    (u ᵥ* polarTransformMatrix (m + 1)) (twoProdFinEquiv m (1, s)) =
      ((fun r ↦ u (twoProdFinEquiv m (1, r))) ᵥ* polarTransformMatrix m) s := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← (twoProdFinEquiv m).sum_comp, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have h0 :
      (∑ r : Fin (2 ^ m),
          u (twoProdFinEquiv m (0, r)) *
            polarTransformMatrix (m + 1) (twoProdFinEquiv m (0, r))
              (twoProdFinEquiv m (1, s))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [polarTransformMatrix_succ_apply]; simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [polarTransformMatrix_succ_apply]; simp

/-- Exact Hamming weight of the $i$-th row of $G_{2^m}$:
$w_H(g_i) = 2^{w_2(i)}$. -/
theorem hammingNorm_polarTransformRow (m : ℕ) (i : Fin (2 ^ m)) :
    hammingNorm (polarTransformRow m i) = 2 ^ indexBitWeight m i := by
  induction m with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    have h0 : indexBitWeight 0 0 = 0 := by simp [indexBitWeight]
    rw [h0]
    have hrow : polarTransformRow 0 0 = fun _ ↦ (1 : ZMod 2) := by
      ext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      simp [polarTransformRow_apply]
    rw [hrow]
    decide
  | succ m ih =>
    obtain ⟨⟨a, r⟩, rfl⟩ := (twoProdFinEquiv m).surjective i
    rw [hammingNorm_splitTwo, indexBitWeight_twoProd]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · have h0 : (fun s ↦ polarTransformRow (m + 1) (twoProdFinEquiv m (0, r))
          (twoProdFinEquiv m (0, s))) = polarTransformRow m r := by
        ext s; simp [polarTransformMatrix_succ_apply]
      have h1 : (fun s ↦ polarTransformRow (m + 1) (twoProdFinEquiv m (0, r))
          (twoProdFinEquiv m (1, s))) = 0 := by
        ext s; simp [polarTransformMatrix_succ_apply]
      rw [h0, h1, ih r, hammingNorm_zero, add_zero, Fin.val_zero, zero_add]
    · have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      have h0 : (fun s ↦ polarTransformRow (m + 1) (twoProdFinEquiv m (1, r))
          (twoProdFinEquiv m (0, s))) = polarTransformRow m r := by
        ext s; simp [polarTransformMatrix_succ_apply]
      have h1 : (fun s ↦ polarTransformRow (m + 1) (twoProdFinEquiv m (1, r))
          (twoProdFinEquiv m (1, s))) = polarTransformRow m r := by
        ext s; simp [polarTransformMatrix_succ_apply]
      change hammingNorm (fun s ↦ polarTransformRow (m + 1) (twoProdFinEquiv m (1, r))
            (twoProdFinEquiv m (0, s))) +
          hammingNorm (fun s ↦ polarTransformRow (m + 1) (twoProdFinEquiv m (1, r))
            (twoProdFinEquiv m (1, s))) =
        2 ^ (1 + indexBitWeight m r)
      rw [h0, h1, ih r, add_comm 1, pow_succ', two_mul]

/-- Lower bound on the Hamming weight of any polar-encoded vector $u G_{2^m}$ whose minimum nonzero
coordinate is $i$: $2^{w_2(i)} \le w_H(u G_{2^m})$. -/
theorem hammingNorm_vecMul_polarTransformMatrix_ge_of_min {m : ℕ}
    {u : Fin (2 ^ m) → ZMod 2} {i : Fin (2 ^ m)} (hi : u i ≠ 0) (hmin : ∀ k < i, u k = 0) :
    2 ^ indexBitWeight m i ≤ hammingNorm (u ᵥ* polarTransformMatrix m) := by
  induction m with
  | zero =>
    have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi0
    have h0 : indexBitWeight 0 0 = 0 := by simp [indexBitWeight]
    rw [h0, polarTransformMatrix_zero, Matrix.vecMul_one]
    have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.mpr fun h ↦ hi (congrFun h 0)
    change 1 ≤ hammingNorm u
    omega
  | succ m ih =>
    obtain ⟨⟨a, r⟩, rfl⟩ := (twoProdFinEquiv m).surjective i
    let u₀ : Fin (2 ^ m) → ZMod 2 := fun t ↦ u (twoProdFinEquiv m (0, t))
    let u₁ : Fin (2 ^ m) → ZMod 2 := fun t ↦ u (twoProdFinEquiv m (1, t))
    have hsplit :
        hammingNorm (u ᵥ* polarTransformMatrix (m + 1)) =
          hammingNorm (u₀ ᵥ* polarTransformMatrix m + u₁ ᵥ* polarTransformMatrix m) +
            hammingNorm (u₁ ᵥ* polarTransformMatrix m) := by
      rw [hammingNorm_splitTwo]
      congr 1
      · congr 1; ext s; exact vecMul_polarTransformMatrix_succ_zero m u s
      · congr 1; ext s; exact vecMul_polarTransformMatrix_succ_one m u s
    rw [hsplit, indexBitWeight_twoProd]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · have hmin0 : ∀ t < r, u₀ t = 0 := by
        intro t ht
        apply hmin (twoProdFinEquiv m (0, t))
        change 2 ^ m * 0 + t.val < 2 ^ m * 0 + r.val
        simpa using ht
      have hih := ih (u := u₀) (i := r) hi hmin0
      have htri :
          hammingNorm (u₀ ᵥ* polarTransformMatrix m) ≤
            hammingNorm (u₀ ᵥ* polarTransformMatrix m + u₁ ᵥ* polarTransformMatrix m) +
              hammingNorm (u₁ ᵥ* polarTransformMatrix m) := by
        have hcancel :
            u₀ ᵥ* polarTransformMatrix m =
              (u₀ ᵥ* polarTransformMatrix m + u₁ ᵥ* polarTransformMatrix m) +
                u₁ ᵥ* polarTransformMatrix m := by
          ext j
          simp only [Pi.add_apply]
          have h2 : (u₁ ᵥ* polarTransformMatrix m) j + (u₁ ᵥ* polarTransformMatrix m) j = 0 :=
            CharTwo.add_self_eq_zero _
          calc
            (u₀ ᵥ* polarTransformMatrix m) j
              = (u₀ ᵥ* polarTransformMatrix m) j +
                  ((u₁ ᵥ* polarTransformMatrix m) j + (u₁ ᵥ* polarTransformMatrix m) j) := by
                  rw [h2, add_zero]
            _ = ((u₀ ᵥ* polarTransformMatrix m) j + (u₁ ᵥ* polarTransformMatrix m) j) +
                  (u₁ ᵥ* polarTransformMatrix m) j := by ring
        conv_lhs => rw [hcancel]
        exact hammingNorm_add_le _ _
      simp only [Fin.val_zero, zero_add]
      exact hih.trans htri
    · have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      have hu0 : u₀ = 0 := by
        ext t
        apply hmin (twoProdFinEquiv m (0, t))
        change 2 ^ m * 0 + t.val < 2 ^ m * 1 + r.val
        have := t.isLt
        omega
      have hmin1 : ∀ t < r, u₁ t = 0 := by
        intro t ht
        apply hmin (twoProdFinEquiv m (1, t))
        change 2 ^ m * 1 + t.val < 2 ^ m * 1 + r.val
        have : t.val < r.val := ht
        omega
      have hih := ih (u := u₁) (i := r) hi hmin1
      change 2 ^ (1 + indexBitWeight m r) ≤
        hammingNorm (u₀ ᵥ* polarTransformMatrix m + u₁ ᵥ* polarTransformMatrix m) +
          hammingNorm (u₁ ᵥ* polarTransformMatrix m)
      rw [hu0, Matrix.zero_vecMul, zero_add, add_comm 1, pow_succ', two_mul]
      omega

/-! ### 3. Polar generator matrix, polar code, parity-check matrix, and principal submatrix -/

/-- The $|\mathcal{A}| \times 2^m$ generator matrix $G_{\mathcal{A}}$ formed by selecting the rows
of $G_{2^m}$ indexed by $\mathcal{A}$ (Section 2.1 Step 5, `paper.md:51`). -/
def polarGeneratorMatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix A (Fin (2 ^ m)) (ZMod 2) :=
  (polarTransformMatrix m).submatrix Subtype.val id

/-- Entrywise evaluation of `polarGeneratorMatrix`. -/
@[simp]
theorem polarGeneratorMatrix_apply {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (r : A) (j : Fin (2 ^ m)) :
    polarGeneratorMatrix A r j = polarTransformMatrix m r.1 j := (rfl)

/-- The rows of `polarGeneratorMatrix A` are linearly independent over $\mathbb{F}_2$. -/
theorem polarGeneratorMatrix_row_linearIndependent {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    LinearIndependent (ZMod 2) (polarGeneratorMatrix A).row := by
  have hfun : (polarGeneratorMatrix A).row = polarTransformRow m ∘ Subtype.val := by
    funext r; ext j; rfl
  rw [hfun]
  exact (polarTransformRow_linearIndependent m).comp Subtype.val Subtype.val_injective

/-- The binary polar code $\mathcal{P}(m, \mathcal{A}) \le \mathbb{F}_2^{2^m}$ generated by
$G_{\mathcal{A}}$ (`TauCeti.LinearCode`, Section 2.1 Step 5, `paper.md:51`). -/
def polarCode (m : ℕ) (A : Finset (Fin (2 ^ m))) : LinearCode (ZMod 2) (Fin (2 ^ m)) :=
  (polarGeneratorMatrix A).generatedBy

/-- `polarGeneratorMatrix A` is a generator matrix of `polarCode m A`. -/
theorem isGeneratorMatrix_polarGeneratorMatrix (m : ℕ) (A : Finset (Fin (2 ^ m))) :
    (polarCode m A).IsGeneratorMatrix (polarGeneratorMatrix A) :=
  isGeneratorMatrix_generatedBy (polarGeneratorMatrix A)

/-- Membership characterization of `polarCode m A`: $x \in \mathcal{P}(m, \mathcal{A})$ iff
$x = u G_{2^m}$ for some $u$ vanishing outside $\mathcal{A}$. -/
theorem mem_polarCode_iff_exists_vecMul {m : ℕ} {A : Finset (Fin (2 ^ m))}
    {x : Fin (2 ^ m) → ZMod 2} :
    x ∈ polarCode m A ↔
      ∃ u : Fin (2 ^ m) → ZMod 2, (∀ i ∉ A, u i = 0) ∧ u ᵥ* polarTransformMatrix m = x := by
  rw [polarCode, mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ if h : i ∈ A then a ⟨i, h⟩ else 0,
      fun i hi ↦ dite_eq_right hi, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, polarGeneratorMatrix_apply]
    calc
      ∑ i : Fin (2 ^ m), (if h : i ∈ A then a ⟨i, h⟩ else 0) * polarTransformMatrix m i j
        = ∑ i ∈ A, (if h : i ∈ A then a ⟨i, h⟩ else 0) * polarTransformMatrix m i j := by
            refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
            intro i _ hi; simp [hi]
      _ = ∑ r : A, a r * polarTransformMatrix m r.1 j := by
            rw [← Finset.sum_coe_sort A
              (fun i ↦ (if h : i ∈ A then a ⟨i, h⟩ else 0) * polarTransformMatrix m i j)]
            refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun r ↦ u r.1, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, polarGeneratorMatrix_apply]
    calc
      ∑ r : A, u r.1 * polarTransformMatrix m r.1 j
        = ∑ i ∈ A, u i * polarTransformMatrix m i j :=
            Finset.sum_coe_sort A (fun i ↦ u i * polarTransformMatrix m i j)
      _ = ∑ i : Fin (2 ^ m), u i * polarTransformMatrix m i j := by
            refine Finset.sum_subset (Finset.subset_univ A) ?_
            intro i _ hi; simp [hu i hi]

/-- The dimension of `polarCode m A` over $\mathbb{F}_2$ equals $|\mathcal{A}|$. -/
@[simp]
theorem finrank_polarCode (m : ℕ) (A : Finset (Fin (2 ^ m))) :
    Module.finrank (ZMod 2) (polarCode m A) = A.card := by
  rw [← Fintype.card_coe,
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (isGeneratorMatrix_polarGeneratorMatrix m A)
      (polarGeneratorMatrix_row_linearIndependent A)]

/-- Exact minimum Hamming distance of a nonempty polar code:
$d_{\min}(\mathcal{P}(m, \mathcal{A})) = \min_{i \in \mathcal{A}} 2^{w_2(i)}$. -/
theorem hammingMinDist_polarCode_eq_inf' {m : ℕ} {A : Finset (Fin (2 ^ m))} (hA : A.Nonempty) :
    Set.hammingMinDist (polarCode m A : Set (Fin (2 ^ m) → ZMod 2)) =
      A.inf' hA (fun i ↦ 2 ^ indexBitWeight m i) := by
  have hbot : (polarCode m A).toAddSubgroup ≠ ⊥ := by
    intro h
    obtain ⟨i₀, hi₀⟩ := hA
    have hmem : polarTransformRow m i₀ ∈ polarCode m A := by
      rw [polarCode]
      exact (polarGeneratorMatrix A).row_mem_generatedBy ⟨i₀, hi₀⟩
    have h0 : polarTransformRow m i₀ = 0 := by
      have := AddSubgroup.ext_iff.mp h (polarTransformRow m i₀)
      exact this.mp hmem
    have hw := congrArg hammingNorm h0
    rw [hammingNorm_polarTransformRow, hammingNorm_zero] at hw
    exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _) hw
  apply le_antisymm
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hA (fun i ↦ 2 ^ indexBitWeight m i)
    rw [heq]
    have hmem : polarTransformRow m i₀ ∈ (polarCode m A : Set (Fin (2 ^ m) → ZMod 2)) := by
      rw [polarCode]
      exact (polarGeneratorMatrix A).row_mem_generatedBy ⟨i₀, hi₀⟩
    have hne0 : polarTransformRow m i₀ ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, hammingNorm_polarTransformRow]
      exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    simpa [hammingNorm_polarTransformRow] using
      Set.hammingMinDist_le_hammingNorm (polarCode m A).zero_mem hmem hne0
  · change _ ≤ Set.hammingMinDist ((polarCode m A).toAddSubgroup : Set (Fin (2 ^ m) → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hbot]
    intro x hx hx0
    obtain ⟨u, hu, rfl⟩ := mem_polarCode_iff_exists_vecMul.mp hx
    let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun i ↦ u i ≠ 0
    have hS : S.Nonempty := by
      by_contra hSe
      rw [Finset.not_nonempty_iff_eq_empty] at hSe
      apply hx0
      have hu0 : u = 0 := by
        ext i
        by_contra hi
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hSe] at this
        exact Finset.notMem_empty i this
      rw [hu0, Matrix.zero_vecMul]
    let i₀ := S.min' hS
    have hi₀S : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_ne : u i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
    have hi₀A : i₀ ∈ A := by
      by_contra hnot
      exact hi₀_ne (hu i₀ hnot)
    have hmin : ∀ k < i₀, u k = 0 := by
      intro k hk
      by_contra huk
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩
      exact not_le_of_gt hk (Finset.min'_le S k hkS)
    exact (Finset.inf'_le (fun i ↦ 2 ^ indexBitWeight m i) hi₀A).trans
      (hammingNorm_vecMul_polarTransformMatrix_ge_of_min hi₀_ne hmin)

/-- The polar parity-check matrix $H_P$ whose transpose $H_P^T$ consists of the columns of
$G_{2^m} = F^{\otimes m}$ indexed by the frozen set $\mathcal{A}^c$
(Section 2.1 Step 6, `paper.md:52`). -/
def polarParityCheckMatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Aᶜ : Finset (Fin (2 ^ m))) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun r j ↦ polarTransformMatrix m j r.1

/-- Entrywise evaluation of `polarParityCheckMatrix`. -/
@[simp]
theorem polarParityCheckMatrix_apply {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (r : (Aᶜ : Finset (Fin (2 ^ m)))) (j : Fin (2 ^ m)) :
    polarParityCheckMatrix A r j = polarTransformMatrix m j r.1 := (rfl)

/-- The transpose of `polarParityCheckMatrix A` selects the columns of $G_{2^m}$ indexed by
$\mathcal{A}^c$ (Section 2.1 Step 6, `paper.md:52`). -/
theorem polarParityCheckMatrix_transpose_apply {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (j : Fin (2 ^ m)) (r : (Aᶜ : Finset (Fin (2 ^ m)))) :
    (polarParityCheckMatrix A)ᵀ j r = polarTransformMatrix m j r.1 := (rfl)

/-- Orthogonality of $G_{\mathcal{A}}$ and $H_P$: $G_{\mathcal{A}} H_P^T = 0$, following from
$G_{2^m}^2 = I_{2^m}$ (Section 2.1 Step 6, `paper.md:52`). -/
theorem polarGeneratorMatrix_mul_parityCheck_transpose_eq_zero {m : ℕ}
    (A : Finset (Fin (2 ^ m))) :
    polarGeneratorMatrix A * (polarParityCheckMatrix A)ᵀ = 0 := by
  ext r c
  simp only [Matrix.mul_apply, polarGeneratorMatrix_apply, polarParityCheckMatrix_transpose_apply,
    Matrix.zero_apply]
  have hsq := congrFun (congrFun (polarTransformMatrix_mul_self m) r.1) c.1
  simp only [Matrix.mul_apply, Matrix.one_apply] at hsq
  have hne : r.1 ≠ c.1 := by
    intro heq
    have hc : c.1 ∈ Aᶜ := c.2
    rw [← heq, Finset.mem_compl] at hc
    exact hc r.2
  rw [ite_eq_right hne] at hsq
  exact hsq

/-- The rows of `polarParityCheckMatrix A` are linearly independent over $\mathbb{F}_2$. -/
theorem polarParityCheckMatrix_row_linearIndependent {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    LinearIndependent (ZMod 2) (polarParityCheckMatrix A).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hmul : ∀ c : Fin (2 ^ m),
      (∑ x : (Aᶜ : Finset (Fin (2 ^ m))), g x * polarTransformMatrix m c x.1) = 0 := by
    intro c
    have hc := congrFun hg c
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using hc
  let v : Fin (2 ^ m) → ZMod 2 := fun j ↦ if h : j ∈ Aᶜ then g ⟨j, h⟩ else 0
  have hGv : polarTransformMatrix m *ᵥ v = 0 := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum :
        (∑ j : Fin (2 ^ m), polarTransformMatrix m c j * v j) =
          ∑ x : (Aᶜ : Finset (Fin (2 ^ m))), g x * polarTransformMatrix m c x.1 := by
      calc
        ∑ j : Fin (2 ^ m), polarTransformMatrix m c j * v j
          = ∑ j ∈ Aᶜ, polarTransformMatrix m c j * v j := by
              refine (Finset.sum_subset (Finset.subset_univ Aᶜ) ?_).symm
              intro j _ hj
              have hvj : v j = 0 := dite_eq_right hj
              rw [hvj, mul_zero]
        _ = ∑ x : (Aᶜ : Finset (Fin (2 ^ m))), g x * polarTransformMatrix m c x.1 := by
              rw [← Finset.sum_coe_sort Aᶜ (fun j ↦ polarTransformMatrix m c j * v j)]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hvx : v x.1 = g x := dite_eq_left x.2
              rw [hvx, mul_comm]
    rw [hsum, hmul c]
  have hv0 : v = 0 := by
    have := congrArg (polarTransformMatrix m *ᵥ ·) hGv
    rw [Matrix.mulVec_mulVec, polarTransformMatrix_mul_self m, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  have hvr : v r.1 = 0 := congrFun hv0 r.1
  have hvr' : v r.1 = g r := dite_eq_left r.2
  rw [← hvr', hvr]

/-- `polarParityCheckMatrix A` is an exact parity-check matrix for `polarCode m A`
(Section 2.1 Step 6, `paper.md:52`). -/
theorem isParityCheckMatrix_polarParityCheckMatrix (m : ℕ) (A : Finset (Fin (2 ^ m))) :
    (polarCode m A).IsParityCheckMatrix (polarParityCheckMatrix A) := by
  have hle : polarCode m A ≤ (polarParityCheckMatrix A).checkedBy := by
    rw [polarCode, generatedBy_le_iff]
    intro r
    rw [mem_checkedBy_iff]
    ext c
    have h0 := congrFun (congrFun (polarGeneratorMatrix_mul_parityCheck_transpose_eq_zero A) r) c
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row_apply, mul_comm] using h0
  have hdim_check :
      Module.finrank (ZMod 2) (polarParityCheckMatrix A).checkedBy = A.card := by
    have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      (isParityCheckMatrix_checkedBy (polarParityCheckMatrix A))
      (polarParityCheckMatrix_row_linearIndependent A)
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hcard
    have hle_univ : A.card ≤ 2 ^ m := by simpa using Finset.card_le_univ A
    have hdim_le : Module.finrank (ZMod 2) (polarParityCheckMatrix A).checkedBy ≤ 2 ^ m := by
      have h1 := Submodule.finrank_le (polarParityCheckMatrix A).checkedBy
      simp only [Module.finrank_pi, Fintype.card_fin] at h1
      exact h1
    omega
  have heq : polarCode m A = (polarParityCheckMatrix A).checkedBy :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_polarCode, hdim_check])
  rw [heq]
  exact isParityCheckMatrix_checkedBy (polarParityCheckMatrix A)

/-- Ordered embedding of an information set `A : Finset (Fin (2 ^ m))` into `Fin (2 ^ m)`. -/
def infoOrderEmb {m : ℕ} (A : Finset (Fin (2 ^ m))) : Fin A.card ↪o Fin (2 ^ m) :=
  A.orderEmbOfFin rfl

/-- Every value of `infoOrderEmb A` belongs to `A`. -/
theorem infoOrderEmb_mem {m : ℕ} (A : Finset (Fin (2 ^ m))) (i : Fin A.card) :
    infoOrderEmb A i ∈ A :=
  Finset.orderEmbOfFin_mem A rfl i

/-- `infoOrderEmb A` agrees with the underlying value of `A.orderIsoOfFin rfl`. -/
theorem infoOrderEmb_eq_orderIsoOfFin {m : ℕ} (A : Finset (Fin (2 ^ m))) (i : Fin A.card) :
    infoOrderEmb A i = (A.orderIsoOfFin rfl i).1 :=
  (rfl)

/-- The $k \times k$ principal submatrix $S = (G_{2^m})_{\mathcal{A}, \mathcal{A}}$ with rows and
columns ordered increasingly along $\mathcal{A}$ (Section 2.1, `paper.md:54`; Algorithm 1 Step 10,
`paper.md:132`). -/
def polarPrincipalSubmatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin A.card) (Fin A.card) (ZMod 2) :=
  (polarTransformMatrix m).submatrix (infoOrderEmb A) (infoOrderEmb A)

/-- Entrywise evaluation of `polarPrincipalSubmatrix`. -/
@[simp]
theorem polarPrincipalSubmatrix_apply {m : ℕ} (A : Finset (Fin (2 ^ m))) (i j : Fin A.card) :
    polarPrincipalSubmatrix A i j = polarTransformMatrix m (infoOrderEmb A i) (infoOrderEmb A j) :=
  (rfl)

/-- Every principal submatrix $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$ is lower triangular
(Section 2.1, `paper.md:54`). -/
theorem polarPrincipalSubmatrix_isLowerTriangular {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (polarPrincipalSubmatrix A).IsLowerTriangular := by
  intro i j hij
  exact polarTransformMatrix_isLowerTriangular m ((infoOrderEmb A).strictMono hij)

/-- Every diagonal entry of $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$ equals $1$
(Section 2.1, `paper.md:54`). -/
theorem polarPrincipalSubmatrix_diag {m : ℕ} (A : Finset (Fin (2 ^ m))) (i : Fin A.card) :
    polarPrincipalSubmatrix A i i = 1 :=
  polarTransformMatrix_diag m (infoOrderEmb A i)

/-- The determinant of every principal submatrix $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$ equals
$1$ over $\mathbb{F}_2$ (Section 2.1, `paper.md:54`). -/
@[simp]
theorem polarPrincipalSubmatrix_det {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (polarPrincipalSubmatrix A).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (polarPrincipalSubmatrix_isLowerTriangular A)]
  simp

/-- Every principal submatrix $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$ is nonsingular (invertible)
over $\mathbb{F}_2$ (Section 2.1, `paper.md:54`; Algorithm 1 Step 10, `paper.md:132`). -/
theorem isUnit_polarPrincipalSubmatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    IsUnit (polarPrincipalSubmatrix A) := by
  rw [Matrix.isUnit_iff_isUnit_det, polarPrincipalSubmatrix_det]
  exact isUnit_one

/-- Left inverse identity for `polarPrincipalSubmatrix A`. -/
theorem polarPrincipalSubmatrix_inv_mul {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (polarPrincipalSubmatrix A)⁻¹ * polarPrincipalSubmatrix A = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [polarPrincipalSubmatrix_det]; exact isUnit_one)

/-- Right inverse identity for `polarPrincipalSubmatrix A`. -/
theorem polarPrincipalSubmatrix_mul_inv {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    polarPrincipalSubmatrix A * (polarPrincipalSubmatrix A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [polarPrincipalSubmatrix_det]; exact isUnit_one)

/-- Because $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$ is invertible, every subset
$\mathcal{A} \subseteq \mathrm{Fin}(2^m)$ is an information set (`TauCeti.IsInformationSet`) of
`polarCode m A` (supporting systematic polar coding [22], `paper.md:54`). -/
theorem isInformationSet_polarCode (m : ℕ) (A : Finset (Fin (2 ^ m))) :
    IsInformationSet (polarCode m A) (A : Set (Fin (2 ^ m))) := by
  rw [isInformationSet_iff_existsUnique]
  intro y
  let eIso : Fin A.card ≃ A := (A.orderIsoOfFin rfl).toEquiv
  have heIso_val : ∀ s : Fin A.card, (eIso s).1 = infoOrderEmb A s := fun _ ↦ rfl
  let yFin : Fin A.card → ZMod 2 := fun r ↦ y (eIso r)
  let aFin : Fin A.card → ZMod 2 := yFin ᵥ* (polarPrincipalSubmatrix A)⁻¹
  let u : Fin (2 ^ m) → ZMod 2 := fun j ↦
    if hj : j ∈ A then aFin (eIso.symm ⟨j, hj⟩) else 0
  have hmem : u ᵥ* polarTransformMatrix m ∈ polarCode m A := by
    rw [mem_polarCode_iff_exists_vecMul]
    exact ⟨u, fun i hi ↦ dite_eq_right hi, rfl⟩
  have heval : ∀ r : Fin A.card, (u ᵥ* polarTransformMatrix m) (infoOrderEmb A r) = yFin r := by
    intro r
    have hsum :
        (u ᵥ* polarTransformMatrix m) (infoOrderEmb A r) =
          (aFin ᵥ* polarPrincipalSubmatrix A) r := by
      simp only [Matrix.vecMul, dotProduct, polarPrincipalSubmatrix_apply]
      calc
        ∑ i : Fin (2 ^ m), u i * polarTransformMatrix m i (infoOrderEmb A r)
          = ∑ i ∈ A, u i * polarTransformMatrix m i (infoOrderEmb A r) := by
              refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
              intro i _ hi
              have hui : u i = 0 := dite_eq_right hi
              rw [hui, zero_mul]
        _ = ∑ s : A, u s.1 * polarTransformMatrix m s.1 (infoOrderEmb A r) :=
              (Finset.sum_coe_sort A
                (fun i ↦ u i * polarTransformMatrix m i (infoOrderEmb A r))).symm
        _ = ∑ s : Fin A.card,
              u (infoOrderEmb A s) * polarTransformMatrix m (infoOrderEmb A s) (infoOrderEmb A r) :=
              (Fintype.sum_equiv eIso
                (fun s ↦ u (infoOrderEmb A s) *
                  polarTransformMatrix m (infoOrderEmb A s) (infoOrderEmb A r))
                (fun s ↦ u s.1 * polarTransformMatrix m s.1 (infoOrderEmb A r))
                fun s ↦ by rw [heIso_val s]).symm
        _ = ∑ s : Fin A.card,
              aFin s * polarTransformMatrix m (infoOrderEmb A s) (infoOrderEmb A r) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hus : u (infoOrderEmb A s) = aFin s := by
                have hmem_s : infoOrderEmb A s ∈ A := infoOrderEmb_mem A s
                have hdef : u (infoOrderEmb A s) = aFin (eIso.symm ⟨infoOrderEmb A s, hmem_s⟩) :=
                  dite_eq_left hmem_s
                rw [hdef]
                congr 1
                have hsub : (⟨infoOrderEmb A s, hmem_s⟩ : A) = eIso s := Subtype.ext rfl
                rw [hsub, Equiv.symm_apply_apply]
              rw [hus]
    rw [hsum, Matrix.vecMul_vecMul, polarPrincipalSubmatrix_inv_mul, Matrix.vecMul_one]
  refine ⟨⟨u ᵥ* polarTransformMatrix m, hmem⟩, ?_, ?_⟩
  · intro i
    let r : Fin A.card := eIso.symm i
    have hr_sub : eIso r = i := Equiv.apply_symm_apply eIso i
    have hr : infoOrderEmb A r = i.1 := by rw [← heIso_val r, hr_sub]
    have h1 := heval r
    change (u ᵥ* polarTransformMatrix m) (infoOrderEmb A r) = y (eIso r) at h1
    rw [hr, hr_sub] at h1
    exact h1
  · intro x hx
    ext j
    obtain ⟨ux, hux, hux_eq⟩ := mem_polarCode_iff_exists_vecMul.mp x.2
    have hax :
        (fun r : Fin A.card ↦ ux (infoOrderEmb A r)) ᵥ* polarPrincipalSubmatrix A = yFin := by
      ext r
      have hxr := hx (eIso r)
      rw [← hux_eq, heIso_val r] at hxr
      simp only [Matrix.vecMul, dotProduct, polarPrincipalSubmatrix_apply] at hxr ⊢
      calc
        ∑ s : Fin A.card,
            ux (infoOrderEmb A s) * polarTransformMatrix m (infoOrderEmb A s) (infoOrderEmb A r)
          = ∑ s : A, ux s.1 * polarTransformMatrix m s.1 (infoOrderEmb A r) :=
              Fintype.sum_equiv eIso _ _ fun s ↦ by rw [heIso_val s]
        _ = ∑ i ∈ A, ux i * polarTransformMatrix m i (infoOrderEmb A r) :=
              Finset.sum_coe_sort A
                (fun i ↦ ux i * polarTransformMatrix m i (infoOrderEmb A r))
        _ = ∑ i : Fin (2 ^ m), ux i * polarTransformMatrix m i (infoOrderEmb A r) := by
              refine Finset.sum_subset (Finset.subset_univ A) ?_
              intro i _ hi; simp [hux i hi]
        _ = yFin r := hxr
    have hux_eq_a : (fun r : Fin A.card ↦ ux (infoOrderEmb A r)) = aFin := by
      calc
        (fun r : Fin A.card ↦ ux (infoOrderEmb A r))
          = ((fun r : Fin A.card ↦ ux (infoOrderEmb A r)) ᵥ* polarPrincipalSubmatrix A) ᵥ*
              (polarPrincipalSubmatrix A)⁻¹ := by
              rw [Matrix.vecMul_vecMul, polarPrincipalSubmatrix_mul_inv, Matrix.vecMul_one]
        _ = aFin := by rw [hax]
    have hux_eq_u : ux = u := by
      ext i
      by_cases hi : i ∈ A
      · let r := eIso.symm ⟨i, hi⟩
        have hr : infoOrderEmb A r = i := by
          rw [← heIso_val r]
          exact congrArg Subtype.val (Equiv.apply_symm_apply eIso ⟨i, hi⟩)
        have h1 : ux (infoOrderEmb A r) = aFin r := congrFun hux_eq_a r
        have h2 : u i = aFin r := dite_eq_left hi
        rw [hr] at h1
        rw [h1, h2]
      · have hui : u i = 0 := dite_eq_right hi
        rw [hux i hi, hui]
    rw [← hux_eq, hux_eq_u]

/-! ### 4. Polar encoding decomposition and code rate (Section 2.2, Equations (4)–(5)) -/

/-- Polar encoding decomposition (Equation (4), `paper.md:61`): any input vector
$u \in \mathbb{F}_2^{2^m}$ encodes via
$u G_{2^m} = u_{\mathcal{A}} G_{\mathcal{A}} + u_{\mathcal{A}^c} G_{\mathcal{A}^c}$. -/
theorem polarEncode_eq_add_frozen {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (u : Fin (2 ^ m) → ZMod 2) :
    u ᵥ* polarTransformMatrix m =
      (fun r : A ↦ u r.1) ᵥ* polarGeneratorMatrix A +
        (fun r : (Aᶜ : Finset (Fin (2 ^ m))) ↦ u r.1) ᵥ* polarGeneratorMatrix Aᶜ := by
  ext j
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, polarGeneratorMatrix_apply]
  rw [← Finset.sum_add_sum_compl A (fun i ↦ u i * polarTransformMatrix m i j),
    Finset.sum_coe_sort A (fun i ↦ u i * polarTransformMatrix m i j),
    Finset.sum_coe_sort Aᶜ (fun i ↦ u i * polarTransformMatrix m i j)]

/-- Polar code rate identity (Equation (5), `paper.md:67`):
$R = |\mathcal{A}| / 2^m = k / n$. -/
theorem linearCodeRate_polarCode (m : ℕ) (A : Finset (Fin (2 ^ m))) :
    Coding.linearCodeRate (polarCode m A) = (A.card : ℝ) / (2 ^ m : ℝ) := by
  rw [Coding.linearCodeRate_def, finrank_polarCode, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end Papers.arxiv_2212_13421
