module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Krishna Gopal Benerjee,
   Adrish Banerjee, "On DNA Codes Over the Non-Chain Ring
   $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$", arXiv:2211.13925 (v1),
   https://arxiv.org/abs/2211.13925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13925.GauMap

/-!
# Section IV: Reed-Muller Type DNA Codes $\mathcal{R}(1, m)$

This module formalizes Section IV of Shibsankar Das, Krishna Gopal
Benerjee, and Adrish Banerjee, *"On DNA Codes Over the Non-Chain Ring
$\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$"* (`arXiv:2211.13925v1`). (Section V and
Remark 3 on code rates and non-vanishing positive-rate DNA code families are formalized in
`Papers.arxiv_2211_13925.Discussion`.)

## Main declarations

* `Papers.arxiv_2211_13925.rmGenMatrix`, `Papers.arxiv_2211_13925.rmCode`,
  `Papers.arxiv_2211_13925.rmDNACode`: the $(m+1) \times 2^m$ Reed-Muller type generator matrix
  $\mathcal{G}_{1,m}(z)$ defined recursively by Equation (3), the linear
  code $\mathcal{R}(1, m) = \langle \mathcal{G}_{1,m}(z) \rangle$ over $R$, and the DNA code
  $\psi(\mathcal{R}(1, m))$ of length $3 \cdot 2^m$.
* `Papers.arxiv_2211_13925.vecRev_rmGenMatrix_row_zero`,
  `Papers.arxiv_2211_13925.vecRev_rmGenMatrix_row_pos`,
  `Papers.arxiv_2211_13925.vecRev_rmGenMatrix_row_mem`,
  `Papers.arxiv_2211_13925.dnaRevPullback_rmGenMatrix_row_mem`: Remark 1 (,
  row reversal identities $\mathbf{g}_1^r = \mathbf{g}_1$ and
  $\mathbf{g}_i^r = \mathbf{g}_1 - \mathbf{g}_i$, and closure of $\langle \mathcal{G}_{1,m} \rangle$
  under both coordinate reversal and DNA reversal pullback).
* `Papers.arxiv_2211_13925.excludedZeroDivisors`,
  `Papers.arxiv_2211_13925.twoAll_mem_span_iff_notMem_excluded`,
  `Papers.arxiv_2211_13925.remark2_zero_counterexample`,
  `Papers.arxiv_2211_13925.twoAllVec_mem_rmCode`,
  `Papers.arxiv_2211_13925.twoAllVec_mem_rmCode_of_mem_zeroDivisorFinset_sdiff`: Remark 2
  (, characterization of $z$ with $2 + 2u + 2u^2 \in \langle z \rangle$, Case-1
  erratum counterexample $z = 0$, and sharp repair over $\mathcal{Z} \setminus (\{0\} \cup E)$).
* `Papers.arxiv_2211_13925.rmCodeEquiv`, `Papers.arxiv_2211_13925.card_rmCode`: exact encoding
  equivalence $(\mathrm{Fin}\,(m+1) \to \langle z \rangle) \simeq \mathcal{R}(1, m)$ and cardinality
  $|\mathcal{R}(1, m)| = |\langle z \rangle|^{m+1}$.
* `Papers.arxiv_2211_13925.unit_rmCode_params`, `Papers.arxiv_2211_13925.unit_rmDNACode_main`,
  `Papers.arxiv_2211_13925.example1_rmDNACode`: Theorem 5, Theorem 6, and Example 1.
* `Papers.arxiv_2211_13925.twoGen_rmCode_params`,
  `Papers.arxiv_2211_13925.twoGen_rmDNACode_main`,
  `Papers.arxiv_2211_13925.example2_rmDNACode`: Theorem 7, Theorem 8, and Example 2.
-/

public section

namespace Papers.arxiv_2211_13925

open Finset Matrix Submodule InformationTheory.Coding

/-! ### 1. Reed-Muller type generator matrix $\mathcal{G}_{1,m}$ and code $\mathcal{R}(1, m)$ -/

/-- The $(m + 1) \times 2^m$ generator matrix $\mathcal{G}_{1,m}(z)$ of the Reed-Muller type code
$\mathcal{R}(1, m)$ over $R$ with generator element $z \in R$, defined recursively by Equation (3)
(, Section IV, lines 406–418):
$\mathcal{G}_{1,1} = \begin{bmatrix} z & z \\ 0 & z \end{bmatrix}$ and
$\mathcal{G}_{1,i+1} = \begin{bmatrix} \mathcal{G}_{1,i} & \mathcal{G}_{1,i} \\
\mathbf{0}_{2^i} & \mathbf{z}_{2^i} \end{bmatrix}$. -/
@[expose] def rmGenMatrix (z : RingR) : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (2 ^ m)) RingR
  | 0 => fun _ _ ↦ z
  | m + 1 => fun i j ↦
      if h : i.1 < m + 1 then
        rmGenMatrix z m ⟨i.1, h⟩ ⟨j.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      else
        if j.1 < 2 ^ m then 0 else z

/-- Base matrix $\mathcal{G}_{1,1}(z) = \begin{bmatrix} z & z \\ 0 & z \end{bmatrix}$
(Section IV, lines 413–416). -/
theorem rmGenMatrix_one (z : RingR) :
    rmGenMatrix z 1 0 0 = z ∧
    rmGenMatrix z 1 0 1 = z ∧
    rmGenMatrix z 1 1 0 = 0 ∧
    rmGenMatrix z 1 1 1 = z :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The top row $\mathbf{g}_1$ (index `0`) of $\mathcal{G}_{1,m}(z)$ is the constant vector
$(z, z, \ldots, z)$ of length $2^m$. -/
@[simp]
theorem rmGenMatrix_row_zero (z : RingR) (m : ℕ) (j : Fin (2 ^ m)) :
    rmGenMatrix z m 0 j = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [rmGenMatrix]
    exact ih _

/-- Every entry of $\mathcal{G}_{1,m}(1)$ is either $0$ or $1$. -/
theorem rmGenMatrix_one_eq_zero_or_one (m : ℕ) (i : Fin (m + 1)) (j : Fin (2 ^ m)) :
    rmGenMatrix 1 m i j = 0 ∨ rmGenMatrix 1 m i j = 1 := by
  induction m with
  | zero => right; rfl
  | succ m ih =>
    dsimp [rmGenMatrix]
    split_ifs with h1 h2
    · exact ih ⟨i.1, h1⟩ _
    · left; rfl
    · right; rfl

/-- Every entry of $\mathcal{G}_{1,m}(z)$ equals $z$ times the corresponding $\{0, 1\}$-entry of
$\mathcal{G}_{1,m}(1)$. -/
theorem rmGenMatrix_eq_mul_one (z : RingR) (m : ℕ) (i : Fin (m + 1)) (j : Fin (2 ^ m)) :
    rmGenMatrix z m i j = z * rmGenMatrix 1 m i j := by
  induction m with
  | zero =>
    dsimp [rmGenMatrix]
    rw [mul_one]
  | succ m ih =>
    dsimp [rmGenMatrix]
    split_ifs with h1 h2
    · exact ih ⟨i.1, h1⟩ ⟨j.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    · simp
    · rw [mul_one]

/-- Every entry of $\mathcal{G}_{1,m}(z)$ belongs to $\{0, z\}$, and in particular to the principal
ideal $\langle z \rangle$. -/
theorem rmGenMatrix_entry_mem_span (z : RingR) (m : ℕ) (i : Fin (m + 1)) (j : Fin (2 ^ m)) :
    rmGenMatrix z m i j ∈ Ideal.span ({z} : Set RingR) := by
  rw [rmGenMatrix_eq_mul_one, mul_comm]
  exact Ideal.mem_span_singleton'.2 ⟨rmGenMatrix 1 m i j, rfl⟩

/-- The Reed-Muller type linear code $\mathcal{R}(1, m) = \langle \mathcal{G}_{1,m}(z) \rangle$ of
length $2^m$ over $R$ (Section IV, line 406). -/
def rmCode (z : RingR) (m : ℕ) : TauCeti.LinearCode RingR (Fin (2 ^ m)) :=
  rowCode (rmGenMatrix z m)

theorem rmCode_def (z : RingR) (m : ℕ) :
    rmCode z m = rowCode (rmGenMatrix z m) := by
  rfl

/-- The DNA code $\psi(\mathcal{R}(1, m)) \subseteq \Sigma_{\mathrm{DNA}}^{3 \cdot 2^m}$ obtained
from $\mathcal{R}(1, m)$ under the distance-conserving map $\psi$ (Section IV, Theorem 6,
line 452). -/
def rmDNACode (z : RingR) (m : ℕ) : Set (DNAWord (3 * 2 ^ m)) :=
  vecPsi '' (rmCode z m : Set (Fin (2 ^ m) → RingR))

theorem rmDNACode_def (z : RingR) (m : ℕ) :
    rmDNACode z m = vecPsi '' (rmCode z m : Set (Fin (2 ^ m) → RingR)) := by
  rfl

/-! ### 2. Remark 1 and Remark 2: Reversal and Complement Closure of $\mathcal{R}(1, m)$ -/

/-- **Remark 1 (First row)** (, Section IV, line 421): for the first row
$\mathbf{g}_1$ (index `0`) of $\mathcal{G}_{1,m}(z)$, $\mathbf{g}_1^r = \mathbf{g}_1$. -/
theorem vecRev_rmGenMatrix_row_zero (z : RingR) (m : ℕ) :
    vecRev (rmGenMatrix z m 0) = rmGenMatrix z m 0 := by
  funext j
  simp

/-- **Remark 1 (Rows $i = 2, \ldots, m + 1$)** (, Section IV, line 421): for each
row $\mathbf{g}_i$ of $\mathcal{G}_{1,m}(z)$ with $i \ge 1$,
$\mathbf{g}_i^r = \mathbf{g}_1 - \mathbf{g}_i$. -/
theorem vecRev_rmGenMatrix_row_pos (z : RingR) :
    ∀ (m : ℕ) (i : Fin (m + 1)), 0 < i.1 →
      vecRev (rmGenMatrix z m i) = rmGenMatrix z m 0 - rmGenMatrix z m i
  | 0, ⟨i, hi⟩, hpos => by omega
  | m + 1, ⟨i, hi⟩, hpos => by
    funext ⟨j, hj⟩
    rw [vecRev_apply, Pi.sub_apply, rmGenMatrix_row_zero]
    dsimp [Fin.rev, rmGenMatrix]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hpow_pos : 0 < 2 ^ m := by positivity
    split_ifs with hlt hj_rev hj_lt
    · have hmod : (2 ^ (m + 1) - (j + 1)) % 2 ^ m = 2 ^ m - (j % 2 ^ m + 1) := by
        have hlt_mod : j % 2 ^ m < 2 ^ m := Nat.mod_lt j hpow_pos
        by_cases hj2 : j < 2 ^ m
        · have hmod_j : j % 2 ^ m = j := Nat.mod_eq_of_lt hj2
          have hj1 : 2 ^ (m + 1) - (j + 1) = 2 ^ m + (2 ^ m - (j + 1)) := by omega
          rw [hj1, hmod_j, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hj_sub : j - 2 ^ m < 2 ^ m := by omega
          have hjeq : j = 2 ^ m + (j - 2 ^ m) := by omega
          have hmod_j : j % 2 ^ m = j - 2 ^ m :=
            calc j % 2 ^ m = (2 ^ m + (j - 2 ^ m)) % 2 ^ m := by rw [← hjeq]
              _ = j - 2 ^ m := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj_sub]
          have hj1 : 2 ^ (m + 1) - (j + 1) = 2 ^ m - (j - 2 ^ m + 1) := by omega
          rw [hj1, hmod_j, Nat.mod_eq_of_lt (by omega)]
      have ih :=
        congrFun (vecRev_rmGenMatrix_row_pos z m ⟨i, hlt⟩ hpos)
          ⟨j % 2 ^ m, Nat.mod_lt _ hpow_pos⟩
      rw [vecRev_apply, Pi.sub_apply, rmGenMatrix_row_zero] at ih
      dsimp [Fin.rev] at ih
      have hfin :
          (⟨(2 ^ (m + 1) - (j + 1)) % 2 ^ m, Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ m)) =
            ⟨2 ^ m - (j % 2 ^ m + 1), by
              have := Nat.mod_lt j hpow_pos
              omega⟩ :=
        Fin.ext hmod
      rw [hfin, ih]
    · omega
    · rw [sub_self]
    · rw [sub_zero]
    · omega

/-- **Remark 1 (Coordinate-reversal closure)** (, Section IV, line 429):
$\mathbf{g}_i^r \in \langle \mathcal{G}_{1,m}(z) \rangle$ for every row
$i \in \{1, \ldots, m+1\}$. -/
theorem vecRev_rmGenMatrix_row_mem (z : RingR) (m : ℕ) (i : Fin (m + 1)) :
    vecRev (rmGenMatrix z m i) ∈ rmCode z m := by
  by_cases hi : i.1 = 0
  · have hi0 : i = 0 := Fin.ext hi
    rw [hi0, vecRev_rmGenMatrix_row_zero]
    exact row_mem_rowCode (rmGenMatrix z m) 0
  · rw [vecRev_rmGenMatrix_row_pos z m i (Nat.pos_of_ne_zero hi)]
    exact (rmCode z m).sub_mem (row_mem_rowCode _ 0) (row_mem_rowCode _ i)

/-- **Remark 1 (DNA-reversal pullback closure)** (, Section IV, line 429, and
Theorem 2 hypothesis): for every $z \in R$ and every row $\mathbf{g}_i$ of $\mathcal{G}_{1,m}(z)$,
$\psi^{-1}(\psi(\mathbf{g}_i)^r) \in \langle \mathcal{G}_{1,m}(z) \rangle$. -/
theorem dnaRevPullback_rmGenMatrix_row_mem (z : RingR) (m : ℕ) (i : Fin (m + 1)) :
    (vecPsiEquiv (2 ^ m)).symm (dnaRev (vecPsi (rmGenMatrix z m i))) ∈ rmCode z m := by
  obtain ⟨a, ha⟩ := RingR.exists_mul_eq_rev z
  have hpull :
      (vecPsiEquiv (2 ^ m)).symm (dnaRev (vecPsi (rmGenMatrix z m i))) =
        a • vecRev (rmGenMatrix z m i) := by
    funext j
    simp only [vecPsiEquiv_symm_dnaRev, Pi.smul_apply, smul_eq_mul, vecRev_apply,
      rmGenMatrix_eq_mul_one z m i j.rev]
    rcases rmGenMatrix_one_eq_zero_or_one m i j.rev with h0 | h1
    · simp [h0]
    · simp [h1, ha]
  rw [hpull]
  exact (rmCode z m).smul_mem a (vecRev_rmGenMatrix_row_mem z m i)

/-- The 15 nonzero zero divisors of $R$ excluded in Remark 2 (, Section IV,
line 433):
$\{2u+2u^2, 2+2u^2, 2+2u, 1+u+2u^2, 1+2u+u^2, 2+u+u^2, 2+3u+3u^2, 3+2u+3u^2, 3+3u+2u^2,
u+3u^2, 3u+u^2, 1+3u^2, 1+3u, 3+u^2, 3+u\}$. -/
@[expose] def excludedZeroDivisors : Finset RingR :=
  { ⟨0, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 2, 0⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩,
    ⟨2, 1, 1⟩, ⟨2, 3, 3⟩, ⟨3, 2, 3⟩, ⟨3, 3, 2⟩, ⟨0, 1, 3⟩,
    ⟨0, 3, 1⟩, ⟨1, 0, 3⟩, ⟨1, 3, 0⟩, ⟨3, 0, 1⟩, ⟨3, 1, 0⟩ }

@[simp]
theorem card_excludedZeroDivisors : excludedZeroDivisors.card = 15 := by
  decide

/-- Every element of `excludedZeroDivisors` is indeed a zero divisor of $R$. -/
theorem excludedZeroDivisors_subset_zeroDivisorFinset :
    excludedZeroDivisors ⊆ RingR.zeroDivisorFinset := by
  decide

/-- For any nonzero $z \in R$, $2 + 2u + 2u^2 \in \langle z \rangle$ if and only if
$z \notin \mathrm{excludedZeroDivisors}$ (Remark 2, , Section IV,
lines 431–435). -/
theorem twoAll_mem_span_iff_notMem_excluded {z : RingR} (hz0 : z ≠ 0) :
    RingR.twoAll ∈ Ideal.span ({z} : Set RingR) ↔ z ∉ excludedZeroDivisors := by
  rw [Ideal.mem_span_singleton', RingR.exists_iff]
  rcases z with ⟨z₀, z₁, z₂⟩
  revert z₀ z₁ z₂ hz0
  decide

/-- **Remark 2 Case-1 erratum counterexample** (, Section IV, line 433):
Remark 2 writes $z \in \mathcal{Z} \setminus \{\text{15 nonzero zero divisors}\}$ without
explicitly excluding $0 \in \mathcal{Z}$; for $z = 0$, $0 \in \mathcal{Z}$ and
$0 \notin \mathrm{excludedZeroDivisors}$, yet $2 + 2u + 2u^2 \notin \langle 0 \rangle$ and
${\bf 2 + 2u + 2u^2} \notin \mathcal{R}(1, m; 0)$ for all $m$. -/
theorem remark2_zero_counterexample :
    (0 : RingR) ∈ RingR.zeroDivisorFinset ∧
    (0 : RingR) ∉ excludedZeroDivisors ∧
    RingR.twoAll ∉ Ideal.span ({(0 : RingR)} : Set RingR) ∧
    ∀ m : ℕ, twoAllVec (2 ^ m) ∉ rmCode 0 m := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [Ideal.span_singleton_zero, Ideal.mem_bot]
    decide
  · intro m hmem
    rw [rmCode_def, mem_rowCode_iff] at hmem
    rcases hmem with ⟨a, ha⟩
    have h0 := congrFun ha ⟨0, by positivity⟩
    have hsum : (∑ i : Fin (m + 1), a i • rmGenMatrix 0 m i) ⟨0, by positivity⟩ = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [rmGenMatrix_eq_mul_one, zero_mul, mul_zero]
    rw [hsum, twoAllVec_apply] at h0
    have hne : (0 : RingR) ≠ RingR.twoAll := by decide
    exact hne h0

/-- **Remark 2 (Sharp repair over $\mathcal{Z} \setminus (\{0\} \cup E)$)**
(, Section IV, line 433): excluding $0$ as well as the 15 listed nonzero zero
divisors gives $2 + 2u + 2u^2 \in \langle z \rangle$. -/
theorem twoAll_mem_span_of_mem_zeroDivisorFinset_sdiff {z : RingR}
    (hz : z ∈ RingR.zeroDivisorFinset \ insert 0 excludedZeroDivisors) :
    RingR.twoAll ∈ Ideal.span ({z} : Set RingR) := by
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
  exact (twoAll_mem_span_iff_notMem_excluded hz.2.1).2 hz.2.2

/-- If $2 + 2u + 2u^2 \in \langle z \rangle$, then the constant vector
${\bf 2 + 2u + 2u^2} \in \mathcal{R}(1, m)$ because the top row of $\mathcal{G}_{1,m}(z)$ is the
all-$z$ vector (Remark 2, , Section IV, lines 433–434). -/
theorem twoAllVec_mem_rmCode_of_twoAll_mem_span {z : RingR} (m : ℕ)
    (hz : RingR.twoAll ∈ Ideal.span ({z} : Set RingR)) :
    twoAllVec (2 ^ m) ∈ rmCode z m := by
  rw [Ideal.mem_span_singleton'] at hz
  rcases hz with ⟨a, ha⟩
  have hrow : twoAllVec (2 ^ m) = a • rmGenMatrix z m 0 := by
    funext j
    simp [← ha]
  rw [hrow]
  exact (rmCode z m).smul_mem a (row_mem_rowCode (rmGenMatrix z m) 0)

/-- **Remark 2** (, Section IV, lines 431–435): for any $m$ and any nonzero
$z \notin \mathrm{excludedZeroDivisors}$ (including all $z \in \mathcal{U}$ and all
$z \in \{2, 2u, 2u^2\}$), ${\bf 2 + 2u + 2u^2} \in \langle \mathcal{G}_{1,m}(z) \rangle$. -/
theorem twoAllVec_mem_rmCode {z : RingR} (m : ℕ) (hz0 : z ≠ 0)
    (hz : z ∉ excludedZeroDivisors) :
    twoAllVec (2 ^ m) ∈ rmCode z m :=
  twoAllVec_mem_rmCode_of_twoAll_mem_span m ((twoAll_mem_span_iff_notMem_excluded hz0).2 hz)

/-- **Remark 2 (Sharp zero-divisor form)**: for any
$z \in \mathcal{Z} \setminus (\{0\} \cup \mathrm{excludedZeroDivisors})$,
${\bf 2 + 2u + 2u^2} \in \mathcal{R}(1, m; z)$. -/
theorem twoAllVec_mem_rmCode_of_mem_zeroDivisorFinset_sdiff {z : RingR} (m : ℕ)
    (hz : z ∈ RingR.zeroDivisorFinset \ insert 0 excludedZeroDivisors) :
    twoAllVec (2 ^ m) ∈ rmCode z m :=
  twoAllVec_mem_rmCode_of_twoAll_mem_span m
    (twoAll_mem_span_of_mem_zeroDivisorFinset_sdiff hz)

/-- For every unit $z \in \mathcal{U}$, $2 + 2u + 2u^2 \in \langle z \rangle$. -/
theorem twoAll_mem_span_of_mem_unitFinset {z : RingR} (hz : z ∈ RingR.unitFinset) :
    RingR.twoAll ∈ Ideal.span ({z} : Set RingR) := by
  have hunit : IsUnit z := (RingR.mem_unitFinset_iff_isUnit z).1 hz
  rw [Ideal.span_singleton_eq_top.2 hunit]
  trivial

/-- For every $z \in \{2, 2u, 2u^2\}$, $2 + 2u + 2u^2 \in \langle z \rangle$. -/
theorem twoAll_mem_span_of_mem_twoGenSet {z : RingR} (hz : z ∈ twoGenSet) :
    RingR.twoAll ∈ Ideal.span ({z} : Set RingR) := by
  rw [mem_span_iff_mem_idealTwoFinset hz]
  decide

/-! ### 3. Exact Cardinality and Minimum Gau Distance of $\mathcal{R}(1, m)$ -/

/-- The evaluation map sending an $(m + 1)$-tuple of elements of $\langle z \rangle$ to the linear
combination $\sum_{i=0}^m x_i \mathbf{g}_i(1) \in R^{2^m}$. -/
def rmIdealEval (z : RingR) (m : ℕ)
    (x : Fin (m + 1) → Ideal.span ({z} : Set RingR)) : Fin (2 ^ m) → RingR :=
  fun j ↦ ∑ i : Fin (m + 1), (x i : RingR) * rmGenMatrix 1 m i j

/-- Recursive decomposition of `rmIdealEval z (m + 1) x` on the first half $j < 2^m$ and the second
half $2^m \le j < 2^{m+1}$. -/
theorem rmIdealEval_succ_first_half (z : RingR) (m : ℕ)
    (x : Fin (m + 2) → Ideal.span ({z} : Set RingR)) (j : Fin (2 ^ m)) :
    rmIdealEval z (m + 1) x ⟨j.1, by have := j.2; omega⟩ =
      rmIdealEval z m (fun i : Fin (m + 1) ↦ x i.castSucc) j := by
  dsimp [rmIdealEval]
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (x (Fin.last (m + 1)) : RingR) *
          rmGenMatrix 1 (m + 1) (Fin.last (m + 1)) ⟨j.1, by have := j.2; omega⟩ = 0 := by
    dsimp [rmGenMatrix, Fin.last]
    split_ifs with h1 h2
    · omega
    · exact mul_zero _
    · exact False.elim (h2 j.2)
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [rmGenMatrix, Fin.castSucc, Fin.castAdd, Fin.castLE]
  split_ifs with hi
  · have hmod : j.1 % 2 ^ m = j.1 := Nat.mod_eq_of_lt j.2
    congr 2
    exact Fin.ext hmod
  · exact False.elim (hi i.2)
  · exact False.elim (hi i.2)

/-- Recursive decomposition of `rmIdealEval z (m + 1) x` on the second half
$2^m \le j < 2^{m+1}$. -/
theorem rmIdealEval_succ_second_half (z : RingR) (m : ℕ)
    (x : Fin (m + 2) → Ideal.span ({z} : Set RingR)) (j : Fin (2 ^ m)) :
    rmIdealEval z (m + 1) x ⟨2 ^ m + j.1, by have := j.2; omega⟩ =
      rmIdealEval z m (fun i : Fin (m + 1) ↦ x i.castSucc) j +
        (x (Fin.last (m + 1)) : RingR) := by
  dsimp [rmIdealEval]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [rmGenMatrix, Fin.castSucc, Fin.castAdd, Fin.castLE]
    split_ifs with hi
    · have hmod : (2 ^ m + j.1) % 2 ^ m = j.1 := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
      congr 2
      exact Fin.ext hmod
    · exact False.elim (hi i.2)
    · exact False.elim (hi i.2)
  · dsimp [rmGenMatrix, Fin.last]
    split_ifs with h1 h2
    · omega
    · omega
    · exact mul_one _

/-- The map `rmIdealEval z m` is injective for every $z \in R$ and $m \in \mathbb{N}$. -/
theorem rmIdealEval_injective (z : RingR) :
    ∀ m : ℕ, Function.Injective (rmIdealEval z m)
  | 0 => by
    intro x y h
    funext i
    fin_cases i
    have h0 := congrFun h 0
    apply Subtype.ext
    simpa [rmIdealEval, rmGenMatrix] using h0
  | m + 1 => by
    intro x y h
    have hfirst :
        rmIdealEval z m (fun i : Fin (m + 1) ↦ x i.castSucc) =
          rmIdealEval z m (fun i : Fin (m + 1) ↦ y i.castSucc) := by
      funext j
      have hj := congrFun h ⟨j.1, by have := j.2; omega⟩
      rwa [rmIdealEval_succ_first_half, rmIdealEval_succ_first_half] at hj
    have hcast := rmIdealEval_injective z m hfirst
    have hpow_pos : 0 < 2 ^ m := by positivity
    have h2pow_pos : 2 ^ m + 0 < 2 ^ (m + 1) := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hlast : x (Fin.last (m + 1)) = y (Fin.last (m + 1)) := by
      have hj := congrFun h ⟨2 ^ m + 0, h2pow_pos⟩
      rw [rmIdealEval_succ_second_half z m x ⟨0, hpow_pos⟩,
        rmIdealEval_succ_second_half z m y ⟨0, hpow_pos⟩, hfirst, add_right_inj] at hj
      exact Subtype.ext hj
    funext i
    refine Fin.lastCases hlast (fun i₀ ↦ ?_) i
    exact congrFun hcast i₀

/-- The range of `rmIdealEval z m` is the Reed-Muller type code $\mathcal{R}(1, m; z)$. -/
theorem range_rmIdealEval_eq_rmCode (z : RingR) (m : ℕ) :
    Set.range (rmIdealEval z m) = (rmCode z m : Set (Fin (2 ^ m) → RingR)) := by
  ext y
  simp only [Set.mem_range, SetLike.mem_coe, rmCode, mem_rowCode_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hchoice : ∀ i : Fin (m + 1), ∃ a : RingR, a * z = (x i : RingR) := fun i ↦
      Ideal.mem_span_singleton'.1 (x i).2
    choose a ha using hchoice
    refine ⟨a, ?_⟩
    funext j
    simp only [rmIdealEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rmGenMatrix_eq_mul_one z, ← mul_assoc, ha i]
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ ⟨a i * z, Ideal.mem_span_singleton'.2 ⟨a i, rfl⟩⟩, ?_⟩
    funext j
    simp only [rmIdealEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rmGenMatrix_eq_mul_one z, mul_assoc]

/-- Explicit equivalence between `(Fin (m + 1) → Ideal.span {z})` and $\mathcal{R}(1, m; z)$. -/
noncomputable def rmCodeEquiv (z : RingR) (m : ℕ) :
    (Fin (m + 1) → Ideal.span ({z} : Set RingR)) ≃ rmCode z m :=
  (Equiv.ofInjective (rmIdealEval z m) (rmIdealEval_injective z m)).trans
    (Equiv.subtypeEquivRight fun y ↦ by
      rw [range_rmIdealEval_eq_rmCode]
      rfl)

/-- For any $z \in R$ and $m \in \mathbb{N}$, the cardinality of $\mathcal{R}(1, m; z)$ is
$|\langle z \rangle|^{m+1}$. -/
theorem card_rmCode (z : RingR) (m : ℕ) :
    Nat.card (rmCode z m) = (Nat.card (Ideal.span ({z} : Set RingR))) ^ (m + 1) := by
  rw [← Nat.card_congr (rmCodeEquiv z m)]
  simp [Nat.card_pi]

/-- Every nonzero codeword of $\mathcal{R}(1, m; z)$ has Hamming weight at least $2^{m-1}$ for
$m \ge 1$ (Section IV, Theorem 5 proof, line 445). -/
theorem two_pow_pred_le_hammingNorm_of_mem_rmCode (z : RingR) :
    ∀ (m : ℕ), 1 ≤ m → ∀ c ∈ rmCode z m, c ≠ 0 → 2 ^ (m - 1) ≤ hammingNorm c
  | 0, hm, _, _, _ => by omega
  | 1, _, c, _, hc0 => Nat.succ_le_of_lt (hammingNorm_pos_iff.2 hc0)
  | m + 2, _, c, hc, hc0 => by
    have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hsub2 : m + 2 - 1 = m + 1 := rfl
    have hsub1 : m + 1 - 1 = m := rfl
    have hmem : c ∈ Set.range (rmIdealEval z (m + 2)) := by
      rw [range_rmIdealEval_eq_rmCode]
      exact hc
    rcases hmem with ⟨x, rfl⟩
    let u : Fin (2 ^ (m + 1)) → RingR :=
      rmIdealEval z (m + 1) (fun i : Fin (m + 2) ↦ x i.castSucc)
    let b : RingR := (x (Fin.last (m + 2)) : RingR)
    let v : Fin (2 ^ (m + 1)) → RingR := fun j ↦ u j + b
    have hu_mem : u ∈ rmCode z (m + 1) := by
      rw [← SetLike.mem_coe, ← range_rmIdealEval_eq_rmCode]
      exact ⟨_, rfl⟩
    have hv_mem : v ∈ rmCode z (m + 1) := by
      have hb_mem : (fun _ : Fin (2 ^ (m + 1)) ↦ b) ∈ rmCode z (m + 1) := by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (x (Fin.last (m + 2))).2
        have hrow : (fun _ : Fin (2 ^ (m + 1)) ↦ b) = a • rmGenMatrix z (m + 1) 0 := by
          funext j
          simp [b, ← ha]
        rw [hrow]
        exact (rmCode z (m + 1)).smul_mem a (row_mem_rowCode _ 0)
      exact (rmCode z (m + 1)).add_mem hu_mem hb_mem
    have hsplit :
        hammingNorm (rmIdealEval z (m + 2) x) = hammingNorm u + hammingNorm v := by
      simp only [hammingNorm, Finset.card_filter]
      have heq :
          ∑ j : Fin (2 ^ (m + 2)),
              (if rmIdealEval z (m + 2) x j ≠ 0 then (1 : ℕ) else 0) =
            (∑ j : Fin (2 ^ (m + 1)),
              (if rmIdealEval z (m + 2) x ⟨j.1, by have := j.2; omega⟩ ≠ 0 then 1 else 0)) +
            (∑ j : Fin (2 ^ (m + 1)),
              (if rmIdealEval z (m + 2) x ⟨2 ^ (m + 1) + j.1, by have := j.2; omega⟩ ≠ 0
               then 1 else 0)) := by
        calc ∑ j : Fin (2 ^ (m + 2)),
              (if rmIdealEval z (m + 2) x j ≠ 0 then (1 : ℕ) else 0)
          _ = ∑ j : Fin (2 ^ (m + 1) + 2 ^ (m + 1)),
                (if rmIdealEval z (m + 2) x (finCongr hpow2.symm j) ≠ 0 then 1 else 0) :=
              Fintype.sum_equiv (finCongr hpow2) _ _ fun j ↦ rfl
          _ = (∑ j : Fin (2 ^ (m + 1)),
                (if rmIdealEval z (m + 2) x ⟨j.1, by have := j.2; omega⟩ ≠ 0 then 1 else 0)) +
              (∑ j : Fin (2 ^ (m + 1)),
                (if rmIdealEval z (m + 2) x ⟨2 ^ (m + 1) + j.1, by have := j.2; omega⟩ ≠ 0
                 then 1 else 0)) :=
              Fin.sum_univ_add _
      rw [heq]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rmIdealEval_succ_first_half]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rmIdealEval_succ_second_half]
    rw [hsplit, hsub2]
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by
        intro hv0
        apply hc0
        funext ⟨j, hj⟩
        by_cases hj1 : j < 2 ^ (m + 1)
        · have := rmIdealEval_succ_first_half z (m + 1) x ⟨j, hj1⟩
          rw [this]
          exact congrFun hu0 ⟨j, hj1⟩
        · have hj2 : j - 2 ^ (m + 1) < 2 ^ (m + 1) := by omega
          let j' : Fin (2 ^ (m + 1)) := ⟨j - 2 ^ (m + 1), hj2⟩
          have he : (⟨j, hj⟩ : Fin (2 ^ (m + 2))) = ⟨2 ^ (m + 1) + j'.1, by omega⟩ :=
            Fin.ext (by dsimp [j']; omega)
          rw [he, rmIdealEval_succ_second_half z (m + 1) x j']
          exact congrFun hv0 j'
      have hconst : ∀ j : Fin (2 ^ (m + 1)), v j = b := fun j ↦ by
        simp [v, hu0]
      have hb0 : b ≠ 0 := by
        intro hb0
        apply hv0
        funext j
        rw [hconst j, hb0, Pi.zero_apply]
      have hnorm_v : hammingNorm v = 2 ^ (m + 1) := by
        simp [hammingNorm, hconst, hb0]
      omega
    · by_cases hv0 : v = 0
      · have hconst : ∀ j : Fin (2 ^ (m + 1)), u j = -b := fun j ↦ by
          have := congrFun hv0 j
          dsimp [v] at this
          exact eq_neg_of_add_eq_zero_left this
        have hnb0 : -b ≠ 0 := by
          intro hnb0
          apply hu0
          funext j
          rw [hconst j, hnb0, Pi.zero_apply]
        have hnorm_u : hammingNorm u = 2 ^ (m + 1) := by
          simp [hammingNorm, hconst, hnb0]
        omega
      · have ihu := two_pow_pred_le_hammingNorm_of_mem_rmCode z (m + 1) (by omega) u hu_mem hu0
        have ihv := two_pow_pred_le_hammingNorm_of_mem_rmCode z (m + 1) (by omega) v hv_mem hv0
        rw [hsub1] at ihu ihv
        omega

/-- For any two distinct codewords $\mathbf{x}, \mathbf{y} \in \mathcal{R}(1, m; z)$ ($m \ge 1$),
their Gau distance is at least $2^{m-1}$. -/
theorem two_pow_pred_le_vecGauDist_of_mem_rmCode {z : RingR} {m : ℕ} (hm : 1 ≤ m)
    {x y : Fin (2 ^ m) → RingR} (hx : x ∈ rmCode z m) (hy : y ∈ rmCode z m) (hxy : x ≠ y) :
    2 ^ (m - 1) ≤ vecGauDist x y := by
  have hsub : -x + y ∈ rmCode z m := (rmCode z m).add_mem ((rmCode z m).neg_mem hx) hy
  have hsub0 : -x + y ≠ 0 := by
    rw [← sub_eq_neg_add]
    exact sub_ne_zero.2 hxy.symm
  have hnorm := two_pow_pred_le_hammingNorm_of_mem_rmCode z m hm (-x + y) hsub hsub0
  rw [← hammingDist_eq_hammingNorm] at hnorm
  exact hnorm.trans (hammingDist_le_vecGauDist x y)

/-- For any $a \in \langle z \rangle$ and $m \ge 1$, the half-zero half-$a$ vector
$\mathbf{0}_{2^{m-1}} \| \mathbf{a}_{2^{m-1}}$ belongs to $\mathcal{R}(1, m; z)$ and has Gau
distance $2^{m-1} \cdot d_{\mathrm{G}}(0, a)$ from $\mathbf{0}_{2^m}$ (Section IV, Theorem 5 proof,
line 446). -/
theorem exists_half_codeword_vecGauDist {z a : RingR} {m : ℕ} (hm : 1 ≤ m)
    (ha : a ∈ Ideal.span ({z} : Set RingR)) (ha0 : a ≠ 0) :
    ∃ c ∈ rmCode z m, c ≠ 0 ∧ vecGauDist 0 c = 2 ^ (m - 1) * gauDist 0 a := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hpow_pos : 0 < 2 ^ k := by positivity
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ha
  let c : Fin (2 ^ (k + 1)) → RingR := r • rmGenMatrix z (k + 1) (Fin.last (k + 1))
  have hc_mem : c ∈ rmCode z (k + 1) :=
    (rmCode z (k + 1)).smul_mem r (row_mem_rowCode _ (Fin.last (k + 1)))
  have hc_eval : ∀ j : Fin (2 ^ (k + 1)), c j = if j.1 < 2 ^ k then 0 else a := by
    intro j
    dsimp [c, rmGenMatrix, Fin.last]
    split_ifs with h1 h2
    · omega
    · omega
    · exact mul_zero r
    · exact hr
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h1 := congrFun hc0 ⟨2 ^ k, by omega⟩
    rw [hc_eval] at h1
    simp [ha0] at h1
  refine ⟨c, hc_mem, hc_ne, ?_⟩
  rw [vecGauDist_def]
  simp only [Pi.zero_apply, hc_eval]
  have hsum :
      ∑ j : Fin (2 ^ (k + 1)), gauDist 0 (if j.1 < 2 ^ k then 0 else a) =
        ∑ j : Fin (2 ^ (k + 1)), if j.1 < 2 ^ k then 0 else gauDist 0 a := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard :
      (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ ¬ j.1 < 2 ^ k).card = 2 ^ k := by
    have hcompl :
        (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ ¬ j.1 < 2 ^ k).card +
          (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ j.1 < 2 ^ k).card =
            2 ^ (k + 1) := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ (k + 1)))))
        (p := fun j : Fin (2 ^ (k + 1)) ↦ ¬ j.1 < 2 ^ k)
    have hlt :
        (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ j.1 < 2 ^ k).card = 2 ^ k := by
      have hbij :
          (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ j.1 < 2 ^ k).card =
            (Finset.univ : Finset (Fin (2 ^ k))).card := by
        refine Finset.card_bij (fun (j : Fin (2 ^ (k + 1))) hj ↦
          (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin (2 ^ k))) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          exact Fin.ext (congrArg (fun x : Fin (2 ^ k) ↦ x.1) h)
        · intro i _
          exact ⟨⟨i.1, by have := i.2; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩, rfl⟩
      simpa using hbij
    omega
  simpa using hcard

/-! ### 4. Theorems 5, 6, 7, 8 and Examples 1, 2 (Section IV) -/

/-- Cardinality preservation under $\psi$: $|\psi(\mathcal{R}(1, m))| = |\mathcal{R}(1, m)|$. -/
theorem card_rmDNACode (z : RingR) (m : ℕ) :
    Nat.card (rmDNACode z m) = Nat.card (rmCode z m) := by
  rw [rmDNACode_def]
  have hinj : Function.Injective (@vecPsi (2 ^ m)) := fun x y h ↦
    (vecPsiEquiv (2 ^ m)).injective (by simpa [vecPsiEquiv_apply] using h)
  exact (Nat.card_congr (Equiv.Set.image vecPsi (rmCode z m : Set (Fin (2 ^ m) → RingR))
    hinj).symm).trans rfl

/-- For any unit $z \in \mathcal{U}$ and $m \in \mathbb{N}$, $|\mathcal{R}(1, m; z)| = 64^{m+1}$. -/
theorem card_unit_rmCode {z : RingR} (hz : z ∈ RingR.unitFinset) (m : ℕ) :
    Nat.card (rmCode z m) = 64 ^ (m + 1) := by
  have hunit : IsUnit z := (RingR.mem_unitFinset_iff_isUnit z).1 hz
  have hspan_top : Ideal.span ({z} : Set RingR) = ⊤ :=
    Ideal.span_singleton_eq_top.2 hunit
  rw [card_rmCode, hspan_top]
  have hcard_top : Nat.card (⊤ : Ideal RingR) = 64 := by
    rw [Nat.card_congr (Submodule.topEquiv (R := RingR) (M := RingR)).toEquiv,
      Nat.card_eq_fintype_card, RingR.card_eq]
  rw [hcard_top]

/-- **Theorem 5** (, Section IV, line 437): for $z \in \mathcal{U}$ and any
positive integer $m \ge 1$, the Reed-Muller type code $\mathcal{R}(1, m)$ over $R$ has length $2^m$,
size $64^{m+1}$, and minimum Gau distance $d_{\mathrm{G}} = 2^{m-1}$. -/
theorem unit_rmCode_params {z : RingR} (hz : z ∈ RingR.unitFinset) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (Fin (2 ^ m)) = 2 ^ m ∧
    Nat.card (rmCode z m) = 64 ^ (m + 1) ∧
    minGauDist (rmCode z m : Set (Fin (2 ^ m) → RingR)) = 2 ^ (m - 1) := by
  have hunit : IsUnit z := (RingR.mem_unitFinset_iff_isUnit z).1 hz
  have hspan_top : Ideal.span ({z} : Set RingR) = ⊤ :=
    Ideal.span_singleton_eq_top.2 hunit
  refine ⟨Fintype.card_fin (2 ^ m), card_unit_rmCode hz m, ?_⟩
  · have h3_mem : (⟨3, 0, 0⟩ : RingR) ∈ Ideal.span ({z} : Set RingR) := by
      rw [hspan_top]
      trivial
    have h3_ne : (⟨3, 0, 0⟩ : RingR) ≠ 0 := by decide
    have h3_dist : gauDist 0 (⟨3, 0, 0⟩ : RingR) = 1 := by decide
    obtain ⟨c, hc_mem, hc_ne, hc_dist⟩ :=
      exists_half_codeword_vecGauDist hm h3_mem h3_ne
    rw [h3_dist, mul_one] at hc_dist
    rw [minGauDist_def]
    apply le_antisymm
    · exact Nat.sInf_le ⟨0, (rmCode z m).zero_mem, c, hc_mem, hc_ne.symm, hc_dist⟩
    · refine le_csInf ⟨2 ^ (m - 1), 0, (rmCode z m).zero_mem, c, hc_mem, hc_ne.symm, hc_dist⟩ ?_
      rintro d ⟨x, hx, y, hy, hxy, rfl⟩
      exact two_pow_pred_le_vecGauDist_of_mem_rmCode hm hx hy hxy

/-- **Theorem 6** (, Section IV, line 450): for $z \in \mathcal{U}$ and any
positive integer $m \ge 1$, the DNA code $\psi(\mathcal{R}(1, m))$ has length $3 \cdot 2^m$, size
$64^{m+1}$, and minimum Hamming distance $2^{m-1}$, and satisfies both the reversible and
reversible-complement constraints. -/
theorem unit_rmDNACode_main {z : RingR} (hz : z ∈ RingR.unitFinset) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (Fin (3 * 2 ^ m)) = 3 * 2 ^ m ∧
    Nat.card (rmDNACode z m) = 64 ^ (m + 1) ∧
    Set.hammingMinDist (rmDNACode z m) = 2 ^ (m - 1) ∧
    SatisfiesReversibleConstraint (rmDNACode z m) ∧
    SatisfiesRevComplConstraint (rmDNACode z m) := by
  have htwo := twoAllVec_mem_rmCode_of_twoAll_mem_span m (twoAll_mem_span_of_mem_unitFinset hz)
  have hrows := dnaRevPullback_rmGenMatrix_row_mem z m
  obtain ⟨hcard, hdist, hrev, hrc⟩ := linearCode_to_dnaCode (rmGenMatrix z m) htwo hrows
  obtain ⟨_, hcard_rm, hdist_rm⟩ := unit_rmCode_params hz hm
  refine ⟨Fintype.card_fin _, ?_, ?_, hrev, hrc⟩
  · exact hcard.trans hcard_rm
  · exact hdist.trans hdist_rm

/-- **Example 1** (, Section IV, line 458): for $m = 2$ and $z = 3 \in R$, the DNA
code $\psi(\mathcal{R}(1, 2))$ has length $n = 12$, size $M = 262144 = 2^{18}$, and minimum Hamming
distance $d_H = 2$, holds the reversible and reversible-complement constraints, and has relative
minimum Hamming distance $2 / 12 = 1 / 6$ ($\approx 0.167$) and code-rate
$(2 + 1) / 2^2 = 3 / 4 = 0.750$. -/
theorem example1_rmDNACode :
    let z : RingR := ⟨3, 0, 0⟩
    3 * 2 ^ 2 = 12 ∧
    Nat.card (rmDNACode z 2) = 262144 ∧
    Set.hammingMinDist (rmDNACode z 2) = 2 ∧
    SatisfiesReversibleConstraint (rmDNACode z 2) ∧
    SatisfiesRevComplConstraint (rmDNACode z 2) ∧
    relativeMinHammingDist (rmDNACode z 2) = 1 / 6 ∧
    |relativeMinHammingDist (rmDNACode z 2) - 0.167| < 0.0005 ∧
    dnaCodeRate (rmDNACode z 2) = 3 / 4 := by
  intro z
  have hz : z ∈ RingR.unitFinset := by decide
  obtain ⟨_, hcard, hdist, hrev, hrc⟩ := unit_rmDNACode_main hz (by decide : 1 ≤ 2)
  have hcard' : Nat.card (rmDNACode z 2) = 262144 := by simpa using hcard
  have hdist' : Set.hammingMinDist (rmDNACode z 2) = 2 := by simpa using hdist
  have hrel : relativeMinHammingDist (rmDNACode z 2) = 1 / 6 := by
    rw [relativeMinHammingDist_def, hdist', Fintype.card_fin]
    norm_num
  have happrox : |relativeMinHammingDist (rmDNACode z 2) - 0.167| < 0.0005 := by
    rw [hrel]
    norm_num
  have hrate : dnaCodeRate (rmDNACode z 2) = 3 / 4 := by
    rw [dnaCodeRate_eq_of_card_eq hcard']
    rw [show ((262144 : ℕ) : ℝ) = (4 : ℝ) ^ (9 : ℕ) by norm_num, Real.logb_pow]
    have h4 : Real.logb 4 4 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [h4]
    norm_num
  exact ⟨by decide, hcard', hdist', hrev, hrc, hrel, happrox, hrate⟩

/-- For any $z \in \{2, 2u, 2u^2\}$, the principal ideal $\langle z \rangle$ has cardinality $8$. -/
theorem card_span_of_mem_twoGenSet {z : RingR} (hz : z ∈ twoGenSet) :
    Nat.card (Ideal.span ({z} : Set RingR)) = 8 := by
  have heq :
      (Ideal.span ({z} : Set RingR) : Set RingR) = (idealTwoFinset : Set RingR) := by
    ext x
    simp [mem_span_iff_mem_idealTwoFinset hz]
  change Nat.card (Ideal.span ({z} : Set RingR) : Set RingR) = 8
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_idealTwoFinset]

/-- For any $z \in \{2, 2u, 2u^2\}$ and $m \in \mathbb{N}$, $|\mathcal{R}(1, m; z)| = 8^{m+1}$. -/
theorem card_twoGen_rmCode {z : RingR} (hz : z ∈ twoGenSet) (m : ℕ) :
    Nat.card (rmCode z m) = 8 ^ (m + 1) := by
  rw [card_rmCode, card_span_of_mem_twoGenSet hz]

/-- **Theorem 7** (, Section IV, line 461): for $z \in \{2, 2u, 2u^2\}$ and any
positive integer $m \ge 1$, the Reed-Muller type code $\mathcal{R}(1, m)$ over $R$ has length $2^m$,
size $8^{m+1}$, and minimum Gau distance $d_{\mathrm{G}} = 2^{m-1}$. -/
theorem twoGen_rmCode_params {z : RingR} (hz : z ∈ twoGenSet) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (Fin (2 ^ m)) = 2 ^ m ∧
    Nat.card (rmCode z m) = 8 ^ (m + 1) ∧
    minGauDist (rmCode z m : Set (Fin (2 ^ m) → RingR)) = 2 ^ (m - 1) := by
  refine ⟨Fintype.card_fin (2 ^ m), card_twoGen_rmCode hz m, ?_⟩
  · have h2u_mem : (⟨0, 2, 0⟩ : RingR) ∈ Ideal.span ({z} : Set RingR) := by
      rw [mem_span_iff_mem_idealTwoFinset hz]
      decide
    have h2u_ne : (⟨0, 2, 0⟩ : RingR) ≠ 0 := by decide
    have h2u_dist : gauDist 0 (⟨0, 2, 0⟩ : RingR) = 1 := by decide
    obtain ⟨c, hc_mem, hc_ne, hc_dist⟩ :=
      exists_half_codeword_vecGauDist hm h2u_mem h2u_ne
    rw [h2u_dist, mul_one] at hc_dist
    rw [minGauDist_def]
    apply le_antisymm
    · exact Nat.sInf_le ⟨0, (rmCode z m).zero_mem, c, hc_mem, hc_ne.symm, hc_dist⟩
    · refine le_csInf ⟨2 ^ (m - 1), 0, (rmCode z m).zero_mem, c, hc_mem, hc_ne.symm, hc_dist⟩ ?_
      rintro d ⟨x, hx, y, hy, hxy, rfl⟩
      exact two_pow_pred_le_vecGauDist_of_mem_rmCode hm hx hy hxy

/-- **Theorem 8** (, Section IV, line 476): for $z \in \{2, 2u, 2u^2\}$ and any
positive integer $m \ge 1$, the DNA code $\psi(\mathcal{R}(1, m))$ satisfies the Homopolymer
$2$-run-length, $\frac{2}{3}$-GC-content ($w_{\mathrm{GC}} = 2 \cdot 2^m$ out of $3 \cdot 2^m$),
reversible, and reversible-complement constraints, with length $3 \cdot 2^m$, size $8^{m+1}$, and
minimum Hamming distance $2^{m-1}$. -/
theorem twoGen_rmDNACode_main {z : RingR} (hz : z ∈ twoGenSet) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (Fin (3 * 2 ^ m)) = 3 * 2 ^ m ∧
    Nat.card (rmDNACode z m) = 8 ^ (m + 1) ∧
    Set.hammingMinDist (rmDNACode z m) = 2 ^ (m - 1) ∧
    SatisfiesHomopolymerConstraint (rmDNACode z m) 2 ∧
    SatisfiesGCContentConstraint (rmDNACode z m) (2 * 2 ^ m) ∧
    SatisfiesReversibleConstraint (rmDNACode z m) ∧
    SatisfiesRevComplConstraint (rmDNACode z m) := by
  have htwo := twoAllVec_mem_rmCode_of_twoAll_mem_span m (twoAll_mem_span_of_mem_twoGenSet hz)
  have hrows := dnaRevPullback_rmGenMatrix_row_mem z m
  have hG := rmGenMatrix_entry_mem_span z m
  obtain ⟨⟨hrev, hrc⟩, hgc, hhomo⟩ :=
    dnaCode_over_ideal_two_properties hz (rmGenMatrix z m) hG htwo hrows
  obtain ⟨hcard, hdist, _, _⟩ := linearCode_to_dnaCode (rmGenMatrix z m) htwo hrows
  obtain ⟨_, hcard_rm, hdist_rm⟩ := twoGen_rmCode_params hz hm
  refine ⟨Fintype.card_fin _, hcard.trans hcard_rm, hdist.trans hdist_rm, hhomo, hgc, hrev, hrc⟩

private theorem logb_four_two : Real.logb 4 2 = 1 / 2 := by
  have h1 : Real.logb 4 ((2 : ℝ) ^ (2 : ℕ)) = 1 := by
    rw [show ((2 : ℝ) ^ (2 : ℕ)) = 4 by norm_num, Real.logb_self_eq_one (by norm_num)]
  rw [Real.logb_pow] at h1
  norm_num at h1
  linarith

private theorem logb_four_eight : Real.logb 4 8 = 3 / 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_four_two]
  norm_num

/-- **Example 2** (, Section IV, line 485): for $m = 2$ and $z = 2u \in R$, the DNA
code $\psi(\mathcal{R}(1, 2))$ has length $n = 12$, size $M = 512$, and minimum Hamming distance
$d_H = 2$, satisfies the Homopolymer $2$-run-length, $\frac{2}{3}$-GC-content ($w_{\mathrm{GC}} = 8$
out of $12$), reversible, and reversible-complement constraints, and has relative minimum Hamming
distance $2 / 12 = 1 / 6$ ($\approx 0.167$) and code-rate $3 / 8 = 0.375$. -/
theorem example2_rmDNACode :
    let z : RingR := ⟨0, 2, 0⟩
    3 * 2 ^ 2 = 12 ∧
    Nat.card (rmDNACode z 2) = 512 ∧
    Set.hammingMinDist (rmDNACode z 2) = 2 ∧
    SatisfiesHomopolymerConstraint (rmDNACode z 2) 2 ∧
    SatisfiesGCContentConstraint (rmDNACode z 2) 8 ∧
    SatisfiesReversibleConstraint (rmDNACode z 2) ∧
    SatisfiesRevComplConstraint (rmDNACode z 2) ∧
    relativeMinHammingDist (rmDNACode z 2) = 1 / 6 ∧
    |relativeMinHammingDist (rmDNACode z 2) - 0.167| < 0.0005 ∧
    dnaCodeRate (rmDNACode z 2) = 3 / 8 := by
  intro z
  have hz : z ∈ twoGenSet := by decide
  obtain ⟨_, hcard, hdist, hhomo, hgc, hrev, hrc⟩ :=
    twoGen_rmDNACode_main hz (by decide : 1 ≤ 2)
  have hcard' : Nat.card (rmDNACode z 2) = 512 := by simpa using hcard
  have hdist' : Set.hammingMinDist (rmDNACode z 2) = 2 := by simpa using hdist
  have hrel : relativeMinHammingDist (rmDNACode z 2) = 1 / 6 := by
    rw [relativeMinHammingDist_def, hdist', Fintype.card_fin]
    norm_num
  have happrox : |relativeMinHammingDist (rmDNACode z 2) - 0.167| < 0.0005 := by
    rw [hrel]
    norm_num
  have hrate : dnaCodeRate (rmDNACode z 2) = 3 / 8 := by
    rw [dnaCodeRate_eq_of_card_eq hcard']
    rw [show ((512 : ℕ) : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_four_eight]
    norm_num
  refine ⟨by decide, hcard', hdist', hhomo, ?_, hrev, hrc, hrel, happrox, hrate⟩
  simpa using hgc

end Papers.arxiv_2211_13925
