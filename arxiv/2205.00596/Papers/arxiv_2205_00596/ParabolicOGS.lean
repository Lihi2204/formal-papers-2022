module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawsan Khaskeia, Robert Shwartz,
   "Generalization of the basis theorem for the B-type Coxeter groups", arXiv:2205.00596,
   https://arxiv.org/abs/2205.00596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00596.HyperoctahedralOGS
public import Papers.arxiv_2205_00596.SymmetricElementary
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Coxeter.Parabolic

/-!
# Generalized Standard OGS Presentation of the Parabolic Subgroup $\dot{S}_n \le B_n$

This module formalizes the positive-index standard parabolic subgroup $\dot{S}_n \le B_n$, its
group isomorphism with `Equiv.Perm (Fin n)`, the $\tau$-ratio Coxeter word decompositions, the
characterization of elements of $\dot{S}_n$ via their generalized standard OGS presentation in
`SignedPerm n`, and the conversion from the generalized standard OGS of $\dot{S}_n$ to the
standard cycle OGS of `Equiv.Perm (Fin n)` from the first half of Section 3 of Sawsan Khaskeia
and Robert Shwartz, *"Generalization of the basis theorem for the B-type Coxeter groups"*,
`arXiv:2205.00596v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.bnParabolicS`, `Papers.arxiv_2205_00596.bnParabolicSEquiv`:
  parabolic subgroup $\dot{S}_n = \langle s_1, \ldots, s_{n-1} \rangle \le B_n$ and its
  multiplicative isomorphism `Equiv.Perm (Fin n) ≃* bnParabolicS n`.
* `Papers.arxiv_2205_00596.bnGenTau_inv_mul_bnGenTau_succ`,
  `Papers.arxiv_2205_00596.bnGenTau_inv_mul_bnGenTau_add`,
  `Papers.arxiv_2205_00596.bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow`,
  `Papers.arxiv_2205_00596.bnGenTau_zpow_neg_mul_bnGenTau_zpow`: Coxeter word decompositions of
  $\tau_k^{-1} \cdot \tau_{k+r}$ and $\tau_{k_1}^{-i} \cdot \tau_{k_2}^i$ in $\dot{S}_n$.
* `Papers.arxiv_2205_00596.bnOGSExp_ofPerm`, `Papers.arxiv_2205_00596.IsBnParabolicSExp`,
  `Papers.arxiv_2205_00596.IsBnParabolicSWord`,
  `Papers.arxiv_2205_00596.mem_bnParabolicS_iff_bnCanonicalWord`: generalized standard OGS
  presentation of elements of $\dot{S}_n$ in both dense and sparse forms.
* `Papers.arxiv_2205_00596.bnToSymExp`,
  `Papers.arxiv_2205_00596.bnGenTau_zpow_neg_mul_eq_ofPerm_symGenT`,
  `Papers.arxiv_2205_00596.symOGSWordProd_map_bnCanonicalWord_ofPerm`,
  `Papers.arxiv_2205_00596.symCanonicalWord_eq_filter_map_bnCanonicalWord_ofPerm`,
  `Papers.arxiv_2205_00596.symOGSEquiv_symm_apply_eq_bnToSymExp`: conversion between the
  generalized standard OGS of $\dot{S}_n$ and the standard cycle OGS of $S_n$.

## Source correspondence

*  and Remark (`main.tex:735-741`): `bnParabolicS`, `bnParabolicSEquiv`,
  `mem_bnParabolicS_iff_exists_ofPerm`, `mem_bnParabolicS_iff_bnOneLine_pos`,
  `mem_bnParabolicS_iff_wordProd_pos`, `pos_of_mem_isReduced_of_mem_bnParabolicS`.
*  (`main.tex:748-767`): `bnGenTau_inv_mul_bnGenTau_succ`,
  `bnGenTau_inv_mul_bnGenTau_add`, `bnGenTau_inv_mul_bnGenTau_add_mem_bnParabolicS`.
*  (`main.tex:768-797`): `bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow`,
  `bnGenTau_zpow_neg_mul_bnGenTau_zpow`, `bnGenTau_zpow_neg_mul_bnGenTau_zpow_mem_bnParabolicS`,
  `bnGenTau_zpow_neg_mul_unrepaired_counterexample`.
*  (`main.tex:799-965`): `bnOGSExp_ofPerm`, `IsBnParabolicSExp`,
  `mem_bnParabolicS_iff_bnOGSExp`, `IsBnParabolicSWord`,
  `bnParabolicSWord_drop_cond_iff_take_cond`, `isBnParabolicSWord_bnCanonicalWord`,
  `bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord`, `mem_bnParabolicS_iff_bnCanonicalWord`.
* Worked parabolic OGS example (`main.tex:972-999`): `bnParabolicS_example_thirteen`.
*  (`main.tex:1003-1041`): `bnGenTau_zpow_neg_mul_eq_ofPerm_symGenT`,
  `bnToSymExp`, `bnWordEval_eq_ofPerm_symOGSWordProd`,
  `symOGSWordProd_map_bnCanonicalWord_ofPerm`,
  `symCanonicalWord_eq_filter_map_bnCanonicalWord_ofPerm`,
  `symOGSEquiv_symm_apply_eq_bnToSymExp`.

## Formalization Notes

* In `arXiv:2205.00596v1`, Lemma 3.0.4 (, `main.tex:771`) prints the upper index
  of the inner product as $j_1 + i - 1$ ($\prod_{j_1=k_1}^{k_2-1}\prod_{j_2=0}^{j_1+i-1}
  s_{j_1-j_2}$), whereas the proof (`main.tex:789, 794`) and subsequent applications
  (`main.tex:826`) use the upper index $i - 1$. At $n = 3$, $k_1 = 2$, $k_2 = 3$, $i = 1$, the
  printed product $s_2 s_1 s_0$ contains $s_0$, does not belong to $\dot{S}_3$, and differs from
  $\tau_2^{-1}\tau_3 = s_2$ (`bnGenTau_zpow_neg_mul_unrepaired_counterexample`);
  `bnGenTau_zpow_neg_mul_bnGenTau_zpow` formalizes the repaired bound $j_2 \in \{0, \ldots,
  i - 1\}$.
-/

public section
namespace Papers.arxiv_2205_00596

private lemma finRange_take_succ {m k : ℕ} (hk : k < m) :
    (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]; rfl

/-! ### The standard parabolic subgroup $\dot{S}_n \le B_n$ and isomorphism with $S_n$ -/

/-- The positive-index standard parabolic subgroup $\dot{S}_n = \langle s_1, \ldots, s_{n-1}
\rangle$ of `SignedPerm n`. -/
noncomputable def bnParabolicS (n : ℕ) : Subgroup (SignedPerm n) :=
  (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | 0 < (i : ℕ)}

theorem bnParabolicS_def (n : ℕ) :
    bnParabolicS n = (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | 0 < (i : ℕ)} := (rfl)

/-- `bnParabolicS n` coincides with the range of `SignedPerm.permEmbedHom n`. -/
theorem bnParabolicS_eq_range_ofPerm (n : ℕ) :
    bnParabolicS n = (SignedPerm.permEmbedHom n).range :=
  SignedPerm.parabolic_pos_eq_range_permEmbedHom n

@[simp] theorem ofPerm_mem_bnParabolicS (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SignedPerm.permEmbedHom n σ ∈ bnParabolicS n := by
  rw [bnParabolicS_eq_range_ofPerm]; exact ⟨σ, rfl⟩

/-- `π ∈ bnParabolicS n` iff `π = SignedPerm.permEmbedHom n σ` for some permutation `σ`. -/
theorem mem_bnParabolicS_iff_exists_ofPerm {n : ℕ} {π : SignedPerm n} :
    π ∈ bnParabolicS n ↔ ∃ σ : Equiv.Perm (Fin n), SignedPerm.permEmbedHom n σ = π := by
  rw [bnParabolicS_eq_range_ofPerm, MonoidHom.mem_range]

/-- Every `π ∈ bnParabolicS n` is recovered from its underlying permutation `π.perm`. -/
theorem ofPerm_perm_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n} (hπ : π ∈ bnParabolicS n) :
    SignedPerm.permEmbedHom n π.perm = π := by
  obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hπ
  simp [SignedPerm.permEmbedHom_def]

/-- Multiplicative isomorphism between `Equiv.Perm (Fin n)` and `bnParabolicS n`. -/
noncomputable def bnParabolicSEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃* bnParabolicS n where
  toFun σ := ⟨SignedPerm.permEmbedHom n σ, ofPerm_mem_bnParabolicS n σ⟩
  invFun π := π.1.perm
  left_inv σ := by dsimp only; rw [SignedPerm.permEmbedHom_def]
  right_inv π := Subtype.ext (ofPerm_perm_of_mem_bnParabolicS π.2)
  map_mul' σ₁ σ₂ := Subtype.ext (map_mul (SignedPerm.permEmbedHom n) σ₁ σ₂)

@[simp] theorem coe_bnParabolicSEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (bnParabolicSEquiv n σ : SignedPerm n) = SignedPerm.permEmbedHom n σ := (rfl)

@[simp] theorem bnParabolicSEquiv_symm_apply (n : ℕ) (π : bnParabolicS n) :
    (bnParabolicSEquiv n).symm π = π.1.perm := (rfl)

/-- `π ∈ bnParabolicS n` iff all sign bits of `π` are `false`. -/
theorem mem_bnParabolicS_iff_sign_eq_false {n : ℕ} {π : SignedPerm n} :
    π ∈ bnParabolicS n ↔ ∀ j : Fin n, π.sign j = false :=
  SignedPerm.mem_parabolic_pos_iff

/-- Signed one-line evaluation of `SignedPerm.permEmbedHom n σ` shifts `symOneLine σ` by `+ 1`. -/
@[simp] theorem bnOneLine_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    bnOneLine (SignedPerm.permEmbedHom n σ) j = ((symOneLine σ j : ℕ) : ℤ) + 1 := by
  rw [bnOneLine_def, ← map_inv, SignedPerm.signedVal_permEmbedHom, symOneLine_def]

/-- `π ∈ bnParabolicS n` iff all entries of its signed one-line notation are positive. -/
theorem mem_bnParabolicS_iff_bnOneLine_pos {n : ℕ} {π : SignedPerm n} :
    π ∈ bnParabolicS n ↔ ∀ j : Fin n, 0 < bnOneLine π j := by
  refine ⟨fun hπ j ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hπ
    rw [bnOneLine_ofPerm]; omega
  · have hinv : π⁻¹ ∈ bnParabolicS n := by
      rw [mem_bnParabolicS_iff_sign_eq_false]; intro j
      by_contra hs
      have htrue : π⁻¹.sign j = true := Bool.eq_true_of_not_eq_false hs
      have hneg := (SignedPerm.isNegative_iff_signedVal_lt_zero π⁻¹ j).mp
        ((SignedPerm.isNegative_iff π⁻¹ j).mpr htrue)
      rw [← bnOneLine_def] at hneg
      have := hpos j; omega
    simpa using Subgroup.inv_mem (bnParabolicS n) hinv

/-- `π ∈ bnParabolicS n` iff `π` is the Coxeter word product of generators with positive index
(no occurrence of $s_0$). -/
theorem mem_bnParabolicS_iff_wordProd_pos {n : ℕ} {π : SignedPerm n} :
    π ∈ bnParabolicS n ↔ ∃ ω : List (Fin n),
      (∀ i ∈ ω, 0 < (i : ℕ)) ∧ (SignedPerm.coxeterSystemRev n).wordProd ω = π := by
  rw [bnParabolicS_def, CoxeterSystem.mem_parabolic_iff_exists_wordProd_eq]; rfl

/-- Every reduced Coxeter word representing an element of `bnParabolicS n` avoids $s_0$. -/
theorem pos_of_mem_isReduced_of_mem_bnParabolicS {n : ℕ} {ω : List (Fin n)}
    (hred : (SignedPerm.coxeterSystemRev n).IsReduced ω)
    (hπ : (SignedPerm.coxeterSystemRev n).wordProd ω ∈ bnParabolicS n)
    {i : Fin n} (hi : i ∈ ω) : 0 < (i : ℕ) := by
  have hmem := (SignedPerm.coxeterSystemRev n).simple_mem_parabolic_of_isReduced ω hred hπ i hi
  rw [SignedPerm.coxeterSystemRev_simple, ← bnParabolicS_def,
    mem_bnParabolicS_iff_sign_eq_false] at hmem
  by_contra h0
  have hn0 : 0 < n := by have := i.isLt; omega
  have hi0 : (i : ℕ) = 0 := by omega
  obtain rfl : i = ⟨0, hn0⟩ := Fin.ext hi0
  have hs := hmem ⟨0, hn0⟩
  cases n with
  | zero => omega
  | succ m =>
    change (SignedPerm.coxeterSimpleRev (0 : Fin (m + 1))).sign 0 = false at hs
    simp [SignedPerm.coxeterSimpleRev_zero] at hs

/-- `SignedPerm.permEmbedHom n` intertwines Coxeter word products in `permCoxeterSystem n` with
shifted word products in `SignedPerm.coxeterSystemRev n`. -/
theorem ofPerm_wordProd_permCoxeterSystem {n : ℕ} (ω : List (Fin (n - 1))) :
    SignedPerm.permEmbedHom n ((TauCeti.permCoxeterSystem n).wordProd ω) =
      (SignedPerm.coxeterSystemRev n).wordProd
        (ω.map fun j : Fin (n - 1) ↦ ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩) := by
  rw [TauCeti.permCoxeterSystem_wordProd, map_list_prod, SignedPerm.coxeterSystemRev_wordProd,
    List.map_map, List.map_map]
  dsimp only [Function.comp_def]
  exact congrArg List.prod (List.map_congr_left fun j _ ↦
    SignedPerm.permEmbedHom_transposition_eq_coxeterSimpleRev j)

/-- Left descents of `SignedPerm.permEmbedHom n σ` in $B_n$ match 1-indexed left descents
`symDes σ`. -/
theorem mem_bnDes_ofPerm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ bnDes (SignedPerm.permEmbedHom n σ) ↔ (i : ℕ) ∈ symDes σ := by
  rw [mem_bnDes_iff, bnOneLineExt_succ, bnOneLine_ofPerm, mem_symDes_iff_symOneLine]
  rcases i with ⟨_ | j, hi⟩
  · rw [show (⟨0, hi⟩ : Fin n).castSucc = 0 from rfl, bnOneLineExt_zero]
    exact ⟨fun h ↦ by omega, fun ⟨h0, _⟩ ↦ absurd h0 (by simp)⟩
  · rw [show (⟨j + 1, hi⟩ : Fin n).castSucc = (⟨j, Nat.lt_of_succ_lt hi⟩ : Fin n).succ from rfl,
      bnOneLineExt_succ, bnOneLine_ofPerm]
    refine ⟨fun hlt ↦ ⟨Nat.succ_pos j, hi, ?_⟩, fun ⟨_, _, hlt⟩ ↦ ?_⟩
    · change symOneLine σ ⟨j + 1, hi⟩ < symOneLine σ ⟨j, Nat.lt_of_succ_lt hi⟩
      rw [Fin.lt_def]; omega
    · change symOneLine σ ⟨j + 1, hi⟩ < symOneLine σ ⟨j, Nat.lt_of_succ_lt hi⟩ at hlt
      rw [Fin.lt_def] at hlt; omega

/-- No element of `bnParabolicS n` has $s_0$ as a left descent. -/
theorem zero_notMem_bnDes_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) (h0 : 0 < n) : (⟨0, h0⟩ : Fin n) ∉ bnDes π := by
  obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hπ
  rw [mem_bnDes_ofPerm_iff, mem_symDes_iff_symOneLine]; simp

/-! ### Coxeter word decompositions of $\tau_k^{-1}\tau_{k+r}$ and $\tau_{k_1}^{-i}\tau_{k_2}^i$ -/

/-- Single-step $\tau$-ratio identity: $\tau_k^{-1} \cdot \tau_{k+1} = s_k$ for $1 \le k < n$. -/
theorem bnGenTau_inv_mul_bnGenTau_succ {n k : ℕ} (hk₁ : 1 ≤ k) (hk : k < n) :
    bnGenTau n k ^ (-1 : ℤ) * bnGenTau n (k + 1) = SignedPerm.coxeterSimpleRev ⟨k, hk⟩ := by
  have hsucc : bnGenTau n (k + 1) = bnGenTau n k * SignedPerm.coxeterSimpleRev ⟨k, hk⟩ := by
    rw [bnGenTau_of_le (by omega) hk, bnGenTau_of_le hk₁ (by omega), List.finRange_succ_last,
      List.map_append, List.map_map, List.map_singleton, List.prod_append, List.prod_singleton]
    rfl
  rw [zpow_neg_one, hsucc, inv_mul_cancel_left]

/-- Ascending Coxeter word decomposition $\tau_k^{-1} \cdot \tau_{k+r} = \prod_{j=k}^{k+r-1} s_j$
for $1 \le k$ and $k + r \le n$. -/
theorem bnGenTau_inv_mul_bnGenTau_add {n k r : ℕ} (hk₁ : 1 ≤ k) (hkr : k + r ≤ n) :
    bnGenTau n k ^ (-1 : ℤ) * bnGenTau n (k + r) =
      (SignedPerm.coxeterSystemRev n).wordProd
        ((List.finRange r).map fun j : Fin r ↦ ⟨k + (j : ℕ), by omega⟩) := by
  induction r with
  | zero =>
    rw [Nat.add_zero, zpow_neg_one, inv_mul_cancel, List.finRange_zero, List.map_nil,
      CoxeterSystem.wordProd_nil]
  | succ r ih =>
    have hsplit : bnGenTau n k ^ (-1 : ℤ) * bnGenTau n (k + (r + 1)) =
        (bnGenTau n k ^ (-1 : ℤ) * bnGenTau n (k + r)) *
          (bnGenTau n (k + r) ^ (-1 : ℤ) * bnGenTau n (k + r + 1)) := by
      simp only [zpow_neg_one, Nat.add_assoc]; group
    rw [hsplit, ih (by omega), bnGenTau_inv_mul_bnGenTau_succ (by omega) (by omega),
      List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
      SignedPerm.coxeterSystemRev_simple]
    rfl

/-- Every ratio $\tau_k^{-1} \cdot \tau_{k+r}$ ($1 \le k$, $k + r \le n$) lies in $\dot{S}_n$. -/
theorem bnGenTau_inv_mul_bnGenTau_add_mem_bnParabolicS {n k r : ℕ} (hk₁ : 1 ≤ k)
    (hkr : k + r ≤ n) : bnGenTau n k ^ (-1 : ℤ) * bnGenTau n (k + r) ∈ bnParabolicS n := by
  rw [bnGenTau_inv_mul_bnGenTau_add hk₁ hkr, bnParabolicS_def]
  refine (SignedPerm.coxeterSystemRev n).wordProd_mem_parabolic fun x hx ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  change 0 < k + (j : ℕ); omega

/-- Cycle-product identity $\tau_{k_1}^{-j} \cdot \tau_{k_2}^j = t_{k_1}^{k_1 - j} \cdot t_{k_2}^j$
embedding standard cycle products into `SignedPerm n` ($1 \le k_1 \le k_2 \le n$, $j \le k_1$). -/
theorem bnGenTau_zpow_neg_mul_eq_ofPerm_symGenT {n k₁ k₂ j : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) (hj : j ≤ k₁) :
    bnGenTau n k₁ ^ (-(j : ℤ)) * bnGenTau n k₂ ^ (j : ℤ) =
      SignedPerm.permEmbedHom n (symGenT n k₁ ^ (k₁ - j) * symGenT n k₂ ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj₁
  · simp [symGenT_pow_self]
  rcases eq_or_lt_of_le hk₁₂ with rfl | hlt
  · rw [zpow_neg, inv_mul_cancel, ← pow_add, Nat.sub_add_cancel hj, symGenT_pow_self, map_one]
  rw [eq_iff_forall_bnOneLine]; intro x
  rw [← bnEval_natCast_succ, bnEval_mul, bnEval_natCast_succ, bnOneLine_ofPerm, symOneLine_mul,
    symOneLine_symGenT_pow (by omega) hk₂ (by omega)]
  have h1 := bnOneLine_bnGenTau_zpow hk₁ (by omega) (ik := -(j : ℤ)) (by omega) (by omega) x
  have hneg : ¬ (0 ≤ -(j : ℤ)) := by omega
  simp only [hneg, ↓reduceIte] at h1
  have hsym1 := symOneLine_symGenT_pow hk₁ (by omega) (Nat.sub_le k₁ j) x
  by_cases hc1 : (x : ℕ) + 1 ≤ -(j : ℤ) + k₁
  · have hx_lt : (x : ℕ) < k₁ - j := by omega
    simp only [hc1, ↓reduceIte] at h1
    rw [h1]
    have hidx : (((x : ℕ) : ℤ) + 1 - -(j : ℤ)) =
        (((⟨(x : ℕ) + j, by omega⟩ : Fin n) : ℕ) : ℤ) + 1 := by dsimp; omega
    rw [hidx, bnEval_natCast_succ,
      bnOneLine_bnGenTau_zpow (by omega) hk₂ (by omega) (by omega)]
    simp only [hx_lt, ↓reduceIte] at hsym1
    rw [hsym1]; dsimp only; split_ifs <;> omega
  · by_cases hc2 : (x : ℕ) + 1 ≤ k₁
    · simp only [hc1, hc2, ↓reduceIte] at h1
      rw [h1]
      have hidx : -(((x : ℕ) : ℤ) + 1 - -(j : ℤ) - k₁) =
          -((((⟨(x : ℕ) + j - k₁, by omega⟩ : Fin n) : ℕ) : ℤ) + 1) := by dsimp; omega
      rw [hidx, bnEval_neg, bnEval_natCast_succ,
        bnOneLine_bnGenTau_zpow (by omega) hk₂ (by omega) (by omega)]
      have hx_ge : ¬ ((x : ℕ) < k₁ - j) := by omega
      have hx_lt : (x : ℕ) < k₁ := by omega
      simp only [hx_ge, hx_lt, ↓reduceIte] at hsym1
      rw [hsym1]; dsimp only; split_ifs <;> omega
    · simp only [hc1, hc2, ↓reduceIte] at h1
      rw [h1, bnEval_natCast_succ,
        bnOneLine_bnGenTau_zpow (by omega) hk₂ (by omega) (by omega)]
      have hx_ge1 : ¬ ((x : ℕ) < k₁ - j) := by omega
      have hx_ge2 : ¬ ((x : ℕ) < k₁) := by omega
      simp only [hx_ge1, hx_ge2, ↓reduceIte] at hsym1
      rw [hsym1]; dsimp only; split_ifs <;> omega

private lemma val_symOneLine_wordProd_symNormBlock {n u y : ℕ} (hun : u ≤ n - 1) (hy : y ≤ u)
    (x : Fin n) :
    (symOneLine ((TauCeti.permCoxeterSystem n).wordProd (symNormBlock n u y)) x : ℕ) =
      if (x : ℕ) < u - y then (x : ℕ) else if (x : ℕ) < u then (x : ℕ) + 1
      else if (x : ℕ) = u then u - y else (x : ℕ) := by
  induction y generalizing x with
  | zero =>
    rw [symNormBlock_zero, CoxeterSystem.wordProd_nil, symOneLine_one]; split_ifs <;> omega
  | succ y ih =>
    have hsucc : symNormBlock n u (y + 1) = symNormBlock n u y ++ [⟨u - 1 - y, by omega⟩] := by
      rw [symNormBlock_of_le hun hy, symNormBlock_of_le hun (by omega),
        List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]; rfl
    rw [hsucc, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, symOneLine_mul,
      ← symSimple_def, val_symOneLine_symSimple, ih (by omega)]
    dsimp only; split_ifs <;> omega

/-- Single-step $\tau$-power ratio equals the embedded descending Coxeter block `symNormBlock`. -/
theorem bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow_eq_ofPerm {n k i : ℕ} (hik : i ≤ k)
    (hk : k < n) :
    bnGenTau n k ^ (-(i : ℤ)) * bnGenTau n (k + 1) ^ (i : ℤ) =
      SignedPerm.permEmbedHom n ((TauCeti.permCoxeterSystem n).wordProd (symNormBlock n k i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₁
  · simp
  rw [bnGenTau_zpow_neg_mul_eq_ofPerm_symGenT (by omega) (by omega) hk hik]
  congr 1; rw [eq_iff_forall_symOneLine]; intro x; ext
  rw [symOneLine_mul, symOneLine_symGenT_pow (by omega) hk (by omega),
    symOneLine_symGenT_pow (by omega) (by omega) (Nat.sub_le k i),
    val_symOneLine_wordProd_symNormBlock (by omega) hik]
  split_ifs <;> omega

/-- Single-step descending Coxeter word decomposition $\tau_k^{-i} \cdot \tau_{k+1}^i =
\prod_{j_2=0}^{i-1} s_{k - j_2}$ ($i \le k < n$). -/
theorem bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow {n k i : ℕ} (hik : i ≤ k) (hk : k < n) :
    bnGenTau n k ^ (-(i : ℤ)) * bnGenTau n (k + 1) ^ (i : ℤ) =
      (SignedPerm.coxeterSystemRev n).wordProd
        ((List.finRange i).map fun j₂ : Fin i ↦ ⟨k - (j₂ : ℕ), by omega⟩) := by
  rw [bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow_eq_ofPerm hik hk,
    symNormBlock_of_le (by omega) hik, ofPerm_wordProd_permCoxeterSystem, List.map_map]
  exact congrArg (SignedPerm.coxeterSystemRev n).wordProd
    (List.map_congr_left fun j₂ _ ↦ Fin.ext (by dsimp; have := j₂.isLt; omega))

private lemma bnGenTau_zpow_neg_mul_add_aux {n k₁ m i : ℕ} (hik : i ≤ k₁)
    (hkm : k₁ + m ≤ n) :
    bnGenTau n k₁ ^ (-(i : ℤ)) * bnGenTau n (k₁ + m) ^ (i : ℤ) =
      (SignedPerm.coxeterSystemRev n).wordProd
        ((List.finRange m).flatMap fun d : Fin m ↦
          (List.finRange i).map fun j₂ : Fin i ↦ ⟨k₁ + (d : ℕ) - (j₂ : ℕ), by omega⟩) := by
  induction m with
  | zero => simp [zpow_neg]
  | succ m ih =>
    have hsplit : bnGenTau n k₁ ^ (-(i : ℤ)) * bnGenTau n (k₁ + (m + 1)) ^ (i : ℤ) =
        (bnGenTau n k₁ ^ (-(i : ℤ)) * bnGenTau n (k₁ + m) ^ (i : ℤ)) *
          (bnGenTau n (k₁ + m) ^ (-(i : ℤ)) * bnGenTau n (k₁ + m + 1) ^ (i : ℤ)) := by
      simp only [zpow_neg, Nat.add_assoc]; group
    rw [hsplit, ih (by omega),
      bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow (by omega) (by omega),
      List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
      CoxeterSystem.wordProd_append]
    rfl

/-- Repaired Coxeter word decomposition $\tau_{k_1}^{-i} \cdot \tau_{k_2}^i =
\prod_{j_1 = k_1}^{k_2 - 1} \prod_{j_2 = 0}^{i - 1} s_{j_1 - j_2}$ for $i \le k_1 \le k_2 \le n$. -/
theorem bnGenTau_zpow_neg_mul_bnGenTau_zpow {n k₁ k₂ i : ℕ} (hik : i ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    bnGenTau n k₁ ^ (-(i : ℤ)) * bnGenTau n k₂ ^ (i : ℤ) =
      (SignedPerm.coxeterSystemRev n).wordProd
        ((List.finRange (k₂ - k₁)).flatMap fun d : Fin (k₂ - k₁) ↦
          (List.finRange i).map fun j₂ : Fin i ↦ ⟨k₁ + (d : ℕ) - (j₂ : ℕ), by omega⟩) := by
  have h := bnGenTau_zpow_neg_mul_add_aux (n := n) (k₁ := k₁) (m := k₂ - k₁) (i := i)
    hik (by omega)
  rw [← h, Nat.add_sub_of_le hk₁₂]

/-- Every balanced power ratio $\tau_{k_1}^{-i} \cdot \tau_{k_2}^i$ ($i \le k_1 \le k_2 \le n$)
belongs to $\dot{S}_n$. -/
theorem bnGenTau_zpow_neg_mul_bnGenTau_zpow_mem_bnParabolicS {n k₁ k₂ i : ℕ}
    (hik : i ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    bnGenTau n k₁ ^ (-(i : ℤ)) * bnGenTau n k₂ ^ (i : ℤ) ∈ bnParabolicS n := by
  rw [bnGenTau_zpow_neg_mul_bnGenTau_zpow hik hk₁₂ hk₂, bnParabolicS_def]
  refine (SignedPerm.coxeterSystemRev n).wordProd_mem_parabolic fun x hx ↦ ?_
  rw [List.mem_flatMap] at hx
  obtain ⟨d, -, hx'⟩ := hx
  obtain ⟨j₂, -, rfl⟩ := List.mem_map.mp hx'
  change 0 < k₁ + (d : ℕ) - (j₂ : ℕ)
  have := j₂.isLt; omega

/-- Genuine-carrier counterexample to the literal inner limit $j_1 + i - 1$ at $n = 3$, $k_1 = 2$,
$k_2 = 3$, $i = 1$: the literal word $s_2 s_1 s_0$ is outside $\dot{S}_3$ and differs from
$\tau_2^{-1} \tau_3 = s_2$. -/
theorem bnGenTau_zpow_neg_mul_unrepaired_counterexample :
    (SignedPerm.coxeterSystemRev 3).wordProd [2, 1, 0] ∉ bnParabolicS 3 ∧
      (SignedPerm.coxeterSystemRev 3).wordProd [2, 1, 0] ≠
        bnGenTau 3 2 ^ (-1 : ℤ) * bnGenTau 3 3 ^ (1 : ℤ) ∧
      bnGenTau 3 2 ^ (-1 : ℤ) * bnGenTau 3 3 ^ (1 : ℤ) =
        (SignedPerm.coxeterSystemRev 3).wordProd [2] := by
  have hrep : bnGenTau 3 2 ^ (-1 : ℤ) * bnGenTau 3 3 ^ (1 : ℤ) =
      (SignedPerm.coxeterSystemRev 3).wordProd [2] := by
    rw [zpow_one, bnGenTau_inv_mul_bnGenTau_succ (by decide) (by decide),
      CoxeterSystem.wordProd_singleton, SignedPerm.coxeterSystemRev_simple]; rfl
  have hnot : (SignedPerm.coxeterSystemRev 3).wordProd [2, 1, 0] ∉ bnParabolicS 3 := by
    rw [mem_bnParabolicS_iff_bnOneLine_pos]
    intro hpos
    have h2 := hpos ⟨2, by decide⟩
    rw [← bnEval_natCast_succ, SignedPerm.coxeterSystemRev_wordProd, List.map_cons, List.map_cons,
      List.map_singleton, List.prod_cons, List.prod_cons, List.prod_singleton,
      bnEval_mul, bnEval_mul,
      show (2 : Fin 3) = ⟨1 + 1, by decide⟩ from rfl,
      show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl,
      show (0 : Fin 3) = ⟨0, by decide⟩ from rfl,
      bnEval_simpleReflection_succ (by decide), bnEval_simpleReflection_succ (by decide),
      bnEval_simpleReflection_zero (by decide)] at h2
    norm_num at h2
  refine ⟨hnot, fun heq ↦ hnot ?_, hrep⟩
  rw [heq, zpow_one]
  exact bnGenTau_inv_mul_bnGenTau_add_mem_bnParabolicS (n := 3) (k := 2) (r := 1)
    (by decide) (by decide)

/-! ### Generalized standard OGS characterization of $\dot{S}_n$ -/

/-- Explicit formula for the generalized standard OGS exponent tuple `bnOGSExp` of an embedded
permutation `SignedPerm.permEmbedHom n σ` via its Björner–Brenti normal tuple `symNormEquiv`. -/
theorem bnOGSExp_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    bnOGSExp (SignedPerm.permEmbedHom n σ) k =
      (if h0 : 0 < (k : ℕ) then (((symNormEquiv n).symm σ).1 ⟨(k : ℕ) - 1, by omega⟩ : ℤ) else 0) -
        (if hk : (k : ℕ) < n - 1 then (((symNormEquiv n).symm σ).1 ⟨(k : ℕ), hk⟩ : ℤ) else 0) := by
  set y := ((symNormEquiv n).symm σ).1
  have hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1 := ((symNormEquiv n).symm σ).2
  let e : Fin n → ℤ := fun j ↦
    (if h0 : 0 < (j : ℕ) then (y ⟨(j : ℕ) - 1, by omega⟩ : ℤ) else 0) -
      (if hj : (j : ℕ) < n - 1 then (y ⟨(j : ℕ), hj⟩ : ℤ) else 0)
  suffices bnOGSExp (SignedPerm.permEmbedHom n σ) = e from congrFun this k
  symm; refine bnOGSExp_unique ((isBnOGSExp_iff e).mpr fun j ↦ ?_) ?_
  · have hA : 0 ≤ (if h0 : 0 < (j : ℕ) then (y ⟨(j : ℕ) - 1, by omega⟩ : ℤ) else 0) ∧
        (if h0 : 0 < (j : ℕ) then (y ⟨(j : ℕ) - 1, by omega⟩ : ℤ) else 0) ≤ (j : ℕ) := by
      split_ifs with h0
      · have := hy ⟨(j : ℕ) - 1, by omega⟩; dsimp only at this; omega
      · omega
    have hB : 0 ≤ (if hj : (j : ℕ) < n - 1 then (y ⟨(j : ℕ), hj⟩ : ℤ) else 0) ∧
        (if hj : (j : ℕ) < n - 1 then (y ⟨(j : ℕ), hj⟩ : ℤ) else 0) ≤ (j : ℕ) + 1 := by
      split_ifs with hj
      · have := hy ⟨(j : ℕ), hj⟩; dsimp only at this; omega
      · omega
    dsimp only [e]; omega
  · have hflat : ∀ l : List (Fin (n - 1)),
        SignedPerm.permEmbedHom n ((TauCeti.permCoxeterSystem n).wordProd
          (l.flatMap fun u : Fin (n - 1) ↦ symNormBlock n ((u : ℕ) + 1) (y u))) =
        (l.map fun u : Fin (n - 1) ↦
          bnGenTau n ((u : ℕ) + 1) ^ (-(y u : ℤ)) * bnGenTau n ((u : ℕ) + 2) ^ (y u : ℤ)).prod := by
      intro l; induction l with
      | nil => simp
      | cons u l ih =>
        rw [List.flatMap_cons, CoxeterSystem.wordProd_append, map_mul, List.map_cons,
          List.prod_cons, ih,
          bnGenTau_zpow_neg_mul_bnGenTau_succ_zpow_eq_ofPerm (hy u) (by omega)]
    have hσ : SignedPerm.permEmbedHom n σ =
        ((List.finRange (n - 1)).map fun u : Fin (n - 1) ↦
          bnGenTau n ((u : ℕ) + 1) ^ (-(y u : ℤ)) *
            bnGenTau n ((u : ℕ) + 2) ^ (y u : ℤ)).prod := by
      conv_lhs => rw [← (symNormEquiv n).apply_symm_apply σ, symNormEquiv_apply, symNormWord_def]
      exact hflat (List.finRange (n - 1))
    rw [hσ, bnOGSEval_def]
    rcases Nat.eq_zero_or_pos n with rfl | hn₁
    · rfl
    have htele : ∀ (K : ℕ) (_ : K ≤ n - 1),
        (((List.finRange n).take K).map fun j : Fin n ↦ bnGenTau n ((j : ℕ) + 1) ^ e j).prod *
          (if h0 : 0 < K then bnGenTau n (K + 1) ^ (y ⟨K - 1, by omega⟩ : ℤ) else 1) =
        (((List.finRange (n - 1)).take K).map fun u : Fin (n - 1) ↦
          bnGenTau n ((u : ℕ) + 1) ^ (-(y u : ℤ)) *
            bnGenTau n ((u : ℕ) + 2) ^ (y u : ℤ)).prod := by
      intro K hK; induction K with
      | zero => simp
      | succ K ih =>
        have hKn : K < n := by omega
        have hKn1 : K < n - 1 := by omega
        rw [finRange_take_succ hKn, finRange_take_succ hKn1, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton, ← ih (by omega), mul_assoc, mul_assoc]
        congr 1
        have heK : e ⟨K, hKn⟩ =
            (if h0 : 0 < K then (y ⟨K - 1, by omega⟩ : ℤ) else 0) - (y ⟨K, hKn1⟩ : ℤ) := by
          simp [e, hKn1]
        have hmid : bnGenTau n (K + 1) ^ e ⟨K, hKn⟩ =
            (if h0 : 0 < K then bnGenTau n (K + 1) ^ (y ⟨K - 1, by omega⟩ : ℤ) else 1) *
              bnGenTau n (K + 1) ^ (-(y ⟨K, hKn1⟩ : ℤ)) := by
          rw [heK, sub_eq_add_neg, zpow_add]; split_ifs <;> simp
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hmid, mul_assoc]
    have hlast := htele (n - 1) le_rfl
    rw [List.take_of_length_le (l := List.finRange (n - 1)) (by simp)] at hlast
    rw [← hlast]
    have hsplit_n := finRange_take_succ (m := n) (k := n - 1) (by omega)
    rw [List.take_of_length_le (by simp; omega)] at hsplit_n
    conv_lhs => rw [hsplit_n, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]
    congr 1
    have he_last : e ⟨n - 1, by omega⟩ =
        if h0 : 0 < n - 1 then (y ⟨n - 1 - 1, by omega⟩ : ℤ) else 0 := by
      dsimp only [e]; simp
    rw [he_last]; dsimp only
    rw [show n - 1 + 1 = n by omega]
    split_ifs <;> simp

/-- Prefix-sum identity for `bnOGSExp (SignedPerm.permEmbedHom n σ)`: the first `K` exponents
telescope to `-y_{K - 1}` (`0` at `K = 0` or `K = n`). -/
theorem sum_take_bnOGSExp_ofPerm {n K : ℕ} (σ : Equiv.Perm (Fin n)) (hK : K ≤ n) :
    (((List.finRange n).take K).map (bnOGSExp (SignedPerm.permEmbedHom n σ))).sum =
      if h : 0 < K ∧ K - 1 < n - 1 then
        -(((symNormEquiv n).symm σ).1 ⟨K - 1, h.2⟩ : ℤ)
      else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [finRange_take_succ (by omega), List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih (by omega), bnOGSExp_ofPerm]
    simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel]
    split_ifs <;> omega

/-- The generalized standard OGS exponents of `SignedPerm.permEmbedHom n σ` sum to zero. -/
@[simp] theorem sum_bnOGSExp_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ k : Fin n, bnOGSExp (SignedPerm.permEmbedHom n σ) k) = 0 := by
  rw [Fin.sum_univ_def]
  have h := sum_take_bnOGSExp_ofPerm σ le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]; split_ifs <;> omega

/-- Dense exponent predicate characterizing OGS tuples `i : Fin n → ℤ` of elements in
$\dot{S}_n$. -/
def IsBnParabolicSExp (n : ℕ) (i : Fin n → ℤ) : Prop :=
  IsBnOGSExp n i ∧ (∑ k : Fin n, i k) = 0 ∧
    ∀ (K : ℕ), 1 ≤ K → K < n →
      -(K : ℤ) ≤ (((List.finRange n).take K).map i).sum ∧
        (((List.finRange n).take K).map i).sum ≤ 0

theorem isBnParabolicSExp_iff (n : ℕ) (i : Fin n → ℤ) :
    IsBnParabolicSExp n i ↔ IsBnOGSExp n i ∧ (∑ k : Fin n, i k) = 0 ∧
      ∀ (K : ℕ), 1 ≤ K → K < n →
        -(K : ℤ) ≤ (((List.finRange n).take K).map i).sum ∧
          (((List.finRange n).take K).map i).sum ≤ 0 := Iff.rfl

/-- Dense OGS characterization of membership in `bnParabolicS n`. -/
theorem mem_bnParabolicS_iff_bnOGSExp {n : ℕ} {π : SignedPerm n} :
    π ∈ bnParabolicS n ↔ IsBnParabolicSExp n (bnOGSExp π) := by
  refine ⟨fun hπ ↦ ?_, fun ⟨hvalid, hsum, hpre⟩ ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hπ
    refine ⟨bnOGSExp_valid _, sum_bnOGSExp_ofPerm σ, fun K hK1 hKn ↦ ?_⟩
    have hc : 0 < K ∧ K - 1 < n - 1 := ⟨by omega, by omega⟩
    rw [sum_take_bnOGSExp_ofPerm σ (by omega)]
    simp only [hc, and_self, ↓reduceDIte]
    have hy := ((symNormEquiv n).symm σ).2 ⟨K - 1, by omega⟩
    dsimp only at hy; omega
  · let S : ℕ → ℤ := fun K ↦ (((List.finRange n).take K).map (bnOGSExp π)).sum
    have hS0 : S 0 = 0 := by simp [S]
    have hSn : S n = 0 := by
      dsimp only [S]; rw [List.take_of_length_le (by simp), ← Fin.sum_univ_def]; exact hsum
    have hS_step : ∀ k : Fin n, S ((k : ℕ) + 1) = S (k : ℕ) + bnOGSExp π k := fun k ↦ by
      dsimp only [S]; rw [finRange_take_succ k.isLt, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    let y : Fin (n - 1) → ℕ := fun u ↦ (-S ((u : ℕ) + 1)).toNat
    have hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1 := fun u ↦ by
      have hb := hpre ((u : ℕ) + 1) (by omega) (by omega)
      change -(((u : ℕ) + 1 : ℕ) : ℤ) ≤ S ((u : ℕ) + 1) ∧ S ((u : ℕ) + 1) ≤ 0 at hb
      dsimp only [y]; omega
    let σ := symNormEquiv n ⟨y, hy⟩
    have hsymm : ((symNormEquiv n).symm σ).1 = y :=
      congrArg Subtype.val ((symNormEquiv n).symm_apply_apply ⟨y, hy⟩)
    have heq_exp : bnOGSExp (SignedPerm.permEmbedHom n σ) = bnOGSExp π := by
      ext k; rw [bnOGSExp_ofPerm, hsymm]
      have hstep := hS_step k
      by_cases h0 : 0 < (k : ℕ) <;> by_cases hk : (k : ℕ) < n - 1
      · have hb1 := hpre (k : ℕ) h0 (by omega)
        have hb2 := hpre ((k : ℕ) + 1) (by omega) (by omega)
        simp only [h0, hk, ↓reduceDIte, y, Nat.sub_add_cancel h0]
        change -((k : ℕ) : ℤ) ≤ S (k : ℕ) ∧ S (k : ℕ) ≤ 0 at hb1
        change -(((k : ℕ) + 1 : ℕ) : ℤ) ≤ S ((k : ℕ) + 1) ∧ S ((k : ℕ) + 1) ≤ 0 at hb2
        omega
      · have hk_eq : (k : ℕ) + 1 = n := by have := k.isLt; omega
        have hb1 := hpre (k : ℕ) h0 (by omega)
        rw [hk_eq, hSn] at hstep
        simp only [h0, hk, ↓reduceDIte, y, Nat.sub_add_cancel h0]
        change -((k : ℕ) : ℤ) ≤ S (k : ℕ) ∧ S (k : ℕ) ≤ 0 at hb1
        omega
      · have hk0 : (k : ℕ) = 0 := by omega
        have hb2 := hpre 1 le_rfl (by omega)
        rw [hk0, zero_add, hS0, zero_add] at hstep
        simp only [h0, hk, ↓reduceDIte, y]
        change 0 - ((-S ((k : ℕ) + 1)).toNat : ℤ) = bnOGSExp π k
        rw [hk0, zero_add]
        change -(1 : ℤ) ≤ S 1 ∧ S 1 ≤ 0 at hb2
        omega
      · have hk0 : (k : ℕ) = 0 := by omega
        have hn1 : n = 1 := by have := k.isLt; omega
        rw [hk0, hS0, show 0 + 1 = n by omega, hSn] at hstep
        simp only [h0, hk, ↓reduceDIte]; omega
    have hπ_eq : π = SignedPerm.permEmbedHom n σ := by
      rw [← bnOGSEval_bnOGSExp π, ← heq_exp, bnOGSEval_bnOGSExp]
    rw [hπ_eq]; exact ofPerm_mem_bnParabolicS n σ

/-- Sparse canonical OGS word predicate for elements of $\dot{S}_n \le B_n$: a canonical $B_n$
word `w` whose first exponent (when nonempty) is negative, whose exponents sum to `0`, and whose
suffix sums satisfy `0 ≤ ∑_{j ≥ r+1} i_{k_j} ≤ k_r`. -/
def IsBnParabolicSWord (n : ℕ) (w : List (ℕ × ℤ)) : Prop :=
  (IsBnCanonicalWord n w ∧ ∀ h : w ≠ [], (w.head h).2 < 0) ∧
    (w.map Prod.snd).sum = 0 ∧
    ∀ r : ℕ, 1 ≤ r → ∀ hr : r < w.length,
      0 ≤ ((w.drop r).map Prod.snd).sum ∧ ((w.drop r).map Prod.snd).sum ≤ (w[r - 1]).1

theorem isBnParabolicSWord_iff (n : ℕ) (w : List (ℕ × ℤ)) :
    IsBnParabolicSWord n w ↔
      (IsBnCanonicalWord n w ∧ ∀ h : w ≠ [], (w.head h).2 < 0) ∧
        (w.map Prod.snd).sum = 0 ∧
        ∀ r : ℕ, 1 ≤ r → ∀ hr : r < w.length,
          0 ≤ ((w.drop r).map Prod.snd).sum ∧ ((w.drop r).map Prod.snd).sum ≤ (w[r - 1]).1 :=
  Iff.rfl

@[simp] theorem isBnParabolicSWord_nil (n : ℕ) : IsBnParabolicSWord n [] := by
  simp [IsBnParabolicSWord]

/-- Equivalence between the suffix-sum condition $0 \le \sum_{j=r+1}^m i_{k_j} \le k_r$ and the
prefix-sum condition $-k_r \le \sum_{j=1}^r i_{k_j} \le 0$ whenever $\sum_{j=1}^m i_{k_j} = 0$. -/
theorem bnParabolicSWord_drop_cond_iff_take_cond {w : List (ℕ × ℤ)}
    (hsum : (w.map Prod.snd).sum = 0) :
    (∀ r : ℕ, 1 ≤ r → ∀ hr : r < w.length,
      0 ≤ ((w.drop r).map Prod.snd).sum ∧ ((w.drop r).map Prod.snd).sum ≤ (w[r - 1]).1) ↔
    (∀ r : ℕ, 1 ≤ r → ∀ hr : r < w.length,
      -((w[r - 1]).1 : ℤ) ≤ ((w.take r).map Prod.snd).sum ∧
        ((w.take r).map Prod.snd).sum ≤ 0) := by
  have hsplit (r : ℕ) : ((w.take r).map Prod.snd).sum + ((w.drop r).map Prod.snd).sum = 0 := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop, hsum]
  refine ⟨fun h r hr1 hr ↦ ?_, fun h r hr1 hr ↦ ?_⟩ <;>
    (have := h r hr1 hr; have := hsplit r; omega)

private lemma sum_filterMap_bnOGS {n : ℕ} (i : Fin n → ℤ) (l : List (Fin n)) :
    ((l.filterMap fun k : Fin n ↦
      if i k = 0 then none else some ((k : ℕ) + 1, i k)).map Prod.snd).sum =
      (l.map i).sum := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with hk <;> simp [hk, ih]

private lemma getElem_lt_of_pairwise_fst {w : List (ℕ × ℤ)}
    (hpw : w.Pairwise (fun a b ↦ a.1 < b.1)) {a b : ℕ} (hab : a < b) (hb : b < w.length) :
    (w[a]).1 < (w[b]).1 :=
  List.pairwise_iff_getElem.mp hpw a b (Nat.lt_trans hab hb) hb hab

/-- Necessity direction of the parabolic OGS theorem: for every `π ∈ bnParabolicS n`, its sparse
canonical word `bnCanonicalWord π` satisfies `IsBnParabolicSWord n`. -/
theorem isBnParabolicSWord_bnCanonicalWord {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) : IsBnParabolicSWord n (bnCanonicalWord π) := by
  obtain ⟨hvalid, hsum_dense, hpre_dense⟩ := mem_bnParabolicS_iff_bnOGSExp.mp hπ
  set w := bnCanonicalWord π
  have hcan : IsBnCanonicalWord n w := isBnCanonicalWord_bnCanonicalWord π
  obtain ⟨hpw, hmem⟩ := isBnCanonicalWord_iff n w |>.mp hcan
  have hsum_w : (w.map Prod.snd).sum = 0 := by
    rw [show w = bnCanonicalWord π from rfl, bnCanonicalWord_def, sum_filterMap_bnOGS,
      ← Fin.sum_univ_def, hsum_dense]
  have htake_eq : ∀ (r : ℕ) (_ : 1 ≤ r) (hr : r < w.length),
      ((w.take r).map Prod.snd).sum =
        (((List.finRange n).take (w[r - 1]).1).map (bnOGSExp π)).sum := by
    intro r hr1 hr
    set K := (w[r - 1]).1
    let f : Fin n → Option (ℕ × ℤ) := fun k ↦
      if bnOGSExp π k = 0 then none else some ((k : ℕ) + 1, bnOGSExp π k)
    have hw_split : w = ((List.finRange n).take K).filterMap f ++
        ((List.finRange n).drop K).filterMap f := by
      rw [← List.filterMap_append, List.take_append_drop]; exact bnCanonicalWord_def π
    set wL := ((List.finRange n).take K).filterMap f
    set wR := ((List.finRange n).drop K).filterMap f
    have hwL_le : ∀ p ∈ wL, p.1 ≤ K := fun p hp ↦ by
      obtain ⟨k, hk, hfk⟩ := List.mem_filterMap.mp hp
      dsimp only [f] at hfk
      split_ifs at hfk; cases Option.some.inj hfk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
      simp only [List.length_take, List.length_finRange] at hi
      rw [List.getElem_take, List.getElem_finRange]
      simp only [Fin.val_cast]; omega
    have hwR_gt : ∀ p ∈ wR, K < p.1 := fun p hp ↦ by
      obtain ⟨k, hk, hfk⟩ := List.mem_filterMap.mp hp
      dsimp only [f] at hfk
      split_ifs at hfk; cases Option.some.inj hfk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
      rw [List.getElem_drop, List.getElem_finRange]
      simp only [Fin.val_cast]; omega
    have hw_len : w.length = wL.length + wR.length := by rw [hw_split, List.length_append]
    have hlen_eq : r = wL.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hget? : w[r]? = wL[r]? := by rw [hw_split, List.getElem?_append_left hlt]
        rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hlt] at hget?
        have h_in_L : w[r] ∈ wL := Option.some.inj hget? ▸ List.getElem_mem hlt
        have h1 := hwL_le w[r] h_in_L
        have h2 : K < (w[r]).1 := getElem_lt_of_pairwise_fst hpw (by omega) hr
        omega
      · have hwL_le_r : wL.length ≤ r - 1 := by omega
        have hrR : r - 1 - wL.length < wR.length := by omega
        have hget? : w[r - 1]? = wR[r - 1 - wL.length]? := by
          rw [hw_split, List.getElem?_append_right hwL_le_r]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hrR] at hget?
        have h_in_R : w[r - 1] ∈ wR := Option.some.inj hget? ▸ List.getElem_mem hrR
        have h1 := hwR_gt w[r - 1] h_in_R
        omega
    have htake : w.take r = wL := by
      conv_lhs => rw [hw_split, hlen_eq]
      exact List.take_left
    rw [htake]; exact sum_filterMap_bnOGS (bnOGSExp π) ((List.finRange n).take K)
  have htake_cond : ∀ (r : ℕ) (_ : 1 ≤ r) (hr : r < w.length),
      -((w[r - 1]).1 : ℤ) ≤ ((w.take r).map Prod.snd).sum ∧
        ((w.take r).map Prod.snd).sum ≤ 0 := by
    intro r hr1 hr
    rw [htake_eq r hr1 hr]
    have h1 := hmem w[r - 1] (List.getElem_mem _)
    have h2 := hmem w[r] (List.getElem_mem hr)
    have hlt : (w[r - 1]).1 < (w[r]).1 := getElem_lt_of_pairwise_fst hpw (by omega) hr
    exact hpre_dense (w[r - 1]).1 h1.1 (by omega)
  have hhead_neg : ∀ h : w ≠ [], (w.head h).2 < 0 := fun h ↦ by
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil h
    have hhead_eq : w.head h = w[0] := List.head_eq_getElem_zero h
    by_cases hlen1 : w.length = 1
    · obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hp := hmem p (hp_eq ▸ List.mem_singleton_self p)
      have h0 : p.2 = 0 := by simpa [hp_eq] using hsum_w
      exact absurd h0 hp.2.2.2.2
    · have hr : 1 < w.length := by omega
      have hb := (htake_cond 1 le_rfl hr).2
      have htake1 : w.take 1 = [w[0]] := by
        simp [List.take_one, List.head?_eq_some_head h, hhead_eq]
      rw [htake1, List.map_singleton, List.sum_singleton] at hb
      have hp0 := hmem w[0] (List.getElem_mem hlen_pos)
      rw [hhead_eq]; omega
  exact ⟨⟨hcan, hhead_neg⟩, hsum_w,
    (bnParabolicSWord_drop_cond_iff_take_cond hsum_w).mpr htake_cond⟩

/-! ### Exponent conversion to the standard OGS of $S_n$ and sufficiency -/

/-- Maps a generalized standard OGS exponent `ik` at index `k` (`-k ≤ ik < k`) to its standard
`S_n` cycle exponent `i'_k ∈ [0, k)`: `ik` if `0 ≤ ik`, and `k + ik` if `ik < 0`. -/
def bnToSymExp (k : ℕ) (ik : ℤ) : ℕ :=
  if 0 ≤ ik then ik.toNat else (k + ik).toNat

theorem bnToSymExp_def (k : ℕ) (ik : ℤ) :
    bnToSymExp k ik = if 0 ≤ ik then ik.toNat else (k + ik).toNat := (rfl)

theorem bnToSymExp_of_nonneg (k : ℕ) {ik : ℤ} (h : 0 ≤ ik) :
    bnToSymExp k ik = ik.toNat := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

theorem bnToSymExp_of_neg (k : ℕ) {ik : ℤ} (h : ik < 0) :
    bnToSymExp k ik = (k + ik).toNat := ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h)

@[simp] theorem bnToSymExp_zero (k : ℕ) : bnToSymExp k 0 = 0 := by simp [bnToSymExp_def]

/-- For `-k ≤ ik < k`, `bnToSymExp k ik < k`. -/
theorem bnToSymExp_lt {k : ℕ} {ik : ℤ} (hlo : -(k : ℤ) ≤ ik) (hhi : ik < k) :
    bnToSymExp k ik < k := by
  rw [bnToSymExp_def]; split_ifs <;> omega

private lemma symGenT_pow_bnToSymExp {n k : ℕ} {ik : ℤ} (hlo : -(k : ℤ) ≤ ik) (hhi : ik < k) :
    symGenT n k ^ bnToSymExp k ik = symGenT n k ^ ((k : ℤ) + ik).toNat := by
  rw [bnToSymExp_def]; split_ifs with h0
  · have hadd : ((k : ℤ) + ik).toNat = k + ik.toNat := by omega
    rw [hadd, pow_add, symGenT_pow_self, one_mul]
  · rfl

private lemma bnWordEval_parabolic_aux {n : ℕ} :
    ∀ (u : List (ℕ × ℤ)) (k₀ c : ℕ),
      1 ≤ k₀ → k₀ ≤ n → c ≤ k₀ →
      u.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ p ∈ u, k₀ ≤ p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ n ∧ -(p.1 : ℤ) ≤ p.2 ∧ p.2 < p.1) →
      (c : ℤ) = (u.map Prod.snd).sum →
      (∀ (r : ℕ) (_ : 1 ≤ r) (hr : r < u.length),
        0 ≤ ((u.drop r).map Prod.snd).sum ∧ ((u.drop r).map Prod.snd).sum ≤ (u[r - 1]).1) →
      bnGenTau n k₀ ^ (-(c : ℤ)) * bnWordEval n u =
        SignedPerm.permEmbedHom n (symGenT n k₀ ^ (k₀ - c) *
          symOGSWordProd n (u.map fun p ↦ (p.1, bnToSymExp p.1 p.2)))
  | [], k₀, c, _, _, _, _, _, hsum, _ => by
    have hc0 : c = 0 := by simp at hsum; omega
    subst hc0; simp [symGenT_pow_self]
  | (k, ik) :: [], k₀, c, hk₀1, _, hck₀, _, hmem, hsum, _ => by
    obtain ⟨hk₀k, _, hkn, _, _⟩ := hmem (k, ik) List.mem_cons_self
    have hik_eq : ik = (c : ℤ) := by simp at hsum; omega
    subst hik_eq
    rw [bnWordEval_cons, bnWordEval_nil, mul_one,
      bnGenTau_zpow_neg_mul_eq_ofPerm_symGenT hk₀1 hk₀k hkn hck₀,
      List.map_cons, List.map_nil, symOGSWordProd_cons, symOGSWordProd_nil, mul_one,
      bnToSymExp_of_nonneg k (Nat.cast_nonneg c), Int.toNat_natCast]
  | (k, ik) :: q :: rest, k₀, c, hk₀1, _, hck₀, hpw, hmem, hsum, hdrop => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hk₀k, hk1, hkn, hik_lo, hik_hi⟩ := hmem (k, ik) List.mem_cons_self
    set u' := q :: rest
    have hr1 : 1 < ((k, ik) :: u').length := by simp [u']
    have hb1 := hdrop 1 le_rfl hr1
    change 0 ≤ (u'.map Prod.snd).sum ∧ (u'.map Prod.snd).sum ≤ (k : ℤ) at hb1
    set c' := ((u'.map Prod.snd).sum).toNat
    have hc'_eq : (c' : ℤ) = (u'.map Prod.snd).sum := Int.toNat_of_nonneg hb1.1
    have hc'_le : c' ≤ k := by omega
    have hc_split : ik = (c : ℤ) - (c' : ℤ) := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    have hmem' : ∀ p ∈ u', k ≤ p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ n ∧ -(p.1 : ℤ) ≤ p.2 ∧ p.2 < p.1 :=
      fun p hp ↦ ⟨Nat.le_of_lt (hpw.1 p hp), (hmem p (List.mem_cons_of_mem _ hp)).2⟩
    have hdrop' : ∀ (r : ℕ) (_ : 1 ≤ r) (hr : r < u'.length),
        0 ≤ ((u'.drop r).map Prod.snd).sum ∧ ((u'.drop r).map Prod.snd).sum ≤ (u'[r - 1]).1 := by
      intro r hr_ge hr_lt
      have hr_lt' : r + 1 < ((k, ik) :: u').length := by
        simp only [List.length_cons]; omega
      have h := hdrop (r + 1) (by omega) hr_lt'
      have hget : (((k, ik) :: u')[r]'(by simp only [List.length_cons]; omega)) = u'[r - 1] := by
        cases r with
        | zero => omega
        | succ m => rfl
      simpa [hget] using h
    have ih := bnWordEval_parabolic_aux u' k c' hk1 hkn hc'_le hpw.2 hmem' hc'_eq hdrop'
    have htau_split : bnGenTau n k ^ ik =
        bnGenTau n k ^ (c : ℤ) * bnGenTau n k ^ (-(c' : ℤ)) := by
      rw [hc_split, sub_eq_add_neg, zpow_add]
    rw [bnWordEval_cons, htau_split, mul_assoc (bnGenTau n k ^ (c : ℤ)),
      ← mul_assoc (bnGenTau n k₀ ^ (-(c : ℤ))),
      bnGenTau_zpow_neg_mul_eq_ofPerm_symGenT hk₀1 hk₀k hkn hck₀, ih, ← map_mul]
    congr 1
    have hcons_rhs :
        symOGSWordProd n (((k, ik) :: u').map fun p ↦ (p.1, bnToSymExp p.1 p.2)) =
          symGenT n k ^ bnToSymExp k ik *
            symOGSWordProd n (u'.map fun p ↦ (p.1, bnToSymExp p.1 p.2)) := by
      rw [List.map_cons, symOGSWordProd_cons]
    rw [hcons_rhs, mul_assoc, ← mul_assoc (symGenT n k ^ c), ← pow_add,
      show c + (k - c') = ((k : ℤ) + ik).toNat by omega,
      ← symGenT_pow_bnToSymExp hik_lo hik_hi]

/-- Every word `w` satisfying `IsBnParabolicSWord n w` evaluates in `SignedPerm n` to the embedded
symmetric cycle-OGS product with converted exponents `bnToSymExp`. -/
theorem bnWordEval_eq_ofPerm_symOGSWordProd {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSWord n w) :
    bnWordEval n w =
      SignedPerm.permEmbedHom n (symOGSWordProd n (w.map fun p ↦ (p.1, bnToSymExp p.1 p.2))) := by
  obtain ⟨⟨hcan, _⟩, hsum, hdrop⟩ := isBnParabolicSWord_iff n w |>.mp hw
  obtain ⟨hpw, hmem⟩ := isBnCanonicalWord_iff n w |>.mp hcan
  cases w with
  | nil => simp
  | cons p rest =>
    have hp := hmem p List.mem_cons_self
    have h := bnWordEval_parabolic_aux (p :: rest) 1 0 le_rfl (by omega) (Nat.zero_le 1) hpw
      (fun q hq ↦ ⟨(hmem q hq).1, (hmem q hq).1, (hmem q hq).2.1, (hmem q hq).2.2.1,
        (hmem q hq).2.2.2.1⟩)
      hsum.symm hdrop
    simpa using h

/-- Sufficiency direction of the parabolic OGS theorem: if `IsBnParabolicSWord n w`, then
`bnWordEval n w ∈ bnParabolicS n`. -/
theorem bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord {n : ℕ} {w : List (ℕ × ℤ)}
    (hw : IsBnParabolicSWord n w) : bnWordEval n w ∈ bnParabolicS n := by
  rw [bnWordEval_eq_ofPerm_symOGSWordProd hw]
  exact ofPerm_mem_bnParabolicS n _

/-- Full sparse OGS characterization of $\dot{S}_n$: `π ∈ bnParabolicS n` iff its sparse canonical
$B_n$ word `bnCanonicalWord π` satisfies `IsBnParabolicSWord n`. -/
theorem mem_bnParabolicS_iff_bnCanonicalWord {n : ℕ} {π : SignedPerm n} :
    π ∈ bnParabolicS n ↔ IsBnParabolicSWord n (bnCanonicalWord π) :=
  ⟨isBnParabolicSWord_bnCanonicalWord, fun hw ↦ by
    rw [← bnWordEval_bnCanonicalWord π]
    exact bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hw⟩

/-- Lower-support descent property in $\dot{S}_n$: if `u ∈ bnParabolicS n` has all canonical OGS
indices `≥ q`, then `u` has no left descents strictly below `q`. -/
theorem notMem_bnDes_of_mem_bnParabolicS_of_lt {n q : ℕ} {u : SignedPerm n}
    (hu : u ∈ bnParabolicS n) (hsupp : ∀ p ∈ bnCanonicalWord u, q ≤ p.1)
    {i : Fin n} (hi : (i : ℕ) < q) : i ∉ bnDes u := by
  obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hu
  rcases i with ⟨_ | i₀, hi_n⟩
  · exact zero_notMem_bnDes_of_mem_bnParabolicS (ofPerm_mem_bnParabolicS n σ) hi_n
  · rw [mem_bnDes_ofPerm_iff, mem_symDes_iff_symOneLine]
    rintro ⟨_, _, hlt⟩
    set y := ((symNormEquiv n).symm σ).1
    have hy := ((symNormEquiv n).symm σ).2
    have hy_zero : ∀ v : Fin (n - 1), (v : ℕ) + 1 < q → y v = 0 := fun v hvq ↦ by
      have hexp_zero : ∀ k ∈ (List.finRange n).take ((v : ℕ) + 1),
          bnOGSExp (SignedPerm.permEmbedHom n σ) k = 0 := fun k hk ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
        simp only [List.length_take, List.length_finRange] at hidx
        rw [List.getElem_take, List.getElem_finRange]
        by_contra hne
        have hmem_w : (idx + 1, bnOGSExp (SignedPerm.permEmbedHom n σ) ⟨idx, by omega⟩) ∈
            bnCanonicalWord (SignedPerm.permEmbedHom n σ) :=
          mem_bnCanonicalWord_iff.mpr ⟨⟨idx, by omega⟩, rfl, rfl, hne⟩
        have hge := hsupp _ hmem_w
        dsimp only at hge; omega
      have hsum0 : (((List.finRange n).take ((v : ℕ) + 1)).map
          (bnOGSExp (SignedPerm.permEmbedHom n σ))).sum = 0 := by
        rw [List.map_congr_left fun k hk ↦ hexp_zero k hk]
        simp
      have hc : 0 < (v : ℕ) + 1 ∧ (v : ℕ) + 1 - 1 < n - 1 := ⟨by omega, by omega⟩
      have hsum_y := sum_take_bnOGSExp_ofPerm σ (K := (v : ℕ) + 1) (by omega)
      simp only [hc, and_self, ↓reduceDIte] at hsum_y
      rw [hsum0] at hsum_y
      have hv_eq : (⟨(v : ℕ) + 1 - 1, by omega⟩ : Fin (n - 1)) = v := Fin.ext (by simp)
      rw [hv_eq] at hsum_y
      change (0 : ℤ) = -(y v : ℤ) at hsum_y; omega
    have hmono : ∀ (K : ℕ) (_ : K ≤ n - 1),
        let pK := (TauCeti.permCoxeterSystem n).wordProd
          (((List.finRange (n - 1)).take K).flatMap fun v : Fin (n - 1) ↦
            symNormBlock n ((v : ℕ) + 1) (y v))
        (symOneLine pK ⟨i₀, by omega⟩ : ℕ) < (symOneLine pK ⟨i₀ + 1, hi_n⟩ : ℕ) ∧
          (symOneLine pK ⟨i₀ + 1, hi_n⟩ : ℕ) < max q (K + 1) := by
      intro K hK; induction K with
      | zero => simp; omega
      | succ K ih =>
        obtain ⟨ih_lt, ih_ub⟩ := ih (by omega)
        dsimp only at ih_lt ih_ub ⊢
        rw [finRange_take_succ (by omega), List.flatMap_append, List.flatMap_singleton,
          CoxeterSystem.wordProd_append, symOneLine_mul, symOneLine_mul]
        set v₀ : Fin (n - 1) := ⟨K, by omega⟩
        by_cases hKq : K + 1 < q
        · have hy0 : y v₀ = 0 := hy_zero v₀ hKq
          rw [hy0, symNormBlock_zero, CoxeterSystem.wordProd_nil, symOneLine_one, symOneLine_one]
          omega
        · rw [val_symOneLine_wordProd_symNormBlock (by omega) (hy v₀),
            val_symOneLine_wordProd_symNormBlock (by omega) (hy v₀)]
          dsimp only [v₀]
          split_ifs <;> omega
    have hfull := (hmono (n - 1) le_rfl).1
    rw [List.take_of_length_le (by simp), ← symNormWord_def, ← symNormEquiv_apply,
      (symNormEquiv n).apply_symm_apply] at hfull
    change symOneLine σ ⟨i₀ + 1, hi_n⟩ < symOneLine σ ⟨i₀, by omega⟩ at hlt
    rw [Fin.lt_def] at hlt; omega

/-- Worked parabolic OGS example in `SignedPerm 13`:
$\pi = \tau_9^{-8} \cdot \tau_{10} \cdot \tau_{11}^{-3} \cdot \tau_{13}^{10}$ decomposes into three
balanced $\tau$-ratios, belongs to $\dot{S}_{13}$, has sparse canonical word
`[(9, -8), (10, 1), (11, -3), (13, 10)]`, and has one-line notation
`[1, 5, 7, 8, 9, 10, 11, 12, 13, 4, 6, 2, 3]`. -/
theorem bnParabolicS_example_thirteen :
    let π : SignedPerm 13 :=
      bnGenTau 13 9 ^ (-8 : ℤ) * bnGenTau 13 10 * bnGenTau 13 11 ^ (-3 : ℤ) *
        bnGenTau 13 13 ^ (10 : ℤ)
    π = (bnGenTau 13 9 ^ (-8 : ℤ) * bnGenTau 13 10 ^ (8 : ℤ)) *
          (bnGenTau 13 10 ^ (-7 : ℤ) * bnGenTau 13 11 ^ (7 : ℤ)) *
          (bnGenTau 13 11 ^ (-10 : ℤ) * bnGenTau 13 13 ^ (10 : ℤ)) ∧
      π ∈ bnParabolicS 13 ∧
      bnCanonicalWord π = [(9, -8), (10, 1), (11, -3), (13, 10)] ∧
      List.ofFn (bnOneLine π) = [1, 5, 7, 8, 9, 10, 11, 12, 13, 4, 6, 2, 3] := by
  let π : SignedPerm 13 :=
    bnGenTau 13 9 ^ (-8 : ℤ) * bnGenTau 13 10 * bnGenTau 13 11 ^ (-3 : ℤ) *
      bnGenTau 13 13 ^ (10 : ℤ)
  have hfac : π = (bnGenTau 13 9 ^ (-8 : ℤ) * bnGenTau 13 10 ^ (8 : ℤ)) *
      (bnGenTau 13 10 ^ (-7 : ℤ) * bnGenTau 13 11 ^ (7 : ℤ)) *
      (bnGenTau 13 11 ^ (-10 : ℤ) * bnGenTau 13 13 ^ (10 : ℤ)) := by
    have h10 : bnGenTau 13 10 ^ (8 : ℤ) * bnGenTau 13 10 ^ (-7 : ℤ) = bnGenTau 13 10 := by
      rw [← zpow_add]; norm_num
    have h11 : bnGenTau 13 11 ^ (7 : ℤ) * bnGenTau 13 11 ^ (-10 : ℤ) =
        bnGenTau 13 11 ^ (-3 : ℤ) := by
      rw [← zpow_add]; norm_num
    dsimp only [π]
    calc bnGenTau 13 9 ^ (-8 : ℤ) * bnGenTau 13 10 * bnGenTau 13 11 ^ (-3 : ℤ) *
          bnGenTau 13 13 ^ (10 : ℤ)
        = bnGenTau 13 9 ^ (-8 : ℤ) * (bnGenTau 13 10 ^ (8 : ℤ) * bnGenTau 13 10 ^ (-7 : ℤ)) *
            (bnGenTau 13 11 ^ (7 : ℤ) * bnGenTau 13 11 ^ (-10 : ℤ)) *
            bnGenTau 13 13 ^ (10 : ℤ) := by rw [h10, h11]
      _ = _ := by simp only [mul_assoc]
  have hmem : π ∈ bnParabolicS 13 := by
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (bnGenTau_zpow_neg_mul_bnGenTau_zpow_mem_bnParabolicS (by decide) (by decide) (by decide))
      (bnGenTau_zpow_neg_mul_bnGenTau_zpow_mem_bnParabolicS (by decide) (by decide) (by decide)))
      (bnGenTau_zpow_neg_mul_bnGenTau_zpow_mem_bnParabolicS (by decide) (by decide) (by decide))
  have hword : bnCanonicalWord π = [(9, -8), (10, 1), (11, -3), (13, 10)] := by
    symm; refine eq_bnCanonicalWord_iff.mpr ⟨by rw [isBnCanonicalWord_iff]; decide, ?_⟩
    simp [bnWordEval_def, π, mul_assoc]
  have hp_ofPerm : π = SignedPerm.permEmbedHom 13
      (symGenT 13 9 ^ 1 * symGenT 13 10 ^ 1 * symGenT 13 11 ^ 8 * symGenT 13 13 ^ 10) := by
    have hev := bnWordEval_eq_ofPerm_symOGSWordProd (isBnParabolicSWord_bnCanonicalWord hmem)
    rw [bnWordEval_bnCanonicalWord, hword] at hev
    simpa [symOGSWordProd_def, bnToSymExp_def, mul_assoc] using hev
  have hfn : bnOneLine π = ![1, 5, 7, 8, 9, 10, 11, 12, 13, 4, 6, 2, 3] := funext fun j ↦ by
    rw [hp_ofPerm, bnOneLine_ofPerm, symOneLine_mul, symOneLine_mul, symOneLine_mul,
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide)]
    fin_cases j <;> decide
  exact ⟨hfac, hmem, hword, by rw [hfn]; decide⟩

/-! ### Converting generalized standard OGS words of $\dot{S}_n$ to standard OGS words of $S_n$ -/

/-- Converting every pair `(k_j, i_{k_j})` in `bnCanonicalWord (SignedPerm.permEmbedHom n σ)` via
`bnToSymExp` produces a cycle-OGS word evaluating to `σ`. -/
theorem symOGSWordProd_map_bnCanonicalWord_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symOGSWordProd n ((bnCanonicalWord (SignedPerm.permEmbedHom n σ)).map
      fun p ↦ (p.1, bnToSymExp p.1 p.2)) = σ := by
  have hw := isBnParabolicSWord_bnCanonicalWord (ofPerm_mem_bnParabolicS n σ)
  have heq := bnWordEval_eq_ofPerm_symOGSWordProd hw
  rw [bnWordEval_bnCanonicalWord] at heq
  exact SignedPerm.permEmbedHom_injective n heq.symm

/-- For `π ∈ bnParabolicS n`, converting `bnCanonicalWord π` via `bnToSymExp` evaluates in `S_n`
to `π.perm`. -/
theorem symOGSWordProd_map_bnCanonicalWord_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    symOGSWordProd n ((bnCanonicalWord π).map fun p ↦ (p.1, bnToSymExp p.1 p.2)) = π.perm := by
  conv_lhs => rw [← ofPerm_perm_of_mem_bnParabolicS hπ]
  exact symOGSWordProd_map_bnCanonicalWord_ofPerm π.perm

/-- Sparse canonical OGS conversion: `symCanonicalWord σ` is obtained from
`bnCanonicalWord (SignedPerm.permEmbedHom n σ)` by applying `bnToSymExp` and dropping zero powers
(which arise precisely when $i_{k_j} = -k_j$). -/
theorem symCanonicalWord_eq_filter_map_bnCanonicalWord_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symCanonicalWord σ =
      ((bnCanonicalWord (SignedPerm.permEmbedHom n σ)).map fun p ↦ (p.1, bnToSymExp p.1 p.2)).filter
        (fun q ↦ decide (0 < q.2)) := by
  set w := bnCanonicalWord (SignedPerm.permEmbedHom n σ)
  set w₁ := w.map fun p ↦ (p.1, bnToSymExp p.1 p.2)
  set w₂ := w₁.filter fun q ↦ decide (0 < q.2)
  obtain ⟨hpw, hmem⟩ := isBnCanonicalWord_iff n w |>.mp (isBnCanonicalWord_bnCanonicalWord _)
  have hprod_filter : ∀ l : List (ℕ × ℕ),
      symOGSWordProd n (l.filter fun q ↦ decide (0 < q.2)) = symOGSWordProd n l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [List.filter_cons]
      by_cases hq : 0 < q.2
      · simp [hq, ih]
      · have hq0 : q.2 = 0 := by omega
        simp [hq0, ih]
  have hcan : IsSymOGSCanonical n w₂ := by
    rw [isSymOGSCanonical_iff]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · have hpw₁ : w₁.Pairwise (fun a b ↦ a.1 < b.1) := by
        rw [List.pairwise_map]; exact hpw
      exact hpw₁.filter _
    · rw [List.mem_filter] at hq
      have hpos : 0 < q.2 := of_decide_eq_true hq.2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq.1
      obtain ⟨hp1, hpn, hplo, hphi, _⟩ := hmem p hp
      have hlt : bnToSymExp p.1 p.2 < p.1 := bnToSymExp_lt hplo hphi
      exact ⟨by omega, hpn, hpos, hlt⟩
  have hprod : symOGSWordProd n w₂ = σ := by
    rw [hprod_filter, symOGSWordProd_map_bnCanonicalWord_ofPerm]
  exact (eq_symCanonicalWord_of_isSymOGSCanonical hcan hprod).symm

/-- Sparse canonical OGS conversion for `π ∈ bnParabolicS n`. -/
theorem symCanonicalWord_perm_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    symCanonicalWord π.perm =
      ((bnCanonicalWord π).map fun p ↦ (p.1, bnToSymExp p.1 p.2)).filter
        (fun q ↦ decide (0 < q.2)) := by
  conv_rhs => rw [← ofPerm_perm_of_mem_bnParabolicS hπ]
  exact symCanonicalWord_eq_filter_map_bnCanonicalWord_ofPerm π.perm

/-- Dense canonical OGS conversion: for every `u : Fin (n - 1)`, the standard `S_n` OGS exponent of
`σ` at $t_{u + 2}$ equals `bnToSymExp (u + 2)` of the $B_n$ OGS exponent of `ofPerm n σ`. -/
theorem symOGSEquiv_symm_apply_eq_bnToSymExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin (n - 1)) :
    ((symOGSEquiv n).symm σ).1 u = bnToSymExp ((u : ℕ) + 2)
      (bnOGSExp (SignedPerm.permEmbedHom n σ) ⟨(u : ℕ) + 1, by omega⟩) := by
  set g := SignedPerm.permEmbedHom n σ
  let e' : Fin (n - 1) → ℕ := fun v ↦
    bnToSymExp ((v : ℕ) + 2) (bnOGSExp g ⟨(v : ℕ) + 1, by omega⟩)
  have he'_lt : ∀ v : Fin (n - 1), e' v < (v : ℕ) + 2 := fun v ↦ by
    have hb := ((isBnOGSExp_iff (bnOGSExp g)).mp (bnOGSExp_valid g)) ⟨(v : ℕ) + 1, by omega⟩
    exact bnToSymExp_lt (by dsimp at hb; omega) (by dsimp at hb; omega)
  have hfilter_prod : ∀ l : List (Fin n),
      symOGSWordProd n ((l.filterMap fun k : Fin n ↦
        if bnOGSExp g k = 0 then none else some ((k : ℕ) + 1, bnOGSExp g k)).map
          fun p ↦ (p.1, bnToSymExp p.1 p.2)) =
      (l.map fun k : Fin n ↦
        symGenT n ((k : ℕ) + 1) ^ bnToSymExp ((k : ℕ) + 1) (bnOGSExp g k)).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.filterMap_cons, List.map_cons, List.prod_cons]
      split_ifs with hz
      · simp [hz, ih]
      · rw [List.map_cons, symOGSWordProd_cons, ih]
  have heval : symOGSEval n e' = σ := by
    rcases n with _ | m
    · exact u.elim0
    · have hσ := symOGSWordProd_map_bnCanonicalWord_ofPerm σ
      rw [bnCanonicalWord_def, hfilter_prod] at hσ
      rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.val_zero, zero_add,
        symGenT_one, one_pow, one_mul, List.map_map] at hσ
      rw [symOGSEval_def, ← hσ]
      exact congrArg List.prod (List.map_congr_left fun v _ ↦ by
        dsimp only [Function.comp_apply, Fin.val_succ, e']
        rfl)
  exact congrFun (heval ▸ symOGSEquiv_symm_apply_symOGSEval he'_lt) u

end Papers.arxiv_2205_00596
