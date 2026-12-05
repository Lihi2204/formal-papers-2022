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

public import Papers.arxiv_2205_00596.ParabolicFactorization
import Mathlib.Tactic.FinCases

/-!
# Left Descent Set Characterizations in the Hyperoctahedral Group $B_n$

This module formalizes the characterization of left descent sets $\mathrm{des}(\pi)$ of elements
in the hyperoctahedral Coxeter group `SignedPerm n` ($B_n$) via their generalized standard OGS
presentations from Section 6 of Sawsan Khaskeia and Robert Shwartz, *"Generalization of the basis
theorem for the B-type Coxeter groups"*, `arXiv:2205.00596v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.mem_bnDes_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS`,
  `Papers.arxiv_2205_00596.mem_bnDes_mk_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS`,
  `Papers.arxiv_2205_00596.bnDes_eq_filter_bnOGSExp_lt_zero_of_mem_bnParabolicS`,
  `Papers.arxiv_2205_00596.lt_of_mem_bnCanonicalWord_of_neg_of_mem_bnParabolicS`,
  `Papers.arxiv_2205_00596.mem_bnDes_of_mem_bnCanonicalWord_of_mem_bnParabolicS`,
  `Papers.arxiv_2205_00596.image_val_bnDes_of_mem_bnParabolicS`: characterization of left
  descents of $\pi \in \dot{S}_n \le B_n$ via negative exponents in its generalized standard OGS
  presentation.
* `Papers.arxiv_2205_00596.bnDes_prefixNeg`,
  `Papers.arxiv_2205_00596.bnDes_bnGenTau_zpow_neg_self`,
  `Papers.arxiv_2205_00596.bnDes_bnGenTau_pow_self`: left descent set
  $\mathrm{des}(\tau_k^{-k}) = \mathrm{des}(\tau_k^k) = \{0, 1, \ldots, k - 1\}$ of the parabolic
  longest element.
* `Papers.arxiv_2205_00596.bnOneLine_bnGenTau_zpow_neg_self_mul`,
  `Papers.arxiv_2205_00596.mem_bnDes_bnGenTau_zpow_neg_self_mul`,
  `Papers.arxiv_2205_00596.bnDes_bnGenTau_zpow_neg_self_mul_of_ge`: signed one-line formula and
  left descent characterization of products $v \cdot u = \tau_{i_1}^{-i_1} \cdot u$ with
  $u \in \dot{S}_n$.
* `Papers.arxiv_2205_00596.bnOneLine_mul_bnGenTau_pow_self`,
  `Papers.arxiv_2205_00596.mem_bnDes_mul_bnGenTau_pow_self`,
  `Papers.arxiv_2205_00596.bnDes_mul_bnGenTau_pow_self_eq_sdiff`,
  `Papers.arxiv_2205_00596.bnDes_mul_bnGenTau_zpow_neg_self_eq_sdiff`: signed one-line formula,
  interval descent characterization, and finset difference identity for products
  $u \cdot v = u \cdot \tau_{i_{m+1}}^{i_{m+1}}$ with $u \in \dot{S}_n$.
* `Papers.arxiv_2205_00596.bnDes_parabolic_example_five`,
  `Papers.arxiv_2205_00596.bnDes_vu_example_ten`,
  `Papers.arxiv_2205_00596.bnDes_uv_example_five`: worked descent examples in $B_5$ and
  $B_{10}$.

## Source correspondence

*  (`main.tex:1647-1685`):
  `mem_bnDes_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS`,
  `mem_bnDes_mk_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS`,
  `bnDes_eq_filter_bnOGSExp_lt_zero_of_mem_bnParabolicS`,
  `lt_of_mem_bnCanonicalWord_of_neg_of_mem_bnParabolicS`,
  `mem_bnDes_of_mem_bnCanonicalWord_of_mem_bnParabolicS`,
  `image_val_bnDes_eq_symDes_perm_of_mem_bnParabolicS`,
  `image_val_bnDes_of_mem_bnParabolicS`.
* Worked parabolic descent example in $\dot{S}_5$ (`main.tex:1686-1722`):
  `bnDes_parabolic_example_five`.
* Descent set of $\tau_k^{-k}$ (`main.tex:1727-1737`): `bnDes_prefixNeg`,
  `bnDes_bnGenTau_zpow_neg_self`, `bnDes_bnGenTau_pow_self`.
* Descent set of $v \cdot u = \tau_{i_1}^{-i_1} \cdot u$ (`main.tex:1741-1770`):
  `bnOneLine_bnGenTau_zpow_neg_self_mul`, `mem_bnDes_bnGenTau_zpow_neg_self_mul`,
  `bnDes_bnGenTau_zpow_neg_self_mul_of_ge`.
* Descent set of $u \cdot v = u \cdot \tau_{i_{m+1}}^{i_{m+1}}$ (`main.tex:1773-1805, 1924`):
  `bnOneLine_eq_of_canonicalWord_le`,
  `bnOneLine_bounds_of_mem_bnParabolicS_of_canonicalWord_le`,
  `bnOneLine_mul_bnGenTau_pow_self`, `mem_bnDes_mul_bnGenTau_pow_self`,
  `bnDes_mul_bnGenTau_pow_self_eq_sdiff`, `bnDes_mul_bnGenTau_zpow_neg_self_eq_sdiff`.
* Worked example for $v \cdot u$ in $B_{10}$ (`main.tex:1809-1868`): `bnDes_vu_example_ten`.
* Worked example for $u \cdot v$ in $B_5$ (`main.tex:1871-1925`): `bnDes_uv_example_five`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2205_00596

private lemma bnOneLine_injective {n : ℕ} (π : SignedPerm n) :
    Function.Injective (bnOneLine π) := fun x y hxy ↦ by
  have h := congrArg Int.natAbs hxy
  rw [natAbs_bnOneLine, natAbs_bnOneLine] at h
  have hfin : symOneLine π.perm x = symOneLine π.perm y := Fin.ext (Nat.succ.inj h)
  rw [symOneLine_def, symOneLine_def] at hfin
  exact π.perm⁻¹.injective hfin

private lemma mem_bnDes_zero_iff {n : ℕ} (π : SignedPerm n) (h0 : 0 < n) :
    (⟨0, h0⟩ : Fin n) ∈ bnDes π ↔ bnOneLine π ⟨0, h0⟩ < 0 := by
  rw [mem_bnDes_iff, bnOneLineExt_succ,
    show (⟨0, h0⟩ : Fin n).castSucc = 0 from rfl, bnOneLineExt_zero]

private lemma mem_bnDes_succ_iff {n : ℕ} (π : SignedPerm n) {m : ℕ} (hm : m + 1 < n) :
    (⟨m + 1, hm⟩ : Fin n) ∈ bnDes π ↔
      bnOneLine π ⟨m + 1, hm⟩ < bnOneLine π ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  rw [mem_bnDes_iff, bnOneLineExt_succ,
    show (⟨m + 1, hm⟩ : Fin n).castSucc = (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n).succ from rfl,
    bnOneLineExt_succ]

/-! ### Left descent set of elements of $\dot{S}_n \le B_n$ -/

/-- For every `π ∈ bnParabolicS n` and `j : Fin n`, `s_j` is a left descent of `π` in $B_n$ if
and only if `0 < j` and the generalized standard OGS exponent of `τ_j` in `π` is strictly
negative. -/
theorem mem_bnDes_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) (j : Fin n) :
    j ∈ bnDes π ↔ ∃ hj : 0 < (j : ℕ), bnOGSExp π ⟨(j : ℕ) - 1, by omega⟩ < 0 := by
  have h_ofPerm := ofPerm_perm_of_mem_bnParabolicS hπ
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
  · have hn0 : 0 < n := Fin.pos j
    obtain rfl : j = ⟨0, hn0⟩ := Fin.ext hj0
    exact ⟨fun hm ↦ absurd hm (zero_notMem_bnDes_of_mem_bnParabolicS hπ hn0),
      fun ⟨h, _⟩ ↦ absurd h (Nat.lt_irrefl 0)⟩
  · refine ⟨fun hm ↦ ⟨hj_pos, ?_⟩, fun ⟨_, hneg⟩ ↦ ?_⟩
    · rw [← h_ofPerm, mem_bnDes_ofPerm_iff] at hm
      have hidx : (j : ℕ) = (⟨(j : ℕ) - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      rw [hidx, mem_symDes_iff_bnOGSExp_ofPerm_lt_zero, h_ofPerm] at hm
      exact hm
    · rw [← h_ofPerm, mem_bnDes_ofPerm_iff]
      have hidx : (j : ℕ) = (⟨(j : ℕ) - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      rw [hidx, mem_symDes_iff_bnOGSExp_ofPerm_lt_zero, h_ofPerm]
      exact hneg

/-- Coordinatewise specialization of `mem_bnDes_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS` at a
positive Coxeter index `1 ≤ k < n`: `⟨k, hk⟩ ∈ bnDes π` iff the exponent of `τ_k` in `bnOGSExp π`
is strictly negative. -/
theorem mem_bnDes_mk_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS {n k : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) (hk₁ : 1 ≤ k) (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∈ bnDes π ↔ bnOGSExp π ⟨k - 1, by omega⟩ < 0 := by
  rw [mem_bnDes_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS hπ]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk₁, h⟩⟩

/-- Explicit finset formula for `bnDes π` when `π ∈ bnParabolicS n` in terms of negative entries
of `bnOGSExp π`. -/
theorem bnDes_eq_filter_bnOGSExp_lt_zero_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    bnDes π = Finset.univ.filter fun j : Fin n ↦
      ∃ hj : 0 < (j : ℕ), bnOGSExp π ⟨(j : ℕ) - 1, by omega⟩ < 0 := by
  ext j
  simp [mem_bnDes_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS hπ]

/-- Every negative-exponent entry `p ∈ bnCanonicalWord π` of an element `π ∈ bnParabolicS n` has
generator index strictly less than `n` (the final generator `τ_n` always has nonnegative exponent
in `bnParabolicS n`). -/
theorem lt_of_mem_bnCanonicalWord_of_neg_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) {p : ℕ × ℤ} (hp : p ∈ bnCanonicalWord π) (hneg : p.2 < 0) :
    p.1 < n := by
  obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hπ
  obtain ⟨k, hp1, hp2, _⟩ := mem_bnCanonicalWord_iff.mp hp
  by_contra hge
  have hk_last : (k : ℕ) = n - 1 := by have := k.isLt; omega
  have hexp := bnOGSExp_ofPerm σ k
  have hnot_lt : ¬ ((k : ℕ) < n - 1) := by omega
  simp only [hnot_lt, ↓reduceDIte, sub_zero] at hexp
  rw [hp2, hexp] at hneg
  split_ifs at hneg <;> omega

/-- Sparse canonical word descent criterion for `π ∈ bnParabolicS n`: for every pair
`p = (k_j, i_{k_j}) ∈ bnCanonicalWord π` with `k_j < n`, `s_{k_j} ∈ bnDes π` if and only if
`i_{k_j} < 0`. -/
theorem mem_bnDes_of_mem_bnCanonicalWord_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) {p : ℕ × ℤ} (hp : p ∈ bnCanonicalWord π) (hpn : p.1 < n) :
    (⟨p.1, hpn⟩ : Fin n) ∈ bnDes π ↔ p.2 < 0 := by
  obtain ⟨k, hp1, hp2, _⟩ := mem_bnCanonicalWord_iff.mp hp
  rw [mem_bnDes_mk_iff_bnOGSExp_lt_zero_of_mem_bnParabolicS hπ (by omega) hpn, hp2]
  have hk_eq : (⟨p.1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  rw [hk_eq]

/-- For `π ∈ bnParabolicS n`, projecting `bnDes π` to `ℕ` recovers the symmetric descent set
`symDes π.perm`. -/
theorem image_val_bnDes_eq_symDes_perm_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    (bnDes π).image Fin.val = symDes π.perm := by
  have h_ofPerm := ofPerm_perm_of_mem_bnParabolicS hπ
  ext m
  simp only [Finset.mem_image]
  refine ⟨fun ⟨j, hj_mem, hj_eq⟩ ↦ ?_, fun hm ↦ ?_⟩
  · rw [← hj_eq, ← mem_bnDes_ofPerm_iff, h_ofPerm]
    exact hj_mem
  · have hm_lt : m < n := ((mem_symDes_iff_symOneLine π.perm m).mp hm).2.1
    refine ⟨⟨m, hm_lt⟩, ?_, rfl⟩
    rw [← h_ofPerm, mem_bnDes_ofPerm_iff]
    exact hm

/-- Sparse finset identity for the left descent set of `π ∈ bnParabolicS n`: the values of
`bnDes π` coincide with the generator indices `k_j` of the negative-exponent entries in
`bnCanonicalWord π`. -/
theorem image_val_bnDes_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    (bnDes π).image Fin.val =
      (((bnCanonicalWord π).filter fun p ↦ decide (p.2 < 0)).map Prod.fst).toFinset := by
  rw [image_val_bnDes_eq_symDes_perm_of_mem_bnParabolicS hπ,
    symDes_perm_eq_toFinset_neg_bnCanonicalWord hπ]

/-- Worked descent example in $\dot{S}_5 \le B_5$:
$\pi = \tau_3^{-2} \cdot \tau_4^{-1} \cdot \tau_5^3$ belongs to `bnParabolicS 5`, has canonical
word `[(3, -2), (4, -1), (5, 3)]`, signed one-line notation `[1, 4, 5, 3, 2]`, and left descent
set `{3, 4}`. -/
theorem bnDes_parabolic_example_five :
    let π : SignedPerm 5 :=
      bnGenTau 5 3 ^ (-2 : ℤ) * bnGenTau 5 4 ^ (-1 : ℤ) * bnGenTau 5 5 ^ (3 : ℤ)
    π ∈ bnParabolicS 5 ∧
      bnCanonicalWord π = [(3, -2), (4, -1), (5, 3)] ∧
      List.ofFn (bnOneLine π) = [1, 4, 5, 3, 2] ∧
      bnDes π = {⟨3, by decide⟩, ⟨4, by decide⟩} := by
  let π : SignedPerm 5 :=
    bnGenTau 5 3 ^ (-2 : ℤ) * bnGenTau 5 4 ^ (-1 : ℤ) * bnGenTau 5 5 ^ (3 : ℤ)
  set w : List (ℕ × ℤ) := [(3, -2), (4, -1), (5, 3)]
  have hw_can : IsBnCanonicalWord 5 w := by rw [isBnCanonicalWord_iff]; decide
  have hw_par : IsBnParabolicSWord 5 w := by
    rw [isBnParabolicSWord_iff]
    refine ⟨⟨hw_can, by simp [w]⟩, by simp [w], fun r hr1 hr ↦ ?_⟩
    rcases r with _ | _ | _ | r <;> simp [w] at hr1 hr ⊢
  have heval : bnWordEval 5 w = π := by simp [bnWordEval_def, w, π, mul_assoc]
  have hmem : π ∈ bnParabolicS 5 :=
    heval ▸ bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hw_par
  have hword : bnCanonicalWord π = w := (eq_bnCanonicalWord_iff.mpr ⟨hw_can, heval⟩).symm
  have hp_ofPerm : π = SignedPerm.permEmbedHom 5
      (symGenT 5 3 ^ 1 * symGenT 5 4 ^ 3 * symGenT 5 5 ^ 3) := by
    have hev := bnWordEval_eq_ofPerm_symOGSWordProd hw_par
    rw [heval] at hev
    simpa [w, symOGSWordProd_def, bnToSymExp_def, mul_assoc] using hev
  have hfn : bnOneLine π = ![1, 4, 5, 3, 2] := funext fun j ↦ by
    rw [hp_ofPerm, bnOneLine_ofPerm, symOneLine_mul, symOneLine_mul,
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide)]
    fin_cases j <;> decide
  have hext : bnOneLineExt π = ![0, 1, 4, 5, 3, 2] := funext fun i ↦ by
    rw [bnOneLineExt_def, hfn]
    fin_cases i <;> decide
  have hdes : bnDes π = {⟨3, by decide⟩, ⟨4, by decide⟩} := by
    rw [bnDes_def, hext]; decide
  exact ⟨hmem, hword, by rw [hfn]; decide, hdes⟩

/-! ### Left descent set of $\tau_k^{-k} = \tau_k^k$ -/

/-- The prefix sign-flip involution `SignedPerm.prefixNeg k` has left descent set
`{j : Fin n | j < k}`. -/
theorem bnDes_prefixNeg (n k : ℕ) :
    bnDes (SignedPerm.prefixNeg (n := n) k) =
      Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases j with ⟨_ | m, hj⟩
  · rw [mem_bnDes_zero_iff, bnOneLine_def, SignedPerm.prefixNeg_inv, SignedPerm.signedVal_prefixNeg]
    dsimp only
    split_ifs <;> omega
  · rw [mem_bnDes_succ_iff, bnOneLine_def, bnOneLine_def, SignedPerm.prefixNeg_inv,
      SignedPerm.signedVal_prefixNeg, SignedPerm.signedVal_prefixNeg]
    dsimp only
    split_ifs <;> omega

/-- For `1 ≤ k ≤ n`, the parabolic longest element `τ_k^{-k}` has left descent set
`{0, 1, ..., k - 1}`, proved directly from its signed one-line presentation
`[-1, -2, ..., -k, k + 1, ..., n]`. -/
theorem bnDes_bnGenTau_zpow_neg_self {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    bnDes (bnGenTau n k ^ (-(k : ℤ))) = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases j with ⟨_ | m, hj⟩
  · rw [mem_bnDes_zero_iff, bnOneLine_bnGenTau_zpow_neg_self hk₁ hkn]
    dsimp only
    split_ifs <;> omega
  · rw [mem_bnDes_succ_iff, bnOneLine_bnGenTau_zpow_neg_self hk₁ hkn,
      bnOneLine_bnGenTau_zpow_neg_self hk₁ hkn]
    dsimp only
    split_ifs <;> omega

/-- Positive-power form of the parabolic longest-element descent identity: for `k ≤ n`,
`bnDes (bnGenTau n k ^ k) = {j : Fin n | j < k}`. -/
theorem bnDes_bnGenTau_pow_self {n k : ℕ} (hkn : k ≤ n) :
    bnDes (bnGenTau n k ^ k) = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k := by
  rw [bnGenTau_pow_self hkn, bnDes_prefixNeg]

/-! ### Left descent set of $v \cdot u = \tau_{i_1}^{-i_1} \cdot u$ -/

/-- Left-multiplying `u : SignedPerm n` by `v = τ_{i_1}^{-i_1}` (`1 ≤ i₁ ≤ n`) negates the first
`i₁` entries of `bnOneLine u` and leaves the remaining entries unchanged. -/
theorem bnOneLine_bnGenTau_zpow_neg_self_mul {n i₁ : ℕ} (hi₁ : 1 ≤ i₁) (hi₁n : i₁ ≤ n)
    (u : SignedPerm n) (j : Fin n) :
    bnOneLine (bnGenTau n i₁ ^ (-(i₁ : ℤ)) * u) j =
      if (j : ℕ) < i₁ then -bnOneLine u j else bnOneLine u j := by
  rw [← bnEval_natCast_succ, bnEval_mul, bnEval_natCast_succ,
    bnOneLine_bnGenTau_zpow_neg_self hi₁ hi₁n]
  by_cases hj : (j : ℕ) < i₁
  · have hle : (j : ℕ) + 1 ≤ i₁ := hj
    simp only [hj, hle, ↓reduceIte, bnEval_neg, bnEval_natCast_succ]
  · have hnle : ¬ ((j : ℕ) + 1 ≤ i₁) := hj
    simp only [hj, hnle, ↓reduceIte, bnEval_natCast_succ]

/-- Three-regime left descent characterization for `v * u = τ_{i_1}^{-i_1} * u` with
`1 ≤ i₁ ≤ n` and `u ∈ bnParabolicS n`:
1. for `0 ≤ j < i₁`, `j ∈ bnDes (v * u) ↔ j ∉ bnDes u`;
2. for `j > i₁`, `j ∈ bnDes (v * u) ↔ j ∈ bnDes u`;
3. `i₁ ∉ bnDes (v * u)` whenever `i₁ < n`. -/
theorem mem_bnDes_bnGenTau_zpow_neg_self_mul {n i₁ : ℕ} {u : SignedPerm n}
    (hi₁ : 1 ≤ i₁) (hi₁n : i₁ ≤ n) (hu : u ∈ bnParabolicS n) :
    let v := bnGenTau n i₁ ^ (-(i₁ : ℤ))
    (∀ j : Fin n, (j : ℕ) < i₁ → (j ∈ bnDes (v * u) ↔ j ∉ bnDes u)) ∧
      (∀ j : Fin n, i₁ < (j : ℕ) → (j ∈ bnDes (v * u) ↔ j ∈ bnDes u)) ∧
      (∀ hi₁_lt : i₁ < n, (⟨i₁, hi₁_lt⟩ : Fin n) ∉ bnDes (v * u)) := by
  dsimp only
  have hpos := mem_bnParabolicS_iff_bnOneLine_pos.mp hu
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun hi₁_lt ↦ ?_⟩
  · rcases j with ⟨_ | m, hjn⟩
    · have h0_not : (⟨0, hjn⟩ : Fin n) ∉ bnDes u :=
        zero_notMem_bnDes_of_mem_bnParabolicS hu hjn
      rw [mem_bnDes_zero_iff, bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n]
      dsimp only at hj ⊢
      simp only [hj, ↓reduceIte, h0_not, not_false_eq_true, iff_true]
      have := hpos ⟨0, hjn⟩
      omega
    · dsimp only at hj
      have hm_lt : m < i₁ := by omega
      have hne : bnOneLine u ⟨m + 1, hjn⟩ ≠ bnOneLine u ⟨m, Nat.lt_of_succ_lt hjn⟩ :=
        fun heq ↦ by
          have := congrArg Fin.val (bnOneLine_injective u heq)
          dsimp at this; omega
      rw [mem_bnDes_succ_iff, mem_bnDes_succ_iff,
        bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n,
        bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n]
      dsimp only
      simp only [hj, hm_lt, ↓reduceIte]
      omega
  · rcases j with ⟨_ | m, hjn⟩
    · dsimp only at hj; omega
    · dsimp only at hj
      have hn1 : ¬ (m + 1 < i₁) := by omega
      have hn0 : ¬ (m < i₁) := by omega
      rw [mem_bnDes_succ_iff, mem_bnDes_succ_iff,
        bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n,
        bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n]
      dsimp only
      simp only [hn1, hn0, ↓reduceIte]
  · obtain ⟨m, rfl⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
    rw [mem_bnDes_succ_iff,
      bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n,
      bnOneLine_bnGenTau_zpow_neg_self_mul hi₁ hi₁n]
    dsimp only
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have hn_lt : ¬ (m + 1 < m + 1) := Nat.lt_irrefl (m + 1)
    simp only [hm_lt, hn_lt, ↓reduceIte]
    have h1 := hpos ⟨m + 1, hi₁_lt⟩
    have h0 := hpos ⟨m, Nat.lt_of_succ_lt hi₁_lt⟩
    omega

/-- Closed-form left descent finset of `v * u = τ_{i_1}^{-i_1} * u` when `1 ≤ i₁ ≤ n`,
`u ∈ bnParabolicS n`, and every generator index in `bnCanonicalWord u` is at least `i₁`: all
indices strictly below `i₁` become descents, `i₁` is not a descent, and descents strictly above
`i₁` agree with those of `u`. -/
theorem bnDes_bnGenTau_zpow_neg_self_mul_of_ge {n i₁ : ℕ} {u : SignedPerm n}
    (hi₁ : 1 ≤ i₁) (hi₁n : i₁ ≤ n) (hu : u ∈ bnParabolicS n)
    (hge : ∀ p ∈ bnCanonicalWord u, i₁ ≤ p.1) :
    bnDes (bnGenTau n i₁ ^ (-(i₁ : ℤ)) * u) =
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i₁) ∪
        (bnDes u).filter (fun j : Fin n ↦ i₁ < (j : ℕ)) := by
  obtain ⟨hlt, hgt, heq_not⟩ := mem_bnDes_bnGenTau_zpow_neg_self_mul hi₁ hi₁n hu
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy (j : ℕ) i₁ with hj_lt | hj_eq | hj_gt
  · have hnot_u : j ∉ bnDes u := notMem_bnDes_of_mem_bnParabolicS_of_lt hu hge hj_lt
    have h_in : j ∈ bnDes (bnGenTau n i₁ ^ (-(i₁ : ℤ)) * u) := (hlt j hj_lt).mpr hnot_u
    exact ⟨fun _ ↦ Or.inl hj_lt, fun _ ↦ h_in⟩
  · have hnot := heq_not (hj_eq ▸ j.isLt)
    have hj_mk : (⟨i₁, hj_eq ▸ j.isLt⟩ : Fin n) = j := Fin.ext hj_eq.symm
    rw [hj_mk] at hnot
    have hfalse : ¬ ((j : ℕ) < i₁ ∨ j ∈ bnDes u ∧ i₁ < (j : ℕ)) := by omega
    exact ⟨fun hm ↦ absurd hm hnot, fun hf ↦ absurd hf hfalse⟩
  · have hn_lt : ¬ ((j : ℕ) < i₁) := not_lt_of_gt hj_gt
    simp only [hn_lt, false_or, hgt j hj_gt, hj_gt, and_true]

/-! ### Left descent set of $u \cdot v = u \cdot \tau_{i_{m+1}}^{i_{m+1}}$ -/

private lemma bnEval_prefixNeg_of_pos {n k : ℕ} {x : ℤ} (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    bnEval (SignedPerm.prefixNeg (n := n) k) x = if x ≤ k then -x else x := by
  have hmem : 1 ≤ x.natAbs ∧ x.natAbs ≤ n := by omega
  rw [bnEval_def, dite_eq_left_of_eq_true (eq_true hmem), bnOneLine_def, SignedPerm.prefixNeg_inv,
    SignedPerm.signedVal_prefixNeg]
  dsimp only
  split_ifs <;> omega

/-- If every generator index in `bnCanonicalWord u` is at most `m`, then `u` fixes all 1-indexed
positions above `m`: `bnOneLine u j = (j : ℕ) + 1` for `m ≤ j`. -/
theorem bnOneLine_eq_of_canonicalWord_le {n m : ℕ} {u : SignedPerm n}
    (hm : ∀ p ∈ bnCanonicalWord u, p.1 ≤ m) {j : Fin n} (hj : m ≤ (j : ℕ)) :
    bnOneLine u j = ((j : ℕ) : ℤ) + 1 := by
  have hmn : m ≤ n := Nat.le_of_lt (lt_of_le_of_lt hj j.isLt)
  have hmem_P : u ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m} := by
    rw [← bnWordEval_bnCanonicalWord u, bnWordEval_def]
    have hprod : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, p.1 ≤ m) →
        (l.map fun p ↦ bnGenTau n p.1 ^ p.2).prod ∈
          (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m} := by
      intro l hl
      induction l with
      | nil => exact Subgroup.one_mem _
      | cons p rest ih =>
        rw [List.map_cons, List.prod_cons]
        exact Subgroup.mul_mem _
          (Subgroup.zpow_mem _
            (bnGenTau_mem_parabolic_lt hmn (hl p List.mem_cons_self)) p.2)
          (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    exact hprod (bnCanonicalWord u) hm
  rw [bnOneLine_def]
  exact (SignedPerm.mem_parabolic_lt_iff hmn).mp (Subgroup.inv_mem _ hmem_P) j hj

/-- For `u ∈ bnParabolicS n` whose canonical OGS generator indices are all at most `m`, every
position `j < m` satisfies `1 ≤ bnOneLine u j ≤ m`. -/
theorem bnOneLine_bounds_of_mem_bnParabolicS_of_canonicalWord_le {n m : ℕ} {u : SignedPerm n}
    (hu : u ∈ bnParabolicS n) (hm : ∀ p ∈ bnCanonicalWord u, p.1 ≤ m)
    {j : Fin n} (hj : (j : ℕ) < m) :
    1 ≤ bnOneLine u j ∧ bnOneLine u j ≤ (m : ℤ) := by
  have hpos : 0 < bnOneLine u j := mem_bnParabolicS_iff_bnOneLine_pos.mp hu j
  refine ⟨by omega, ?_⟩
  by_contra hgt
  have habs := (natAbs_bnOneLine_bounds u j).2
  have hle_n : bnOneLine u j ≤ (n : ℤ) := by omega
  let k : Fin n := ⟨(bnOneLine u j).toNat - 1, by omega⟩
  have hk_ge : m ≤ (k : ℕ) := by dsimp [k]; omega
  have heq : bnOneLine u k = bnOneLine u j := by
    rw [bnOneLine_eq_of_canonicalWord_le hm hk_ge]
    dsimp [k]; omega
  have hk_val : (k : ℕ) = (j : ℕ) := congrArg Fin.val (bnOneLine_injective u heq)
  omega

/-- Signed one-line formula for `u * v = u * τ_{im₁}^{im₁}` when `u ∈ bnParabolicS n`,
`im ≤ im₁ ≤ n`, and every generator index in `bnCanonicalWord u` is at most `im`. -/
theorem bnOneLine_mul_bnGenTau_pow_self {n im im₁ : ℕ} {u : SignedPerm n}
    (hu : u ∈ bnParabolicS n) (him_le : im ≤ im₁) (him₁n : im₁ ≤ n)
    (him : ∀ p ∈ bnCanonicalWord u, p.1 ≤ im) (j : Fin n) :
    bnOneLine (u * bnGenTau n im₁ ^ im₁) j =
      if (j : ℕ) < im then -bnOneLine u j
      else if (j : ℕ) < im₁ then -(((j : ℕ) : ℤ) + 1)
      else ((j : ℕ) : ℤ) + 1 := by
  have hpos : 0 < bnOneLine u j := mem_bnParabolicS_iff_bnOneLine_pos.mp hu j
  have habs := (natAbs_bnOneLine_bounds u j).2
  rw [bnGenTau_pow_self him₁n, ← bnEval_natCast_succ, bnEval_mul, bnEval_natCast_succ,
    bnEval_prefixNeg_of_pos (by omega) (by omega)]
  by_cases hj_im : (j : ℕ) < im
  · have hb := (bnOneLine_bounds_of_mem_bnParabolicS_of_canonicalWord_le hu him hj_im).2
    have hle : bnOneLine u j ≤ (im₁ : ℤ) := by omega
    simp only [hj_im, hle, ↓reduceIte]
  · have heq := bnOneLine_eq_of_canonicalWord_le him (Nat.le_of_not_lt hj_im)
    rw [heq]
    simp only [hj_im, ↓reduceIte]
    split_ifs <;> omega

/-- Three-regime left descent characterization for `u * v = u * τ_{im₁}^{im₁}` with
`u ∈ bnParabolicS n`, `im ≤ im₁ ≤ n`, and all generator indices in `bnCanonicalWord u` at most
`im`:
1. for `0 ≤ j < im`, `j ∈ bnDes (u * v) ↔ j ∉ bnDes u`;
2. for `im ≤ j < im₁`, `j ∈ bnDes (u * v)`;
3. for `im₁ ≤ j`, `j ∉ bnDes (u * v)`. -/
theorem mem_bnDes_mul_bnGenTau_pow_self {n im im₁ : ℕ} {u : SignedPerm n}
    (hu : u ∈ bnParabolicS n) (him_le : im ≤ im₁) (him₁n : im₁ ≤ n)
    (him : ∀ p ∈ bnCanonicalWord u, p.1 ≤ im) :
    let v := bnGenTau n im₁ ^ im₁
    (∀ j : Fin n, (j : ℕ) < im → (j ∈ bnDes (u * v) ↔ j ∉ bnDes u)) ∧
      (∀ j : Fin n, im ≤ (j : ℕ) → (j : ℕ) < im₁ → j ∈ bnDes (u * v)) ∧
      (∀ j : Fin n, im₁ ≤ (j : ℕ) → j ∉ bnDes (u * v)) := by
  dsimp only
  have hpos := mem_bnParabolicS_iff_bnOneLine_pos.mp hu
  refine ⟨fun j hj ↦ ?_, fun j hj_ge hj_lt ↦ ?_, fun j hj_ge ↦ ?_⟩
  · rcases j with ⟨_ | r, hjn⟩
    · have h0_not : (⟨0, hjn⟩ : Fin n) ∉ bnDes u :=
        zero_notMem_bnDes_of_mem_bnParabolicS hu hjn
      rw [mem_bnDes_zero_iff, bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him]
      dsimp only at hj ⊢
      simp only [hj, ↓reduceIte, h0_not, not_false_eq_true, iff_true]
      have := hpos ⟨0, hjn⟩
      omega
    · dsimp only at hj
      have hr_lt : r < im := by omega
      have hne : bnOneLine u ⟨r + 1, hjn⟩ ≠ bnOneLine u ⟨r, Nat.lt_of_succ_lt hjn⟩ :=
        fun heq ↦ by
          have := congrArg Fin.val (bnOneLine_injective u heq)
          dsimp at this; omega
      rw [mem_bnDes_succ_iff, mem_bnDes_succ_iff,
        bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him,
        bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him]
      dsimp only
      simp only [hj, hr_lt, ↓reduceIte]
      omega
  · rcases j with ⟨_ | r, hjn⟩
    · dsimp only at hj_ge hj_lt
      have hn_im : ¬ (0 < im) := by omega
      rw [mem_bnDes_zero_iff, bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him]
      dsimp only
      simp only [hn_im, hj_lt, ↓reduceIte]
      omega
    · dsimp only at hj_ge hj_lt
      have hn_r1 : ¬ (r + 1 < im) := by omega
      have hr_lt1 : r < im₁ := by omega
      rw [mem_bnDes_succ_iff, bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him,
        bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him]
      dsimp only
      simp only [hn_r1, hj_lt, hr_lt1, ↓reduceIte]
      by_cases hr_im : r < im
      · have hb :=
          (bnOneLine_bounds_of_mem_bnParabolicS_of_canonicalWord_le hu him
            (j := ⟨r, Nat.lt_of_succ_lt hjn⟩) hr_im).2
        simp only [hr_im, ↓reduceIte]
        omega
      · simp only [hr_im, ↓reduceIte]
        omega
  · rcases j with ⟨_ | r, hjn⟩
    · dsimp only at hj_ge
      have hn_im : ¬ (0 < im) := by omega
      have hn_im1 : ¬ (0 < im₁) := by omega
      rw [mem_bnDes_zero_iff, bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him]
      dsimp only
      simp only [hn_im, hn_im1, ↓reduceIte]
      omega
    · dsimp only at hj_ge
      have hn_r1_im : ¬ (r + 1 < im) := by omega
      have hn_r1_im1 : ¬ (r + 1 < im₁) := by omega
      rw [mem_bnDes_succ_iff, bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him,
        bnOneLine_mul_bnGenTau_pow_self hu him_le him₁n him]
      dsimp only
      simp only [hn_r1_im, hn_r1_im1, ↓reduceIte]
      have hr0 := hpos ⟨r, Nat.lt_of_succ_lt hjn⟩
      split_ifs <;> omega

/-- Exact finset difference formula for the left descent set of `u * τ_{im₁}^{im₁}` when
`u ∈ bnParabolicS n`, `im₁ ≤ n`, and every generator index in `bnCanonicalWord u` is at most
`im₁`: `bnDes (u * τ_{im₁}^{im₁}) = {0, 1, ..., im₁ - 1} \ bnDes u`. -/
theorem bnDes_mul_bnGenTau_pow_self_eq_sdiff {n im₁ : ℕ} {u : SignedPerm n}
    (hu : u ∈ bnParabolicS n) (him₁n : im₁ ≤ n)
    (him₁ : ∀ p ∈ bnCanonicalWord u, p.1 ≤ im₁) :
    bnDes (u * bnGenTau n im₁ ^ im₁) =
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < im₁) \ bnDes u := by
  obtain ⟨hlt, -, hge⟩ := mem_bnDes_mul_bnGenTau_pow_self hu le_rfl him₁n him₁
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : (j : ℕ) < im₁
  · simp only [hj, true_and, hlt j hj]
  · simp only [hj, false_and, iff_false]
    exact hge j (Nat.le_of_not_lt hj)

/-- Negative-exponent form of `bnDes_mul_bnGenTau_pow_self_eq_sdiff`: for `u ∈ bnParabolicS n`,
`im₁ ≤ n`, and every generator index in `bnCanonicalWord u` at most `im₁`,
`bnDes (u * τ_{im₁}^{-im₁}) = {0, 1, ..., im₁ - 1} \ bnDes u`. -/
theorem bnDes_mul_bnGenTau_zpow_neg_self_eq_sdiff {n im₁ : ℕ} {u : SignedPerm n}
    (hu : u ∈ bnParabolicS n) (him₁n : im₁ ≤ n)
    (him₁ : ∀ p ∈ bnCanonicalWord u, p.1 ≤ im₁) :
    bnDes (u * bnGenTau n im₁ ^ (-(im₁ : ℤ))) =
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < im₁) \ bnDes u := by
  rw [bnGenTau_zpow_neg_self him₁n, ← bnGenTau_pow_self him₁n]
  exact bnDes_mul_bnGenTau_pow_self_eq_sdiff hu him₁n him₁

/-! ### Worked descent examples for $v \cdot u$ and $u \cdot v$ -/

/-- Worked descent example for $\pi = v \cdot u$ in `SignedPerm 10`:
with $\pi = \tau_9^4 \cdot \tau_{10}^4$, $v = \tau_8^{-8}$, and
$u = \tau_8^{-8} \cdot \tau_9^4 \cdot \tau_{10}^4$, we have $\pi = v \cdot u$,
$u \in \dot{S}_{10}$, $u = [2, 3, 4, 5, 7, 8, 9, 10, 1, 6]$,
$\pi = [-2, -3, -4, -5, -7, -8, -9, -10, 1, 6]$, $\mathrm{des}(u) = \{8\}$, and
$\mathrm{des}(\pi) = \{0, 1, 2, 3, 4, 5, 6, 7\}$. -/
theorem bnDes_vu_example_ten :
    let π : SignedPerm 10 := bnGenTau 10 9 ^ (4 : ℤ) * bnGenTau 10 10 ^ (4 : ℤ)
    let v : SignedPerm 10 := bnGenTau 10 8 ^ (-8 : ℤ)
    let u : SignedPerm 10 :=
      bnGenTau 10 8 ^ (-8 : ℤ) * bnGenTau 10 9 ^ (4 : ℤ) * bnGenTau 10 10 ^ (4 : ℤ)
    π = v * u ∧
      u ∈ bnParabolicS 10 ∧
      List.ofFn (bnOneLine u) = [2, 3, 4, 5, 7, 8, 9, 10, 1, 6] ∧
      List.ofFn (bnOneLine π) = [-2, -3, -4, -5, -7, -8, -9, -10, 1, 6] ∧
      bnDes u = {⟨8, by decide⟩} ∧
      bnDes π = Finset.univ.filter (fun j : Fin 10 ↦ (j : ℕ) < 8) := by
  let π : SignedPerm 10 := bnGenTau 10 9 ^ (4 : ℤ) * bnGenTau 10 10 ^ (4 : ℤ)
  let v : SignedPerm 10 := bnGenTau 10 8 ^ (-8 : ℤ)
  let u : SignedPerm 10 :=
    bnGenTau 10 8 ^ (-8 : ℤ) * bnGenTau 10 9 ^ (4 : ℤ) * bnGenTau 10 10 ^ (4 : ℤ)
  have hπ_eq : π = v * u := by
    have hv2 : v * v = 1 := by
      dsimp only [v]
      rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) from rfl, bnGenTau_zpow_neg_self (by decide),
        SignedPerm.prefixNeg_mul_self]
    dsimp only [u, π]
    rw [mul_assoc v, ← mul_assoc v v, hv2, one_mul]
  set wu : List (ℕ × ℤ) := [(8, -8), (9, 4), (10, 4)]
  have hwu_can : IsBnCanonicalWord 10 wu := by rw [isBnCanonicalWord_iff]; decide
  have hwu_par : IsBnParabolicSWord 10 wu := by
    rw [isBnParabolicSWord_iff]
    refine ⟨⟨hwu_can, by simp [wu]⟩, by simp [wu], fun r hr1 hr ↦ ?_⟩
    rcases r with _ | _ | _ | r <;> simp [wu] at hr1 hr ⊢
  have heval_u : bnWordEval 10 wu = u := by simp [bnWordEval_def, wu, u, mul_assoc]
  have hu_mem : u ∈ bnParabolicS 10 :=
    heval_u ▸ bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hwu_par
  have hu_word : bnCanonicalWord u = wu := (eq_bnCanonicalWord_iff.mpr ⟨hwu_can, heval_u⟩).symm
  have hu_ofPerm : u = SignedPerm.permEmbedHom 10 (symGenT 10 9 ^ 4 * symGenT 10 10 ^ 4) := by
    have hev := bnWordEval_eq_ofPerm_symOGSWordProd hwu_par
    rw [heval_u] at hev
    simpa [wu, symOGSWordProd_def, bnToSymExp_def, mul_assoc] using hev
  have hfn_u : bnOneLine u = ![2, 3, 4, 5, 7, 8, 9, 10, 1, 6] := funext fun j ↦ by
    rw [hu_ofPerm, bnOneLine_ofPerm, symOneLine_mul,
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide)]
    fin_cases j <;> decide
  have hfn_π : bnOneLine π = ![-2, -3, -4, -5, -7, -8, -9, -10, 1, 6] := funext fun j ↦ by
    rw [hπ_eq]
    dsimp only [v]
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) from rfl,
      bnOneLine_bnGenTau_zpow_neg_self_mul (by decide) (by decide), hfn_u]
    fin_cases j <;> decide
  have hext_u : bnOneLineExt u = ![0, 2, 3, 4, 5, 7, 8, 9, 10, 1, 6] := funext fun i ↦ by
    rw [bnOneLineExt_def, hfn_u]
    fin_cases i <;> decide
  have hdes_u : bnDes u = {⟨8, by decide⟩} := by
    rw [bnDes_def, hext_u]; decide
  have hge_u : ∀ p ∈ bnCanonicalWord u, 8 ≤ p.1 := by
    rw [hu_word]; decide
  have hdes_π : bnDes π = Finset.univ.filter (fun j : Fin 10 ↦ (j : ℕ) < 8) := by
    rw [hπ_eq]
    dsimp only [v]
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) from rfl,
      bnDes_bnGenTau_zpow_neg_self_mul_of_ge (by decide) (by decide) hu_mem hge_u, hdes_u]
    decide
  exact ⟨hπ_eq, hu_mem, by rw [hfn_u]; decide, by rw [hfn_π]; decide, hdes_u, hdes_π⟩

/-- Worked descent example for $\pi = u \cdot v$ in `SignedPerm 5`:
with $u = \tau_3^{-1} \cdot \tau_4^{-2} \cdot \tau_5^3$, $v = \tau_5^{-5}$, and $\pi = u \cdot v$,
we have $u \in \dot{S}_5$, $u = [1, 3, 5, 4, 2]$, $\pi = [-1, -3, -5, -4, -2]$,
$\mathrm{des}(u) = \{3, 4\}$, $\mathrm{des}(v) = \{0, 1, 2, 3, 4\}$, and
$\mathrm{des}(\pi) = \{0, 1, 2\}$. -/
theorem bnDes_uv_example_five :
    let u : SignedPerm 5 :=
      bnGenTau 5 3 ^ (-1 : ℤ) * bnGenTau 5 4 ^ (-2 : ℤ) * bnGenTau 5 5 ^ (3 : ℤ)
    let v : SignedPerm 5 := bnGenTau 5 5 ^ (-5 : ℤ)
    let π : SignedPerm 5 := u * v
    u ∈ bnParabolicS 5 ∧
      List.ofFn (bnOneLine u) = [1, 3, 5, 4, 2] ∧
      List.ofFn (bnOneLine π) = [-1, -3, -5, -4, -2] ∧
      bnDes u = {⟨3, by decide⟩, ⟨4, by decide⟩} ∧
      bnDes v = Finset.univ ∧
      bnDes π = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  let u : SignedPerm 5 :=
    bnGenTau 5 3 ^ (-1 : ℤ) * bnGenTau 5 4 ^ (-2 : ℤ) * bnGenTau 5 5 ^ (3 : ℤ)
  let v : SignedPerm 5 := bnGenTau 5 5 ^ (-5 : ℤ)
  let π : SignedPerm 5 := u * v
  set wu : List (ℕ × ℤ) := [(3, -1), (4, -2), (5, 3)]
  have hwu_can : IsBnCanonicalWord 5 wu := by rw [isBnCanonicalWord_iff]; decide
  have hwu_par : IsBnParabolicSWord 5 wu := by
    rw [isBnParabolicSWord_iff]
    refine ⟨⟨hwu_can, by simp [wu]⟩, by simp [wu], fun r hr1 hr ↦ ?_⟩
    rcases r with _ | _ | _ | r <;> simp [wu] at hr1 hr ⊢
  have heval_u : bnWordEval 5 wu = u := by simp [bnWordEval_def, wu, u, mul_assoc]
  have hu_mem : u ∈ bnParabolicS 5 :=
    heval_u ▸ bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hwu_par
  have hu_word : bnCanonicalWord u = wu := (eq_bnCanonicalWord_iff.mpr ⟨hwu_can, heval_u⟩).symm
  have hu_ofPerm : u = SignedPerm.permEmbedHom 5
      (symGenT 5 3 ^ 2 * symGenT 5 4 ^ 2 * symGenT 5 5 ^ 3) := by
    have hev := bnWordEval_eq_ofPerm_symOGSWordProd hwu_par
    rw [heval_u] at hev
    simpa [wu, symOGSWordProd_def, bnToSymExp_def, mul_assoc] using hev
  have hfn_u : bnOneLine u = ![1, 3, 5, 4, 2] := funext fun j ↦ by
    rw [hu_ofPerm, bnOneLine_ofPerm, symOneLine_mul, symOneLine_mul,
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide),
      symOneLine_symGenT_pow (by decide) (by decide) (by decide)]
    fin_cases j <;> decide
  have him_u : ∀ p ∈ bnCanonicalWord u, p.1 ≤ 5 := by
    rw [hu_word]; decide
  have hv_eq : v = bnGenTau 5 5 ^ 5 := by
    dsimp only [v]
    rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, bnGenTau_zpow_neg_self le_rfl,
      bnGenTau_pow_self le_rfl]
  have hfn_π : bnOneLine π = ![-1, -3, -5, -4, -2] := funext fun j ↦ by
    dsimp only [π]
    rw [hv_eq, bnOneLine_mul_bnGenTau_pow_self hu_mem le_rfl le_rfl him_u, hfn_u]
    fin_cases j <;> decide
  have hext_u : bnOneLineExt u = ![0, 1, 3, 5, 4, 2] := funext fun i ↦ by
    rw [bnOneLineExt_def, hfn_u]
    fin_cases i <;> decide
  have hdes_u : bnDes u = {⟨3, by decide⟩, ⟨4, by decide⟩} := by
    rw [bnDes_def, hext_u]; decide
  have hdes_v : bnDes v = Finset.univ := by
    dsimp only [v]
    rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl,
      bnDes_bnGenTau_zpow_neg_self (n := 5) (k := 5) (by decide) le_rfl]
    decide
  have hdes_π : bnDes π = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    dsimp only [π, v]
    rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl,
      bnDes_mul_bnGenTau_zpow_neg_self_eq_sdiff hu_mem le_rfl him_u, hdes_u]
    decide
  exact ⟨hu_mem, by rw [hfn_u]; decide, by rw [hfn_π]; decide, hdes_u, hdes_v, hdes_π⟩

end Papers.arxiv_2205_00596
