module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.FatShatteringApplications

/-!
# High-Dimensional $\ell_s$-Simplex and Euclidean Lower Bounds
(`arXiv:2205.03728v1`, Section 3 Part 4 & Appendix G)

Formalizes the $\ell_s$-constrained simplex $\mathcal{D}_s$, its exact Shtarkov supremum
evaluation, the minimax regret lower bound (Theorem 6 `\label{th7}` / Equation (13)
`\label{eq-th7}`), and the matching high-dimensional Euclidean lower bound on
$\mathcal{H}_{\mathrm{abs}}(d) = \{\mathbf{x} \mapsto |\langle \mathbf{w}, \mathbf{x} \rangle| :
\mathbf{w} \in \mathcal{B}_2^d(1)\}$ from Section 3 and Appendix G of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- `Papers.«arxiv-2205.03728».l_sSimplex`: the $\ell_s$-constrained simplex
  $\mathcal{D}_s = \{\mathbf{p} \in [0, 1]^T : \sum_{t=1}^T p_t^s \le 1\}$.
- `Papers.«arxiv-2205.03728».shtarkov_l_sSimplex_iSup_eq`: exact evaluation
  $\sup_{\mathbf{p} \in \mathcal{D}_s} p(y^T) = k^{-k/s}$ for $k = |\{t : y_t = 1\}| \ge 1$
  (and $1$ for $k = 0$).
- `Papers.«arxiv-2205.03728».th7_l_sSimplex_seqRegret_ge`: Theorem 6 (`\label{th7}`),
  $r_T^a(\mathcal{D}_s) \ge r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s e} T^{s / (s + 1)} -
  \frac{s + 1}{s}$.
- `Papers.«arxiv-2205.03728».absLinear_highDim_seqRegret_ge`: high-dimensional Euclidean lower
  bound $r_T^a(\mathcal{H}_{\mathrm{abs}}(d)) \ge r_T^*(\mathcal{H}_{\mathrm{abs}}(d)) \ge
  \frac{3}{2e} T^{2/3} - \frac{3}{2}$ for $d \ge T$.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{th7}` / `\label{eq-th7}` (lines 1042–1065 & Appendix G lines 1645–1678):
    `l_sSimplex`, `shtarkov_l_sSimplex_iSup_eq`, `th7_l_sSimplex_seqRegret_ge`,
    `absLinear_highDim_seqRegret_ge`.

## Formalization notes

- See `README.md#formalization-notes` and `Papers/arxiv-2205.03728/ErrataCounterexamples.lean`
  for the integer-rounding correction $-\frac{s+1}{s}$ to Appendix G line 1675.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### High-Dimensional $\ell_s$-Simplex and Euclidean Lower Bounds (Theorem 6 `\label{th7}`) -/

/-- The $\ell_s$-constrained simplex $\mathcal{D}_s = \{\mathbf{p} \in [0, 1]^T :
\sum_{t=1}^T p_t^s \le 1\}$ from Theorem 6 (`\label{th7}`, line 1045). -/
@[expose] def l_sSimplex (T : ℕ) (s : ℝ) : Set (Fin T → ℝ) :=
  {p | (∀ t : Fin T, p t ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ t : Fin T, (p t) ^ s ≤ 1}

lemma l_sSimplex_def (T : ℕ) (s : ℝ) :
    l_sSimplex T s =
      {p | (∀ t : Fin T, p t ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ t : Fin T, (p t) ^ s ≤ 1} := rfl

private lemma zero_mem_l_sSimplex (T : ℕ) {s : ℝ} (hs : 0 < s) :
    (0 : Fin T → ℝ) ∈ l_sSimplex T s :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [Real.zero_rpow hs.ne']⟩

/-- Exact Shtarkov term evaluation over $\mathcal{D}_s$ (Appendix G lines 1650–1664): for any
$y^T \in \{0, 1\}^T$ with $k = |\{t : y_t = 1\}|$,
$$\sup_{\mathbf{p} \in \mathcal{D}_s} p(y^T) = \begin{cases} 1 & k = 0, \\ k^{-k/s} & k \ge 1.
\end{cases}$$ -/
theorem shtarkov_l_sSimplex_iSup_eq {T : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin T → Bool) :
    let k := (Finset.univ.filter (fun t : Fin T ↦ y t = true)).card
    (⨆ p : l_sSimplex T s, seqProb p.1 y) =
      if k = 0 then 1 else (k : ℝ) ^ (-(k : ℝ) / s) := by
  have : Nonempty (l_sSimplex T s) := ⟨⟨0, zero_mem_l_sSimplex T hs⟩⟩
  let I := Finset.univ.filter (fun t : Fin T ↦ y t = true)
  let k := I.card
  change (⨆ p : l_sSimplex T s, seqProb p.1 y) = if k = 0 then 1 else (k : ℝ) ^ (-(k : ℝ) / s)
  have hBdd : BddAbove (Set.range fun p : l_sSimplex T s ↦ seqProb p.1 y) :=
    ⟨1, Set.forall_mem_range.2 fun p ↦ seqProb_le_one p.2.1 y⟩
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    refine le_antisymm (ciSup_le fun p ↦ seqProb_le_one p.2.1 y) ?_
    have hZeroProb : seqProb (0 : Fin T → ℝ) y = 1 := by
      rw [seqProb_def]; refine Finset.prod_eq_one fun t _ ↦ ?_
      have hNotTrue : y t ≠ true := fun ht ↦ by
        have : 0 < k := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
        omega
      simp [Bool.eq_false_iff.mpr hNotTrue]
    exact hZeroProb ▸ le_ciSup hBdd ⟨0, zero_mem_l_sSimplex T hs⟩
  · simp only [hk, ↓reduceIte]
    have hkPosNat : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr hkPosNat
    have hkGe1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hkPosNat
    let r : ℝ := (k : ℝ) ^ (-1 / s)
    have hrPos : 0 < r := Real.rpow_pos_of_pos hkPos _
    have hrLe1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hkGe1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le)
    have hrPowS : r ^ s = (k : ℝ)⁻¹ := by
      dsimp [r]; rw [← Real.rpow_mul hkPos.le, show (-1 / s) * s = -1 by field_simp [hs.ne'],
        Real.rpow_neg_one]
    have hrPowK : r ^ k = (k : ℝ) ^ (-(k : ℝ) / s) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hkPos.le]; congr 1; ring
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun p ↦ ?_
      by_cases hAnyZero : ∃ i ∈ I, p.1 i = 0
      · obtain ⟨i₀, hi₀I, hi₀0⟩ := hAnyZero
        have hyi₀ : y i₀ = true := (Finset.mem_filter.mp hi₀I).2
        rw [seqProb_def, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hyi₀, hi₀0])]
        positivity
      · push Not at hAnyZero
        have hPosI : ∀ i ∈ I, 0 < p.1 i := fun i hi ↦
          lt_of_le_of_ne (p.2.1 i).1 (Ne.symm (hAnyZero i hi))
        have hSeqLeProd : seqProb p.1 y ≤ ∏ i ∈ I, p.1 i := by
          rw [seqProb_def, ← Finset.prod_sdiff (Finset.subset_univ I)]
          have hS : (∏ t ∈ I, bernProb (p.1 t) (y t)) = ∏ i ∈ I, p.1 i :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hyi : y i = true := (Finset.mem_filter.mp hi).2; simp [hyi]
          have hSc : (∏ t ∈ Finset.univ \ I, bernProb (p.1 t) (y t)) ≤ 1 := by
            induction (Finset.univ \ I) using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact le_trans
                (mul_le_mul_of_nonneg_left ih (bernProb_nonneg (p.2.1 a) (y a)))
                (by simpa using bernProb_le_one (p.2.1 a) (y a))
          rw [hS]; nlinarith [Finset.prod_nonneg (s := I) fun i hi ↦ (hPosI i hi).le]
        have hLogSumLe : ∑ i ∈ I, Real.log (p.1 i / r) ≤ 0 := by
          have hTerm : ∀ i ∈ I, s * Real.log (p.1 i / r) ≤ (p.1 i / r) ^ s - 1 := by
            intro i hi
            have hQuotPos : 0 < p.1 i / r := div_pos (hPosI i hi) hrPos
            rw [← Real.log_rpow hQuotPos s]
            exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQuotPos s)
          have hPowDiv : ∀ i ∈ I, (p.1 i / r) ^ s = (p.1 i) ^ s / r ^ s := fun i hi ↦
            Real.div_rpow (hPosI i hi).le hrPos.le s
          have hSum : s * ∑ i ∈ I, Real.log (p.1 i / r) ≤ 0 := by
            calc
              s * ∑ i ∈ I, Real.log (p.1 i / r) =
                  ∑ i ∈ I, s * Real.log (p.1 i / r) := Finset.mul_sum _ _ _
              _ ≤ ∑ i ∈ I, ((p.1 i / r) ^ s - 1) := Finset.sum_le_sum hTerm
              _ = (∑ i ∈ I, (p.1 i) ^ s) / r ^ s - (k : ℝ) := by
                rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hPowDiv, Finset.sum_div,
                  Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ 1 / (k : ℝ)⁻¹ - (k : ℝ) := by
                have hSubSum : ∑ i ∈ I, (p.1 i) ^ s ≤ 1 :=
                  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
                    (fun t _ _ ↦ Real.rpow_nonneg (p.2.1 t).1 s)) p.2.2
                rw [hrPowS]; linarith [div_le_div_of_nonneg_right hSubSum (inv_nonneg.mpr hkPos.le)]
              _ = 0 := by rw [one_div, inv_inv, sub_self]
          exact nonpos_of_mul_nonpos_right hSum hs
        have hProdPos : 0 < ∏ i ∈ I, p.1 i := Finset.prod_pos hPosI
        have hLogProd : Real.log (∏ i ∈ I, p.1 i) ≤ Real.log ((k : ℝ) ^ (-(k : ℝ) / s)) := by
          rw [← hrPowK, Real.log_prod fun i hi ↦ (hPosI i hi).ne', Real.log_pow]
          have hLogDiv : ∀ i ∈ I, Real.log (p.1 i / r) = Real.log (p.1 i) - Real.log r :=
            fun i hi ↦ Real.log_div (hPosI i hi).ne' hrPos.ne'
          have hDiffLog : ∑ i ∈ I, Real.log (p.1 i / r) =
              (∑ i ∈ I, Real.log (p.1 i)) - (k : ℝ) * Real.log r := by
            rw [Finset.sum_congr rfl hLogDiv, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul]
          linarith
        exact le_trans hSeqLeProd ((Real.log_le_log_iff hProdPos (by positivity)).mp hLogProd)
    · let pStar : Fin T → ℝ := fun t ↦ if y t = true then r else 0
      have hpStarMem : pStar ∈ l_sSimplex T s := by
        refine ⟨fun t ↦ ?_, ?_⟩
        · dsimp [pStar]; split_ifs
          · exact ⟨hrPos.le, hrLe1⟩
          · exact ⟨le_rfl, zero_le_one⟩
        · rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
          have hS : (∑ t ∈ I, (pStar t) ^ s) = (k : ℝ) * (k : ℝ)⁻¹ := by
            have hEq : ∀ t ∈ I, (pStar t) ^ s = r ^ s := fun t ht ↦ by
              have hyt : y t = true := (Finset.mem_filter.mp ht).2; simp [pStar, hyt]
            rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, hrPowS]
          have hSc : (∑ t ∈ Finset.univ \ I, (pStar t) ^ s) = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            have hNt : y t ≠ true := fun hyt ↦
              (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hyt⟩)
            simp [pStar, hNt, Real.zero_rpow hs.ne']
          rw [hS, hSc, add_zero, mul_inv_cancel₀ hkPos.ne']
      have hStarProb : seqProb pStar y = (k : ℝ) ^ (-(k : ℝ) / s) := by
        rw [seqProb_def, ← Finset.prod_sdiff (Finset.subset_univ I), ← hrPowK]
        have hS : (∏ t ∈ I, bernProb (pStar t) (y t)) = r ^ k := by
          have hEq : ∀ t ∈ I, bernProb (pStar t) (y t) = r := fun t ht ↦ by
            have hyt : y t = true := (Finset.mem_filter.mp ht).2; simp [pStar, hyt]
          rw [Finset.prod_congr rfl hEq, Finset.prod_const]
        have hSc : (∏ t ∈ Finset.univ \ I, bernProb (pStar t) (y t)) = 1 := by
          refine Finset.prod_eq_one fun t ht ↦ ?_
          have hNt : y t ≠ true := fun hyt ↦
            (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hyt⟩)
          simp [pStar, hNt]
        rw [hS, hSc, one_mul]
      exact hStarProb ▸ le_ciSup hBdd ⟨pStar, hpStarMem⟩

private lemma choose_ge_div_pow {T k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    ((T : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose T k : ℝ) := by
  have hFactorial : ((T : ℝ) / (k : ℝ)) ^ k * (k.factorial : ℝ) ≤
      (Nat.choose T k : ℝ) * (k.factorial : ℝ) := by
    have hNat : (Nat.choose T k * k.factorial : ℝ) = (Nat.descFactorial T k : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose T k).symm
    rw [hNat]; clear hNat
    induction k generalizing T with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · simp
      · obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
        rw [Nat.succ_descFactorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        have hStep : ((T' + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ ((T' : ℝ) / (r : ℝ)) := by
          have hrPos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
          rw [div_le_div_iff₀ (by positivity) hrPos]
          have hLe : (r : ℝ) ≤ (T' : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast; nlinarith
        have hPow : (((T' + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) ≤
            (((T' + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (((T' : ℝ) / (r : ℝ)) ^ r) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hStep r) (by positivity)
        calc
          (((T' + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) *
              (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) ≤
              ((((T' + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (((T' : ℝ) / (r : ℝ)) ^ r)) *
                (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hPow (by positivity)
          _ = ((T' + 1 : ℕ) : ℝ) * ((((T' : ℝ) / (r : ℝ)) ^ r) * (r.factorial : ℝ)) := by
            field_simp [show ((r + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          _ ≤ ((T' + 1 : ℕ) : ℝ) * (Nat.descFactorial T' r : ℝ) :=
            mul_le_mul_of_nonneg_left (ih hr1 (by omega : r ≤ T')) (by positivity)
  exact le_of_mul_le_mul_right hFactorial (Nat.cast_pos.mpr (Nat.factorial_pos k))

/-- Theorem 6 (`\label{th7}` / `\label{eq-th7}`, lines 1042–1052 & Appendix G lines 1645–1678):
for any $s > 0$ and horizon $T$, the $\ell_s$-simplex class $\mathcal{D}_s$ satisfies
$$r_T^a(\mathcal{D}_s) \ge r_T^*(\mathcal{D}_s) \ge
\frac{s + 1}{s e} T^{s/(s+1)} - \frac{s + 1}{s}.$$ -/
theorem th7_l_sSimplex_seqRegret_ge (T : ℕ) {s : ℝ} (hs : 0 < s) :
    ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s ≤
      fixedDesignRegret T (l_sSimplex T s) ∧
    fixedDesignRegret T (l_sSimplex T s) ≤ seqRegret T (l_sSimplex T s) := by
  rcases Nat.eq_zero_or_pos T with rfl | hTPosNat
  · have hZero : (0 : ℝ) ^ (s / (s + 1)) = 0 :=
      Real.zero_rpow (div_ne_zero hs.ne' (by linarith))
    have hNonpos : ((s + 1) / (s * Real.exp 1)) * ((0 : ℕ) : ℝ) ^ (s / (s + 1)) -
        (s + 1) / s ≤ 0 := by
      simp only [Nat.cast_zero, hZero, mul_zero, zero_sub]
      have : 0 ≤ (s + 1) / s := by positivity
      linarith
    have : Nonempty (l_sSimplex 0 s) := ⟨⟨0, zero_mem_l_sSimplex 0 hs⟩⟩
    have hFD0 : fixedDesignRegret 0 (l_sSimplex 0 s) = 0 := by
      rw [fixedDesignRegret_eq_iSup_log_shtarkovSum (fun _ hp t ↦ (l_sSimplex_def 0 s ▸ hp).1 t),
        ciSup_unique]
      change Real.log (∑ y : Fin 0 → Bool, ⨆ h : l_sSimplex 0 s, expertProb h.1 default y) = 0
      simp [expertProb_def, seqProb_def]
    have hSeq0 : seqRegret 0 (l_sSimplex 0 s) = 0 := by
      rw [seqRegret_def]
      change Real.log (⨆ h : l_sSimplex 0 s, expertProb h.1 Fin.elim0 Fin.elim0) = 0
      simp [expertProb_def, seqProb_def]
    rw [hFD0, hSeq0]; exact ⟨hNonpos, le_rfl⟩
  · have : Nonempty (Fin T) := ⟨⟨0, hTPosNat⟩⟩
    have hDNe : (l_sSimplex T s).Nonempty := ⟨0, zero_mem_l_sSimplex T hs⟩
    have hDBound : ∀ p ∈ l_sSimplex T s, ∀ t : Fin T, p t ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ hp t ↦ hp.1 t
    refine ⟨?_, fixedDesignRegret_le_seqRegret hDNe hDBound⟩
    let k := Nat.floor ((T : ℝ) ^ (s / (s + 1)) / Real.exp 1)
    have hFloorLe : (k : ℝ) ≤ (T : ℝ) ^ (s / (s + 1)) / Real.exp 1 := Nat.floor_le (by positivity)
    have hTGe1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hTPosNat
    have hkLeT : k ≤ T := by
      have hDivLe : (T : ℝ) ^ (s / (s + 1)) / Real.exp 1 ≤ (T : ℝ) ^ (s / (s + 1)) :=
        div_le_self (by positivity) (Real.one_le_exp zero_le_one)
      have hPowLeT : (T : ℝ) ^ (s / (s + 1)) ≤ (T : ℝ) := by
        calc
          (T : ℝ) ^ (s / (s + 1)) ≤ (T : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hTGe1
              ((div_le_one (by linarith : (0 : ℝ) < s + 1)).mpr (by linarith))
          _ = (T : ℝ) := Real.rpow_one _
      exact_mod_cast le_trans (le_trans hFloorLe hDivLe) hPowLeT
    have hShtarkovTerm :
        (Nat.choose T k : ℝ) * (if k = 0 then (1 : ℝ) else (k : ℝ) ^ (-(k : ℝ) / s)) ≤
          shtarkovSum T (l_sSimplex T s) id := by
      let Fiber := (Finset.univ : Finset (Fin T → Bool)).filter (fun y ↦
        (Finset.univ.filter (fun t : Fin T ↦ y t = true)).card = k)
      have hFiberCard : Fiber.card = Nat.choose T k := by
        let e : {y : Fin T → Bool //
            (Finset.univ.filter (fun t : Fin T ↦ y t = true)).card = k} ≃
            {S : Finset (Fin T) // S.card = k} :=
          { toFun := fun y ↦ ⟨Finset.univ.filter (fun t ↦ y.1 t = true), y.2⟩
            invFun := fun S ↦ ⟨fun t ↦ decide (t ∈ S.1), by convert S.2 using 2; ext t; simp⟩
            left_inv := fun y ↦ by ext t; rcases y with ⟨y, _⟩; cases y t <;> simp
            right_inv := fun S ↦ by ext t; simp }
        let e2 : {S : Finset (Fin T) // S.card = k} ≃
            {S : Finset (Fin T) // S ∈ (Finset.univ : Finset (Fin T)).powersetCard k} :=
          { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
            invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_congr e2,
          Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hTermNonneg : ∀ y : Fin T → Bool, 0 ≤ ⨆ p : l_sSimplex T s, seqProb p.1 y := fun y ↦
        le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun p : l_sSimplex T s ↦ seqProb_le_one p.2.1 y⟩
          ⟨0, zero_mem_l_sSimplex T hs⟩ (seqProb_nonneg (hDBound 0 (zero_mem_l_sSimplex T hs)) y)
      calc
        (Nat.choose T k : ℝ) * (if k = 0 then (1 : ℝ) else (k : ℝ) ^ (-(k : ℝ) / s)) =
            ∑ _ ∈ Fiber, (if k = 0 then (1 : ℝ) else (k : ℝ) ^ (-(k : ℝ) / s)) := by
          rw [Finset.sum_const, hFiberCard, nsmul_eq_mul]
        _ = ∑ y ∈ Fiber, (⨆ p : l_sSimplex T s, seqProb p.1 y) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [shtarkov_l_sSimplex_iSup_eq hs y]; simp [(Finset.mem_filter.mp hy).2]
        _ ≤ ∑ y : Fin T → Bool, ⨆ p : l_sSimplex T s, seqProb p.1 y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fiber)
            (fun y _ _ ↦ hTermNonneg y)
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · have hFloorLt : (T : ℝ) ^ (s / (s + 1)) / Real.exp 1 < 1 := by
        have := Nat.lt_floor_add_one ((T : ℝ) ^ (s / (s + 1)) / Real.exp 1)
        have hKCast : (k : ℝ) = 0 := by exact_mod_cast hk0
        linarith
      have hLhsNonpos :
          ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s ≤ 0 := by
        have h1 : (T : ℝ) ^ (s / (s + 1)) < Real.exp 1 := (div_lt_one (Real.exp_pos 1)).mp hFloorLt
        have h2 := mul_le_mul_of_nonneg_left h1.le
          (show 0 ≤ (s + 1) / (s * Real.exp 1) by positivity)
        have h3 : ((s + 1) / (s * Real.exp 1)) * Real.exp 1 = (s + 1) / s := by
          field_simp [hs.ne', (Real.exp_pos 1).ne']
        linarith
      have hShtarkovGe1 : (1 : ℝ) ≤ shtarkovSum T (l_sSimplex T s) id := by
        simpa [hk0] using hShtarkovTerm
      calc
        ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s ≤ 0 := hLhsNonpos
        _ = Real.log 1 := Real.log_one.symm
        _ ≤ Real.log (shtarkovSum T (l_sSimplex T s) id) :=
          Real.log_le_log zero_lt_one hShtarkovGe1
        _ ≤ fixedDesignRegret T (l_sSimplex T s) :=
          log_shtarkovSum_le_fixedDesignRegret hDBound id
    · have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr hTPosNat
      have hBaseGeExp : Real.exp ((s + 1) / s) ≤ (T : ℝ) * (k : ℝ) ^ (-(s + 1) / s) := by
        have hKPowGe :
            ((T : ℝ) ^ (s / (s + 1)) / Real.exp 1) ^ (-(s + 1) / s) ≤
              (k : ℝ) ^ (-(s + 1) / s) :=
          Real.rpow_le_rpow_of_nonpos hkPos hFloorLe
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
        have hDivPow :
            ((T : ℝ) ^ (s / (s + 1)) / Real.exp 1) ^ (-(s + 1) / s) =
              (T : ℝ)⁻¹ * Real.exp ((s + 1) / s) := by
          rw [Real.div_rpow (by positivity) (Real.exp_pos 1).le,
            ← Real.rpow_mul (by positivity),
            show (s / (s + 1)) * (-(s + 1) / s) = -1 by
              field_simp [hs.ne', show s + 1 ≠ 0 by linarith],
            Real.rpow_neg_one, ← Real.exp_mul, one_mul, div_eq_mul_inv,
            ← Real.exp_neg, neg_div, neg_neg]
        calc
          Real.exp ((s + 1) / s) = (T : ℝ) * ((T : ℝ)⁻¹ * Real.exp ((s + 1) / s)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hTPos.ne', one_mul]
          _ = (T : ℝ) * ((T : ℝ) ^ (s / (s + 1)) / Real.exp 1) ^ (-(s + 1) / s) := by rw [hDivPow]
          _ ≤ (T : ℝ) * (k : ℝ) ^ (-(s + 1) / s) :=
            mul_le_mul_of_nonneg_left hKPowGe hTPos.le
      have hProdGeExp : Real.exp ((k : ℝ) * ((s + 1) / s)) ≤
          (Nat.choose T k : ℝ) * (k : ℝ) ^ (-(k : ℝ) / s) := by
        calc
          Real.exp ((k : ℝ) * ((s + 1) / s)) = (Real.exp ((s + 1) / s)) ^ k := by
            rw [← Real.exp_nat_mul, mul_comm]
          _ ≤ ((T : ℝ) * (k : ℝ) ^ (-(s + 1) / s)) ^ k :=
            pow_le_pow_left₀ (Real.exp_pos _).le hBaseGeExp k
          _ = ((T : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ (-(k : ℝ) / s) := by
            rw [mul_pow, div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-(s + 1) / s)) k,
              ← Real.rpow_mul hkPos.le, ← Real.rpow_natCast (k : ℝ) k,
              div_eq_mul_inv ((T : ℝ) ^ k), ← Real.rpow_neg hkPos.le, mul_assoc,
              ← Real.rpow_add hkPos]
            congr 2; field_simp [hs.ne']; ring
          _ ≤ (Nat.choose T k : ℝ) * (k : ℝ) ^ (-(k : ℝ) / s) :=
            mul_le_mul_of_nonneg_right (choose_ge_div_pow hk1 hkLeT) (by positivity)
      have hShtarkovGe : Real.exp ((k : ℝ) * ((s + 1) / s)) ≤
          shtarkovSum T (l_sSimplex T s) id := by
        have hTerm := hShtarkovTerm
        simp only [show k ≠ 0 by omega, ↓reduceIte] at hTerm
        exact le_trans hProdGeExp hTerm
      have hFloorGt : (T : ℝ) ^ (s / (s + 1)) / Real.exp 1 - 1 ≤ (k : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hLinGe : ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s ≤
          (k : ℝ) * ((s + 1) / s) := by
        have hMul := mul_le_mul_of_nonneg_right hFloorGt (by positivity : 0 ≤ (s + 1) / s)
        have hEq : ((T : ℝ) ^ (s / (s + 1)) / Real.exp 1 - 1) * ((s + 1) / s) =
            ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s := by ring
        linarith
      calc
        ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s ≤
            (k : ℝ) * ((s + 1) / s) := hLinGe
        _ = Real.log (Real.exp ((k : ℝ) * ((s + 1) / s))) := (Real.log_exp _).symm
        _ ≤ Real.log (shtarkovSum T (l_sSimplex T s) id) :=
          Real.log_le_log (Real.exp_pos _) hShtarkovGe
        _ ≤ fixedDesignRegret T (l_sSimplex T s) :=
          log_shtarkovSum_le_fixedDesignRegret hDBound id

/-- Matching high-dimensional Euclidean lower bound (lines 1054–1065): for $d \ge T$, the class
$\mathcal{H}_{\mathrm{abs}}(d) = \{\mathbf{x} \mapsto |\langle \mathbf{w}, \mathbf{x} \rangle| :
\mathbf{w} \in \mathcal{B}_2^d(1)\}$ on the unit Euclidean ball $\mathcal{B}_2^d(1)$ embeds
$\mathcal{D}_2$ along the first $T$ standard basis vectors and satisfies
$$r_T^a(\mathcal{H}_{\mathrm{abs}}(d)) \ge r_T^*(\mathcal{H}_{\mathrm{abs}}(d)) \ge
\frac{3}{2e} T^{2/3} - \frac{3}{2}.$$ -/
theorem absLinear_highDim_seqRegret_ge {d T : ℕ} (hTd : T ≤ d) :
    (3 / (2 * Real.exp 1)) * (T : ℝ) ^ (2 / 3 : ℝ) - 3 / 2 ≤
      fixedDesignRegret T (absLinearClass d) ∧
    fixedDesignRegret T (absLinearClass d) ≤ seqRegret T (absLinearClass d) := by
  have hH_bound : ∀ h ∈ absLinearClass d, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ hh x ↦ absLinearClass_mem_Icc d hh x
  have hH_ne : (absLinearClass d).Nonempty := ⟨_, 0, by simp, rfl⟩
  let eVec : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦
    EuclideanSpace.single ⟨t.1, Nat.lt_of_lt_of_le t.2 hTd⟩ 1
  have heMem : ∀ t : Fin T, eVec t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro t; simp only [Metric.mem_closedBall, dist_zero_right]
    have hSq : ‖eVec t‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; simp [eVec]
    nlinarith [norm_nonneg (eVec t)]
  let e : Fin T → Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun t ↦ ⟨eVec t, heMem t⟩
  have : Nonempty (l_sSimplex T 2) := ⟨⟨0, zero_mem_l_sSimplex T (by norm_num)⟩⟩
  have hDBound : ∀ p ∈ l_sSimplex T 2, ∀ t : Fin T, p t ∈ Set.Icc (0 : ℝ) 1 := fun _ hp t ↦ hp.1 t
  have hShtarkovEmb : ∀ x : Fin T → Fin T,
      shtarkovSum T (l_sSimplex T 2) x ≤ shtarkovSum T (absLinearClass d) (fun t ↦ e (x t)) := by
    intro x
    change (∑ y : Fin T → Bool, ⨆ p : l_sSimplex T 2, seqProb (fun t ↦ p.1 (x t)) y) ≤
      ∑ y : Fin T → Bool, ⨆ h : absLinearClass d, expertProb h.1 (fun t ↦ e (x t)) y
    refine Finset.sum_le_sum fun y _ ↦ ciSup_le fun p ↦ ?_
    let w : EuclideanSpace ℝ (Fin d) := ∑ t : Fin T, (p.1 t) • eVec t
    have hwInner : ∀ t : Fin T, @inner ℝ _ _ w (eVec t) = p.1 t := by
      intro t; dsimp [w, eVec]; rw [sum_inner, Finset.sum_eq_single t]
      · simp [inner_smul_left]
      · intro s _ hst
        have hNe : (⟨t.1, Nat.lt_of_lt_of_le t.2 hTd⟩ : Fin d) ≠
            ⟨s.1, Nat.lt_of_lt_of_le s.2 hTd⟩ := fun h ↦ hst (Fin.ext (Fin.mk.inj h)).symm
        simp [inner_smul_left, EuclideanSpace.inner_single_left, hNe]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    have hwMem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hNormSq : ‖w‖ ^ 2 ≤ 1 := by
        calc
          ‖w‖ ^ 2 = @inner ℝ _ _ w w := (real_inner_self_eq_norm_sq w).symm
          _ = ∑ t : Fin T, (p.1 t) * @inner ℝ _ _ w (eVec t) := by
            dsimp [w]; rw [inner_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_right, real_inner_comm]
          _ = ∑ t : Fin T, (p.1 t) ^ (2 : ℝ) :=
            Finset.sum_congr rfl fun t _ ↦ by rw [hwInner t, Real.rpow_two]; ring
          _ ≤ 1 := p.2.2
      nlinarith [norm_nonneg w]
    let h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun z ↦ |@inner ℝ _ _ w z.1|
    have hProbEq : seqProb (fun t ↦ p.1 (x t)) y = expertProb h (fun t ↦ e (x t)) y := by
      rw [expertProb_def, seqProb_def]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hVal : h (e (x t)) = p.1 (x t) := by
        dsimp [h, e]; rw [hwInner (x t), abs_of_nonneg (p.2.1 (x t)).1]
      change bernProb (p.1 (x t)) (y t) = bernProb (h (e (x t))) (y t); rw [hVal]
    rw [hProbEq]
    have hhMem : h ∈ absLinearClass d := by rw [absLinearClass_def]; exact ⟨w, hwMem, rfl⟩
    exact le_ciSup (bddAbove_expertProb hH_bound (fun t ↦ e (x t)) y) ⟨h, hhMem⟩
  have hShtarkovPos : ∀ x : Fin T → Fin T, 0 < shtarkovSum T (l_sSimplex T 2) x := by
    intro x
    have hZeroProb : 0 < seqProb (fun t ↦ (0 : Fin T → ℝ) (x t)) (fun _ ↦ false) := by
      rw [seqProb_def]; exact Finset.prod_pos fun _ _ ↦ by simp
    have hTermPos : 0 < ⨆ p : l_sSimplex T 2, seqProb (fun t ↦ p.1 (x t)) (fun _ ↦ false) :=
      lt_of_lt_of_le hZeroProb
        (le_ciSup_of_le
          ⟨1, Set.forall_mem_range.2 fun p : l_sSimplex T 2 ↦
            seqProb_le_one (fun t ↦ p.2.1 (x t)) _⟩
          (⟨0, zero_mem_l_sSimplex T (by norm_num)⟩ : l_sSimplex T 2) le_rfl)
    have hTermNonneg : ∀ y : Fin T → Bool,
        0 ≤ ⨆ p : l_sSimplex T 2, seqProb (fun t ↦ p.1 (x t)) y := fun y ↦
      le_ciSup_of_le
        ⟨1, Set.forall_mem_range.2 fun p : l_sSimplex T 2 ↦ seqProb_le_one (fun t ↦ p.2.1 (x t)) y⟩
        ⟨0, zero_mem_l_sSimplex T (by norm_num)⟩
        (seqProb_nonneg (fun t ↦ hDBound 0 (zero_mem_l_sSimplex T (by norm_num)) (x t)) y)
    exact Finset.sum_pos' (fun y _ ↦ hTermNonneg y) ⟨fun _ ↦ false, Finset.mem_univ _, hTermPos⟩
  obtain ⟨hTh7, _⟩ := th7_l_sSimplex_seqRegret_ge T (by norm_num : (0 : ℝ) < 2)
  have hConstEq : ((2 + 1) / (2 * Real.exp 1)) * (T : ℝ) ^ (2 / (2 + 1) : ℝ) - (2 + 1) / 2 =
      (3 / (2 * Real.exp 1)) * (T : ℝ) ^ (2 / 3 : ℝ) - 3 / 2 := by congr 2 <;> norm_num
  have : Nonempty (Fin T → Fin T) := ⟨id⟩
  have hFDLe : fixedDesignRegret T (l_sSimplex T 2) ≤ fixedDesignRegret T (absLinearClass d) := by
    rw [fixedDesignRegret_eq_iSup_log_shtarkovSum hDBound]
    refine ciSup_le fun x ↦ ?_
    exact le_trans (Real.log_le_log (hShtarkovPos x) (hShtarkovEmb x))
      (log_shtarkovSum_le_fixedDesignRegret hH_bound (fun t ↦ e (x t)))
  refine ⟨?_, @fixedDesignRegret_le_seqRegret T _
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩ _ hH_ne hH_bound⟩
  calc
    (3 / (2 * Real.exp 1)) * (T : ℝ) ^ (2 / 3 : ℝ) - 3 / 2 ≤
        fixedDesignRegret T (l_sSimplex T 2) := by rw [← hConstEq]; exact hTh7
    _ ≤ fixedDesignRegret T (absLinearClass d) := hFDLe

end Papers.arxiv_2205_03728
