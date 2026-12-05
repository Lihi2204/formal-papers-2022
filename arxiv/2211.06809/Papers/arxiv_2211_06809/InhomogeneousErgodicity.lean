module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import Papers.arxiv_2211_06809.Dynamics

/-!
# Inhomogeneous Markov Chains, Dobrushin Contraction, and SCA Doeblin Bound

Time-inhomogeneous finite Markov chain transition products $P_j P_{j+1} \cdots P_t$,
Dobrushin minorization contraction in total variation, telescoping ergodic convergence under
$O(1/k)$ Doeblin lower bounds and summable stationary-measure drift, and the uniform Doeblin
minorization bound for pinned SCA kernels under the logarithmic schedule $\beta_t = \log t / \Gamma$
of Theorem `\ref{thm:SAforSCA}` in Fukushima-Kimura, Kamijima, Kawamura, and Sakai
(`arXiv:2211.06809v1`).

## Main declarations

- **Inhomogeneous Markov chain products**: `inhomogMarkovProd`, `inhomogMarkovProd_def`,
  `inhomogMarkovProd_of_lt`, `inhomogMarkovProd_self`, `inhomogMarkovProd_succ`,
  `isStochasticMatrix_inhomogMarkovProd`.
- **Dobrushin contraction & telescoping ergodic theorem**: `tvDistVec_vecMul_le_of_entry_ge`,
  `prod_Icc_sub_one_div`, `tendsto_sup_tvDistVec_inhomogMarkovProd_of_doeblin`.
- **SCA Doeblin minorization & logarithmic cooling schedule**: `isingAnnealingSiteBound`,
  `isingAnnealingScale`, `isingAnnealingBeta`, `isingSCAMatrix_ge_exp_neg_mul_scale`,
  `isingSCAMatrix_isingAnnealingBeta_ge`.

## Source correspondence

In `ISCIE.tex` (`\label{sec:MT}`, lines 273–289, Theorem
`\ref{thm:SAforSCA}`, referencing `[SCA21]`):
- Inhomogeneous chain evolution $\mu P^{\mathrm{SCA}}_{\beta_j, \boldsymbol{q}} \cdots
  P^{\mathrm{SCA}}_{\beta_t, \boldsymbol{q}}$: `inhomogMarkovProd`,
  `isStochasticMatrix_inhomogMarkovProd`, `tvDistVec_vecMul_le_of_entry_ge`,
  `prod_Icc_sub_one_div`, `tendsto_sup_tvDistVec_inhomogMarkovProd_of_doeblin`.
- Logarithmic inverse-temperature schedule $\beta_t = \log t / \Gamma$ with
  $\Gamma = \sum_{x \in V} \Gamma_x$ and $\Gamma_x = q_x + |h_x| + \sum_{y \in V} |J_{x,y}|$
  (lines 277–283): `isingAnnealingSiteBound`, `isingAnnealingScale`, `isingAnnealingBeta`,
  `isingSCAMatrix_ge_exp_neg_mul_scale`, `isingSCAMatrix_isingAnnealingBeta_ge`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06809

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Time-inhomogeneous finite Markov chain products -/

section InhomogProd
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Forward transition matrix product $P_j P_{j+1} \cdots P_t$ of a time-inhomogeneous Markov
chain, defined as the identity matrix `1` for $t < j$. -/
noncomputable def inhomogMarkovProd (P : ℕ → Matrix S S ℝ) (j : ℕ) : ℕ → Matrix S S ℝ
  | 0 => if 0 < j then 1 else P 0
  | t + 1 =>
      if t + 1 < j then 1
      else if t + 1 = j then P j
      else inhomogMarkovProd P j t * P (t + 1)

/-- Definitional recursion equation for `inhomogMarkovProd P j t`. -/
theorem inhomogMarkovProd_def (P : ℕ → Matrix S S ℝ) (j t : ℕ) :
    inhomogMarkovProd P j t =
      if t < j then 1 else if t = j then P j else inhomogMarkovProd P j (t - 1) * P t := by
  cases t with
  | zero => cases j <;> rfl
  | succ t => rfl

/-- For $t < j$, `inhomogMarkovProd P j t` is the identity matrix `1`. -/
theorem inhomogMarkovProd_of_lt (P : ℕ → Matrix S S ℝ) {j t : ℕ} (h : t < j) :
    inhomogMarkovProd P j t = 1 := by
  rw [inhomogMarkovProd_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- At the initial time $t = j$, `inhomogMarkovProd P j j` equals `P j`. -/
theorem inhomogMarkovProd_self (P : ℕ → Matrix S S ℝ) (j : ℕ) :
    inhomogMarkovProd P j j = P j := by
  rw [inhomogMarkovProd_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl j)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Step relation
`inhomogMarkovProd P j (t + 1) = inhomogMarkovProd P j t * P (t + 1)` for $j \le t$. -/
theorem inhomogMarkovProd_succ (P : ℕ → Matrix S S ℝ) {j t : ℕ} (h : j ≤ t) :
    inhomogMarkovProd P j (t + 1) = inhomogMarkovProd P j t * P (t + 1) := by
  have h1 : ¬ t + 1 < j := not_lt.mpr (Nat.le_succ_of_le h)
  have h2 : t + 1 ≠ j := Nat.ne_of_gt (Nat.lt_succ_of_le h)
  rw [inhomogMarkovProd_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h1),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h2), Nat.add_sub_cancel]

/-- Every finite product `inhomogMarkovProd P j t` of row-stochastic matrices is row-stochastic. -/
theorem isStochasticMatrix_inhomogMarkovProd {P : ℕ → Matrix S S ℝ}
    (hP : ∀ k, IsStochasticMatrix (P k)) (j t : ℕ) :
    IsStochasticMatrix (inhomogMarkovProd P j t) := by
  induction t with
  | zero =>
    rw [inhomogMarkovProd_def]
    split_ifs with h0 h1
    · exact isStochasticMatrix_one
    · exact hP j
    · omega
  | succ t ih =>
    rw [inhomogMarkovProd_def]
    split_ifs
    · exact isStochasticMatrix_one
    · exact hP j
    · exact ih.mul (hP (t + 1))

end InhomogProd

/-! ### 2. Dobrushin minorization contraction in total variation -/

section DobrushinContraction
variable {S : Type*} [Fintype S]

private lemma posPart_sub_negPart_sub (a b : ℝ) :
    max (a - b) 0 - max (b - a) 0 = a - b := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_left (sub_nonneg.mpr hab)]; ring
  · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hab)]; ring

private lemma posPart_add_negPart_sub (a b : ℝ) :
    max (a - b) 0 + max (b - a) 0 = |a - b| := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_left (sub_nonneg.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr hab)]; ring

private lemma abs_sub_le_add_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u - v| ≤ u + v := by
  rcases le_total u v with huv | huv
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; linarith

/-- Dobrushin minorization contraction: if every entry of a row-stochastic matrix $P$ is at least
$\alpha \ge 0$, then right multiplication by $P$ contracts total variation between probability
distributions by at least $1 - |S| \alpha$. -/
theorem tvDistVec_vecMul_le_of_entry_ge {P : Matrix S S ℝ} {μ ν : S → ℝ} {α : ℝ}
    (hP : IsStochasticMatrix P) (_hα : 0 ≤ α) (hlow : ∀ x y : S, α ≤ P x y)
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - (Fintype.card S : ℝ) * α) * tvDistVec μ ν := by
  let a : S → ℝ := fun x ↦ max (μ x - ν x) 0
  let b : S → ℝ := fun x ↦ max (ν x - μ x) 0
  have hab_sub (x : S) : a x - b x = μ x - ν x := posPart_sub_negPart_sub (μ x) (ν x)
  have hab_add (x : S) : a x + b x = |μ x - ν x| := posPart_add_negPart_sub (μ x) (ν x)
  have hsum_eq : ∑ x : S, a x = ∑ x : S, b x := by
    have hdiff : ∑ x : S, (a x - b x) = 0 := by
      simp_rw [hab_sub]; rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
    linarith [Finset.sum_sub_distrib (s := Finset.univ) a b]
  have hcoord (y : S) :
      (μ ᵥ* P) y - (ν ᵥ* P) y =
        (∑ x : S, a x * (P x y - α)) - ∑ x : S, b x * (P x y - α) := by
    have hα_cancel : ∑ x : S, (a x - b x) * α = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_eq, sub_self, zero_mul]
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    calc ∑ x : S, (μ x - ν x) * P x y
        = ∑ x : S, (a x - b x) * P x y := Finset.sum_congr rfl fun x _ ↦ by rw [hab_sub x]
      _ = ∑ x : S, (a x - b x) * P x y - ∑ x : S, (a x - b x) * α := by rw [hα_cancel, sub_zero]
      _ = ∑ x : S, (a x - b x) * (P x y - α) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hy_abs (y : S) : |(μ ᵥ* P) y - (ν ᵥ* P) y| ≤ ∑ x : S, |μ x - ν x| * (P x y - α) := by
    rw [hcoord y]
    have ha_nn : 0 ≤ ∑ x : S, a x * (P x y - α) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (hlow x y))
    have hb_nn : 0 ≤ ∑ x : S, b x * (P x y - α) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (hlow x y))
    calc |(∑ x : S, a x * (P x y - α)) - ∑ x : S, b x * (P x y - α)|
        ≤ (∑ x : S, a x * (P x y - α)) + ∑ x : S, b x * (P x y - α) :=
            abs_sub_le_add_of_nonneg ha_nn hb_nn
      _ = ∑ x : S, |μ x - ν x| * (P x y - α) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [← add_mul, hab_add x]
  simp only [tvDistVec_apply]
  have hsum_le :
      ∑ y : S, |(μ ᵥ* P) y - (ν ᵥ* P) y| ≤ (1 - (Fintype.card S : ℝ) * α) * ∑ x : S, |μ x - ν x| :=
    calc ∑ y : S, |(μ ᵥ* P) y - (ν ᵥ* P) y|
        ≤ ∑ y : S, ∑ x : S, |μ x - ν x| * (P x y - α) := Finset.sum_le_sum fun y _ ↦ hy_abs y
      _ = ∑ x : S, ∑ y : S, |μ x - ν x| * (P x y - α) := Finset.sum_comm
      _ = ∑ x : S, |μ x - ν x| * (1 - (Fintype.card S : ℝ) * α) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, hP.row_sum x, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
      _ = (1 - (Fintype.card S : ℝ) * α) * ∑ x : S, |μ x - ν x| := by
            rw [← Finset.sum_mul, mul_comm]
  linarith

end DobrushinContraction

/-! ### 3. Telescoping ergodic contraction under $O(1/k)$ Doeblin bounds -/

section TelescopingErgodic
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma Icc_eq_insert_succ {m t : ℕ} (hmt : m ≤ t + 1) :
    Finset.Icc m (t + 1) = insert (t + 1) (Finset.Icc m t) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Telescoping product $\prod_{k=m}^t \frac{k - 1}{k} = \frac{m - 1}{t}$ for $1 \le m \le t$. -/
theorem prod_Icc_sub_one_div {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    ∏ k ∈ Finset.Icc m t, ((k - 1 : ℝ) / (k : ℝ)) = ((m - 1 : ℝ) / (t : ℝ)) := by
  induction t, hmt using Nat.le_induction with
  | base => simp
  | succ t hmt ih =>
    have hnotmem : t + 1 ∉ Finset.Icc m t := by simp
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmt))
    rw [Icc_eq_insert_succ (Nat.le_succ_of_le hmt), Finset.prod_insert hnotmem, ih]
    push_cast
    have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := by linarith
    field_simp [ht_ne, ht1_ne]
    ring

private noncomputable def supTvDistInhomog (P : ℕ → Matrix S S ℝ) (π : ℕ → S → ℝ)
    (j t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ μ : S → ℝ, IsProbDist μ ∧ r = tvDistVec (μ ᵥ* inhomogMarkovProd P j t) (π t)}

private lemma supTvDistInhomog_bddAbove (P : ℕ → Matrix S S ℝ) (π : ℕ → S → ℝ)
    (hP : ∀ k, IsStochasticMatrix (P k)) (hπ : ∀ k, IsProbDist (π k)) (j t : ℕ) :
    BddAbove
      {r : ℝ | ∃ μ : S → ℝ, IsProbDist μ ∧ r = tvDistVec (μ ᵥ* inhomogMarkovProd P j t) (π t)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨μ, hμ, rfl⟩
  exact tvDistVec_le_one
    ((isStochasticMatrix_inhomogMarkovProd hP j t).vecMul_isProbDist hμ) (hπ t)

private lemma supTvDistInhomog_nonneg (P : ℕ → Matrix S S ℝ) (π : ℕ → S → ℝ)
    (hP : ∀ k, IsStochasticMatrix (P k)) (hπ : ∀ k, IsProbDist (π k)) (j t : ℕ) :
    0 ≤ supTvDistInhomog P π j t :=
  le_csSup_of_le (supTvDistInhomog_bddAbove P π hP hπ j t) ⟨π 0, hπ 0, rfl⟩ (tvDistVec_nonneg _ _)

private lemma supTvDistInhomog_le_one (P : ℕ → Matrix S S ℝ) (π : ℕ → S → ℝ)
    (hP : ∀ k, IsStochasticMatrix (P k)) (hπ : ∀ k, IsProbDist (π k)) (j t : ℕ) :
    supTvDistInhomog P π j t ≤ 1 := by
  refine csSup_le ⟨tvDistVec (π 0 ᵥ* inhomogMarkovProd P j t) (π t), π 0, hπ 0, rfl⟩ ?_
  rintro r ⟨μ, hμ, rfl⟩
  exact tvDistVec_le_one
    ((isStochasticMatrix_inhomogMarkovProd hP j t).vecMul_isProbDist hμ) (hπ t)

private lemma supTvDistInhomog_step {P : ℕ → Matrix S S ℝ} {π : ℕ → S → ℝ} {j k : ℕ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hdoeblin : ∀ n : ℕ, 1 ≤ n → ∀ x y : S, (1 / (Fintype.card S : ℝ)) * (1 / (n : ℝ)) ≤ P n x y)
    (hk : j + 1 ≤ k) :
    supTvDistInhomog P π j k ≤
      ((k - 1 : ℝ) / (k : ℝ)) * supTvDistInhomog P π j (k - 1) +
        ((k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)) / (k : ℝ) := by
  have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 j) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hcard_ne : (Fintype.card S : ℝ) ≠ 0 := by
    intro h0
    have hemp : IsEmpty S := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0)
    have hsum := (hπ_prob 0).sum_eq_one
    simp at hsum
  have hrate : 1 - (Fintype.card S : ℝ) * ((1 / (Fintype.card S : ℝ)) * (1 / (k : ℝ))) =
      ((k - 1 : ℝ) / (k : ℝ)) := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp [hcard_ne, hk_ne]
  have hrate_nn : 0 ≤ ((k - 1 : ℝ) / (k : ℝ)) :=
    div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hk1)) hk_pos.le
  refine csSup_le ⟨tvDistVec (π 0 ᵥ* inhomogMarkovProd P j k) (π k), π 0, hπ_prob 0, rfl⟩ ?_
  rintro r ⟨μ, hμ, rfl⟩
  have hprod_eq : inhomogMarkovProd P j k = inhomogMarkovProd P j (k - 1) * P k := by
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    conv_lhs => rw [← hsub]
    rw [inhomogMarkovProd_succ P (by omega), hsub]
  let ν := μ ᵥ* inhomogMarkovProd P j (k - 1)
  have hν : IsProbDist ν :=
    (isStochasticMatrix_inhomogMarkovProd hP j (k - 1)).vecMul_isProbDist hμ
  have hstat_eq : π k ᵥ* P k = π k := (isStationaryMeasure_iff (P k) (π k)).mp (hπ_stat k)
  have hdob :=
    tvDistVec_vecMul_le_of_entry_ge (hP k) (by positivity) (hdoeblin k hk1) hν (hπ_prob k)
  rw [hrate, hstat_eq] at hdob
  have htri : tvDistVec ν (π k) ≤ supTvDistInhomog P π j (k - 1) + tvDistVec (π (k - 1)) (π k) := by
    have hle : tvDistVec ν (π (k - 1)) ≤ supTvDistInhomog P π j (k - 1) :=
      le_csSup (supTvDistInhomog_bddAbove P π hP hπ_prob j (k - 1)) ⟨μ, hμ, rfl⟩
    linarith [tvDistVec_triangle ν (π (k - 1)) (π k)]
  rw [hprod_eq, ← Matrix.vecMul_vecMul]
  calc tvDistVec (ν ᵥ* P k) (π k)
      ≤ ((k - 1 : ℝ) / (k : ℝ)) * tvDistVec ν (π k) := hdob
    _ ≤ ((k - 1 : ℝ) / (k : ℝ)) *
          (supTvDistInhomog P π j (k - 1) + tvDistVec (π (k - 1)) (π k)) :=
        mul_le_mul_of_nonneg_left htri hrate_nn
    _ = ((k - 1 : ℝ) / (k : ℝ)) * supTvDistInhomog P π j (k - 1) +
          ((k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)) / (k : ℝ) := by ring

private lemma supTvDistInhomog_unroll {P : ℕ → Matrix S S ℝ} {π : ℕ → S → ℝ} {j m t : ℕ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hdoeblin : ∀ n : ℕ, 1 ≤ n → ∀ x y : S, (1 / (Fintype.card S : ℝ)) * (1 / (n : ℝ)) ≤ P n x y)
    (hm : j + 1 ≤ m) (hmt : m ≤ t) :
    supTvDistInhomog P π j t ≤
      (∏ k ∈ Finset.Icc m t, ((k - 1 : ℝ) / (k : ℝ))) * supTvDistInhomog P π j (m - 1) +
        (1 / (t : ℝ)) * ∑ k ∈ Finset.Icc m t, (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k) := by
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 j) hm
  induction t, hmt using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton, one_div_mul_eq_div]
    exact supTvDistInhomog_step hP hπ_prob hπ_stat hdoeblin hm
  | succ t hmt ih =>
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmt))
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
    have hstep : supTvDistInhomog P π j (t + 1) ≤
        (((t + 1 : ℕ) - 1 : ℝ) / ((t + 1 : ℕ) : ℝ)) * supTvDistInhomog P π j t +
          (((t + 1 : ℕ) - 1 : ℝ) * tvDistVec (π t) (π (t + 1))) / ((t + 1 : ℕ) : ℝ) :=
      supTvDistInhomog_step hP hπ_prob hπ_stat hdoeblin (le_trans hm (Nat.le_succ_of_le hmt))
    have hrate_nn : 0 ≤ (((t + 1 : ℕ) - 1 : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.succ_pos t))) ht1_pos.le
    have hnotmem : t + 1 ∉ Finset.Icc m t := by simp
    have hprod_eq :
        (((t + 1 : ℕ) - 1 : ℝ) / ((t + 1 : ℕ) : ℝ)) *
            (∏ k ∈ Finset.Icc m t, ((k - 1 : ℝ) / (k : ℝ))) =
          ∏ k ∈ Finset.Icc m (t + 1), ((k - 1 : ℝ) / (k : ℝ)) := by
      rw [Icc_eq_insert_succ (Nat.le_succ_of_le hmt), Finset.prod_insert hnotmem]
    have hsum_eq :
        (((t + 1 : ℕ) - 1 : ℝ) / ((t + 1 : ℕ) : ℝ)) *
            ((1 / (t : ℝ)) *
              ∑ k ∈ Finset.Icc m t, (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)) +
          (((t + 1 : ℕ) - 1 : ℝ) * tvDistVec (π t) (π (t + 1))) / ((t + 1 : ℕ) : ℝ) =
        (1 / ((t + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc m (t + 1), (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k) := by
      rw [Icc_eq_insert_succ (Nat.le_succ_of_le hmt), Finset.sum_insert hnotmem]
      push_cast
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      have ht1_ne : (t : ℝ) + 1 ≠ 0 := by linarith
      field_simp [ht_ne, ht1_ne]
      ring
    calc supTvDistInhomog P π j (t + 1)
        ≤ (((t + 1 : ℕ) - 1 : ℝ) / ((t + 1 : ℕ) : ℝ)) * supTvDistInhomog P π j t +
            (((t + 1 : ℕ) - 1 : ℝ) * tvDistVec (π t) (π (t + 1))) / ((t + 1 : ℕ) : ℝ) := hstep
      _ ≤ (((t + 1 : ℕ) - 1 : ℝ) / ((t + 1 : ℕ) : ℝ)) *
            ((∏ k ∈ Finset.Icc m t, ((k - 1 : ℝ) / (k : ℝ))) * supTvDistInhomog P π j (m - 1) +
              (1 / (t : ℝ)) *
                ∑ k ∈ Finset.Icc m t, (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)) +
            (((t + 1 : ℕ) - 1 : ℝ) * tvDistVec (π t) (π (t + 1))) / ((t + 1 : ℕ) : ℝ) := by
          gcongr
      _ = (∏ k ∈ Finset.Icc m (t + 1), ((k - 1 : ℝ) / (k : ℝ))) *
              supTvDistInhomog P π j (m - 1) +
            (1 / ((t + 1 : ℕ) : ℝ)) *
              ∑ k ∈ Finset.Icc m (t + 1), (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k) := by
          linear_combination supTvDistInhomog P π j (m - 1) * hprod_eq + hsum_eq

/-- Weak ergodicity and tracking of quasi-stationary distributions for inhomogeneous Markov chains:
if each $P_k$ satisfies the $O(1/k)$ Doeblin minorization $P_k(x, y) \ge \frac{1}{|S| k}$ and
$(k - 1) \, d_{\mathrm{TV}}(\pi_{k-1}, \pi_k) \to 0$, then
$\sup_\mu d_{\mathrm{TV}}(\mu P_j \cdots P_t, \pi_t) \to 0$ as $t \to \infty$. -/
theorem tendsto_sup_tvDistVec_inhomogMarkovProd_of_doeblin
    {P : ℕ → Matrix S S ℝ} {π : ℕ → S → ℝ} (j : ℕ)
    (hP : ∀ k, IsStochasticMatrix (P k))
    (hπ_prob : ∀ k, IsProbDist (π k))
    (hπ_stat : ∀ k, IsStationaryMeasure (P k) (π k))
    (hdoeblin : ∀ k : ℕ, 1 ≤ k → ∀ x y : S, (1 / (Fintype.card S : ℝ)) * (1 / (k : ℝ)) ≤ P k x y)
    (hvar : Tendsto (fun k : ℕ ↦ (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)) atTop (nhds 0)) :
    Tendsto (fun t : ℕ ↦
      sSup {r : ℝ | ∃ μ : S → ℝ, IsProbDist μ ∧ r = tvDistVec (μ ᵥ* inhomogMarkovProd P j t) (π t)})
      atTop (nhds 0) := by
  change Tendsto (supTvDistInhomog P π j) atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hvar (ε / 2) (half_pos hε)
  let m := max (j + 1) N₀
  have hm_j : j + 1 ≤ m := le_max_left _ _
  have hm_N : N₀ ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 j) hm_j
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (m : ℝ) / ε)
  refine ⟨max m N₁, fun t ht ↦ ?_⟩
  have hmt : m ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmt))
  have hd_nn : 0 ≤ supTvDistInhomog P π j t := supTvDistInhomog_nonneg P π hP hπ_prob j t
  have hunroll := supTvDistInhomog_unroll hP hπ_prob hπ_stat hdoeblin hm_j hmt
  rw [prod_Icc_sub_one_div hm1 hmt] at hunroll
  have hterm1 : ((m - 1 : ℝ) / (t : ℝ)) * supTvDistInhomog P π j (m - 1) < ε / 2 := by
    have hdiv_nn : 0 ≤ (m - 1 : ℝ) / (t : ℝ) :=
      div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hm1)) ht_pos.le
    have ht_gt : 2 * (m : ℝ) / ε < (t : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
    have hfrac_lt : (m - 1 : ℝ) / (t : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ ht_pos]
      have h1 : 2 * (m : ℝ) < (t : ℝ) * ε := by have := (div_lt_iff₀ hε).mp ht_gt; linarith
      linarith
    calc ((m - 1 : ℝ) / (t : ℝ)) * supTvDistInhomog P π j (m - 1)
        ≤ ((m - 1 : ℝ) / (t : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (supTvDistInhomog_le_one P π hP hπ_prob j (m - 1)) hdiv_nn
      _ < ε / 2 := by rwa [mul_one]
  have hterm2 :
      (1 / (t : ℝ)) * ∑ k ∈ Finset.Icc m t, (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k) ≤ ε / 2 := by
    have hsum_le :
        ∑ k ∈ Finset.Icc m t, (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k) ≤
          ∑ _k ∈ Finset.Icc m t, (ε / 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hdist := hN₀ k (hm_N.trans (Finset.mem_Icc.mp hk).1)
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans hdist.le
    have hcard_le : ((Finset.Icc m t).card : ℝ) ≤ (t : ℝ) := by
      rw [Nat.card_Icc]; exact Nat.cast_le.mpr (by omega)
    calc (1 / (t : ℝ)) * ∑ k ∈ Finset.Icc m t, (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)
        ≤ (1 / (t : ℝ)) * ∑ _k ∈ Finset.Icc m t, (ε / 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((Finset.Icc m t).card : ℝ) / (t : ℝ)) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (ε / 2) := by gcongr; exact (div_le_one ht_pos).mpr hcard_le
      _ = ε / 2 := one_mul _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn]
  linarith

end TelescopingErgodic

/-! ### 4. Pinned SCA Doeblin minorization and logarithmic schedule -/

section SCADoeblin
variable {V : Type*} [Fintype V]

/-- Sitewise energy scale $\Gamma_x = q_x + |h_x| + \sum_{y \in V} |J_{x,y}|$ bounding the
magnitude of the pinned cavity field $\tilde h_x(\sigma) + q_x s(\sigma_x)$ at vertex $x$. -/
def isingAnnealingSiteBound (J : Matrix V V ℝ) (h q : V → ℝ) (x : V) : ℝ :=
  q x + |h x| + ∑ y : V, |J x y|

/-- Definitional unfolding of `isingAnnealingSiteBound`. -/
theorem isingAnnealingSiteBound_def (J : Matrix V V ℝ) (h q : V → ℝ) (x : V) :
    isingAnnealingSiteBound J h q x = q x + |h x| + ∑ y : V, |J x y| := rfl

/-- Total annealing temperature scale $\Gamma = \sum_{x \in V} \Gamma_x$. -/
def isingAnnealingScale (J : Matrix V V ℝ) (h q : V → ℝ) : ℝ :=
  ∑ x : V, isingAnnealingSiteBound J h q x

/-- Definitional unfolding of `isingAnnealingScale`. -/
theorem isingAnnealingScale_def (J : Matrix V V ℝ) (h q : V → ℝ) :
    isingAnnealingScale J h q = ∑ x : V, isingAnnealingSiteBound J h q x := rfl

/-- Logarithmic inverse-temperature cooling schedule $\beta_t = \log t / \Gamma$. -/
noncomputable def isingAnnealingBeta (Γ : ℝ) (t : ℕ) : ℝ :=
  Real.log (t : ℝ) / Γ

/-- Definitional unfolding of `isingAnnealingBeta`. -/
theorem isingAnnealingBeta_def (Γ : ℝ) (t : ℕ) :
    isingAnnealingBeta Γ t = Real.log (t : ℝ) / Γ := rfl

private lemma abs_isingSpin (b : Bool) : |isingSpin b| = 1 := by
  cases b <;> simp [isingSpin_true, isingSpin_false]

private lemma abs_cavityField_add_pin_le (J : Matrix V V ℝ) (h q : V → ℝ)
    {x : V} (hqx : 0 ≤ q x) (σ : V → Bool) :
    |isingCavityField J h σ x + q x * isingSpin (σ x)| ≤ isingAnnealingSiteBound J h q x := by
  rw [isingCavityField_def, isingAnnealingSiteBound_def]
  have hsum : |∑ y : V, J x y * isingSpin (σ y)| ≤ ∑ y : V, |J x y| :=
    calc |∑ y : V, J x y * isingSpin (σ y)|
        ≤ ∑ y : V, |J x y * isingSpin (σ y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : V, |J x y| :=
          Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_isingSpin, mul_one]
  have hpin : |q x * isingSpin (σ x)| = q x := by
    rw [abs_mul, abs_of_nonneg hqx, abs_isingSpin, mul_one]
  calc |∑ y : V, J x y * isingSpin (σ y) + h x + q x * isingSpin (σ x)|
      ≤ |∑ y : V, J x y * isingSpin (σ y) + h x| + |q x * isingSpin (σ x)| := abs_add_le _ _
    _ ≤ |∑ y : V, J x y * isingSpin (σ y)| + |h x| + |q x * isingSpin (σ x)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (∑ y : V, |J x y|) + |h x| + q x := by rw [hpin]; gcongr
    _ = q x + |h x| + ∑ y : V, |J x y| := by ring

private lemma isingSCALocalProb_ge_half_exp {β : ℝ} (hβ : 0 ≤ β) (J : Matrix V V ℝ)
    (h q : V → ℝ) {x : V} (hqx : 0 ≤ q x) (σ : V → Bool) (s : Bool) :
    (1 / 2 : ℝ) * Real.exp (-β * isingAnnealingSiteBound J h q x) ≤
      isingSCALocalProb β J h (q x) σ x s := by
  let u := (β / 2) * (isingCavityField J h σ x + q x * isingSpin (σ x))
  let B := (β / 2) * isingAnnealingSiteBound J h q x
  have huB : |u| ≤ B := by
    dsimp only [u, B]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_cavityField_add_pin_le J h q hqx σ) (by positivity)
  have hus : -B ≤ u * isingSpin s := by
    have habs : |u * isingSpin s| ≤ B := by
      rw [abs_mul, abs_isingSpin, mul_one]; exact huB
    linarith [neg_abs_le (u * isingSpin s)]
  have hcosh : 2 * Real.cosh u ≤ 2 * Real.exp B := by
    have h1 : Real.exp u ≤ Real.exp B := Real.exp_le_exp.mpr ((le_abs_self u).trans huB)
    have h2 : Real.exp (-u) ≤ Real.exp B := Real.exp_le_exp.mpr ((neg_le_abs u).trans huB)
    rw [Real.cosh_eq]; linarith
  have hnum : Real.exp (-B) ≤ Real.exp (u * isingSpin s) := Real.exp_le_exp.mpr hus
  rw [isingSCALocalProb_def]
  calc (1 / 2 : ℝ) * Real.exp (-β * isingAnnealingSiteBound J h q x)
      = Real.exp (-B) / (2 * Real.exp B) := by
          have hexp : Real.exp (-β * isingAnnealingSiteBound J h q x) =
              Real.exp (-B) * Real.exp (-B) := by
            rw [← Real.exp_add]; congr 1; dsimp only [B]; ring
          rw [hexp, Real.exp_neg]; field_simp [Real.exp_ne_zero B]
    _ ≤ Real.exp (u * isingSpin s) / (2 * Real.exp B) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ Real.exp (u * isingSpin s) / (2 * Real.cosh u) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le
            (mul_pos zero_lt_two (Real.cosh_pos u)) hcosh

/-- Exponential Doeblin minorization bound for the pinned SCA transition matrix: for $\beta \ge 0$
and $q_x \ge 0$, every entry of $P^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$ is at least
$2^{-|V|} \exp(-\beta \Gamma)$. -/
theorem isingSCAMatrix_ge_exp_neg_mul_scale {β : ℝ} (hβ : 0 ≤ β) (J : Matrix V V ℝ)
    (h q : V → ℝ) (hq : ∀ x : V, 0 ≤ q x) (σ τ : V → Bool) :
    (1 / 2 : ℝ) ^ Fintype.card V * Real.exp (-β * isingAnnealingScale J h q) ≤
      isingSCAMatrix β J h q σ τ := by
  rw [isingSCAMatrix_apply, isingAnnealingScale_def]
  calc (1 / 2 : ℝ) ^ Fintype.card V * Real.exp (-β * ∑ x : V, isingAnnealingSiteBound J h q x)
      = (∏ _x : V, (1 / 2 : ℝ)) *
          ∏ x : V, Real.exp (-β * isingAnnealingSiteBound J h q x) := by
          rw [Finset.prod_const, Finset.card_univ, Finset.mul_sum, Real.exp_sum]
    _ = ∏ x : V, ((1 / 2 : ℝ) * Real.exp (-β * isingAnnealingSiteBound J h q x)) :=
          Finset.prod_mul_distrib.symm
    _ ≤ ∏ x : V, isingSCALocalProb β J h (q x) σ x (τ x) := by
          gcongr with x
          exact isingSCALocalProb_ge_half_exp hβ J h q (hq x) σ (τ x)

/-- Under the logarithmic schedule $\beta_t = \log t / \Gamma$ with $\Gamma = \sum_x \Gamma_x > 0$
and $q_x \ge 0$, the pinned SCA transition matrix satisfies the uniform Doeblin lower bound
$P^{\mathrm{SCA}}_{\beta_t, \boldsymbol{q}}(\sigma, \tau) \ge \frac{1}{2^{|V|} t}$ for all
$t \ge 1$. -/
theorem isingSCAMatrix_isingAnnealingBeta_ge [DecidableEq V] {Γ : ℝ} (hΓ : 0 < Γ)
    (J : Matrix V V ℝ) (h q : V → ℝ) (hΓ_eq : Γ = isingAnnealingScale J h q)
    (hq : ∀ x : V, 0 ≤ q x) {t : ℕ} (ht : 1 ≤ t) (σ τ : V → Bool) :
    (1 / (Fintype.card (V → Bool) : ℝ)) * (1 / (t : ℝ)) ≤
      isingSCAMatrix (isingAnnealingBeta Γ t) J h q σ τ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hβ_nn : 0 ≤ isingAnnealingBeta Γ t :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr ht)) hΓ.le
  have hcard : (1 / (Fintype.card (V → Bool) : ℝ)) = (1 / 2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, _root_.one_div_pow]
  have hexp : Real.exp (-isingAnnealingBeta Γ t * isingAnnealingScale J h q) = 1 / (t : ℝ) := by
    rw [isingAnnealingBeta_def, ← hΓ_eq, neg_mul, div_mul_cancel₀ _ hΓ.ne', Real.exp_neg,
      Real.exp_log ht_pos, inv_eq_one_div]
  rw [hcard, ← hexp]
  exact isingSCAMatrix_ge_exp_neg_mul_scale hβ_nn J h q hq σ τ

end SCADoeblin

end Papers.arxiv_2211_06809
