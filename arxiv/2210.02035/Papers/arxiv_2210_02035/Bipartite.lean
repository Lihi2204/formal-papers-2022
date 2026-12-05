module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, Shivam Nadimpalli, Bhargav
   Narayanan, "A Counterexample to a Directed KKL Inequality", arXiv:2210.02035 (v1),
   https://arxiv.org/abs/2210.02035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02035.Defs

/-!
# Bipartite Hypercube Sandwich and Directed-Tribes Bounds

Intermediate reduction, bipartite hypercube distance formulas, and slice/influence bounds (under
standard Lean axioms) for Dubroff–Nadimpalli–Narayanan (*A Counterexample to a Directed KKL
Inequality*, `arXiv:2210.02035v1`):

- Reduction of the uniform and asymptotic directed Eldan–Gross conjectures to a maximal negative
  coordinate influence bound with quadratic distance dependence.
- The Khot–Minzer–Safra bipartite monotone–antimonotone distance formula and variance sandwich
  (Lemma 7, `Lemma 3.11 of [kms]`) on $\{0, 1\}^{2n} \simeq \{0, 1\}^n \times \{0, 1\}^n$, together
  with left- and right-half negative coordinate influence formulas for `bipartiteCubeFun`.
- Uniform acceptance probability of conjunction clauses, left-monotonicity and right-antitonicity
  of `directedTribes`, coordinatewise negative influence upper bounds, unique-clause slice
  variance lower bounds, and Markov bounds on satisfied clauses for `directedTribesCube`.

## Main declarations

- `Papers.arxiv_2210_02035.exists_negCoordInf_ge_of_directedEldanGrossConjecture`,
  `exists_eventually_negCoordInf_ge_of_asymptoticDirectedEldanGrossConjecture`.
- `Papers.arxiv_2210_02035.monoDist_bipartiteCubeFun_eq`,
  `Papers.arxiv_2210_02035.kms_bipartite_monoDist_sandwich`,
  `Papers.arxiv_2210_02035.monoDist_finTwoMul_eq`,
  `Papers.arxiv_2210_02035.kms_finTwoMul_monoDist_sandwich`,
  `Papers.arxiv_2210_02035.negCoordInf_bipartiteCubeFun_eq_zero_of_lt`,
  `Papers.arxiv_2210_02035.negCoordInf_bipartiteCubeFun_eq_of_ge`.
- `Papers.arxiv_2210_02035.boolProb_tribeClause`,
  `Papers.arxiv_2210_02035.monotone_directedTribes_left`,
  `Papers.arxiv_2210_02035.antitone_directedTribes_right`,
  `Papers.arxiv_2210_02035.negCoordInf_directedTribesCube_eq_zero_of_lt`,
  `Papers.arxiv_2210_02035.negCoordInf_directedTribesCube_le_of_ge`,
  `Papers.arxiv_2210_02035.boolVar_directedTribes_of_card_activeTribes_eq_one`,
  `Papers.arxiv_2210_02035.quarter_prob_activeTribes_eq_one_le_monoDist`,
  `Papers.arxiv_2210_02035.cubeExpect_card_activeTribes`,
  `Papers.arxiv_2210_02035.cubeExpect_two_le_card_activeTribes_le`.

## Source correspondence

- `directed-kkl-is-false.tex`:
  - Directed Eldan–Gross reduction (line 164):
    `Papers.arxiv_2210_02035.exists_negCoordInf_ge_of_directedEldanGrossConjecture`,
    `exists_eventually_negCoordInf_ge_of_asymptoticDirectedEldanGrossConjecture`.
  - Lemma 7 (`Lemma 3.11 of [kms]`, lines 200–204):
    `Papers.arxiv_2210_02035.monoDist_bipartiteCubeFun_eq`,
    `Papers.arxiv_2210_02035.kms_bipartite_monoDist_sandwich`,
    `Papers.arxiv_2210_02035.monoDist_finTwoMul_eq`,
    `Papers.arxiv_2210_02035.kms_finTwoMul_monoDist_sandwich`.
  - Section 2 directed-tribes bounds (lines 190–216):
    `Papers.arxiv_2210_02035.boolProb_tribeClause`,
    `Papers.arxiv_2210_02035.monotone_directedTribes_left`,
    `Papers.arxiv_2210_02035.antitone_directedTribes_right`,
    `Papers.arxiv_2210_02035.negCoordInf_directedTribesCube_eq_zero_of_lt`,
    `Papers.arxiv_2210_02035.negCoordInf_directedTribesCube_le_of_ge`,
    `Papers.arxiv_2210_02035.boolVar_directedTribes_of_card_activeTribes_eq_one`,
    `Papers.arxiv_2210_02035.quarter_prob_activeTribes_eq_one_le_monoDist`,
    `Papers.arxiv_2210_02035.cubeExpect_card_activeTribes`,
    `Papers.arxiv_2210_02035.cubeExpect_two_le_card_activeTribes_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02035

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Directed Eldan–Gross Reduction -/

section EldanGrossReduction

private lemma exists_negCoordInf_ge_of_eldanGross_step {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool)
    (heg : 0 < monoDist f →
      c * (monoDist f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
        cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))) :
    ∃ i : Fin n,
      min (4 / 3) (2 * c ^ 2 / 3) * (monoDist f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) ≤
        negCoordInf i f := by
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun j : Fin n ↦ negCoordInf j f)
  set M : ℝ := negCoordInf i₀ f
  have hle_M : ∀ j : Fin n, negCoordInf j f ≤ M := fun j ↦ by
    rw [← hi₀_max]; exact Finset.le_sup' (fun k ↦ negCoordInf k f) (Finset.mem_univ j)
  refine ⟨i₀, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp [negCoordInf_nonneg i₀ f]
  rcases (monoDist_nonneg f).eq_or_lt with hzero | hpos
  · rw [← hzero]; simp [negCoordInf_nonneg i₀ f]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hdist_sq : monoDist f ^ 2 ≤ 1 / 4 := by
    nlinarith [monoDist_le_one_half f, monoDist_nonneg f]
  set S : ℝ := ∑ j : Fin n, negCoordInf j f ^ 2
  have hS_pos : 0 < S := monoDist_pos_iff_sum_negCoordInf_sq_pos.mp hpos
  have hS_le : S ≤ (n : ℝ) * M ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (negCoordInf_nonneg j f) (hle_M j) 2).trans_eq
      (by simp)
  have hM_pos : 0 < M := by
    by_contra hM0
    rw [le_antisymm (le_of_not_gt hM0) (negCoordInf_nonneg i₀ f)] at hS_le
    norm_num at hS_le; linarith
  by_cases hlarge : 1 ≤ (n : ℝ) ^ 2 * M ^ 3
  · have hu_pos : 0 < (n : ℝ) * M := mul_pos hn_pos hM_pos
    have hcube : (n : ℝ) ≤ ((n : ℝ) * M) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hlarge hn_pos.le]
    have hlog_le : Real.log (n : ℝ) ≤ 3 * ((n : ℝ) * M) := by
      calc Real.log (n : ℝ) ≤ Real.log (((n : ℝ) * M) ^ 3) := Real.log_le_log hn_pos hcube
        _ = 3 * Real.log ((n : ℝ) * M) := by rw [Real.log_pow]; norm_num
        _ ≤ 3 * ((n : ℝ) * M) := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hdiv : Real.log (n : ℝ) / (n : ℝ) ≤ 3 * M := (div_le_iff₀ hn_pos).mpr (by linarith)
    have h1 : monoDist f ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (1 / 4) * (3 * M) := by
      nlinarith [div_nonneg hlog_nn hn_pos.le]
    nlinarith [min_le_left (4 / 3) (2 * c ^ 2 / 3),
      mul_nonneg (sq_nonneg (monoDist f)) (div_nonneg hlog_nn hn_pos.le)]
  · push Not at hlarge
    have hprod_lt : ((n : ℝ) * M ^ 2) ^ 3 * (n : ℝ) < 1 := by
      have hnn : 0 ≤ (n : ℝ) ^ 2 * M ^ 3 := by positivity
      linarith [show ((n : ℝ) ^ 2 * M ^ 3) ^ 2 < 1 by nlinarith,
        show ((n : ℝ) * M ^ 2) ^ 3 * (n : ℝ) = ((n : ℝ) ^ 2 * M ^ 3) ^ 2 by ring]
    have hS3 : S ^ 3 * (n : ℝ) ≤ 1 := by nlinarith [pow_le_pow_left₀ hS_pos.le hS_le 3]
    have hn_le_inv : (n : ℝ) ≤ (1 / S) ^ 3 := by
      rw [one_div_pow, le_div_iff₀ (pow_pos hS_pos 3)]; linarith
    set A : ℝ := 2 + Real.exp 1 / S
    have hinv_le_A : 1 / S ≤ A := by
      linarith [div_le_div_of_nonneg_right (Real.one_le_exp zero_le_one) hS_pos.le]
    have hA_gt1 : 1 ≤ A := by linarith [div_pos (Real.exp_pos 1) hS_pos]
    have hlog_bound : Real.log (n : ℝ) ≤ 3 * Real.log A := by
      have hpow_le : (n : ℝ) ≤ A ^ 3 :=
        hn_le_inv.trans (pow_le_pow_left₀ (by positivity) hinv_le_A 3)
      calc Real.log (n : ℝ) ≤ Real.log (A ^ 3) := Real.log_le_log hn_pos hpow_le
        _ = 3 * Real.log A := by rw [Real.log_pow]; norm_num
    have hsq_eg := pow_le_pow_left₀ (by positivity) (heg hpos) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.log_nonneg hA_gt1)] at hsq_eg
    have htot_le : negTotalInf f ≤ (n : ℝ) * M := by
      rw [negTotalInf_def]; exact (Finset.sum_le_sum fun j _ ↦ hle_M j).trans_eq (by simp)
    have hcs := sq_cubeExpect_sqrt_negSensitivity_le_half_negTotalInf f
    have hstep_log : c ^ 2 * monoDist f ^ 2 * Real.log (n : ℝ) ≤
        3 * (c ^ 2 * (monoDist f ^ 2 * Real.log A)) :=
      (mul_le_mul_of_nonneg_left hlog_bound (by positivity)).trans_eq (by ring)
    have hM_ge : (2 * c ^ 2 / 3) * (monoDist f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) ≤ M := by
      rw [show (2 * c ^ 2 / 3) * (monoDist f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) =
          (2 * (c ^ 2 * monoDist f ^ 2 * Real.log (n : ℝ))) / (3 * (n : ℝ)) by ring,
        div_le_iff₀ (by positivity)]
      linarith
    nlinarith [min_le_right (4 / 3) (2 * c ^ 2 / 3),
      mul_nonneg (sq_nonneg (monoDist f)) (div_nonneg hlog_nn hn_pos.le)]

/-- `Papers.arxiv_2210_02035.DirectedEldanGrossConjecture` implies the existence of an
absolute constant $c' > 0$ such that for every $n \ge 1$ and $f : \{0, 1\}^n \to \{0, 1\}$,
some coordinate $i \in \mathrm{Fin}\,n$ satisfies
$c'\,\varepsilon(f)^2\,\frac{\log n}{n} \le \mathrm{Inf}^-_i(f)$
(matching the directed KKL lower bound whenever $\varepsilon(f) = \Omega(1)$). -/
theorem exists_negCoordInf_ge_of_directedEldanGrossConjecture
    (h : DirectedEldanGrossConjecture) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ i : Fin n,
        c' * (monoDist f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f := by
  obtain ⟨c, hc, hall⟩ := directedEldanGrossConjecture_iff.mp h
  exact ⟨min (4 / 3) (2 * c ^ 2 / 3), by positivity,
    fun n hn f ↦ exists_negCoordInf_ge_of_eldanGross_step hc hn f (hall n f)⟩

/-- `Papers.arxiv_2210_02035.AsymptoticDirectedEldanGrossConjecture` implies the existence of
an absolute constant $c' > 0$ such that eventually for all sufficiently large $n \in \mathbb{N}$
and every $f : \{0, 1\}^n \to \{0, 1\}$, some coordinate $i \in \mathrm{Fin}\,n$ satisfies
$c'\,\varepsilon(f)^2\,\frac{\log n}{n} \le \mathrm{Inf}^-_i(f)$. -/
theorem exists_eventually_negCoordInf_ge_of_asymptoticDirectedEldanGrossConjecture
    (h : AsymptoticDirectedEldanGrossConjecture) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool,
      ∃ i : Fin n,
        c' * (monoDist f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f := by
  obtain ⟨c, hc, hev⟩ := asymptoticDirectedEldanGrossConjecture_iff.mp h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨min (4 / 3) (2 * c ^ 2 / 3), by positivity,
    Filter.eventually_atTop.mpr ⟨max 1 N, fun n hn f ↦ ?_⟩⟩
  exact exists_negCoordInf_ge_of_eldanGross_step hc ((le_max_left 1 N).trans hn) f
    (hN n ((le_max_right 1 N).trans hn) f)

end EldanGrossReduction

/-! ### Bipartite Hypercube Identification and the Khot–Minzer–Safra Distance Sandwich -/

section BipartiteCube

private def sumCubeFun {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (w : Fin n ⊕ Fin n → Bool) : Bool :=
  f (fun j ↦ w (Sum.inl j)) (fun j ↦ w (Sum.inr j))

private lemma bipartiteCubeFun_eq_comp_cubeCongr {n : ℕ}
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    bipartiteCubeFun f = fun z ↦ sumCubeFun f (cubeCongr (finTwoMulSumEquiv n).symm z) := by
  funext z; rw [bipartiteCubeFun_apply]; rfl

private lemma bipartiteCubeFun_symm_eq {n : ℕ} (F : (Fin (2 * n) → Bool) → Bool) :
    bipartiteCubeFun (fun x y ↦ F ((finTwoMulCubeOrderIso n).symm (x, y))) = F := by
  funext z; rw [bipartiteCubeFun_def, Prod.mk.eta, OrderIso.symm_apply_apply]

/-- Exact distance to monotonicity of `Papers.arxiv_2210_02035.bipartiteCubeFun` for
functions monotone in the first $n$ coordinates and antitone in the last $n$ coordinates:
$\varepsilon(f) = \mathbb{E}_x[\min(p(x), 1 - p(x))]$ where $p(x) = \Pr_y[f(x, y) = 1]$. -/
theorem monoDist_bipartiteCubeFun_eq {n : ℕ} {f : (Fin n → Bool) → (Fin n → Bool) → Bool}
    (hmono : ∀ y : Fin n → Bool, Monotone (fun x ↦ f x y))
    (hanti : ∀ x : Fin n → Bool, Antitone (fun y ↦ f x y)) :
    monoDist (bipartiteCubeFun f) =
      cubeExpect (fun x : Fin n → Bool ↦ min (boolProb (f x)) (1 - boolProb (f x))) := by
  rw [bipartiteCubeFun_eq_comp_cubeCongr,
    monoDist_comp_cubeCongr (finTwoMulSumEquiv n).symm (sumCubeFun f)]
  exact monoDist_bipartite_eq (f := sumCubeFun f) hmono hanti

/-- **Khot–Minzer–Safra Bipartite Variance Sandwich** (Lemma 7, `Lemma 3.11 of [kms]`) on
$\{0, 1\}^{2n}$: for $f : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$ monotone in its first $n$
coordinates and antitone in its last $n$ coordinates,
$\mathbb{E}_x[\mathrm{Var}_y(f(x, y))] \le \varepsilon(f) \le
2\,\mathbb{E}_x[\mathrm{Var}_y(f(x, y))]$. -/
theorem kms_bipartite_monoDist_sandwich {n : ℕ} {f : (Fin n → Bool) → (Fin n → Bool) → Bool}
    (hmono : ∀ y : Fin n → Bool, Monotone (fun x ↦ f x y))
    (hanti : ∀ x : Fin n → Bool, Antitone (fun y ↦ f x y)) :
    cubeExpect (fun x : Fin n → Bool ↦ boolVar (f x)) ≤ monoDist (bipartiteCubeFun f) ∧
      monoDist (bipartiteCubeFun f) ≤ 2 * cubeExpect (fun x : Fin n → Bool ↦ boolVar (f x)) := by
  rw [bipartiteCubeFun_eq_comp_cubeCongr,
    monoDist_comp_cubeCongr (finTwoMulSumEquiv n).symm (sumCubeFun f)]
  exact ⟨cubeExpect_boolVar_le_monoDist_bipartite (f := sumCubeFun f) hmono hanti,
    monoDist_bipartite_le_two_mul_cubeExpect_boolVar (f := sumCubeFun f) hmono hanti⟩

/-- Direct $\mathrm{Fin}(2n) \to \mathrm{Bool}$ formulation of the Khot–Minzer–Safra bipartite
distance formula for $F : \{0, 1\}^{2n} \to \{0, 1\}$. -/
theorem monoDist_finTwoMul_eq {n : ℕ} {F : (Fin (2 * n) → Bool) → Bool}
    (hmono : ∀ y : Fin n → Bool,
      Monotone (fun x : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y))))
    (hanti : ∀ x : Fin n → Bool,
      Antitone (fun y : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y)))) :
    monoDist F = cubeExpect (fun x : Fin n → Bool ↦
      min (boolProb (fun y : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y))))
        (1 - boolProb (fun y : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y))))) := by
  have heq := monoDist_bipartiteCubeFun_eq hmono hanti
  rwa [bipartiteCubeFun_symm_eq F] at heq

/-- Direct $\mathrm{Fin}(2n) \to \mathrm{Bool}$ formulation of the Khot–Minzer–Safra bipartite
variance sandwich for $F : \{0, 1\}^{2n} \to \{0, 1\}$. -/
theorem kms_finTwoMul_monoDist_sandwich {n : ℕ} {F : (Fin (2 * n) → Bool) → Bool}
    (hmono : ∀ y : Fin n → Bool,
      Monotone (fun x : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y))))
    (hanti : ∀ x : Fin n → Bool,
      Antitone (fun y : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y)))) :
    cubeExpect (fun x : Fin n → Bool ↦
        boolVar (fun y : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y)))) ≤
      monoDist F ∧ monoDist F ≤ 2 * cubeExpect (fun x : Fin n → Bool ↦
        boolVar (fun y : Fin n → Bool ↦ F ((finTwoMulCubeOrderIso n).symm (x, y)))) := by
  have hsand := kms_bipartite_monoDist_sandwich hmono hanti
  rwa [bipartiteCubeFun_symm_eq F] at hsand

private lemma flipCoord_sum_elim_inr {n : ℕ} (j : Fin n) (x y : Fin n → Bool) :
    flipCoord (Sum.inr j) (Sum.elim x y) = Sum.elim x (flipCoord j y) := by
  ext (k | k); · rw [flipCoord_of_ne (Sum.elim x y) (by simp)]; rfl
  by_cases hk : k = j; · subst hk; simp
  rw [flipCoord_of_ne (Sum.elim x y) (by simp [hk]), Sum.elim_inr, Sum.elim_inr,
    flipCoord_of_ne y hk]

/-- Any bipartite function monotone in its first $n$ coordinates has zero negative influence at
every coordinate $i < n$. -/
theorem negCoordInf_bipartiteCubeFun_eq_zero_of_lt {n : ℕ}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool}
    (hmono : ∀ y : Fin n → Bool, Monotone (fun x ↦ f x y)) {i : Fin (2 * n)} (hi : i.val < n) :
    negCoordInf i (bipartiteCubeFun f) = 0 := by
  rw [bipartiteCubeFun_eq_comp_cubeCongr,
    negCoordInf_comp_cubeCongr (finTwoMulSumEquiv n).symm i (sumCubeFun f),
    finTwoMulSumEquiv_symm_of_lt hi, negCoordInf_eq_two_mul_cubeExpect]
  have hempty : ∀ w : Fin n ⊕ Fin n → Bool,
      Sum.inl ⟨i.val, hi⟩ ∉ negSensitiveCoords (sumCubeFun f) w := fun w hmem ↦ by
    rw [mem_negSensitiveCoords_iff] at hmem
    have hx_le : (fun k : Fin n ↦ w (Sum.inl k)) ≤
        fun k : Fin n ↦ flipCoord (Sum.inl ⟨i.val, hi⟩) w (Sum.inl k) :=
      fun k ↦ hmem.2 (Sum.inl k)
    have hy_eq : (fun k : Fin n ↦ flipCoord (Sum.inl ⟨i.val, hi⟩) w (Sum.inr k)) =
        fun k : Fin n ↦ w (Sum.inr k) := funext fun k ↦ flipCoord_of_ne w (by simp)
    exact not_lt_of_ge (by dsimp [sumCubeFun]; rw [hy_eq]; exact hmono _ hx_le) hmem.1
  rw [(cubeExpect_eq_zero_iff_of_nonneg fun _ ↦ by split_ifs <;> norm_num).mpr
    fun w ↦ by simp [hempty w], mul_zero]

/-- For any bipartite function $f$, the negative coordinate influence at a right-half coordinate
$i \ge n$ equals the expectation over $x$ of $\mathrm{Inf}^-_{i - n}(f(x, \cdot))$. -/
theorem negCoordInf_bipartiteCubeFun_eq_of_ge {n : ℕ}
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) {i : Fin (2 * n)} (hi : n ≤ i.val) :
    negCoordInf i (bipartiteCubeFun f) =
      cubeExpect (fun x : Fin n → Bool ↦ negCoordInf ⟨i.val - n, by omega⟩ (f x)) := by
  rw [bipartiteCubeFun_eq_comp_cubeCongr,
    negCoordInf_comp_cubeCongr (finTwoMulSumEquiv n).symm i (sumCubeFun f),
    finTwoMulSumEquiv_symm_of_ge hi, negCoordInf_eq_two_mul_cubeExpect, cubeExpect_sum_elim,
    ← cubeExpect_smul]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  rw [negCoordInf_eq_two_mul_cubeExpect]
  refine congr_arg (2 * ·) (congr_arg cubeExpect (funext fun y ↦ ?_))
  refine if_congr ?_ rfl rfl
  rw [mem_negSensitiveCoords_iff_eq, mem_negSensitiveCoords_iff_eq, flipCoord_sum_elim_inr]; rfl

end BipartiteCube

/-! ### Directed Tribes Slice and Influence Bounds -/

section DirectedTribesBounds

private lemma update_fin_congr {n : ℕ} (x : Fin n → Bool) (a : Fin n) (b : Bool) :
    (@Function.update (Fin n) (fun _ ↦ Bool) (Classical.decEq (Fin n)) x a b) =
      Function.update x a b := by convert rfl

/-- Uniform acceptance probability $\Pr_x[\bigwedge_{j \in S} x_j = 1] = 2^{-|S|}$. -/
theorem boolProb_tribeClause {n : ℕ} (S : Finset (Fin n)) :
    boolProb (tribeClause S) = ((2 : ℝ) ^ S.card)⁻¹ := by
  induction S using Finset.induction with
  | empty => simp [show (tribeClause (∅ : Finset (Fin n))) = fun _ ↦ true from
      funext tribeClause_empty]
  | insert a s ha ih =>
    rw [boolProb_def, cubeExpect_split_coord a]; simp_rw [update_fin_congr]
    have hfalse : ∀ x : Fin n → Bool,
        tribeClause (insert a s) (Function.update x a false) = false := fun x ↦ by
      rw [Bool.eq_false_iff]; intro htr
      have ha_tr := tribeClause_eq_true_iff.mp htr a (Finset.mem_insert_self a s); simp at ha_tr
    have htrue : ∀ x : Fin n → Bool,
        tribeClause (insert a s) (Function.update x a true) = tribeClause s x := fun x ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [tribeClause_eq_true_iff, Finset.forall_mem_insert, Function.update_self, true_and]
      refine ⟨fun hs j hj ↦ ?_, fun hs j hj ↦ ?_⟩
      · have hup := hs j hj; rwa [Function.update_of_ne (fun h : j = a ↦ ha (h ▸ hj))] at hup
      · rw [Function.update_of_ne (fun h : j = a ↦ ha (h ▸ hj))]; exact hs j hj
    have hpt : (fun x : Fin n → Bool ↦
        ((tribeClause (insert a s) (Function.update x a false)).toReal +
          (tribeClause (insert a s) (Function.update x a true)).toReal) / 2) =
        fun x ↦ (2⁻¹ : ℝ) * (tribeClause s x).toReal := funext fun x ↦ by
      rw [hfalse x, htrue x]; simp; ring
    rw [hpt, cubeExpect_smul, ← boolProb_def, ih, Finset.card_insert_of_notMem ha, pow_succ',
      mul_inv]

/-- `Papers.arxiv_2210_02035.directedTribes` is monotone in $x$ for every fixed $y$. -/
theorem monotone_directedTribes_left {n : ℕ} (T : Fin n → Finset (Fin n)) (y : Fin n → Bool) :
    Monotone (fun x ↦ directedTribes T x y) := by
  intro x₁ x₂ hx; rw [Bool.le_iff_imp, directedTribes_eq_true_iff, directedTribes_eq_true_iff]
  exact fun ⟨i, hi, hy⟩ ↦ ⟨i, Bool.le_iff_imp.mp (monotone_tribeClause (T i) hx) hi, hy⟩

/-- `Papers.arxiv_2210_02035.directedTribes` is antitone in $y$ for every fixed $x$. -/
theorem antitone_directedTribes_right {n : ℕ} (T : Fin n → Finset (Fin n)) (x : Fin n → Bool) :
    Antitone (fun y ↦ directedTribes T x y) := by
  intro y₁ y₂ hy; rw [Bool.le_iff_imp, directedTribes_eq_true_iff, directedTribes_eq_true_iff]
  refine fun ⟨i, hi, hy2⟩ ↦ ⟨i, hi, ?_⟩
  cases hy1 : y₁ i <;> [rfl; exact absurd (Bool.le_iff_imp.mp (hy i) hy1) (by simp [hy2])]

/-- Every coordinate $i < n$ in the first half of $\{0, 1\}^{2n}$ has zero negative influence on
`Papers.arxiv_2210_02035.directedTribesCube`. -/
theorem negCoordInf_directedTribesCube_eq_zero_of_lt {n : ℕ} (T : Fin n → Finset (Fin n))
    {i : Fin (2 * n)} (hi : i.val < n) : negCoordInf i (directedTribesCube T) = 0 := by
  rw [directedTribesCube_def]
  exact negCoordInf_bipartiteCubeFun_eq_zero_of_lt (monotone_directedTribes_left T) hi

/-- Every coordinate $i \ge n$ in the second half of $\{0, 1\}^{2n}$ has negative influence at
most $2^{-|T_{i - n}|}$ on `Papers.arxiv_2210_02035.directedTribesCube`. -/
theorem negCoordInf_directedTribesCube_le_of_ge {n : ℕ} (T : Fin n → Finset (Fin n))
    {i : Fin (2 * n)} (hi : n ≤ i.val) :
    negCoordInf i (directedTribesCube T) ≤ ((2 : ℝ) ^ (T ⟨i.val - n, by omega⟩).card)⁻¹ := by
  rw [directedTribesCube_def, negCoordInf_bipartiteCubeFun_eq_of_ge (directedTribes T) hi]
  set j : Fin n := ⟨i.val - n, by omega⟩
  rw [← boolProb_tribeClause (T j), boolProb_def]
  refine cubeExpect_mono fun x ↦ ?_
  cases hcl : tribeClause (T j) x
  · have hirrel : ∀ y : Fin n → Bool,
        directedTribes T x (flipCoord j y) = directedTribes T x y := fun y ↦ by
      apply Bool.eq_iff_iff.mpr; simp only [directedTribes_eq_true_iff]
      refine ⟨fun ⟨k, hk, hyk⟩ ↦ ?_, fun ⟨k, hk, hyk⟩ ↦ ?_⟩ <;>
      · have hkj : k ≠ j := fun h ↦ by subst h; simp [hcl] at hk
        exact ⟨k, hk, by simpa [flipCoord_of_ne y hkj] using hyk⟩
    have hnot : ∀ y : Fin n → Bool, j ∉ negSensitiveCoords (directedTribes T x) y := fun y hm ↦ by
      rw [mem_negSensitiveCoords_iff_eq, hirrel y] at hm
      rw [hm.2.1] at hm; exact Bool.false_ne_true hm.2.2.symm
    rw [negCoordInf_eq_two_mul_cubeExpect,
      (cubeExpect_eq_zero_iff_of_nonneg fun _ ↦ by split_ifs <;> norm_num).mpr
        fun y ↦ by simp [hnot y], mul_zero, Bool.toReal_false]
  · simp only [Bool.toReal_true]
    exact (negCoordInf_le_boolCoordInf j (directedTribes T x)).trans
      (boolCoordInf_le_one j (directedTribes T x))

/-- Whenever $x \in \{0, 1\}^n$ satisfies a unique clause in $T$, the slice $y \mapsto f_T(x, y)$
has $\{0, 1\}$-variance $1 / 4$. -/
theorem boolVar_directedTribes_of_card_activeTribes_eq_one {n : ℕ} {T : Fin n → Finset (Fin n)}
    {x : Fin n → Bool} (hx : (activeTribes T x).card = 1) :
    boolVar (directedTribes T x) = 1 / 4 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hx
  have hanti_dict : directedTribes T x = fun y : Fin n → Bool ↦ !(y i₀) := funext fun y ↦ by
    apply Bool.eq_iff_iff.mpr; simp only [directedTribes_eq_true_iff, Bool.not_eq_true']
    refine ⟨fun ⟨k, hk, hyk⟩ ↦ ?_, fun hy0 ↦ ?_⟩
    · have hk_eq : k = i₀ := Finset.mem_singleton.mp (hi₀ ▸ mem_activeTribes_iff.mpr hk)
      rwa [← hk_eq]
    · exact ⟨i₀, mem_activeTribes_iff.mp (hi₀ ▸ Finset.mem_singleton_self i₀), hy0⟩
  rw [hanti_dict, boolVar_not, (boolVar_dictator_and_negSensitivity_eq_zero i₀).1]

/-- Unique-clause distance-to-monotonicity lower bound:
$\frac{1}{4}\,\Pr_x[|\mathrm{activeTribes}(T, x)| = 1] \le
\varepsilon(\mathrm{directedTribesCube}(T))$. -/
theorem quarter_prob_activeTribes_eq_one_le_monoDist {n : ℕ} (T : Fin n → Finset (Fin n)) :
    (1 / 4 : ℝ) * cubeExpect (fun x : Fin n → Bool ↦
      if (activeTribes T x).card = 1 then (1 : ℝ) else 0) ≤ monoDist (directedTribesCube T) := by
  rw [← cubeExpect_smul, directedTribesCube_def]
  refine (cubeExpect_mono fun x ↦ ?_).trans (kms_bipartite_monoDist_sandwich
    (monotone_directedTribes_left T) (antitone_directedTribes_right T)).1
  split_ifs with hx
  · rw [mul_one, boolVar_directedTribes_of_card_activeTribes_eq_one hx]
  · rw [mul_zero]; exact boolVar_nonneg _

/-- Exact expected number of satisfied clauses when every clause in $T$ has width $w$:
$\mathbb{E}_x[|\mathrm{activeTribes}(T, x)|] = n \cdot 2^{-w}$. -/
theorem cubeExpect_card_activeTribes {n w : ℕ} {T : Fin n → Finset (Fin n)}
    (hw : ∀ i : Fin n, (T i).card = w) :
    cubeExpect (fun x : Fin n → Bool ↦ ((activeTribes T x).card : ℝ)) =
      (n : ℝ) * ((2 : ℝ) ^ w)⁻¹ := by
  simp_rw [card_activeTribes_eq_sum, cubeExpect_sum, ← boolProb_def, boolProb_tribeClause, hw]
  simp

/-- Markov upper bound $\Pr_x[|\mathrm{activeTribes}(T, x)| \ge 2] \le (n \cdot 2^{-w}) / 2$ when
every clause in $T$ has width $w$. -/
theorem cubeExpect_two_le_card_activeTribes_le {n w : ℕ} {T : Fin n → Finset (Fin n)}
    (hw : ∀ i : Fin n, (T i).card = w) :
    cubeExpect (fun x : Fin n → Bool ↦ if 2 ≤ (activeTribes T x).card then (1 : ℝ) else 0) ≤
      ((n : ℝ) * ((2 : ℝ) ^ w)⁻¹) / 2 := by
  rw [← cubeExpect_card_activeTribes hw, div_eq_mul_inv, mul_comm, ← cubeExpect_smul]
  refine cubeExpect_mono fun x ↦ ?_
  split_ifs with h2
  · linarith [show (2 : ℝ) ≤ ((activeTribes T x).card : ℝ) by exact_mod_cast h2]
  · positivity

end DirectedTribesBounds

end Papers.arxiv_2210_02035
