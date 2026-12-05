module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulius Norvidas, "A note on n-divisible
   positive definite functions", arXiv:2210.03503, https://arxiv.org/abs/2210.03503. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Bochner.PolyaCriterion
public import Papers.arxiv_2210_03503.Defs

/-!
# N-Divisible Positive-Definite Functions: Tent-Comb Root Family Constructions

This module establishes the sharp attainability theorems for the cardinality of $n$-th
positive-definite root families $D_n(f) = \{g \in PD(\mathbb{R}) \mid g^n = f\}$ from
Saulius Norvidas, *A note on n-divisible positive definite functions* (`arXiv:2210.03503v1`),
under standard Lean axioms.

Given any origin-symmetric open subset $E \subseteq \mathbb{R}$ with $0 \in E$, $E \ne \mathbb{R}$,
and a uniform positive lower bound $2\sigma > 0$ on the extended diameters of its connected
components, the central component around $0$ is a symmetric bounded interval $(-b_0, b_0)$ with
$\sigma \le b_0$, while the family of strictly positive components is countable and consists of
intervals $(a, b)$ with $b - a \ge 2\sigma$ together with at most one unbounded ray $(a, \infty)$.
Using shifted averages and geometric series of normalized triangular tent kernels $\Lambda_\sigma$,
each component supports a continuous nonnegative bump function bounded by $1$ whose unit-phase
reflection pairs become positive definite once balanced against $2\Lambda_\sigma$ at the origin.
Summing these phase-twisted component bumps against summable dyadic weights produces an injective
family of roots $g_p \in D_n(f)$ indexed by phase profiles $p : \Sigma_+ \to \mathbb{Z}/n\mathbb{Z}$
for $f = g_0^n \in PD_n(\mathbb{R})$ with $S_f = E$.

Combining this construction with the upper bound $|D_n(f)| \le n^{k-1}$ yields exact realization
$\mathrm{card}(D_n(f)) = n^{k-1}$ whenever $\mathrm{comp}(E) = 2k - 1$ (handling $E = \mathbb{R}$
via the constant function $1$), and yields $\mathrm{card}(D_n(f)) = \infty$ whenever
$\mathrm{comp}(E) = \infty$ and $\inf_{C} \mathrm{diam}(C) = 2\sigma > 0$. Finally, the periodic
union $\bigcup_{m \in \mathbb{Z}} (3m - 1, 3m + 1)$ provides an explicit non-degenerate witness
satisfying all hypotheses of the infinite-component theorem simultaneously.

## Main declarations

* `Papers.arxiv_2210_03503.countable_openComponents`,
  `Papers.arxiv_2210_03503.countable_posOpenComponents`,
  `Papers.arxiv_2210_03503.exists_connectedComponentIn_zero_eq_Ioo`,
  `Papers.arxiv_2210_03503.mem_posOpenComponents_eq_Ioo_or_Ioi`: countability and interval
  classification of the connected components of origin-symmetric open subsets $E \ne \mathbb{R}$.
* `Papers.arxiv_2210_03503.intervalTentBump`, `Papers.arxiv_2210_03503.rayTentBump`,
  `Papers.arxiv_2210_03503.essentialSupport_intervalTentBump`,
  `Papers.arxiv_2210_03503.isPositiveDefiniteSub_two_mul_add_intervalTentBump`,
  `Papers.arxiv_2210_03503.essentialSupport_rayTentBump`,
  `Papers.arxiv_2210_03503.isPositiveDefiniteSub_two_mul_add_rayTentBump`: shifted tent-comb
  bumps on $(a, b)$ and $(a, \infty)$ and their three-term Hermitian positive-definiteness
  estimates.
* `Papers.arxiv_2210_03503.exists_phaseFamily_posDefRoots`: unified $n$-th root phase-family
  construction for any origin-symmetric open set $E \ne \mathbb{R}$ with component diameters
  bounded below by $2\sigma$.
* `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq`,
  `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_threeComponents`: exact realization of
  $\mathrm{card}(D_n(f)) = n^{k-1}$ for any origin-symmetric open set $E$ with $0 \in E$ and
  $\mathrm{comp}(E) = 2k - 1$, plus a three-component joint-hypothesis witness.
* `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq_top`: construction of
  $f \in PD_n(\mathbb{R})$ with $S_f = E$ and $\mathrm{card}(D_n(f)) = \infty$ when
  $\mathrm{comp}(E) = \infty$ and the infimum of component extended diameters equals $2\sigma > 0$.
* `Papers.arxiv_2210_03503.periodicOpenUnion`,
  `Papers.arxiv_2210_03503.compCount_periodicOpenUnion`,
  `Papers.arxiv_2210_03503.inf_diam_openComponents_periodicOpenUnion`,
  `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_periodicOpenUnion`: explicit periodic
  open-union witness for the infinite-component theorem.

## Source correspondence

* Section 1, Theorem 2 (Equations (8)–(9)) and Section 2, Proof of Theorem 2 (Equations (29)–(50)):
  `Papers.arxiv_2210_03503.intervalTentBump`, `Papers.arxiv_2210_03503.rayTentBump`,
  `Papers.arxiv_2210_03503.exists_phaseFamily_posDefRoots`,
  `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq`.
* Section 1, Theorem 5 (Equations (17)–(19)) and Section 2, Proof of Theorem 5
  (Equations (54)–(63)): `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq_top`,
  `Papers.arxiv_2210_03503.periodicOpenUnion`,
  `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_periodicOpenUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_03503

open ComplexConjugate Filter Set TauCeti
open scoped ComplexOrder ENNReal Pointwise Topology

/-! ### 1. Interval classification and countability of connected components -/

section ComponentClassification

private lemma csInf_notMem_of_isOpen {s : Set ℝ} (hs : IsOpen s) (hb : BddBelow s) :
    sInf s ∉ s := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs (sInf s) hmem
  have hlt : sInf s - ε / 2 ∈ Metric.ball (sInf s) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  linarith [csInf_le hb (hball hlt)]

private lemma csSup_notMem_of_isOpen {s : Set ℝ} (hs : IsOpen s) (ha : BddAbove s) :
    sSup s ∉ s := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs (sSup s) hmem
  have hlt : sSup s + ε / 2 ∈ Metric.ball (sSup s) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  linarith [le_csSup ha (hball hlt)]

private lemma eq_Ioo_csInf_csSup_of_isOpen_isConnected {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsConnected s) (hb : BddBelow s) (ha : BddAbove s) :
    s = Set.Ioo (sInf s) (sSup s) ∧ sInf s < sSup s := by
  have heq : s = Set.Ioo (sInf s) (sSup s) := by
    refine Set.Subset.antisymm (fun x hx ↦ ⟨?_, ?_⟩) (hs_conn.Ioo_csInf_csSup_subset hb ha)
    · exact lt_of_le_of_ne (csInf_le hb hx) fun h ↦ csInf_notMem_of_isOpen hs_open hb (h ▸ hx)
    · exact lt_of_le_of_ne (le_csSup ha hx) fun h ↦ csSup_notMem_of_isOpen hs_open ha (h ▸ hx)
  exact ⟨heq, Set.nonempty_Ioo.mp (heq ▸ hs_conn.nonempty)⟩

private lemma eq_Ioi_csInf_of_isOpen_isConnected {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsConnected s) (hb : BddBelow s) (ha : ¬ BddAbove s) :
    s = Set.Ioi (sInf s) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (hs_conn.isPreconnected.Ioi_csInf_subset hb ha)
  exact lt_of_le_of_ne (csInf_le hb hx) fun h ↦ csInf_notMem_of_isOpen hs_open hb (h ▸ hx)

/-- The connected components of any open subset `E ⊆ ℝ` form a countable family. -/
theorem countable_openComponents {E : Set ℝ} (hE_open : IsOpen E) :
    (openComponents E).Countable :=
  (pairwiseDisjoint_openComponents E).countable_of_isOpen
    (fun _ hC ↦ isOpen_of_mem_openComponents hE_open hC)
    (fun _ hC ↦ nonempty_of_mem_openComponents hC)

/-- The strictly positive connected components of any open subset `E ⊆ ℝ` form a countable
family. -/
theorem countable_posOpenComponents {E : Set ℝ} (hE_open : IsOpen E) :
    (posOpenComponents E).Countable :=
  (countable_openComponents hE_open).mono fun _ hC ↦ (mem_posOpenComponents_iff.mp hC).1

/-- For an origin-symmetric proper open subset `E ⊆ ℝ` containing `0` whose connected components
have extended diameter at least `ENNReal.ofReal (2 * σ)`, the central component
`connectedComponentIn E 0` is a symmetric bounded open interval `(-b₀, b₀)` with `0 < b₀` and
`σ ≤ b₀`. -/
theorem exists_connectedComponentIn_zero_eq_Ioo {E : Set ℝ} (hE_open : IsOpen E)
    (h0 : 0 ∈ E) (hsym : -E = E) (hE_univ : E ≠ Set.univ) {σ : ℝ}
    (hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ σ ≤ b₀ ∧ connectedComponentIn E 0 = Set.Ioo (-b₀) b₀ := by
  set C₀ := connectedComponentIn E 0
  have hC₀_mem : C₀ ∈ openComponents E := connectedComponentIn_mem_openComponents h0
  have hC₀_open : IsOpen C₀ := isOpen_of_mem_openComponents hE_open hC₀_mem
  have hC₀_conn : IsConnected C₀ := isConnected_of_mem_openComponents hC₀_mem
  have hC₀_sym : -C₀ = C₀ :=
    (neg_eq_self_iff_eq_connectedComponentIn_zero h0 hsym hC₀_mem).mpr rfl
  have hC₀_univ : C₀ ≠ Set.univ := fun huniv ↦
    hE_univ (Set.eq_univ_of_subset (subset_of_mem_openComponents hC₀_mem) huniv)
  have hbdd_iff : BddAbove C₀ ↔ BddBelow C₀ := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨-M, fun x hx ↦ ?_⟩
      have hnx : -x ∈ C₀ := by rw [← hC₀_sym]; exact Set.neg_mem_neg.mpr hx
      linarith [hM hnx]
    · rintro ⟨m, hm⟩
      refine ⟨-m, fun x hx ↦ ?_⟩
      have hnx : -x ∈ C₀ := by rw [← hC₀_sym]; exact Set.neg_mem_neg.mpr hx
      linarith [hm hnx]
  have ha : BddAbove C₀ := by
    by_contra hna
    exact hC₀_univ (hC₀_conn.isPreconnected.eq_univ_of_unbounded (hbdd_iff.not.mp hna) hna)
  obtain ⟨hIoo, hlt⟩ :=
    eq_Ioo_csInf_csSup_of_isOpen_isConnected hC₀_open hC₀_conn (hbdd_iff.mp ha) ha
  have hneg_Ioo : -Set.Ioo (sInf C₀) (sSup C₀) = Set.Ioo (-sSup C₀) (-sInf C₀) := by
    ext x
    simp only [Set.mem_neg, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hInf_eq : sInf C₀ = -sSup C₀ := by
    have heq_Ioo : Set.Ioo (-sSup C₀) (-sInf C₀) = Set.Ioo (sInf C₀) (sSup C₀) := by
      rw [← hneg_Ioo, ← hIoo, hC₀_sym]
    have hcs := congrArg sInf heq_Ioo
    rw [csInf_Ioo (by linarith : -sSup C₀ < -sInf C₀), csInf_Ioo hlt] at hcs
    exact hcs.symm
  have hC₀_eq : C₀ = Set.Ioo (-sSup C₀) (sSup C₀) := by rwa [← hInf_eq]
  have hb₀_pos : 0 < sSup C₀ := by
    have h0_mem : (0 : ℝ) ∈ C₀ := mem_connectedComponentIn h0
    rw [hC₀_eq] at h0_mem
    exact h0_mem.2
  have hdiam_C₀ : ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal (2 * sSup C₀) := by
    have hd := hdiam C₀ hC₀_mem
    rw [hC₀_eq, Real.ediam_Ioo, sub_neg_eq_add, ← two_mul] at hd
    exact hd
  have h2le : 2 * σ ≤ 2 * sSup C₀ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdiam_C₀
  exact ⟨sSup C₀, hb₀_pos, by linarith, hC₀_eq⟩

private lemma posOpenComponent_bddAbove_spec {E C : Set ℝ} (hE_open : IsOpen E)
    (hC : C ∈ posOpenComponents E) {σ : ℝ}
    (hdiam : ENNReal.ofReal (2 * σ) ≤ Metric.ediam C) (ha : BddAbove C) :
    0 ≤ sInf C ∧ 2 * σ ≤ sSup C - sInf C ∧ C = Set.Ioo (sInf C) (sSup C) := by
  obtain ⟨hC_mem, hC_pos⟩ := mem_posOpenComponents_iff.mp hC
  have hC_open : IsOpen C := isOpen_of_mem_openComponents hE_open hC_mem
  have hC_conn : IsConnected C := isConnected_of_mem_openComponents hC_mem
  have hb : BddBelow C := ⟨0, fun x hx ↦ (hC_pos hx).le⟩
  have h0_le : 0 ≤ sInf C := le_csInf hC_conn.nonempty fun x hx ↦ (hC_pos hx).le
  obtain ⟨hIoo, hlt⟩ := eq_Ioo_csInf_csSup_of_isOpen_isConnected hC_open hC_conn hb ha
  have hd : ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal (sSup C - sInf C) := by
    have hd' := hdiam
    rw [hIoo, Real.ediam_Ioo] at hd'
    exact hd'
  have hlen : 2 * σ ≤ sSup C - sInf C :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hlt.le)).mp hd
  exact ⟨h0_le, hlen, hIoo⟩

private lemma posOpenComponent_not_bddAbove_spec {E C : Set ℝ} (hE_open : IsOpen E)
    (hC : C ∈ posOpenComponents E) (ha : ¬ BddAbove C) :
    0 ≤ sInf C ∧ C = Set.Ioi (sInf C) := by
  obtain ⟨hC_mem, hC_pos⟩ := mem_posOpenComponents_iff.mp hC
  have hC_open : IsOpen C := isOpen_of_mem_openComponents hE_open hC_mem
  have hC_conn : IsConnected C := isConnected_of_mem_openComponents hC_mem
  have hb : BddBelow C := ⟨0, fun x hx ↦ (hC_pos hx).le⟩
  have h0_le : 0 ≤ sInf C := le_csInf hC_conn.nonempty fun x hx ↦ (hC_pos hx).le
  exact ⟨h0_le, eq_Ioi_csInf_of_isOpen_isConnected hC_open hC_conn hb ha⟩

/-- Every strictly positive connected component `C ∈ posOpenComponents E` of an open set `E ⊆ ℝ`
with extended diameter at least `ENNReal.ofReal (2 * σ)` is either a bounded open interval `(a, b)`
with `0 ≤ a` and `2 * σ ≤ b - a`, or an unbounded open ray `(a, ∞)` with `0 ≤ a`. -/
theorem mem_posOpenComponents_eq_Ioo_or_Ioi {E C : Set ℝ} (hE_open : IsOpen E)
    (hC : C ∈ posOpenComponents E) {σ : ℝ}
    (hdiam : ENNReal.ofReal (2 * σ) ≤ Metric.ediam C) :
    (∃ a b : ℝ, 0 ≤ a ∧ 2 * σ ≤ b - a ∧ C = Set.Ioo a b) ∨
      (∃ a : ℝ, 0 ≤ a ∧ C = Set.Ioi a) := by
  by_cases ha : BddAbove C
  · obtain ⟨h0_le, hlen, hIoo⟩ := posOpenComponent_bddAbove_spec hE_open hC hdiam ha
    exact Or.inl ⟨sInf C, sSup C, h0_le, hlen, hIoo⟩
  · obtain ⟨h0_le, hIoi⟩ := posOpenComponent_not_bddAbove_spec hE_open hC ha
    exact Or.inr ⟨sInf C, h0_le, hIoi⟩

end ComponentClassification

/-! ### 2. Shifted tent-comb bumps on bounded intervals and unbounded rays -/

section TentCombBumps

private lemma tentKernel_pos_of_abs_lt {σ t : ℝ} (hσ : 0 < σ) (ht : |t| < σ) :
    0 < tentKernel σ t := by
  rw [tentKernel_of_pos hσ]
  exact lt_max_of_lt_right (sub_pos.mpr ((div_lt_one hσ).mpr ht))

private lemma abs_lt_of_tentKernel_ne_zero {σ t : ℝ} (hne : tentKernel σ t ≠ 0) :
    |t| < σ := by
  by_contra hge
  exact hne (tentKernel_eq_zero_of_le_abs (not_lt.mp hge))

private lemma hasSum_half_pow_succ : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) 1 := by
  have hgeom : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) ((1 - 1 / 2 : ℝ)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r) 1 := by
    convert hgeom.mul_left (1 / 2 : ℝ) using 1
    norm_num
  exact hmul.congr_fun fun r ↦ pow_succ' (1 / 2 : ℝ) r

private lemma isPositiveDefiniteSub_tsum {ι : Type*} {F : ι → ℝ → ℂ}
    (hpd : ∀ i, IsPositiveDefiniteSub (F i)) (hsum : ∀ x, Summable (fun i ↦ F i x)) :
    IsPositiveDefiniteSub (fun x ↦ ∑' i, F i x) :=
  IsPositiveDefiniteSub.of_tendsto
    (Eventually.of_forall fun s : Finset ι ↦ IsPositiveDefiniteSub.sum (s := s) fun i _ ↦ hpd i)
    (fun x ↦ (hsum x).hasSum)

/-- Normalized uniform tent-comb bump on a bounded open interval `(a, b)`, averaging `N + 1`
equally spaced shifts of `tentKernel σ` across `[a + σ, b - σ]` with
`N = ⌊(b - a - 2 * σ) / σ⌋₊ + 1`. -/
noncomputable def intervalTentBump (σ a b x : ℝ) : ℝ :=
  let N : ℕ := ⌊(b - a - 2 * σ) / σ⌋₊ + 1
  (1 / (N + 1 : ℝ)) * ∑ s : Fin (N + 1),
    tentKernel σ (x - (a + σ + ((s : ℝ) / (N : ℝ)) * (b - a - 2 * σ)))

/-- Function-level definitional expansion of `Papers.arxiv_2210_03503.intervalTentBump`. -/
theorem intervalTentBump_def (σ a b : ℝ) :
    intervalTentBump σ a b = fun x ↦
      let N : ℕ := ⌊(b - a - 2 * σ) / σ⌋₊ + 1
      (1 / (N + 1 : ℝ)) * ∑ s : Fin (N + 1),
        tentKernel σ (x - (a + σ + ((s : ℝ) / (N : ℝ)) * (b - a - 2 * σ))) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.intervalTentBump`. -/
@[grind =]
theorem intervalTentBump_apply (σ a b x : ℝ) :
    intervalTentBump σ a b x =
      let N : ℕ := ⌊(b - a - 2 * σ) / σ⌋₊ + 1
      (1 / (N + 1 : ℝ)) * ∑ s : Fin (N + 1),
        tentKernel σ (x - (a + σ + ((s : ℝ) / (N : ℝ)) * (b - a - 2 * σ))) := by
  rfl

/-- `intervalTentBump σ a b` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_intervalTentBump (σ a b : ℝ) : Continuous (intervalTentBump σ a b) := by
  rw [intervalTentBump_def]
  fun_prop

/-- `intervalTentBump σ a b x` is nonnegative for all `σ a b x : ℝ`. -/
theorem intervalTentBump_nonneg (σ a b x : ℝ) : 0 ≤ intervalTentBump σ a b x := by
  rw [intervalTentBump_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ tentKernel_nonneg _ _)

/-- `intervalTentBump σ a b x ≤ 1` for all `σ a b x : ℝ`. -/
theorem intervalTentBump_le_one (σ a b x : ℝ) : intervalTentBump σ a b x ≤ 1 := by
  set N : ℕ := ⌊(b - a - 2 * σ) / σ⌋₊ + 1
  let τ : Fin (N + 1) → ℝ := fun s ↦ a + σ + ((s : ℝ) / (N : ℝ)) * (b - a - 2 * σ)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hval : intervalTentBump σ a b x =
      (1 / ((N : ℝ) + 1)) * ∑ s : Fin (N + 1), tentKernel σ (x - τ s) := rfl
  rw [hval]
  have hsum_le : (∑ s : Fin (N + 1), tentKernel σ (x - τ s)) ≤ (N : ℝ) + 1 := by
    calc
      (∑ s : Fin (N + 1), tentKernel σ (x - τ s))
        ≤ ∑ _s : Fin (N + 1), (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ tentKernel_le_one _ _
      _ = (N : ℝ) + 1 := by simp [Nat.cast_add, Nat.cast_one]
  calc
    (1 / ((N : ℝ) + 1)) * ∑ s : Fin (N + 1), tentKernel σ (x - τ s)
      ≤ (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := one_div_mul_cancel hN_pos.ne'

/-- When `0 < σ` and `2 * σ ≤ b - a`, the strict nonvanishing set of `intervalTentBump σ a b` is
precisely the bounded open interval `(a, b)`. -/
theorem essentialSupport_intervalTentBump {σ a b : ℝ} (hσ : 0 < σ) (hab : 2 * σ ≤ b - a) :
    {x : ℝ | intervalTentBump σ a b x ≠ 0} = Set.Ioo a b := by
  set L : ℝ := b - a - 2 * σ
  have hL_nonneg : 0 ≤ L := by dsimp only [L]; linarith
  set N : ℕ := ⌊L / σ⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let τ : Fin (N + 1) → ℝ := fun s ↦ a + σ + ((s : ℝ) / (N : ℝ)) * L
  have hval : ∀ y : ℝ, intervalTentBump σ a b y =
      (1 / ((N : ℝ) + 1)) * ∑ s : Fin (N + 1), tentKernel σ (y - τ s) := fun _ ↦ rfl
  have hτ_bounds : ∀ s : Fin (N + 1), a + σ ≤ τ s ∧ τ s ≤ b - σ := by
    intro s
    have hs_le : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ s.2
    have hdiv_nonneg : 0 ≤ (s : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv_le : (s : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hs_le
    exact ⟨by dsimp only [τ]; linarith [mul_nonneg hdiv_nonneg hL_nonneg],
      by dsimp only [τ, L]; nlinarith [mul_le_mul_of_nonneg_right hdiv_le hL_nonneg]⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · intro hne
    rw [hval x] at hne
    have hsum_ne : (∑ s : Fin (N + 1), tentKernel σ (x - τ s)) ≠ 0 :=
      fun hs0 ↦ hne (mul_eq_zero_of_right _ hs0)
    obtain ⟨s, -, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_lt_of_tentKernel_ne_zero hs_ne)
    obtain ⟨hτ_lo, hτ_hi⟩ := hτ_bounds s
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hax, hxb⟩
    suffices h_ex : ∃ s : Fin (N + 1), |x - τ s| < σ by
      obtain ⟨s₀, hs₀⟩ := h_ex
      have hsum_pos : 0 < ∑ s : Fin (N + 1), tentKernel σ (x - τ s) :=
        Finset.sum_pos' (fun s _ ↦ tentKernel_nonneg _ _)
          ⟨s₀, Finset.mem_univ s₀, tentKernel_pos_of_abs_lt hσ hs₀⟩
      rw [hval x]
      exact (mul_pos (one_div_pos.mpr hNp1_pos) hsum_pos).ne'
    by_cases hx_left : x < a + σ
    · refine ⟨⟨0, Nat.zero_lt_succ N⟩, ?_⟩
      have hτ0 : τ ⟨0, Nat.zero_lt_succ N⟩ = a + σ := by simp [τ]
      rw [hτ0, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · by_cases hx_right : b - σ ≤ x
      · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
        have hτN : τ ⟨N, Nat.lt_succ_self N⟩ = b - σ := by
          dsimp only [τ, L]
          rw [div_self hN_pos.ne']
          ring
        rw [hτN, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · push Not at hx_left hx_right
        have hL_pos : 0 < L := by dsimp only [L]; linarith
        set step : ℝ := L / (N : ℝ)
        have hstep_pos : 0 < step := div_pos hL_pos hN_pos
        have hstep_lt : step < σ := by
          have hfl : L / σ < (N : ℝ) := by
            dsimp only [N]
            rw [Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one (L / σ)
          exact (div_lt_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ hσ).mp hfl])
        set k : ℕ := ⌊(x - (a + σ)) / step⌋₊
        have hquot_nonneg : 0 ≤ (x - (a + σ)) / step := div_nonneg (by linarith) hstep_pos.le
        have hquot_lt : (x - (a + σ)) / step < (N : ℝ) := by
          rw [div_lt_iff₀ hstep_pos, mul_div_cancel₀ L hN_pos.ne']
          dsimp only [L]
          linarith
        have hk_lt_N : k < N := (Nat.floor_lt hquot_nonneg).mpr hquot_lt
        refine ⟨⟨k, Nat.lt_succ_of_lt hk_lt_N⟩, ?_⟩
        have hτk : τ ⟨k, Nat.lt_succ_of_lt hk_lt_N⟩ = a + σ + (k : ℝ) * step := by
          dsimp only [τ, step]; ring
        have hlo_k : (k : ℝ) * step ≤ x - (a + σ) :=
          (le_div_iff₀ hstep_pos).mp (Nat.floor_le hquot_nonneg)
        have hhi_k : x - (a + σ) < ((k : ℝ) + 1) * step :=
          (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((x - (a + σ)) / step))
        rw [hτk, abs_lt]
        exact ⟨by linarith, by linarith⟩

/-- Three-term Hermitian positive definiteness for `intervalTentBump`: for any unit complex phase
`‖z‖ = 1`, balancing `z * intervalTentBump σ a b x + conj z * intervalTentBump σ a b (-x)` with
`2 * tentKernel σ x` yields a positive-definite function. -/
theorem isPositiveDefiniteSub_two_mul_add_intervalTentBump (σ a b : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    IsPositiveDefiniteSub (fun x : ℝ ↦
      2 * (tentKernel σ x : ℂ) + z * (intervalTentBump σ a b x : ℂ) +
        conj z * (intervalTentBump σ a b (-x) : ℂ)) := by
  set N : ℕ := ⌊(b - a - 2 * σ) / σ⌋₊ + 1
  let τ : Fin (N + 1) → ℝ := fun s ↦ a + σ + ((s : ℝ) / (N : ℝ)) * (b - a - 2 * σ)
  have hNp1_ne : ((N : ℝ) + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (N : ℝ) + 1 ≠ 0)
  have hval : ∀ y : ℝ, intervalTentBump σ a b y =
      (1 / ((N : ℝ) + 1)) * ∑ s : Fin (N + 1), tentKernel σ (y - τ s) := fun _ ↦ rfl
  have heq : (fun x : ℝ ↦
      2 * (tentKernel σ x : ℂ) + z * (intervalTentBump σ a b x : ℂ) +
        conj z * (intervalTentBump σ a b (-x) : ℂ)) =
      fun x : ℝ ↦ (1 / ((N : ℝ) + 1)) • ∑ s : Fin (N + 1),
        (2 * (tentKernel σ x : ℂ) + z * (tentKernel σ (x - τ s) : ℂ) +
          conj z * (tentKernel σ (x + τ s) : ℂ)) := by
    ext x
    rw [hval x, hval (-x)]
    have hneg_eq : ∀ s : Fin (N + 1), tentKernel σ (-x - τ s) = tentKernel σ (x + τ s) := fun s ↦ by
      rw [show -x - τ s = -(x + τ s) by ring, tentKernel_neg]
    simp_rw [hneg_eq]
    rw [Complex.real_smul, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hNp1_ne]
  rw [heq]
  exact (IsPositiveDefiniteSub.sum fun s _ ↦
    isPositiveDefiniteSub_two_mul_add_unit_shift (isPositiveDefiniteSub_tentKernel σ) (τ s)
      hz).real_smul (by positivity)

/-- Dyadically weighted tent-comb bump on the unbounded open ray `(a, ∞)`, defined by
`∑' r : ℕ, (1 / 2) ^ (r + 1) * tentKernel σ (x - (a + (r + 1) * σ))`. -/
noncomputable def rayTentBump (σ a x : ℝ) : ℝ :=
  ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x - (a + ((r + 1 : ℕ) : ℝ) * σ))

/-- Function-level definitional expansion of `Papers.arxiv_2210_03503.rayTentBump`. -/
theorem rayTentBump_def (σ a : ℝ) :
    rayTentBump σ a = fun x ↦
      ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x - (a + ((r + 1 : ℕ) : ℝ) * σ)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.rayTentBump`. -/
@[grind =]
theorem rayTentBump_apply (σ a x : ℝ) :
    rayTentBump σ a x =
      ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x - (a + ((r + 1 : ℕ) : ℝ) * σ)) := by
  rfl

private lemma summable_rayTentBump_term (σ a x : ℝ) :
    Summable (fun r : ℕ ↦
      (1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x - (a + ((r + 1 : ℕ) : ℝ) * σ))) :=
  Summable.of_nonneg_of_le
    (fun r ↦ mul_nonneg (by positivity) (tentKernel_nonneg _ _))
    (fun r ↦ mul_le_of_le_one_right (by positivity) (tentKernel_le_one _ _))
    hasSum_half_pow_succ.summable

/-- `rayTentBump σ a` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_rayTentBump (σ a : ℝ) : Continuous (rayTentBump σ a) := by
  rw [rayTentBump_def]
  refine continuous_tsum
    (fun r ↦ continuous_const.mul ((continuous_tentKernel σ).comp
      (continuous_id.sub continuous_const)))
    hasSum_half_pow_succ.summable
    (fun r x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tentKernel_nonneg _ _))]
  exact mul_le_of_le_one_right (by positivity) (tentKernel_le_one _ _)

/-- `rayTentBump σ a x` is nonnegative for all `σ a x : ℝ`. -/
theorem rayTentBump_nonneg (σ a x : ℝ) : 0 ≤ rayTentBump σ a x := by
  rw [rayTentBump_apply]
  exact tsum_nonneg fun r ↦ mul_nonneg (by positivity) (tentKernel_nonneg _ _)

/-- `rayTentBump σ a x ≤ 1` for all `σ a x : ℝ`. -/
theorem rayTentBump_le_one (σ a x : ℝ) : rayTentBump σ a x ≤ 1 := by
  calc
    rayTentBump σ a x
      ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) := by
        rw [rayTentBump_apply]
        exact (summable_rayTentBump_term σ a x).tsum_le_tsum
          (fun r ↦ mul_le_of_le_one_right (by positivity) (tentKernel_le_one _ _))
          hasSum_half_pow_succ.summable
    _ = 1 := hasSum_half_pow_succ.tsum_eq

/-- When `0 < σ`, the strict nonvanishing set of `rayTentBump σ a` is the open ray `(a, ∞)`. -/
theorem essentialSupport_rayTentBump {σ a : ℝ} (hσ : 0 < σ) :
    {x : ℝ | rayTentBump σ a x ≠ 0} = Set.Ioi a := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · intro hne
    by_contra hle
    push Not at hle
    apply hne
    rw [rayTentBump_apply]
    have hzero : (fun r : ℕ ↦
        (1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x - (a + ((r + 1 : ℕ) : ℝ) * σ))) =
        fun _ ↦ 0 := by
      ext r
      have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have habs : σ ≤ |x - (a + ((r + 1 : ℕ) : ℝ) * σ)| := by
        have hneg : x - (a + ((r + 1 : ℕ) : ℝ) * σ) ≤ -σ := by
          nlinarith [mul_le_mul_of_nonneg_right hr1 hσ.le]
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [tentKernel_eq_zero_of_le_abs habs, mul_zero]
    rw [hzero, tsum_zero]
  · intro hax
    set t : ℝ := (x - a) / σ
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hax) hσ
    have h_ex : ∃ r : ℕ, |x - (a + ((r + 1 : ℕ) : ℝ) * σ)| < σ := by
      by_cases ht2 : t < 2
      · refine ⟨0, ?_⟩
        have hdiff : x - (a + ((0 + 1 : ℕ) : ℝ) * σ) = (t - 1) * σ := by
          dsimp only [t]; push_cast; field_simp [hσ.ne']; ring
        rw [hdiff, abs_mul, abs_of_pos hσ]
        have habs_t : |t - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith
      · push Not at ht2
        have hfl_ge : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht2
        refine ⟨⌊t⌋₊ - 1, ?_⟩
        have hr_eq : ⌊t⌋₊ - 1 + 1 = ⌊t⌋₊ := by omega
        rw [hr_eq]
        have hdiff : x - (a + (⌊t⌋₊ : ℝ) * σ) = (t - (⌊t⌋₊ : ℝ)) * σ := by
          dsimp only [t]; field_simp [hσ.ne']; ring
        rw [hdiff, abs_mul, abs_of_pos hσ]
        have hlo : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_pos.le
        have hhi : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
        have habs_t : |t - (⌊t⌋₊ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith
    obtain ⟨r₀, hr₀⟩ := h_ex
    have hterm_pos :
        0 < (1 / 2 : ℝ) ^ (r₀ + 1) * tentKernel σ (x - (a + ((r₀ + 1 : ℕ) : ℝ) * σ)) :=
      mul_pos (by positivity) (tentKernel_pos_of_abs_lt hσ hr₀)
    have hle_tsum :
        (1 / 2 : ℝ) ^ (r₀ + 1) * tentKernel σ (x - (a + ((r₀ + 1 : ℕ) : ℝ) * σ)) ≤
          rayTentBump σ a x := by
      rw [rayTentBump_apply]
      exact (summable_rayTentBump_term σ a x).le_tsum r₀
        fun r _ ↦ mul_nonneg (by positivity) (tentKernel_nonneg _ _)
    exact (lt_of_lt_of_le hterm_pos hle_tsum).ne'

/-- Three-term Hermitian positive definiteness for `rayTentBump`: for any unit complex phase
`‖z‖ = 1`, balancing `z * rayTentBump σ a x + conj z * rayTentBump σ a (-x)` with
`2 * tentKernel σ x` yields a positive-definite function. -/
theorem isPositiveDefiniteSub_two_mul_add_rayTentBump (σ a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    IsPositiveDefiniteSub (fun x : ℝ ↦
      2 * (tentKernel σ x : ℂ) + z * (rayTentBump σ a x : ℂ) +
        conj z * (rayTentBump σ a (-x) : ℂ)) := by
  let τ : ℕ → ℝ := fun r ↦ a + ((r + 1 : ℕ) : ℝ) * σ
  let F : ℕ → ℝ → ℂ := fun r x ↦ ((1 / 2 : ℝ) ^ (r + 1)) •
    (2 * (tentKernel σ x : ℂ) + z * (tentKernel σ (x - τ r) : ℂ) +
      conj z * (tentKernel σ (x + τ r) : ℂ))
  have hF_pd : ∀ r : ℕ, IsPositiveDefiniteSub (F r) := fun r ↦
    (isPositiveDefiniteSub_two_mul_add_unit_shift (isPositiveDefiniteSub_tentKernel σ) (τ r)
      hz).real_smul (by positivity)
  have hhasSum : ∀ x : ℝ, HasSum (fun r ↦ F r x)
      (2 * (tentKernel σ x : ℂ) + z * (rayTentBump σ a x : ℂ) +
        conj z * (rayTentBump σ a (-x) : ℂ)) := by
    intro x
    have h1 : HasSum (fun r : ℕ ↦ (((1 / 2 : ℝ) ^ (r + 1) : ℝ) : ℂ) * (2 * (tentKernel σ x : ℂ)))
        (2 * (tentKernel σ x : ℂ)) := by
      simpa using (Complex.hasSum_ofReal.mpr hasSum_half_pow_succ).mul_right
        (2 * (tentKernel σ x : ℂ))
    have h2 : HasSum (fun r : ℕ ↦
          z * ((((1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x - τ r) : ℝ)) : ℂ))
        (z * (rayTentBump σ a x : ℂ)) := by
      rw [rayTentBump_apply]
      exact (Complex.hasSum_ofReal.mpr (summable_rayTentBump_term σ a x).hasSum).mul_left z
    have h3 : HasSum (fun r : ℕ ↦
          conj z * ((((1 / 2 : ℝ) ^ (r + 1) * tentKernel σ (x + τ r) : ℝ)) : ℂ))
        (conj z * (rayTentBump σ a (-x) : ℂ)) := by
      have hneg_pt : ∀ r : ℕ, tentKernel σ (x + τ r) = tentKernel σ (-x - τ r) := fun r ↦ by
        rw [show -x - τ r = -(x + τ r) by ring, tentKernel_neg]
      simp_rw [hneg_pt]
      rw [rayTentBump_apply]
      exact (Complex.hasSum_ofReal.mpr (summable_rayTentBump_term σ a (-x)).hasSum).mul_left
        (conj z)
    refine ((h1.add h2).add h3).congr_fun fun r ↦ ?_
    dsimp only [F]
    rw [Complex.real_smul]
    push_cast
    ring
  have heq : (fun x : ℝ ↦
      2 * (tentKernel σ x : ℂ) + z * (rayTentBump σ a x : ℂ) +
        conj z * (rayTentBump σ a (-x) : ℂ)) = fun x : ℝ ↦ ∑' r : ℕ, F r x :=
    funext fun x ↦ (hhasSum x).tsum_eq.symm
  rw [heq]
  exact isPositiveDefiniteSub_tsum hF_pd fun x ↦ (hhasSum x).summable

end TentCombBumps

/-! ### 3. Unified phase-family construction on origin-symmetric open sets (`E ≠ Set.univ`) -/

section UnifiedPhaseFamily

private lemma coe_mem_openComponents {E : Set ℝ} (C : posOpenComponents E) :
    C.1 ∈ openComponents E :=
  (mem_posOpenComponents_iff.mp C.2).1

private lemma coe_subset_Ioi {E : Set ℝ} (C : posOpenComponents E) :
    C.1 ⊆ Set.Ioi 0 :=
  (mem_posOpenComponents_iff.mp C.2).2

private noncomputable def componentTentBump (σ : ℝ) (C : Set ℝ) : ℝ → ℝ := by
  classical
  exact if BddAbove C then intervalTentBump σ (sInf C) (sSup C) else rayTentBump σ (sInf C)

private lemma continuous_componentTentBump (σ : ℝ) (C : Set ℝ) :
    Continuous (componentTentBump σ C) := by
  classical
  dsimp only [componentTentBump]
  split_ifs
  · exact continuous_intervalTentBump σ (sInf C) (sSup C)
  · exact continuous_rayTentBump σ (sInf C)

private lemma componentTentBump_nonneg (σ : ℝ) (C : Set ℝ) (x : ℝ) :
    0 ≤ componentTentBump σ C x := by
  classical
  dsimp only [componentTentBump]
  split_ifs
  · exact intervalTentBump_nonneg σ (sInf C) (sSup C) x
  · exact rayTentBump_nonneg σ (sInf C) x

private lemma componentTentBump_le_one (σ : ℝ) (C : Set ℝ) (x : ℝ) :
    componentTentBump σ C x ≤ 1 := by
  classical
  dsimp only [componentTentBump]
  split_ifs
  · exact intervalTentBump_le_one σ (sInf C) (sSup C) x
  · exact rayTentBump_le_one σ (sInf C) x

private lemma essentialSupport_componentTentBump {E C : Set ℝ} (hE_open : IsOpen E)
    (hC : C ∈ posOpenComponents E) {σ : ℝ} (hσ : 0 < σ)
    (hdiam : ENNReal.ofReal (2 * σ) ≤ Metric.ediam C) :
    {x : ℝ | componentTentBump σ C x ≠ 0} = C := by
  classical
  dsimp only [componentTentBump]
  split_ifs with ha
  · obtain ⟨-, hlen, hIoo⟩ := posOpenComponent_bddAbove_spec hE_open hC hdiam ha
    rw [essentialSupport_intervalTentBump hσ hlen, ← hIoo]
  · obtain ⟨-, hIoi⟩ := posOpenComponent_not_bddAbove_spec hE_open hC ha
    rw [essentialSupport_rayTentBump hσ, ← hIoi]

private lemma componentTentBump_eq_zero_of_notMem {E : Set ℝ} (hE_open : IsOpen E)
    {σ : ℝ} (hσ : 0 < σ)
    (hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C)
    (C : posOpenComponents E) {x : ℝ} (hx : x ∉ C.1) :
    componentTentBump σ C.1 x = 0 :=
  not_imp_comm.mp
    (Set.ext_iff.mp (essentialSupport_componentTentBump hE_open C.2 hσ
      (hdiam C.1 (coe_mem_openComponents C))) x).mp hx

private lemma isPositiveDefiniteSub_two_mul_add_componentTentBump (σ : ℝ) (C : Set ℝ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    IsPositiveDefiniteSub (fun x : ℝ ↦
      2 * (tentKernel σ x : ℂ) + z * (componentTentBump σ C x : ℂ) +
        conj z * (componentTentBump σ C (-x) : ℂ)) := by
  classical
  dsimp only [componentTentBump]
  split_ifs
  · exact isPositiveDefiniteSub_two_mul_add_intervalTentBump σ (sInf C) (sSup C) hz
  · exact isPositiveDefiniteSub_two_mul_add_rayTentBump σ (sInf C) hz

private noncomputable def centralTentBump (σ b₀ x : ℝ) : ℝ :=
  4 * tentKernel σ x +
    (1 / 2 : ℝ) * (intervalTentBump σ (-b₀) b₀ x + intervalTentBump σ (-b₀) b₀ (-x))

private lemma continuous_centralTentBump (σ b₀ : ℝ) : Continuous (centralTentBump σ b₀) := by
  unfold centralTentBump
  fun_prop

private lemma four_le_centralTentBump_zero {σ : ℝ} (hσ : 0 < σ) (b₀ : ℝ) :
    4 ≤ centralTentBump σ b₀ 0 := by
  unfold centralTentBump
  rw [tentKernel_zero_right hσ]
  linarith [intervalTentBump_nonneg σ (-b₀) b₀ 0, intervalTentBump_nonneg σ (-b₀) b₀ (-0)]

private lemma centralTentBump_ne_zero_iff {σ b₀ : ℝ} (hσ : 0 < σ) (hσb₀ : σ ≤ b₀) (x : ℝ) :
    centralTentBump σ b₀ x ≠ 0 ↔ x ∈ Set.Ioo (-b₀) b₀ := by
  have hb₀_len : 2 * σ ≤ b₀ - -b₀ := by linarith
  have hmid_iff : ∀ y : ℝ, intervalTentBump σ (-b₀) b₀ y ≠ 0 ↔ y ∈ Set.Ioo (-b₀) b₀ :=
    fun y ↦ Set.ext_iff.mp (essentialSupport_intervalTentBump hσ hb₀_len) y
  constructor
  · intro hne
    by_contra hx_not
    apply hne
    have habs_ge : b₀ ≤ |x| := by
      rw [Set.mem_Ioo, not_and_or] at hx_not
      rcases hx_not with hle | hge
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have ht0 : tentKernel σ x = 0 := tentKernel_eq_zero_of_le_abs (hσb₀.trans habs_ge)
    have hm1 : intervalTentBump σ (-b₀) b₀ x = 0 := not_imp_comm.mp (hmid_iff x).mp hx_not
    have hnx_not : -x ∉ Set.Ioo (-b₀) b₀ :=
      fun hnx ↦ hx_not ⟨by linarith [hnx.2], by linarith [hnx.1]⟩
    have hm2 : intervalTentBump σ (-b₀) b₀ (-x) = 0 := not_imp_comm.mp (hmid_iff (-x)).mp hnx_not
    unfold centralTentBump
    rw [ht0, hm1, hm2]
    ring
  · intro hx_mem
    have hm_pos : 0 < intervalTentBump σ (-b₀) b₀ x :=
      lt_of_le_of_ne (intervalTentBump_nonneg σ (-b₀) b₀ x) ((hmid_iff x).mpr hx_mem).symm
    have hu_pos : 0 < centralTentBump σ b₀ x := by
      unfold centralTentBump
      linarith [tentKernel_nonneg σ x, intervalTentBump_nonneg σ (-b₀) b₀ (-x)]
    exact hu_pos.ne'

private noncomputable def phaseRootTerm {E : Set ℝ} (σ : ℝ) (w : posOpenComponents E → ℝ)
    (n : ℕ) (p : posOpenComponents E → ZMod n) (C : posOpenComponents E) (x : ℝ) : ℂ :=
  (w C : ℂ) *
    (unitPhase n (p C) * (componentTentBump σ C.1 x : ℂ) +
      conj (unitPhase n (p C)) * (componentTentBump σ C.1 (-x) : ℂ))

private lemma norm_phaseRootTerm_le {E : Set ℝ} (σ : ℝ) {w : posOpenComponents E → ℝ}
    (hw_nonneg : ∀ C, 0 ≤ w C) (n : ℕ) (p : posOpenComponents E → ZMod n)
    (C : posOpenComponents E) (x : ℝ) :
    ‖phaseRootTerm σ w n p C x‖ ≤ 2 * w C := by
  unfold phaseRootTerm
  rw [norm_mul, Complex.norm_of_nonneg (hw_nonneg C)]
  have hb1 : ‖unitPhase n (p C) * (componentTentBump σ C.1 x : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_unitPhase, one_mul,
      Complex.norm_of_nonneg (componentTentBump_nonneg σ C.1 x)]
    exact componentTentBump_le_one σ C.1 x
  have hb2 : ‖conj (unitPhase n (p C)) * (componentTentBump σ C.1 (-x) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_conj, norm_unitPhase, one_mul,
      Complex.norm_of_nonneg (componentTentBump_nonneg σ C.1 (-x))]
    exact componentTentBump_le_one σ C.1 (-x)
  have hsum :
      ‖unitPhase n (p C) * (componentTentBump σ C.1 x : ℂ) +
          conj (unitPhase n (p C)) * (componentTentBump σ C.1 (-x) : ℂ)‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith)
  nlinarith [hw_nonneg C]

private noncomputable def phaseRoot {E : Set ℝ} (σ b₀ : ℝ) (w : posOpenComponents E → ℝ)
    (n : ℕ) (p : posOpenComponents E → ZMod n) (x : ℝ) : ℂ :=
  (centralTentBump σ b₀ x : ℂ) + ∑' C : posOpenComponents E, phaseRootTerm σ w n p C x

private lemma continuous_phaseRoot {E : Set ℝ} (σ b₀ : ℝ) {w : posOpenComponents E → ℝ}
    (hw_nonneg : ∀ C, 0 ≤ w C) (hw_sum : Summable w) (n : ℕ)
    (p : posOpenComponents E → ZMod n) :
    Continuous (phaseRoot σ b₀ w n p) := by
  unfold phaseRoot
  refine (Complex.continuous_ofReal.comp (continuous_centralTentBump σ b₀)).add ?_
  refine continuous_tsum (fun C ↦ ?_) (hw_sum.mul_left 2)
    (norm_phaseRootTerm_le σ hw_nonneg n p)
  unfold phaseRootTerm
  have hc1 : Continuous (fun x : ℝ ↦ (componentTentBump σ C.1 x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_componentTentBump σ C.1)
  have hc2 : Continuous (fun x : ℝ ↦ (componentTentBump σ C.1 (-x) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_componentTentBump σ C.1).comp continuous_neg)
  exact continuous_const.mul ((continuous_const.mul hc1).add (continuous_const.mul hc2))

private lemma isPositiveDefiniteSub_phaseRoot {E : Set ℝ} (σ b₀ : ℝ) {w : posOpenComponents E → ℝ}
    (hw_nonneg : ∀ C, 0 ≤ w C) (hw_sum : Summable w) (hw_le : (∑' C, w C) ≤ 1)
    (n : ℕ) (p : posOpenComponents E → ZMod n) :
    IsPositiveDefiniteSub (phaseRoot σ b₀ w n p) := by
  set S : ℝ := ∑' C : posOpenComponents E, w C
  have h3S : 0 ≤ 3 - 2 * S := by linarith
  let pd₁ : ℝ → ℂ := fun x ↦ (3 - 2 * S) • (tentKernel σ x : ℂ)
  let pd₂ : ℝ → ℂ := fun x ↦ (1 / 2 : ℝ) •
    (2 * (tentKernel σ x : ℂ) + (1 : ℂ) * (intervalTentBump σ (-b₀) b₀ x : ℂ) +
      conj (1 : ℂ) * (intervalTentBump σ (-b₀) b₀ (-x) : ℂ))
  let pd₃Term : posOpenComponents E → ℝ → ℂ := fun C x ↦ (w C) •
    (2 * (tentKernel σ x : ℂ) + unitPhase n (p C) * (componentTentBump σ C.1 x : ℂ) +
      conj (unitPhase n (p C)) * (componentTentBump σ C.1 (-x) : ℂ))
  have hpd₁ : IsPositiveDefiniteSub pd₁ := (isPositiveDefiniteSub_tentKernel σ).real_smul h3S
  have hpd₂ : IsPositiveDefiniteSub pd₂ :=
    (isPositiveDefiniteSub_two_mul_add_intervalTentBump σ (-b₀) b₀ norm_one).real_smul
      (by norm_num)
  have hpd₃ : ∀ C : posOpenComponents E, IsPositiveDefiniteSub (pd₃Term C) := fun C ↦
    (isPositiveDefiniteSub_two_mul_add_componentTentBump σ C.1
      (norm_unitPhase n (p C))).real_smul (hw_nonneg C)
  have hhasSum : ∀ x : ℝ, HasSum (fun C ↦ pd₃Term C x)
      (((2 * S : ℝ) : ℂ) * (tentKernel σ x : ℂ) +
        ∑' C : posOpenComponents E, phaseRootTerm σ w n p C x) := by
    intro x
    have hs1 : HasSum (fun C : posOpenComponents E ↦ (w C : ℂ) * (2 * (tentKernel σ x : ℂ)))
        (((2 * S : ℝ) : ℂ) * (tentKernel σ x : ℂ)) := by
      have hmul := (Complex.hasSum_ofReal.mpr hw_sum.hasSum).mul_right (2 * (tentKernel σ x : ℂ))
      simpa [S, mul_assoc, mul_left_comm] using hmul
    have hs2 : HasSum (fun C : posOpenComponents E ↦ phaseRootTerm σ w n p C x)
        (∑' C : posOpenComponents E, phaseRootTerm σ w n p C x) :=
      (Summable.of_norm_bounded (hw_sum.mul_left 2)
        (fun C ↦ norm_phaseRootTerm_le σ hw_nonneg n p C x)).hasSum
    refine (hs1.add hs2).congr_fun fun C ↦ ?_
    dsimp only [pd₃Term, phaseRootTerm]
    rw [Complex.real_smul]
    ring
  have heq : phaseRoot σ b₀ w n p =
      fun x ↦ pd₁ x + pd₂ x + ∑' C : posOpenComponents E, pd₃Term C x := by
    ext x
    rw [(hhasSum x).tsum_eq]
    dsimp only [phaseRoot, centralTentBump, pd₁, pd₂]
    simp only [Complex.real_smul, map_one, one_mul]
    push_cast
    ring
  rw [heq]
  exact (hpd₁.add hpd₂).add
    (isPositiveDefiniteSub_tsum hpd₃ fun x ↦ (hhasSum x).summable)

private lemma phaseRoot_eval_central {E : Set ℝ} (hE_open : IsOpen E) (h0 : 0 ∈ E)
    (hsym : -E = E) {σ : ℝ} (hσ : 0 < σ)
    (hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C)
    (b₀ : ℝ) (w : posOpenComponents E → ℝ) (n : ℕ) (p : posOpenComponents E → ZMod n)
    {x : ℝ} (hx : x ∈ connectedComponentIn E 0) :
    phaseRoot σ b₀ w n p x = (centralTentBump σ b₀ x : ℂ) := by
  dsimp only [phaseRoot]
  have hzero : (fun C : posOpenComponents E ↦ phaseRootTerm σ w n p C x) = fun _ ↦ 0 := by
    ext C
    have hdisj : Disjoint (connectedComponentIn E 0) C.1 :=
      pairwiseDisjoint_openComponents E (connectedComponentIn_mem_openComponents h0)
        (coe_mem_openComponents C)
        (fun heq ↦ connectedComponentIn_zero_notMem_posOpenComponents h0 (heq ▸ C.2))
    have hnx_C₀ : -x ∈ connectedComponentIn E 0 := by
      have hsym_C₀ : -connectedComponentIn E 0 = connectedComponentIn E 0 :=
        (neg_eq_self_iff_eq_connectedComponentIn_zero h0 hsym
          (connectedComponentIn_mem_openComponents h0)).mpr rfl
      rw [← hsym_C₀]
      exact Set.neg_mem_neg.mpr hx
    have hb1 :=
      componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C (Set.disjoint_left.mp hdisj hx)
    have hb2 :=
      componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C (Set.disjoint_left.mp hdisj hnx_C₀)
    simp [phaseRootTerm, hb1, hb2]
  rw [hzero, tsum_zero, add_zero]

private lemma phaseRoot_eval_pos {E : Set ℝ} (hE_open : IsOpen E) (h0 : 0 ∈ E)
    {σ b₀ : ℝ} (hσ : 0 < σ) (hσb₀ : σ ≤ b₀) (hC₀_eq : connectedComponentIn E 0 = Set.Ioo (-b₀) b₀)
    (hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C)
    (w : posOpenComponents E → ℝ) (n : ℕ) (p : posOpenComponents E → ZMod n)
    (C₁ : posOpenComponents E) {x : ℝ} (hx : x ∈ C₁.1) :
    phaseRoot σ b₀ w n p x =
      (w C₁ : ℂ) * (unitPhase n (p C₁) * (componentTentBump σ C₁.1 x : ℂ)) := by
  have hdisj₀ : Disjoint (connectedComponentIn E 0) C₁.1 :=
    pairwiseDisjoint_openComponents E (connectedComponentIn_mem_openComponents h0)
      (coe_mem_openComponents C₁)
      (fun heq ↦ connectedComponentIn_zero_notMem_posOpenComponents h0 (heq ▸ C₁.2))
  have hu₀_zero : centralTentBump σ b₀ x = 0 := by
    refine not_imp_comm.mp (centralTentBump_ne_zero_iff hσ hσb₀ x).mp ?_
    rw [← hC₀_eq]
    exact Set.disjoint_right.mp hdisj₀ hx
  have hx_pos : 0 < x := Set.mem_Ioi.mp (coe_subset_Ioi C₁ hx)
  have hnx_not : ∀ C : posOpenComponents E, -x ∉ C.1 := fun C hnx ↦ by
    linarith [Set.mem_Ioi.mp (coe_subset_Ioi C hnx)]
  dsimp only [phaseRoot]
  rw [hu₀_zero, Complex.ofReal_zero, zero_add, tsum_eq_single C₁]
  · have hb2 := componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C₁ (hnx_not C₁)
    simp [phaseRootTerm, hb2]
  · intro C hne
    have hdisjC : Disjoint C.1 C₁.1 :=
      pairwiseDisjoint_openComponents E (coe_mem_openComponents C)
        (coe_mem_openComponents C₁) (Subtype.coe_ne_coe.mpr hne)
    have hb1 :=
      componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C (Set.disjoint_right.mp hdisjC hx)
    have hb2 := componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C (hnx_not C)
    simp [phaseRootTerm, hb1, hb2]

private lemma phaseRoot_eval_outside {E : Set ℝ} (hE_open : IsOpen E) (h0 : 0 ∈ E)
    (hsym : -E = E) {σ b₀ : ℝ} (hσ : 0 < σ) (hσb₀ : σ ≤ b₀)
    (hC₀_eq : connectedComponentIn E 0 = Set.Ioo (-b₀) b₀)
    (hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C)
    (w : posOpenComponents E → ℝ) (n : ℕ) (p : posOpenComponents E → ZMod n)
    {x : ℝ} (hx_not : x ∉ E) :
    phaseRoot σ b₀ w n p x = 0 := by
  have hx_not_C₀ : x ∉ Set.Ioo (-b₀) b₀ := by
    rw [← hC₀_eq]
    exact fun hx0 ↦ hx_not (subset_of_mem_openComponents
      (connectedComponentIn_mem_openComponents h0) hx0)
  have hu₀_zero : centralTentBump σ b₀ x = 0 :=
    not_imp_comm.mp (centralTentBump_ne_zero_iff hσ hσb₀ x).mp hx_not_C₀
  have hnx_not : -x ∉ E := fun hnx ↦ hx_not (hsym ▸ Set.mem_neg.mpr hnx)
  dsimp only [phaseRoot]
  have hzero : (fun C : posOpenComponents E ↦ phaseRootTerm σ w n p C x) = fun _ ↦ 0 := by
    ext C
    have hb1 := componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C
      (fun h ↦ hx_not (subset_of_mem_openComponents (coe_mem_openComponents C) h))
    have hb2 := componentTentBump_eq_zero_of_notMem hE_open hσ hdiam C
      (fun h ↦ hnx_not (subset_of_mem_openComponents (coe_mem_openComponents C) h))
    simp [phaseRootTerm, hb1, hb2]
  rw [hu₀_zero, Complex.ofReal_zero, zero_add, hzero, tsum_zero]

/-- For any origin-symmetric proper open subset `E ⊆ ℝ` containing `0` whose connected components
have extended diameter at least `2 * σ` (`0 < σ`), and any integer `n ≥ 2`, there exist an
`n`-divisible positive-definite function `f` with `essentialSupport f = E` and an injective family
`g : (posOpenComponents E → ZMod n) → ℝ → ℂ` of `n`-th positive-definite roots of `f`. -/
theorem exists_phaseFamily_posDefRoots {E : Set ℝ} (hE_open : IsOpen E)
    (h0 : 0 ∈ E) (hsym : -E = E) (hE_univ : E ≠ Set.univ)
    {σ : ℝ} (hσ : 0 < σ)
    (hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : ℝ → ℂ) (g : (posOpenComponents E → ZMod n) → ℝ → ℂ),
      IsNDivisiblePosDef n f ∧
      essentialSupport f = E ∧
      Function.Injective g ∧
      ∀ p, g p ∈ posDefRoots n f := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  obtain ⟨b₀, -, hσb₀, hC₀_eq⟩ :=
    exists_connectedComponentIn_zero_eq_Ioo hE_open h0 hsym hE_univ hdiam
  have hcount : Countable (posOpenComponents E) := (countable_posOpenComponents hE_open).to_subtype
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat (posOpenComponents E)
  let w : posOpenComponents E → ℝ := fun C ↦ (1 / 2 : ℝ) ^ (enc C + 1)
  have hw_pos : ∀ C : posOpenComponents E, 0 < w C := fun C ↦ by dsimp only [w]; positivity
  have hw_nonneg : ∀ C : posOpenComponents E, 0 ≤ w C := fun C ↦ (hw_pos C).le
  have hw_sum : Summable w := hasSum_half_pow_succ.summable.comp_injective henc_inj
  have hw_le : (∑' C : posOpenComponents E, w C) ≤ 1 := by
    calc
      (∑' C : posOpenComponents E, w C)
        ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) :=
          hw_sum.tsum_le_tsum_of_inj enc henc_inj (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
            hasSum_half_pow_succ.summable
      _ = 1 := hasSum_half_pow_succ.tsum_eq
  have huC_supp : ∀ (C : posOpenComponents E) (x : ℝ),
      componentTentBump σ C.1 x ≠ 0 ↔ x ∈ C.1 := fun C x ↦
    Set.ext_iff.mp
      (essentialSupport_componentTentBump hE_open C.2 hσ (hdiam C.1 (coe_mem_openComponents C))) x
  let g : (posOpenComponents E → ZMod n) → ℝ → ℂ := phaseRoot σ b₀ w n
  have hg_pd : ∀ p, IsPositiveDefiniteSub (g p) :=
    isPositiveDefiniteSub_phaseRoot σ b₀ hw_nonneg hw_sum hw_le n
  have hg_eval_C₀ : ∀ p {x : ℝ}, x ∈ connectedComponentIn E 0 →
      g p x = (centralTentBump σ b₀ x : ℂ) :=
    fun p _ hx ↦ phaseRoot_eval_central hE_open h0 hsym hσ hdiam b₀ w n p hx
  have hg_eval_pos : ∀ p (C₁ : posOpenComponents E) {x : ℝ}, x ∈ C₁.1 →
      g p x = (w C₁ : ℂ) * (unitPhase n (p C₁) * (componentTentBump σ C₁.1 x : ℂ)) :=
    fun p C₁ _ hx ↦ phaseRoot_eval_pos hE_open h0 hσ hσb₀ hC₀_eq hdiam w n p C₁ hx
  have hg_eval_outside : ∀ p {x : ℝ}, x ∉ E → g p x = 0 :=
    fun p _ hx ↦ phaseRoot_eval_outside hE_open h0 hsym hσ hσb₀ hC₀_eq hdiam w n p hx
  have hg_nontriv : ∀ p, IsNontrivialContPosDef (g p) := by
    intro p
    refine isNontrivialContPosDef_iff.mpr
      ⟨continuous_phaseRoot σ b₀ hw_nonneg hw_sum n p, ?_, hg_pd p⟩
    intro hzero
    have hg0 : g p 0 = 0 := congr_fun hzero 0
    rw [hg_eval_C₀ p (mem_connectedComponentIn h0)] at hg0
    linarith [Complex.ofReal_eq_zero.mp hg0, four_le_centralTentBump_zero hσ b₀]
  let f : ℝ → ℂ := g 0 ^ n
  have hg_pow : ∀ p, g p ^ n = f := by
    intro p
    ext x
    change g p x ^ n = g 0 x ^ n
    by_cases hxE : x ∈ E
    · have hCx : connectedComponentIn E x ∈ openComponents E :=
        connectedComponentIn_mem_openComponents hxE
      have hx_mem : x ∈ connectedComponentIn E x := mem_connectedComponentIn hxE
      rcases mem_openComponents_trichotomy hCx with hC0 | hCpos | hCneg
      · rw [hC0] at hx_mem
        rw [hg_eval_C₀ p hx_mem, hg_eval_C₀ 0 hx_mem]
      · let C₁ : posOpenComponents E := ⟨connectedComponentIn E x, hCpos⟩
        rw [hg_eval_pos p C₁ hx_mem, hg_eval_pos 0 C₁ hx_mem]
        simp only [Pi.zero_apply, unitPhase_zero, one_mul, mul_pow, unitPhase_pow hn0]
      · let C₁ : posOpenComponents E :=
          (posOpenComponentsNegEquiv hsym).symm ⟨connectedComponentIn E x, hCneg⟩
        have hnx_mem : -x ∈ C₁.1 := by
          rw [coe_posOpenComponentsNegEquiv_symm_apply]
          exact Set.neg_mem_neg.mpr hx_mem
        have hp_neg : g p x = conj (g p (-x)) := by simpa [neg_neg] using (hg_pd p).map_neg (-x)
        have h0_neg : g 0 x = conj (g 0 (-x)) := by simpa [neg_neg] using (hg_pd 0).map_neg (-x)
        rw [hp_neg, h0_neg, ← map_pow, ← map_pow]
        congr 1
        rw [hg_eval_pos p C₁ hnx_mem, hg_eval_pos 0 C₁ hnx_mem]
        simp only [Pi.zero_apply, unitPhase_zero, one_mul, mul_pow, unitPhase_pow hn0]
    · rw [hg_eval_outside p hxE, hg_eval_outside 0 hxE]
  have hsupp_g0 : essentialSupport (g 0) = E := by
    ext x
    rw [mem_essentialSupport_iff]
    refine ⟨fun hne ↦ by by_contra hxE; exact hne (hg_eval_outside 0 hxE), fun hxE ↦ ?_⟩
    have hCx : connectedComponentIn E x ∈ openComponents E :=
      connectedComponentIn_mem_openComponents hxE
    have hx_mem : x ∈ connectedComponentIn E x := mem_connectedComponentIn hxE
    rcases mem_openComponents_trichotomy hCx with hC0 | hCpos | hCneg
    · rw [hC0] at hx_mem
      rw [hg_eval_C₀ 0 hx_mem]
      exact Complex.ofReal_ne_zero.mpr ((centralTentBump_ne_zero_iff hσ hσb₀ x).mpr
        (hC₀_eq ▸ hx_mem))
    · let C₁ : posOpenComponents E := ⟨connectedComponentIn E x, hCpos⟩
      rw [hg_eval_pos 0 C₁ hx_mem]
      simp only [Pi.zero_apply, unitPhase_zero, one_mul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hw_pos C₁).ne')
        (Complex.ofReal_ne_zero.mpr ((huC_supp C₁ x).mpr hx_mem))
    · let C₁ : posOpenComponents E :=
        (posOpenComponentsNegEquiv hsym).symm ⟨connectedComponentIn E x, hCneg⟩
      have hnx_mem : -x ∈ C₁.1 := by
        rw [coe_posOpenComponentsNegEquiv_symm_apply]
        exact Set.neg_mem_neg.mpr hx_mem
      have h0_neg : g 0 x = conj (g 0 (-x)) := by simpa [neg_neg] using (hg_pd 0).map_neg (-x)
      rw [h0_neg, map_ne_zero, hg_eval_pos 0 C₁ hnx_mem]
      simp only [Pi.zero_apply, unitPhase_zero, one_mul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hw_pos C₁).ne')
        (Complex.ofReal_ne_zero.mpr ((huC_supp C₁ (-x)).mpr hnx_mem))
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ hgeq
    ext C₁
    obtain ⟨x, hx⟩ := nonempty_of_mem_openComponents (coe_mem_openComponents C₁)
    have hval : g p₁ x = g p₂ x := congr_fun hgeq x
    rw [hg_eval_pos p₁ C₁ hx, hg_eval_pos p₂ C₁ hx] at hval
    have hw_ne : (w C₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos C₁).ne'
    have hu_ne : (componentTentBump σ C₁.1 x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((huC_supp C₁ x).mpr hx)
    exact unitPhase_injective (mul_right_cancel₀ hu_ne (mul_left_cancel₀ hw_ne hval))
  refine ⟨f, g, isNDivisiblePosDef_iff_exists.mpr ⟨g 0, hg_nontriv 0, rfl⟩, ?_, hg_inj,
    fun p ↦ mem_posDefRoots_iff.mpr ⟨hg_nontriv p, hg_pow p⟩⟩
  rw [essentialSupport_pow hn0, hsupp_g0]

end UnifiedPhaseFamily

/-! ### 4. Exact root cardinality for finitely many components -/

section FiniteComponentConstruction

private lemma compCount_univ : compCount (Set.univ : Set ℝ) = 1 := by
  have huniv : openComponents (Set.univ : Set ℝ) = {Set.univ} := by
    ext C
    rw [mem_openComponents_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, rfl⟩
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    · rintro rfl
      refine ⟨0, Set.mem_univ 0, ?_⟩
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  rw [compCount_def, huniv, Set.encard_singleton]

private lemma ediam_pos_of_isOpen_nonempty {C : Set ℝ} (hopen : IsOpen C) (hne : C.Nonempty) :
    0 < Metric.ediam C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  have hy : x + ε / 2 ∈ C := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  exact Metric.ediam_pos_iff'.mpr ⟨x, hx, x + ε / 2, hy, by linarith⟩

/-- For every integer `n ≥ 2`, every integer `k ≥ 1`, and every origin-symmetric open subset
`E ⊆ ℝ` containing `0` with `compCount E = 2 * k - 1`, there exists an `n`-divisible
positive-definite function `f` in $PD_n(\mathbb{R})$ such that `essentialSupport f = E` and
`(posDefRoots n f).encard = n ^ (k - 1)`. -/
theorem exists_isNDivisiblePosDef_card_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {E : Set ℝ} (hE_open : IsOpen E) (h0 : 0 ∈ E) (hsym : -E = E)
    (hcomp : compCount E = ((2 * k - 1 : ℕ) : ℕ∞)) :
    ∃ f : ℝ → ℂ, IsNDivisiblePosDef n f ∧ essentialSupport f = E ∧
      (posDefRoots n f).encard = (n : ℕ∞) ^ (k - 1) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  by_cases hE_univ : E = Set.univ
  · subst hE_univ
    rw [compCount_univ] at hcomp
    have hnat : 1 = 2 * k - 1 := by exact_mod_cast hcomp
    have hk1 : k = 1 := by omega
    subst hk1
    let f : ℝ → ℂ := fun _ ↦ (1 : ℂ)
    have hf_root : f ∈ posDefRoots n f :=
      mem_posDefRoots_iff.mpr ⟨isNontrivialContPosDef_const_one, by ext; simp [f]⟩
    have hf_div : IsNDivisiblePosDef n f :=
      isNDivisiblePosDef_iff.mpr ⟨isNontrivialContPosDef_const_one, ⟨f, hf_root⟩⟩
    have hsupp : essentialSupport f = Set.univ := by
      ext x
      simp [mem_essentialSupport_iff, f]
    have hle : (posDefRoots n f).encard ≤ 1 := by
      simpa using card_posDefRoots_le hn le_rfl hf_div (by rw [hsupp, compCount_univ]; norm_num)
    have hge : 1 ≤ (posDefRoots n f).encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨f, hf_root⟩
    exact ⟨f, hf_div, hsupp, by simpa using le_antisymm hle hge⟩
  · have hfin_open : (openComponents E).Finite :=
      Set.finite_of_encard_eq_coe (compCount_def E ▸ hcomp)
    have hne_open : hfin_open.toFinset.Nonempty :=
      (Set.Finite.toFinset_nonempty hfin_open).mpr
        ⟨connectedComponentIn E 0, connectedComponentIn_mem_openComponents h0⟩
    obtain ⟨Cₘ, hCₘ_fin, hCₘ_min⟩ :=
      Finset.exists_min_image hfin_open.toFinset Metric.ediam hne_open
    have hCₘ_mem : Cₘ ∈ openComponents E := hfin_open.mem_toFinset.mp hCₘ_fin
    have hd_pos : 0 < Metric.ediam Cₘ :=
      ediam_pos_of_isOpen_nonempty (isOpen_of_mem_openComponents hE_open hCₘ_mem)
        (nonempty_of_mem_openComponents hCₘ_mem)
    set d : ℝ≥0∞ := min (Metric.ediam Cₘ) 1
    have hd0 : 0 < d := lt_min hd_pos zero_lt_one
    have hd_top : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set σ : ℝ := d.toReal / 2
    have hσ : 0 < σ := half_pos (ENNReal.toReal_pos hd0.ne' hd_top)
    have hdiam : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C := by
      intro C hC
      have h2σ : 2 * σ = d.toReal := by dsimp only [σ]; ring
      rw [h2σ, ENNReal.ofReal_toReal hd_top]
      exact (min_le_left _ _).trans (hCₘ_min C (hfin_open.mem_toFinset.mpr hC))
    obtain ⟨f, g, hf_div, hsupp, hg_inj, hg_mem⟩ :=
      exists_phaseFamily_posDefRoots hE_open h0 hsym hE_univ hσ hdiam hn
    have hle : (posDefRoots n f).encard ≤ (n : ℕ∞) ^ (k - 1) :=
      card_posDefRoots_le hn hk hf_div (by rwa [hsupp])
    have hencard_pos : (posOpenComponents E).encard = (k - 1 : ℕ) :=
      encard_posOpenComponents_of_compCount_eq hk h0 hsym hcomp
    have hfin_pos : (posOpenComponents E).Finite := Set.finite_of_encard_eq_coe hencard_pos
    let _ : Fintype (posOpenComponents E) := hfin_pos.fintype
    have hcard_pos : Fintype.card (posOpenComponents E) = k - 1 := by
      have hcoe : ((Fintype.card (posOpenComponents E) : ℕ) : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) := by
        rw [Set.coe_fintypeCard, hencard_pos]
      exact Nat.cast_inj.mp hcoe
    let emb : (posOpenComponents E → ZMod n) → posDefRoots n f :=
      fun p ↦ ⟨g p, hg_mem p⟩
    have hemb_inj : Function.Injective emb :=
      fun p₁ p₂ hp ↦ hg_inj (Subtype.ext_iff.mp hp)
    have hge : (n : ℕ∞) ^ (k - 1) ≤ (posDefRoots n f).encard := by
      have hcard_ge : ENat.card (posOpenComponents E → ZMod n) ≤ ENat.card (posDefRoots n f) :=
        ENat.card_le_card_of_injective hemb_inj
      rw [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fun, ZMod.card,
        hcard_pos, Nat.cast_pow] at hcard_ge
      exact hcard_ge
    exact ⟨f, hf_div, hsupp, le_antisymm hle hge⟩

/-- Joint intended-domain witness for `exists_isNDivisiblePosDef_card_eq`: for every `n ≥ 2`, the
three-component origin-symmetric open set `(-4, -2) ∪ (-1, 1) ∪ (2, 4)` supports an `n`-divisible
positive-definite function `f` with `essentialSupport f = (-4, -2) ∪ (-1, 1) ∪ (2, 4)` and
`(posDefRoots n f).encard = n`. -/
theorem exists_isNDivisiblePosDef_threeComponents {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℝ → ℂ, IsNDivisiblePosDef n f ∧
      essentialSupport f = Set.Ioo (-4 : ℝ) (-2) ∪ Set.Ioo (-1 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 4 ∧
      (posDefRoots n f).encard = (n : ℕ∞) := by
  let E : Set ℝ := Set.Ioo (-4 : ℝ) (-2) ∪ Set.Ioo (-1 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 4
  let I : Fin 3 → Set ℝ := fun i ↦
    match i with
    | 0 => Set.Ioo (-4 : ℝ) (-2)
    | 1 => Set.Ioo (-1 : ℝ) 1
    | 2 => Set.Ioo (2 : ℝ) 4
  have hE_eq : E = ⋃ i : Fin 3, I i := by
    ext x
    simp only [E, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, I]
    tauto
  have hE_open : IsOpen E := (isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo
  have h0 : (0 : ℝ) ∈ E := Or.inl (Or.inr ⟨by norm_num, by norm_num⟩)
  have hsym : -E = E := by
    ext x
    simp only [E, Set.mem_neg, Set.mem_union, Set.mem_Ioo]
    constructor <;> rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
  have hcomp : compCount E = ((2 * 2 - 1 : ℕ) : ℕ∞) := by
    rw [hE_eq, compCount_iUnion_of_disjoint_frontier]
    · simp
    · intro i
      fin_cases i <;> exact isConnected_Ioo (by norm_num)
    · intro i
      fin_cases i <;> exact isOpen_Ioo
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
           simp only [I, Set.mem_Ioo] at hx₁ hx₂
           linarith)
    · intro i
      rw [← hE_eq]
      fin_cases i <;>
        · dsimp only [I]
          rw [frontier_Ioo (by norm_num)]
          refine Set.disjoint_left.mpr fun x hx hmem ↦ ?_
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, E, Set.mem_union,
            Set.mem_Ioo] at hx hmem
          rcases hx with rfl | rfl <;> rcases hmem with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;>
            linarith
  simpa using exists_isNDivisiblePosDef_card_eq hn (k := 2) (by omega) hE_open h0 hsym hcomp

end FiniteComponentConstruction

/-! ### 5. Infinite root cardinality under uniform component diameter bound -/

section InfiniteComponentConstruction

/-- For any origin-symmetric open subset `E ⊆ ℝ` containing `0` with infinitely many connected
components (`compCount E = ⊤`) whose infimum extended component diameter equals
`ENNReal.ofReal (2 * σ)` for some `σ > 0`, and any integer `n ≥ 2`, there exists an `n`-divisible
positive-definite function `f` in $PD_n(\mathbb{R})$ with `essentialSupport f = E` and
`(posDefRoots n f).encard = ⊤`. -/
theorem exists_isNDivisiblePosDef_card_eq_top {E : Set ℝ} (hE_open : IsOpen E)
    (h0 : 0 ∈ E) (hsym : -E = E) (hcomp : compCount E = ⊤)
    {σ : ℝ} (hσ : 0 < σ)
    (hdiam : (⨅ C ∈ openComponents E, Metric.ediam C) = ENNReal.ofReal (2 * σ))
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℝ → ℂ, IsNDivisiblePosDef n f ∧ essentialSupport f = E ∧
      (posDefRoots n f).encard = ⊤ := by
  classical
  have hE_univ : E ≠ Set.univ := by
    rintro rfl
    rw [compCount_univ] at hcomp
    exact ENat.one_ne_top hcomp
  have hdiam_le : ∀ C ∈ openComponents E, ENNReal.ofReal (2 * σ) ≤ Metric.ediam C := by
    intro C hC
    rw [← hdiam]
    exact biInf_le Metric.ediam hC
  obtain ⟨f, g, hf_div, hsupp, hg_inj, hg_mem⟩ :=
    exists_phaseFamily_posDefRoots hE_open h0 hsym hE_univ hσ hdiam_le hn
  have hpos_encard : (posOpenComponents E).encard = ⊤ := by
    rw [compCount_eq_one_add_two_mul_posOpenComponents h0 hsym] at hcomp
    cases hm : (posOpenComponents E).encard with
    | top => rfl
    | coe m =>
      rw [hm] at hcomp
      have hcoe : (((1 + 2 * m : ℕ) : ℕ∞)) = ⊤ := by exact_mod_cast hcomp
      exact absurd hcoe (ENat.natCast_ne_top _)
  have hpos_inf : Infinite (posOpenComponents E) :=
    Set.infinite_coe_iff.mpr (Set.encard_eq_top_iff.mp hpos_encard)
  let _ : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨z₀, z₁, hz_ne⟩ := exists_pair_ne (ZMod n)
  let ind : posOpenComponents E → (posOpenComponents E → ZMod n) :=
    fun C₀ C ↦ if C = C₀ then z₁ else z₀
  have hind_inj : Function.Injective ind := by
    intro C₁ C₂ heq
    by_contra hne
    have hval := congr_fun heq C₁
    simp only [ind, ↓reduceIte, hne] at hval
    exact hz_ne hval.symm
  let emb : posOpenComponents E → posDefRoots n f :=
    fun C₀ ↦ ⟨g (ind C₀), hg_mem (ind C₀)⟩
  have hemb_inj : Function.Injective emb :=
    fun C₁ C₂ heq ↦ hind_inj (hg_inj (Subtype.ext_iff.mp heq))
  have hroots_inf : Infinite (posDefRoots n f) := Infinite.of_injective emb hemb_inj
  exact ⟨f, hf_div, hsupp, Set.encard_eq_top_iff.mpr (Set.infinite_coe_iff.mp hroots_inf)⟩

end InfiniteComponentConstruction

/-! ### 6. Periodic open-union witness for infinite root cardinality -/

section PeriodicOpenUnionWitness

/-- The origin-symmetric periodic union `⋃ m : ℤ, (3 * m - 1, 3 * m + 1)` of disjoint open intervals
of length `2`. -/
def periodicOpenUnion : Set ℝ :=
  ⋃ m : ℤ, Set.Ioo (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)

/-- Definitional expansion of `Papers.arxiv_2210_03503.periodicOpenUnion`. -/
theorem periodicOpenUnion_def :
    periodicOpenUnion = ⋃ m : ℤ, Set.Ioo (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2210_03503.periodicOpenUnion`. -/
@[simp, grind =]
theorem mem_periodicOpenUnion_iff {x : ℝ} :
    x ∈ periodicOpenUnion ↔ ∃ m : ℤ, 3 * (m : ℝ) - 1 < x ∧ x < 3 * (m : ℝ) + 1 := by
  simp [periodicOpenUnion_def]

/-- `periodicOpenUnion` is an open subset of `ℝ`. -/
theorem isOpen_periodicOpenUnion : IsOpen periodicOpenUnion := by
  rw [periodicOpenUnion_def]
  exact isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- `0` belongs to `periodicOpenUnion`. -/
theorem zero_mem_periodicOpenUnion : (0 : ℝ) ∈ periodicOpenUnion :=
  mem_periodicOpenUnion_iff.mpr ⟨0, by norm_num, by norm_num⟩

/-- `periodicOpenUnion` is symmetric under negation. -/
theorem neg_periodicOpenUnion : -periodicOpenUnion = periodicOpenUnion := by
  ext x
  simp only [Set.mem_neg, mem_periodicOpenUnion_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    refine ⟨-m, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨m, h1, h2⟩
    refine ⟨-m, ?_, ?_⟩ <;> push_cast at h1 h2 ⊢ <;> linarith

private lemma disjoint_frontier_periodicCell (m : ℤ) :
    Disjoint (frontier (Set.Ioo (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1))) periodicOpenUnion := by
  rw [frontier_Ioo (by linarith : 3 * (m : ℝ) - 1 < 3 * (m : ℝ) + 1)]
  refine Set.disjoint_left.mpr fun x hx hmem ↦ ?_
  obtain ⟨k, hk1, hk2⟩ := mem_periodicOpenUnion_iff.mp hmem
  rcases Set.mem_insert_iff.mp hx with rfl | hx_right
  · have hkm_real : (k : ℝ) < (m : ℝ) := by linarith
    have hkm : k + 1 ≤ m := Int.add_one_le_iff.mpr (Int.cast_lt.mp hkm_real)
    have hkm_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith
  · rw [Set.mem_singleton_iff] at hx_right
    subst hx_right
    have hmk_real : (m : ℝ) < (k : ℝ) := by linarith
    have hmk : m + 1 ≤ k := Int.add_one_le_iff.mpr (Int.cast_lt.mp hmk_real)
    have hmk_le : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
    linarith

/-- `periodicOpenUnion` has infinitely many connected components (`compCount = ⊤`). -/
theorem compCount_periodicOpenUnion : compCount periodicOpenUnion = ⊤ := by
  rw [periodicOpenUnion_def, compCount_iUnion_of_disjoint_frontier]
  · exact ENat.card_eq_top_of_infinite
  · exact fun m ↦ isConnected_Ioo (by linarith)
  · exact fun _ ↦ isOpen_Ioo
  · intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hx₁.2, hx₂.1]
    · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hx₁.1, hx₂.2]
  · intro m
    rw [← periodicOpenUnion_def]
    exact disjoint_frontier_periodicCell m

/-- Every connected component of `periodicOpenUnion` has extended diameter `2`, so the infimum of
component diameters equals `ENNReal.ofReal (2 * 1)`. -/
theorem inf_diam_openComponents_periodicOpenUnion :
    (⨅ C ∈ openComponents periodicOpenUnion, Metric.ediam C) = ENNReal.ofReal (2 * 1) := by
  have hcomp_eq : openComponents periodicOpenUnion =
      Set.range (fun m : ℤ ↦ Set.Ioo (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)) := by
    rw [periodicOpenUnion_def, openComponents_iUnion_of_disjoint_frontier]
    · exact fun m ↦ isConnected_Ioo (by linarith)
    · exact fun _ ↦ isOpen_Ioo
    · intro m
      rw [← periodicOpenUnion_def]
      exact disjoint_frontier_periodicCell m
  rw [hcomp_eq]
  have h0_mem : Set.Ioo (3 * ((0 : ℤ) : ℝ) - 1) (3 * ((0 : ℤ) : ℝ) + 1) ∈
      Set.range (fun m : ℤ ↦ Set.Ioo (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)) :=
    Set.mem_range_self 0
  refine le_antisymm ?_ ?_
  · refine (biInf_le Metric.ediam h0_mem).trans_eq ?_
    rw [Real.ediam_Ioo]
    congr 1
    ring
  · refine le_iInf₂ fun C hC ↦ ?_
    obtain ⟨m, rfl⟩ := Set.mem_range.mp hC
    rw [Real.ediam_Ioo]
    exact le_of_eq (by congr 1; ring)

/-- Joint intended-domain witness for `exists_isNDivisiblePosDef_card_eq_top`: for every `n ≥ 2`,
`periodicOpenUnion` supports an `n`-divisible positive-definite function `f` with
`essentialSupport f = periodicOpenUnion` and `(posDefRoots n f).encard = ⊤`. -/
theorem exists_isNDivisiblePosDef_periodicOpenUnion {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℝ → ℂ, IsNDivisiblePosDef n f ∧ essentialSupport f = periodicOpenUnion ∧
      (posDefRoots n f).encard = ⊤ :=
  exists_isNDivisiblePosDef_card_eq_top isOpen_periodicOpenUnion zero_mem_periodicOpenUnion
    neg_periodicOpenUnion compCount_periodicOpenUnion zero_lt_one
    inf_diam_openComponents_periodicOpenUnion hn

end PeriodicOpenUnionWitness

end Papers.arxiv_2210_03503
